//! Checks the proof in vlean claims, for leap-elab and leap-kernel.
//!
//! `leap-claim-verifier < CLAIM` prints what the claim shows, as one line of JSON ([`Answer`]). leap-elab compares it with
//! the theorem that uses the claim.
//!
//! `leap-claim-verifier --serve-socket` answers leap-kernel's questions, whether a claim proves the statement of these
//! hashes, until its standard input ends ([`serve`]).
//!
//! `leap-claim-verifier --keys` prints the SHA-256 of the verifying keys in it, for the release's check that they are those
//! that leap-kernel pins. `leap-claim-verifier --releases` prints the [`RELEASES`] that it takes.
//!
//! The process gives up the file system, the network and everything else but computing before it reads a claim ([`confine`]).
#![forbid(unsafe_code)]
mod confine;
mod serve;

use serde::{Deserialize, Serialize};
use std::io::Read;
use vlean_verify::Verifier;
use vlean_verify::bundle::{self, Bundle};
use vlean_verify::wire::{Declaration, Document, Hex, Kind, Record};

/// What a claim shows, or why it shows nothing. `leap/src/claims/verifier.rs` reads it.
#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
enum Answer {
    Openings(Vec<Opening>),
    Refused(Refusal),
}

#[derive(Clone, Serialize)]
struct Refusal {
    reason: Reason,
    detail: String,
}

#[derive(Clone, Copy, Serialize)]
#[serde(rename_all = "camelCase")]
enum Reason {
    NotAClaim,
    /// A vlean file of another kind, such as the publication a claim is opened from.
    OtherKind,
    /// A claim written in a format this verifier does not read. Its proof may be good.
    OtherFormat,
    /// A claim whose proof is about another kind of hash.
    OtherVersion,
    Damaged,
    /// The proof assumes declarations it does not prove.
    Conditional,
    Unproven,
    /// The claim is sound and does not prove the statement asked about, or not from the axioms asked about.
    OpeningMismatch,
}

#[derive(Clone, Serialize)]
struct Opening {
    /// As vlean writes it.
    name: String,
    #[serde(skip)]
    address: Hex,
    #[serde(skip)]
    info: Hex,
    /// Of a theorem: the digest of its statement, and the number of its universe parameters.
    theorem: Option<Theorem>,
    /// In ascending order of their addresses.
    #[serde(serialize_with = "by_name")]
    axioms: Vec<Hex>,
}

#[derive(Clone, Serialize)]
struct Theorem {
    statement: Hex,
    universes: u64,
}

/// The addresses in Lean 4.36 of the axioms that proofs may rest on, in the order of leap-kernel's bits, and of `sorry`'s.
const AXIOMS: [(&str, &str); 4] = [
    ("propext", "76f1e97f01a1cc483784e2a96c6400c27505e1087211bd60446b46330b1e9bc4"),
    ("Classical.choice", "060a036f61da9c9d1e07c555315561cf5d99b2a846b8d9f2670066a346c33bbc"),
    ("Quot.sound", "194c418f2ddc888028cf4061091a7188025ab09736d184bb490a0b512f7427c8"),
    ("sorryAx", "3efe3ed51b7b0704095b5aa803138e8e3e7433e066d6df8748f6d9fd69f2286e"),
];

/// Axioms by name, those of [`AXIOMS`], or by address.
fn by_name<S: serde::Serializer>(axioms: &[Hex], to: S) -> Result<S::Ok, S::Error> {
    to.collect_seq(axioms.iter().map(|axiom| {
        let address = axiom.to_string();
        AXIOMS.iter().find(|(_, a)| *a == address).map_or(address, |(name, _)| name.to_string())
    }))
}

#[derive(Deserialize)]
struct Header {
    format: String,
    version: u32,
    hash_version: u32,
    kind: Kind,
}

fn refused<T>(reason: Reason, detail: impl std::fmt::Display) -> Result<T, Refusal> {
    Err(Refusal { reason, detail: detail.to_string() })
}

/// The version of the format of claims that show their proof's axioms and place, and of zero-knowledge ones, which vlean calls bundles.
const FORMAT: u32 = 2;
const BUNDLE: u32 = bundle::VERSION;

/// The proof systems of zero-knowledge claims that this program takes, by vlean's numbers. Number 0 is a stand-in for tests: its proofs are
/// checked like all others, but hide nothing. Those of number 1 are made to hide something, but a claim shows which others it builds on.
/// Number 2 hides that as well.
const RELEASES: &[u32] = match (cfg!(feature = "clear-release"), cfg!(feature = "draft-release")) {
    (false, false) => &[],
    (true, false) => &[0],
    (false, true) => &[1, 2],
    (true, true) => &[0, 1, 2],
};

/// What `decl` states, when it is a theorem.
fn theorem(decl: &Declaration) -> Option<Theorem> {
    (decl[0].0 == vlean_hash::tag::ADDR_THM).then(|| Theorem { statement: decl[0].2[1], universes: decl[0].1[0] })
}

/// The theorems that the zero-knowledge claim `claim` proves from nothing: what the last of the claims in it states. Each one assumes only
/// what those before it state, and all are checked. The axioms are those that the claim permits: the proofs may use fewer.
fn check_bundle(verifier: &Verifier, claim: &[u8]) -> Result<Vec<Opening>, Refusal> {
    let bundle = Bundle::read(claim).or_else(|e| refused(Reason::Damaged, format!("{e:#}")))?;
    if let Some(node) = bundle.nodes().iter().find(|node| !RELEASES.contains(&node.release())) {
        return refused(Reason::OtherVersion, format!("a proof of release {}, not of {RELEASES:?}", node.release()));
    }
    let statements = verifier.verify_bundle(&bundle).or_else(|e| refused(Reason::Unproven, format!("{e:#}")))?;
    Ok(statements.iter().map(|s| Opening {
        name: s.name.clone(),
        address: s.entry.address,
        info: s.entry.info,
        theorem: theorem(&s.decl),
        axioms: s.entry.axioms.addresses(),
    }).collect())
}

/// The declarations that `claim` proves from nothing.
fn check(verifier: &Verifier, claim: &[u8]) -> Result<Vec<Opening>, Refusal> {
    let first = claim.split(|&b| b == b'\n').next().unwrap_or_default();
    let Ok(header) = serde_json::from_slice::<Header>(first) else {
        return refused(Reason::NotAClaim, "it does not start with a vlean header");
    };
    if header.format != "vlean" {
        return refused(Reason::NotAClaim, format!("its format is {:?}", header.format));
    }
    if header.hash_version != vlean_hash::HASH_VERSION {
        return refused(Reason::OtherVersion, format!("hash version {}, not {}", header.hash_version, vlean_hash::HASH_VERSION));
    }
    if header.kind != Kind::Claim {
        return refused(Reason::OtherKind, header.kind);
    }
    match header.version {
        FORMAT => {}
        BUNDLE => return check_bundle(verifier, claim),
        version => return refused(Reason::OtherFormat, format!("version {version}, not {FORMAT} or {BUNDLE}")),
    }
    let document = Document::read(claim).or_else(|e| refused(Reason::Damaged, format!("{e:#}")))?;
    if document.before != Hex::empty() {
        return refused(Reason::Conditional, document.before);
    }
    verifier.authenticate(&document).or_else(|e| refused(Reason::Unproven, format!("{e:#}")))?;
    // `Document::read` has checked each opening's path to the proven root, its digests and name against its preimages,
    // that its set is defined, and the order of each set.
    let sets: Vec<&Vec<Hex>> = document
        .records()
        .iter()
        .filter_map(|record| match record {
            Record::Set { axioms, .. } => Some(axioms),
            _ => None,
        })
        .collect();
    let openings = document.records().iter().filter_map(|record| match record {
        Record::Opening { name, address, info, decl, set, .. } => Some(Opening {
            name: name.clone(),
            address: *address,
            info: *info,
            theorem: theorem(decl),
            axioms: sets[*set].clone(),
        }),
        _ => None,
    });
    Ok(openings.collect())
}

/// The SHA-256 of the keys that `verifier` checks proofs with, as vlean writes them.
fn keys(verifier: &Verifier) -> String {
    use sha2::Digest;
    let keys = verifier.key_bytes().expect("the embedded keys");
    sha2::Sha256::digest(keys).iter().map(|b| format!("{b:02x}")).collect()
}

fn main() {
    let serving = match std::env::args().skip(1).collect::<Vec<_>>().as_slice() {
        [] => false,
        [mode] if mode == "--serve-socket" => true,
        [mode] if mode == "--keys" => return println!("{}", keys(&Verifier::local().expect("the embedded keys"))),
        [mode] if mode == "--releases" => return println!("{}", RELEASES.iter().map(u32::to_string).collect::<Vec<_>>().join(" ")),
        _ => panic!("usage: leap-claim-verifier [--serve-socket | --keys | --releases]"),
    };
    let verifier = Verifier::local().expect("the embedded keys");
    confine::confine().expect("giving up the system's calls");
    if serving {
        return serve::serve(&verifier, &mut std::io::stdin().lock(), &mut std::io::stdout().lock());
    }
    let mut claim = Vec::new();
    std::io::stdin().lock().read_to_end(&mut claim).expect("reading the claim");
    let answer = check(&verifier, &claim).map_or_else(Answer::Refused, Answer::Openings);
    println!("{}", serde_json::to_string(&answer).expect("an answer is JSON"));
}
