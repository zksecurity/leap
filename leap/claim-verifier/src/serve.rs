//! leap-kernel's questions, whose format `kernel/src/vlean/verifier.rs` defines. Integers are little-endian.
//!
//! - A question: `VLV1`, its number (u64), the version of the verifying keys (u32), the axioms allowed (u8, a bit for
//!   each of the first [`ALLOWED`] of [`AXIOMS`]), the statement's address and info (8 u32 each), the claim's length (u32), the claim.
//! - The answer: `VLR1`, the question's number, 0 for yes or 1 for no (u8), the [`Reason`] for a no (u8), the length of a
//!   detail (u32), the detail.
//!
//! Yes means: the claim proves, from nothing and under the keys of that version, a theorem of exactly this address and
//! info, and the axioms that it says the proof may use are exactly those allowed. A stream that breaks the format ends the process, which leap-kernel takes for
//! a no.
use crate::{AXIOMS, Opening, Reason, Refusal, check, refused};
use std::io::{Read, Write};
use vlean_verify::Verifier;

/// The version of the keys in this program.
const KEYS: u32 = 1;
const LONGEST_CLAIM: u32 = 64 << 20;
const LONGEST_DETAIL: usize = 64 << 10;

/// How many of [`AXIOMS`] have a bit.
const ALLOWED: usize = 3;

struct Question {
    number: u64,
    keys: u32,
    allowed: u8,
    address: String,
    info: String,
}

/// Answer the questions on `from` until it ends. The claim checked last is kept: theorems of one claim come together.
pub fn serve(verifier: &Verifier, from: &mut impl Read, to: &mut impl Write) {
    let mut last: Option<(Vec<u8>, Result<Vec<Opening>, Refusal>)> = None;
    while let Some((question, claim)) = read(from) {
        let openings = match last.take() {
            Some((of, openings)) if of == claim => openings,
            _ => check(verifier, &claim),
        };
        let answer = openings.as_ref().map_err(Clone::clone).and_then(|openings| judge(&question, openings));
        write(to, question.number, answer);
        last = Some((claim, openings));
    }
}

fn read(from: &mut impl Read) -> Option<(Question, Vec<u8>)> {
    let mut magic = [0; 4];
    match from.read(&mut magic[..1]).expect("reading a question") {
        0 => return None,
        _ => from.read_exact(&mut magic[1..]).expect("reading a question"),
    }
    assert_eq!(&magic, b"VLV1", "a question starts with its format");
    let mut head = [0; 81];
    from.read_exact(&mut head).expect("reading a question");
    let (number, rest) = head.split_first_chunk::<8>().expect("its number");
    let (keys, rest) = rest.split_first_chunk::<4>().expect("its keys");
    let ([allowed], rest) = rest.split_first_chunk::<1>().expect("its axioms");
    let (address, rest) = rest.split_first_chunk::<32>().expect("its address");
    let (info, length) = rest.split_first_chunk::<32>().expect("its info");
    let length = u32::from_le_bytes(length.try_into().expect("the claim's length"));
    assert!(length <= LONGEST_CLAIM, "a claim of {length} bytes");
    let mut claim = vec![0; length as usize];
    from.read_exact(&mut claim).expect("reading a claim");
    let (number, keys) = (u64::from_le_bytes(*number), u32::from_le_bytes(*keys));
    Some((Question { number, keys, allowed: *allowed, address: hex(address), info: hex(info) }, claim))
}

/// A digest as vlean writes it.
fn hex(digest: &[u8; 32]) -> String {
    digest.chunks(4).map(|w| format!("{:08x}", u32::from_le_bytes(w.try_into().expect("four bytes")))).collect()
}

fn judge(question: &Question, openings: &[Opening]) -> Result<(), Refusal> {
    if question.keys != KEYS {
        return refused(Reason::OtherVersion, format!("asked about keys {}, this verifier has {KEYS}", question.keys));
    }
    let mut allowed: Vec<&str> = AXIOMS.iter().take(ALLOWED).enumerate().filter(|(i, _)| question.allowed >> i & 1 == 1).map(|(_, (_, a))| *a).collect();
    allowed.sort_unstable();
    let mut other = None;
    for opening in openings.iter().filter(|o| o.theorem.is_some()) {
        if (opening.address.to_string(), opening.info.to_string()) != (question.address.clone(), question.info.clone()) { continue; }
        let axioms: Vec<String> = opening.axioms.iter().map(|a| a.to_string()).collect();
        if axioms == allowed && question.allowed >> ALLOWED == 0 { return Ok(()); }
        other = Some(axioms);
    }
    match other {
        Some(axioms) => refused(Reason::OpeningMismatch, format!("the claim proves this statement from other axioms: [{}]", axioms.join(", "))),
        None => refused(Reason::OpeningMismatch, format!("no opening of the claim has the address {}", question.address)),
    }
}

/// The codes of leap-kernel's `RefusalReason`.
fn code(reason: Reason) -> u8 {
    match reason {
        Reason::NotAClaim => 1,
        Reason::OtherKind => 2,
        Reason::OtherFormat | Reason::OtherVersion => 3,
        Reason::Damaged => 4,
        Reason::Conditional => 5,
        Reason::Unproven => 6,
        Reason::OpeningMismatch => 7,
    }
}

fn write(to: &mut impl Write, number: u64, answer: Result<(), Refusal>) {
    let (no, reason, mut detail) = match answer {
        Ok(()) => (0, 0, String::new()),
        Err(refusal) => (1, code(refusal.reason), refusal.detail),
    };
    let end = (0..=LONGEST_DETAIL.min(detail.len())).rev().find(|&i| detail.is_char_boundary(i)).expect("the start is one");
    detail.truncate(end);
    let mut out = Vec::with_capacity(18 + detail.len());
    out.extend_from_slice(b"VLR1");
    out.extend_from_slice(&number.to_le_bytes());
    out.extend_from_slice(&[no, reason]);
    out.extend_from_slice(&(detail.len() as u32).to_le_bytes());
    out.extend_from_slice(detail.as_bytes());
    to.write_all(&out).and_then(|()| to.flush()).expect("writing an answer");
}
