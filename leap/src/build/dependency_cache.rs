//! The release server's cache of workspaces' dependency builds: the user's cache entries (`build::user_cache`: each
//! module's index entry and its artifact) of the modules of a workspace's other packages, as a build of them over the
//! toolchain's base set makes them. FORMAT is the artifact format (`artifact::toolchain`). A package's build by a binary is
//! its manifest, `URL/FORMAT/manifests/KEY.json.zst` ([`Manifest`]): KEY ([`key`]) names the package at its revision
//! with the packages its own manifest pins, as the workspace's manifests give them before anything is built, and the
//! binary's build identity and base set, so that a manifest serves the binary that built it, and every workspace on that
//! revision whatever it imports of it. The manifest holds the package's index entries, which are under keys of that binary,
//! and names its packs, `URL/FORMAT/packs/ID.tar.zst`, which hold its artifacts and are named by their content (ID, their
//! SHA-256): a binary that builds the same artifacts publishes only its manifest. What a manifest brings is checked module by
//! module: the user's cache takes a module's entry only under the module's own key (`build::user_cache`), so a module of
//! other content builds from source. `LEAP_CACHE_URL` names the server's directory of the binary's Lean version, by
//! default [`DEFAULT_URL`]'s. A pack holds each artifact's prefix up to its first theorem-proof node with its record
//! (`partial/HASH.json`, [`super::partial`]); the rest of each artifact is in a deferred pack beside it, in
//! independent zstd frames of [`FRAME`] artifacts each, which a reader that needs a deferred part fetches by range.
use crate::artifact::Hash;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};

/// The release server's cache base URL; each Lean patch lives under `<base>/<LEAN>`.
const DEFAULT_URL_PREFIX: &str = "https://leap.mitscha-baude.at/cache";

/// The release server's directory for the active Lean patch version: `https://leap.mitscha-baude.at/cache/LEAN`.
pub(crate) fn default_url() -> String {
    format!("{DEFAULT_URL_PREFIX}/{}", lean_rt::patches::active().version)
}

/// What a pack's record names as the deferred pack: the one beside the pack, whose URL `get` gives it.
const DEFERRED: &str = "beside";

/// How many bytes of artifacts a group of a pack holds at most ([`super::columns`]): a reader holds a group's columns, a third of them, and
/// one of its artifacts for each thread that decodes one ([`DECODERS`]). A larger artifact is in the pack by itself.
const GROUP: usize = 32 << 20;

/// How many bytes a group's columns have at most in a pack that a reader takes: they are smaller than the artifacts but for the lists of
/// the artifacts and the columns.
const GROUP_COLUMNS: u64 = GROUP as u64 + (1 << 20);

/// How a pack has its artifacts, up to their cuts.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Form {
    /// In groups by columns ([`super::columns`]): a third smaller to download or more, for the binary that wrote them.
    Columns,
    /// Each as its file: a baseline's, which any binary of the same artifact format and Lean core reads.
    Files,
}

/// The most bytes of a manifest that a reader takes, compressed and not; the most index entries of one, the most bytes of an entry, and the most
/// dependency sets that it names.
const MANIFEST: u64 = 64 << 20;
const ENTRIES: usize = 1 << 18;
const ENTRY: usize = 1 << 20;
const DERIVED: usize = 8;

/// The most bytes that the first parts of the single artifacts of one download have together; and the headers of one.
const FIRST_PARTS: u64 = 8 << 30;
const HEADERS: u64 = 128 << 20;

/// The most bytes of the files of a pack of a kernel image: Mathlib's has 270 MB.
const IMAGE: u64 = 2 << 30;

/// How many threads decode a pack's groups while it streams in.
const DECODERS: usize = 4;

/// How many artifacts' deferred suffixes a frame of the deferred pack holds: a reader that needs one fetches its frame.
const FRAME: usize = 16;

/// The zstd window of a pack and of its deferred pack's frames (`--long=23`): a decoder takes up to 8 MiB for it, which
/// `leap cache get` holds while a pack streams in and `leap cache get --full` once per frame it decodes. Mathlib's
/// pack is about 3% larger than with a 128 MiB window, whose decoder would hold about 120 MiB more.
pub(super) const WINDOW_LOG: u32 = 23;

/// The server's directory of the active Lean patch version: `LEAP_CACHE_URL`, else [`default_url`].
pub(crate) fn url() -> String {
    std::env::var("LEAP_CACHE_URL").unwrap_or_else(|_| default_url()).trim_end_matches('/').to_string()
}

/// Marker path in `cache` for manifest `key` under the active Lean patch version (`downloads/<LEAN>/<KEY>`),
/// keeping per-patch manifest downloads isolated when two patches share dependency revisions.
fn download_marker(cache: &Path, key: &Hash) -> PathBuf {
    cache.join("downloads").join(lean_rt::patches::active().version).join(crate::artifact::hex(key))
}

/// How long a server's answer that it has no manifest of a key stands.
const MISSING_FOR: std::time::Duration = std::time::Duration::from_secs(3600);

/// The key of package `package` at revision `rev`, whose own manifest pins the packages `pinned` (name and revision),
/// built over the base set `base` (its key) by this binary.
pub(crate) fn key(base: &Hash, package: &str, rev: &str, pinned: &[(String, String)]) -> Hash {
    key_of(env!("LEAP_BUILD_ID"), base, package, rev, pinned)
}

/// [`key`] for the binary of build identity `build_id`, which release/cache-key.py computes too: the release server
/// checks a manifest's key with it, from the release's metadata (`leap-elab cache-identity`).
fn key_of(build_id: &str, base: &Hash, package: &str, rev: &str, pinned: &[(String, String)]) -> Hash {
    let mut h = blake3::Hasher::new_derive_key("leap dependency cache v1");
    h.update(build_id.as_bytes());
    h.update(base);
    let mut pinned = pinned.to_vec();
    pinned.sort();
    for (name, rev) in std::iter::once((package.to_string(), rev.to_string())).chain(pinned) {
        for part in [name.as_bytes(), rev.as_bytes()] {
            h.update(&(part.len() as u64).to_le_bytes());
            h.update(part);
        }
    }
    *h.finalize().as_bytes()
}

/// The git packages a Lake manifest (`lake-manifest.json`'s text) pins: name and revision.
pub(crate) fn pinned(manifest: &str) -> Result<Vec<(String, String)>, String> {
    let m: serde_json::Value = serde_json::from_str(manifest).map_err(|e| format!("a Lake manifest: {e}"))?;
    Ok(m["packages"].as_array().into_iter().flatten().filter_map(|p| {
        Some((p["name"].as_str()?.to_string(), p["rev"].as_str()?.to_string()))
    }).collect())
}

/// The path on the server and in a published directory of the manifest of `key`: `FORMAT/manifests/KEY.json.zst`.
pub(crate) fn manifest_path(key: &Hash) -> String {
    format!("{}/manifests/{}.json.zst", crate::artifact::hex(&crate::artifact::toolchain()), crate::artifact::hex(key))
}

/// The path of the pack `id` (its SHA-256 in hex): `FORMAT/packs/ID.tar.zst`.
fn pack_path(id: &str) -> String {
    format!("{}/packs/{id}.tar.zst", crate::artifact::hex(&crate::artifact::toolchain()))
}

/// The path of the deferred pack `id` (its SHA-256 in hex), which a pack names in its `deferred` file:
/// `FORMAT/packs/ID.deferred`.
fn deferred_path(id: &str) -> String {
    format!("{}/packs/{id}.deferred", crate::artifact::hex(&crate::artifact::toolchain()))
}

/// The path of the file `id` (its SHA-256 in hex) of single artifacts, which a manifest names: `FORMAT/packs/ID.singles`.
fn singles_path(id: &str) -> String {
    format!("{}/packs/{id}.singles", crate::artifact::hex(&crate::artifact::toolchain()))
}

/// A package's build by a binary, in the server's cache: the packs that hold its artifacts, by ID; its index entries,
/// by key in hex; of the package whose closure a workspace's dependency set is, what that binary's build derived
/// from the set; and the artifacts one by one.
#[derive(serde::Serialize, serde::Deserialize, Default)]
pub(crate) struct Manifest {
    pub packs: Vec<String>,
    pub index: Index,
    pub derived: Vec<DerivedRefs>,
    /// The artifacts of the packs one by one, for a project that needs some of them.
    pub singles: Option<super::singles::Singles>,
    /// Stock's builds of the package's modules, by leap's artifact of each, in hex.
    pub stock: std::collections::BTreeMap<String, super::stock_records::StockRecord>,
}

/// A manifest's index entries, each the JSON text of one, by its key in hex.
#[derive(serde::Serialize, Default)]
#[serde(transparent)]
pub(crate) struct Index(std::collections::BTreeMap<String, Box<serde_json::value::RawValue>>);

impl Index {
    pub(crate) fn insert(&mut self, key: String, entry: &serde_json::Value) {
        self.0.insert(key, serde_json::value::to_raw_value(entry).expect("an index entry"));
    }
}

impl FromIterator<(String, serde_json::Value)> for Index {
    fn from_iter<T: IntoIterator<Item = (String, serde_json::Value)>>(entries: T) -> Self {
        let mut index = Index::default();
        for (key, entry) in entries { index.insert(key, &entry); }
        index
    }
}

/// Bounded while it is read: a manifest is what the server sends.
impl<'de> serde::Deserialize<'de> for Index {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Entries;
        impl<'de> serde::de::Visitor<'de> for Entries {
            type Value = Index;
            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.write_str("index entries by their keys") }
            fn visit_map<A: serde::de::MapAccess<'de>>(self, mut map: A) -> Result<Index, A::Error> {
                use serde::de::Error;
                let mut index = Index::default();
                while let Some(key) = map.next_key::<String>()? {
                    if key.len() != 64 || index.0.len() == ENTRIES { return Err(A::Error::custom(format!("more than {ENTRIES} index entries, or one not named by its key"))); }
                    let entry = map.next_value::<Box<serde_json::value::RawValue>>()?;
                    if entry.get().len() > ENTRY { return Err(A::Error::custom(format!("an index entry of more than {ENTRY} bytes"))); }
                    if index.0.insert(key, entry).is_some() { return Err(A::Error::custom("two index entries of one key")); }
                }
                Ok(index)
            }
        }
        deserializer.deserialize_map(Entries)
    }
}

/// A baseline manifest ([`baseline_path`]): the packs of a package's artifacts, by ID, no index entry and nothing derived. Every binary of the same
/// artifact format and Lean core reads and writes this form, whatever else [`Manifest`] comes to hold.
#[derive(serde::Serialize, serde::Deserialize)]
struct Baseline {
    packs: Vec<String>,
    index: Index,
    derived: Option<Box<serde_json::value::RawValue>>,
}

/// What a build derived from its workspace's dependency set, which the top package's manifest names: the set, by its key
/// (`set`, [`super::deps::DependencySet::key`]) and its roots, the package's modules the workspace's own import, whose
/// closure the set is past the toolchain's modules; and the packs, by ID, of its kernel image (`kernel.image`,
/// `sections.bin`, `ws-manifest.bin`, named by no key) and of its dependency snapshot (`snapshots/NAME/`), either absent
/// when the build made none. A consumer takes them only for the set it makes itself of the roots' closure, which it
/// plans from the package's sources, and of the artifacts its cache holds under the keys it computes for those modules,
/// under the names it computes for that set. The image's size and the set's modules past the toolchain's are what a consumer chooses by among
/// several ([`choice`]).
#[derive(serde::Serialize, serde::Deserialize, Clone, PartialEq, Debug)]
pub(crate) struct DerivedRefs {
    pub set: String,
    pub roots: Vec<String>,
    pub image: Option<String>,
    pub image_bytes: u64,
    pub modules: Vec<String>,
    pub snapshot: Option<String>,
}

/// The shares, in percent, of a dependency set's modules that the smaller images of its package have, those that the most of the others need. An
/// image is as large as its modules' kernel sections, about, and saves their replay: one that fits a project closely is the least to download.
pub(crate) const MOST_USED: [usize; 3] = [40, 25, 10];

/// What a module that an image lacks costs a workspace that needs it, in bytes of a download: its kernel section and the time to add it.
const LACKING: u64 = 60 << 10;

/// Of what a build derived from several sets, that which a workspace of the dependency modules `graph` takes: the first, the whole
/// package's, when it has no modules yet, else the one whose image, with the modules that it lacks, costs the least.
fn choice<'a>(derived: &'a [DerivedRefs], graph: &DependencyGraph) -> Option<&'a DerivedRefs> {
    if graph.0.is_empty() { return derived.first(); }
    derived.iter().filter(|refs| refs.image.is_some()).min_by_key(|refs| {
        let has: std::collections::HashSet<&str> = refs.modules.iter().map(String::as_str).collect();
        let lacking = graph.0.iter().filter(|(m, _)| !has.contains(m.as_str())).count() as u64;
        refs.image_bytes.saturating_add(lacking * LACKING)
    }).or(derived.first())
}

/// A dependency set a consumer made itself of the roots its top package's manifest names ([`DerivedRefs`]): its key, the
/// toolchain's module count and its artifacts' identity, each module in order, and the artifacts of the top package's
/// modules in it, whose manifest alone vouches for what its build derived from the set.
pub(crate) struct VerifiedSet {
    pub key: Hash,
    pub toolchain: usize,
    pub toolchain_artifacts: Hash,
    pub modules: Vec<SetModule>,
    pub authority: Vec<Hash>,
}

/// A module of a [`VerifiedSet`]: its name, its artifact, the file that holds it and the place of its constants section
/// in it, its kernel section's hash, and its direct imports, each as the index of the module in the set (earlier) with
/// its flags ([`super::deps::DependencySet::imports`]).
pub(crate) struct SetModule {
    pub name: String,
    pub artifact: Hash,
    pub path: PathBuf,
    pub constants: (u64, u64),
    pub kernel: Hash,
    pub imports: Vec<(usize, String)>,
}

/// A dependency set whose derived files a get took from its top package's manifest (`downloads/sets/KEY` in the user's
/// cache, [`downloaded_sets`]): its toolchain's artifacts' identity, its artifacts past the toolchain's in order, and the
/// artifacts of the top package's modules in it. Every kernel image of a set that starts with it may hold what that
/// package's build derived, directly or through an image or snapshot made over it here: a workspace projects such an
/// image only when it holds one of the top package's artifacts, so it depends on that package, which it trusts for what
/// the package's build derived ([`super::checkpoint`]'s `authorizes`).
#[derive(serde::Serialize, serde::Deserialize, Clone, PartialEq, Debug)]
pub(crate) struct DownloadedSet {
    pub toolchain_artifacts: Hash,
    pub modules: Vec<Hash>,
    pub authority: Vec<Hash>,
}

/// The dependency sets whose derived files a get took into the user's cache `cache` ([`DownloadedSet`]): an error when a
/// record does not read, which leaves no image projectable.
pub(crate) fn downloaded_sets(cache: &Path) -> Result<Vec<DownloadedSet>, String> {
    let dir = cache.join("downloads").join("sets");
    let entries = match std::fs::read_dir(&dir) {
        Ok(entries) => entries,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(format!("{}: {e}", dir.display())),
    };
    entries.map(|entry| {
        let path = entry.map_err(|e| format!("{}: {e}", dir.display()))?.path();
        let bytes = std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        bincode::deserialize(&bytes).map_err(|e| format!("{}: {e}", path.display()))
    }).collect()
}

/// Record the set `set` in the user's cache `cache` as one whose derived files a get takes ([`DownloadedSet`]), durably
/// before any of them enters it. A record stays: images made over the set's may outlive its own.
fn record_downloaded_set(cache: &Path, staging: &Path, set: &VerifiedSet) -> Result<(), String> {
    let dir = cache.join("downloads").join("sets");
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let record = DownloadedSet {
        toolchain_artifacts: set.toolchain_artifacts,
        modules: set.modules[set.toolchain..].iter().map(|m| m.artifact).collect(),
        authority: set.authority.clone(),
    };
    let staged = staging.join("set");
    let written = (|| {
        let mut file = std::fs::File::create(&staged)?;
        file.write_all(&bincode::serialize(&record).expect("a downloaded set"))?;
        file.sync_all()
    })();
    written.map_err(|e| format!("{}: {e}", staged.display()))?;
    let to = dir.join(crate::artifact::hex(&set.key));
    std::fs::rename(&staged, &to).map_err(|e| format!("{}: {e}", to.display()))?;
    std::fs::File::open(&dir).and_then(|d| d.sync_all()).map_err(|e| format!("{}: {e}", dir.display()))
}

/// A workspace's dependency modules, in its plan's order, each with its imports among them: what tells whether a
/// dependency set's snapshot is of the workspace's set ([`DependencyGraph::takes_set_of`]).
#[derive(Clone, PartialEq)]
pub(crate) struct DependencyGraph(pub Vec<(String, Vec<String>)>);

impl DependencyGraph {
    /// Whether the workspace takes the snapshot of the set of `roots` and what they import, transitively: when its modules are these and no
    /// other, or when it imports none, as one that is new does, or one whose files are in no library.
    pub(crate) fn takes_set_of(&self, roots: &[String]) -> bool {
        if self.0.is_empty() { return true; }
        let imports: std::collections::HashMap<&str, &[String]> = self.0.iter().map(|(m, i)| (m.as_str(), i.as_slice())).collect();
        let mut seen = std::collections::HashSet::new();
        let mut todo: Vec<&str> = roots.iter().map(String::as_str).collect();
        while let Some(m) = todo.pop() {
            let Some(is) = imports.get(m) else { return false };
            if seen.insert(m) { todo.extend(is.iter().map(String::as_str)); }
        }
        seen.len() == self.0.len()
    }
}

/// The files of a kernel image, which its consumer seals under the name it computes.
const IMAGE_FILES: [&str; 3] = ["kernel.image", super::driver::KERNEL_SECTIONS_FILE, super::checkpoint::WS_MANIFEST_FILE];

/// The files a pack of a kernel image holds: [`IMAGE_FILES`] with the image in its slim form ([`super::slim_image`]),
/// over the toolchain set's kernel image.
pub(crate) const PACKED_IMAGE_FILES: [&str; 3] = [SLIM_IMAGE, super::driver::KERNEL_SECTIONS_FILE, super::checkpoint::WS_MANIFEST_FILE];
const SLIM_IMAGE: &str = "kernel.slim";

/// The kernel image of the toolchain set whose artifacts' key is `toolchain` ([`VerifiedSet::toolchain_artifacts`]),
/// over which a pack's image is slim: bundled beside the executable, or in the user's snapshot cache `root`, with the
/// lease that keeps it there while it is read.
pub(crate) fn toolchain_image(root: &Path, toolchain: &Hash) -> Option<(PathBuf, Option<std::fs::File>)> {
    let name = super::cache::KernelImageKeys::dependencies().key(toolchain);
    super::cache::bundled_snapshot_roots().into_iter().map(|r| r.join(&name))
        .find(|dir| super::cache::snapshot_complete(dir, &name)).map(|dir| (dir.join("kernel.image"), None))
        .or_else(|| super::cache::try_lease_existing(root, &name).map(|(dir, lease)| (dir.join("kernel.image"), Some(lease))))
}

/// What a downloaded kernel image is slim over: the image of this binary's toolchain set.
pub(crate) struct ToolchainImage {
    /// The key of the toolchain set's artifacts ([`VerifiedSet::toolchain_artifacts`]).
    pub artifacts: Hash,
    /// Makes the image in the user's cache, which has none.
    pub make: Box<dyn FnOnce() -> Result<(), String> + Send>,
}

/// What a workspace asks of a package besides its archive: what its build derived from its dependency set ([`Manifest::derived`]).
pub(crate) struct DerivedAsk<'a> {
    /// The workspace's dependency modules, of the package and those it depends on.
    pub graph: DependencyGraph,
    pub toolchain: ToolchainImage,
    /// Told once whether the package's build has any, says whether the workspace takes them: not beside those of a package above it, whose
    /// set holds its own. It waits until that is known, but for no download.
    pub taken: &'a dyn Fn(bool) -> bool,
}

/// The toolchain image that a downloaded image is slim over, in this binary's files or the user's snapshot cache `root` ([`toolchain_image`]),
/// where it is made when it isn't there, once the download that needs it is asked for.
fn base_image(root: &Path, toolchain: ToolchainImage, watch: &Watch) -> Result<(PathBuf, Option<std::fs::File>), String> {
    if let Some(found) = toolchain_image(root, &toolchain.artifacts) { return Ok(found); }
    watch.asked_for()?;
    (toolchain.make)()?;
    toolchain_image(root, &toolchain.artifacts).ok_or_else(|| "this binary's toolchain image is not here".into())
}

/// What `get`s took of a manifest into the user's cache (`downloads/VERSION/KEY`): the manifest's URL, whether they took all of it, else
/// the modules they asked it for, whether it has them or not, and the artifacts that came.
#[derive(serde::Serialize, serde::Deserialize, Default, Clone, PartialEq, Debug)]
struct Taken {
    url: String,
    all: bool,
    modules: std::collections::BTreeSet<String>,
    artifacts: std::collections::BTreeSet<String>,
    /// Of the modules that came, each with its artifact, those that did not fit the workspace that asked for them ([`Staged::admit`]): the cache
    /// has no index entry of theirs, and another workspace may take them.
    #[serde(default)]
    left_out: std::collections::BTreeMap<String, String>,
}

impl Taken {
    /// What the marker `marker` says was taken: none without one.
    fn read(marker: &Path) -> Result<Option<Taken>, String> {
        let text = match std::fs::read(marker) {
            Ok(text) => text,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(format!("{}: {e}", marker.display())),
        };
        serde_json::from_slice(&text).map(Some).map_err(|e| format!("{}: {e}", marker.display()))
    }

    /// Those of `needed` that were left out, each by its artifact, which the cache `cache` has: what the marker says of an artifact is not taken
    /// without its header, which its hash is of. A module whose artifact is not there any more, or is another's, counts as not taken.
    fn again(&mut self, cache: &Path, needed: &Needed) -> std::collections::HashMap<Hash, String> {
        let left_out: Vec<(&String, &String)> = self.left_out.iter().filter(|(module, _)| needed.holds(module)).collect();
        let found: Vec<Option<Hash>> = super::par::map(&left_out, |(module, artifact)| crate::artifact::of_hex(artifact).ok().filter(|hash| module_of(cache, hash).as_ref() == Some(*module)));
        let lost: Vec<String> = left_out.iter().zip(&found).filter(|(_, found)| found.is_none()).map(|((module, _), _)| module.to_string()).collect();
        let again = left_out.iter().zip(&found).filter_map(|((module, _), found)| Some(((*found)?, module.to_string()))).collect();
        self.all &= lost.is_empty();
        for module in &lost { self.modules.remove(module); }
        again
    }

    /// Have the marker `marker` say this besides what it says, by way of `staging`: under a lock, as gets of other workspaces may add to it now.
    /// A module that it says was left out stays so unless `is_admitted`, which is asked under the lock: an entry is in the index before its get comes
    /// here, so that whichever of two gets comes last, a module that fitted one of them is not left out.
    fn add_to(&self, is_admitted: impl Fn(&str) -> bool, staging: &Path, marker: &Path) -> Result<(), String> {
        let lock = marker.with_extension("lock");
        let _lock = super::cache::lock_exclusive_path(&lock, false).map_err(|e| format!("{}: {e}", lock.display()))?;
        let mut taken = Taken::read(marker)?.unwrap_or_default();
        taken.url = self.url.clone();
        taken.all |= self.all;
        taken.modules.extend(self.modules.iter().cloned());
        taken.artifacts.extend(self.artifacts.iter().cloned());
        taken.left_out.extend(self.left_out.iter().map(|(module, artifact)| (module.clone(), artifact.clone())));
        taken.left_out.retain(|module, _| !is_admitted(module));
        write_marker(staging, marker, &serde_json::to_string(&taken).expect("what was taken"))
    }
}

/// The module of the artifact `hash` in the user's cache `cache`, by its header, which the hash is of: none when it isn't there.
fn module_of(cache: &Path, hash: &Hash) -> Option<String> {
    let path = crate::artifact::path(&cache.join("artifacts"), hash);
    if super::partial::evicted(hash, &path) { return None; }
    let mut file = std::fs::File::open(path).ok()?;
    let mut bytes = vec![0; 16];
    file.read_exact(&mut bytes).ok()?;
    let len = u64::from(u32::from_le_bytes(bytes[12..].try_into().expect("4 bytes"))).min(HEADERS);
    file.take(len.saturating_sub(16)).read_to_end(&mut bytes).ok()?;
    crate::artifact::Artifact::header_alone(&bytes, hash).ok().map(|(header, _)| header.module)
}

/// Note for each of the packages of `keys` that a `get` asked for nothing of it, unless one took some: the workspace imports none of its modules,
/// which are in its archive as those of the packages that it does import are ([`had`]).
pub(crate) fn note_unused(cache: &Path, keys: impl Iterator<Item = Hash>) -> Result<(), String> {
    let mut staging = None;
    for key in keys {
        let marker = download_marker(cache, &key);
        if marker.exists() { continue; }
        std::fs::create_dir_all(marker.parent().expect("the downloads' directory")).map_err(|e| format!("{}: {e}", cache.display()))?;
        if staging.is_none() { staging = Some(tempdir(cache, DOWNLOAD)?); }
        Taken::default().add_to(|_| false, staging.as_ref().expect("a directory"), &marker)?;
    }
    Ok(())
}

/// The modules of a package that a workspace needs, by name: all that its archive has, or some.
#[derive(Clone, PartialEq, Debug)]
pub(crate) enum Needed {
    All,
    Some(std::collections::BTreeSet<String>),
}

impl Needed {
    fn holds(&self, module: &str) -> bool {
        match self {
            Needed::All => true,
            Needed::Some(modules) => modules.contains(module),
        }
    }

    /// Those not yet taken: none when all are.
    fn past(self, taken: Option<&Taken>) -> Option<Needed> {
        match (self, taken) {
            (_, Some(taken)) if taken.all => None,
            (Needed::All, _) => Some(Needed::All),
            (Needed::Some(modules), taken) => {
                let left: std::collections::BTreeSet<String> = modules.into_iter().filter(|m| taken.is_none_or(|t| !t.modules.contains(m))).collect();
                (!left.is_empty()).then_some(Needed::Some(left))
            }
        }
    }
}

/// The modules that the server has of the package of `key`, by its manifest as the user's cache `cache` keeps it ([`kept_manifest`]): none
/// without one, or with one of packs alone.
pub(crate) fn listed(cache: &Path, key: &Hash) -> Option<std::collections::HashSet<String>> {
    let manifest: Manifest = read_manifest(std::fs::File::open(kept_manifest(cache, key)).ok()?).ok()?;
    Some(manifest.singles?.modules.into_iter().collect())
}

/// What the server records of stock's builds of the modules of the packages of `keys`, by the manifests that the user's cache `cache` keeps
/// ([`Manifest::stock`]), by leap's artifact of each.
pub(crate) fn stock_records<'a>(cache: &Path, keys: impl Iterator<Item = &'a Hash>) -> super::stock_records::Records {
    #[derive(serde::Deserialize)]
    struct Recorded { stock: std::collections::BTreeMap<String, super::stock_records::StockRecord> }
    let keys: std::collections::BTreeSet<&Hash> = keys.collect();
    keys.into_iter().filter_map(|key| read_manifest::<Recorded>(std::fs::File::open(kept_manifest(cache, key)).ok()?).ok())
        .flat_map(|manifest| manifest.stock)
        .filter_map(|(artifact, record)| Some((crate::artifact::of_hex(&artifact).ok()?, std::sync::Arc::new(record)))).collect()
}

/// What curl said in the error `error` of a download when it got no connection to the server: no name for its host or its proxy's (5, 6), none that
/// took one (7), or no answer in time (28).
pub(crate) fn unreachable(error: &str) -> Option<String> {
    let code = |mark: &str| {
        let at = error.find(mark)?;
        let digits: String = error[at + mark.len()..].chars().take_while(char::is_ascii_digit).collect();
        Some((at, digits.parse::<u32>().ok()?))
    };
    let (at, code) = code("curl: (").or_else(|| code("curl exit status: "))?;
    let said = error[at..].lines().next()?;
    matches!(code, 5 | 6 | 7 | 28).then(|| said.split(" (exit status").next().unwrap_or(said).trim_end_matches(" (HTTP 000)").to_owned())
}

/// The artifacts the server's manifest of `key` brought into the user's cache `cache` ([`Taken`]): none when it brought none.
pub(crate) fn admitted(cache: &Path, key: &Hash) -> Result<Vec<Hash>, String> {
    let marker = download_marker(cache, key);
    let taken = Taken::read(&marker)?.unwrap_or_default();
    taken.artifacts.iter().map(|h| crate::artifact::of_hex(h).map_err(|e| format!("{}: {e}", marker.display()))).collect()
}

/// What a download did.
pub(crate) enum Got {
    /// The server's manifest and packs, unpacked into the user's cache: the packs' compressed size and the modules they held.
    Unpacked { bytes: u64, modules: usize },
    /// The user's cache holds the manifest's build already: an earlier `get` unpacked it (`downloads/VERSION/KEY` in the cache).
    Had,
    /// The server has no manifest of the key.
    Missing,
}

/// The server's manifest of `key` and the artifacts of the modules `needed` that no `get` took before, out of its packs, each checked against
/// its SHA-256, or, when that is less to download, one by one ([`super::singles`]), staged beside the user's cache `cache`
/// (`~/.cache/leap`) for its admission ([`Staged`]), which writes each file beside its place and renames it into it, a
/// file the cache already has kept. With `derived`, the workspace's dependency modules, also what the build derived from
/// the dependency set ([`Manifest::derived`]): its kernel image, made whole over the toolchain image with them, and its snapshot when the set's
/// modules are those, which still download when this returns ([`DerivedFetch`]). Once admitted, `downloads/VERSION/KEY` in the cache records them ([`Taken`]), and a later `get` of the key
/// downloads only what others it needs. A server without the manifest is asked again only after [`MISSING_FOR`] (`downloads/KEY.missing`).
/// `watch` says what it shows, and ends it.
pub(crate) fn download(key: &Hash, cache: &Path, needed: Needed, derived: Option<DerivedAsk<'_>>, watch: &Watch, downloading: impl FnOnce()) -> Result<Fetched, String> {
    download_from(&url(), key, cache, needed, derived, watch, downloading)
}

/// How a download runs: what it shows, whether it goes on, and whether it is asked for yet.
#[derive(Clone, Default)]
pub(crate) struct Watch {
    /// A progress bar on standard error when it is a terminal: for one of the downloads that run at once, whose bars would overwrite each other.
    pub progress: bool,
    end: std::sync::Arc<End>,
    gate: std::sync::Arc<Gate>,
}

/// What a download that began by a guess does outside its staging directory, and says, in order, until somebody asks for it: none once it is asked
/// for, as most are from the start. Of one that is stopped before, nothing is done.
#[derive(Default)]
struct Gate(std::sync::Mutex<Option<Vec<Box<dyn FnOnce() + Send>>>>);

/// A transfer's curl.
type Curl = std::sync::Arc<std::sync::Mutex<std::process::Child>>;

/// The transfers that run, until they all end and no other can start.
struct Transfers {
    ended: std::sync::atomic::AtomicBool,
    curls: std::sync::Mutex<Vec<std::sync::Weak<std::sync::Mutex<std::process::Child>>>>,
}

/// This process's, which end with it: where the system doesn't see to that, they would outlive it.
static TRANSFERS: Transfers = Transfers::new();

impl Transfers {
    const fn new() -> Transfers { Transfers { ended: std::sync::atomic::AtomicBool::new(false), curls: std::sync::Mutex::new(Vec::new()) } }

    fn have_ended(&self) -> bool { self.ended.load(std::sync::atomic::Ordering::SeqCst) }

    /// Start `curl`, which is known here once it runs, so that [`Transfers::end`] misses none.
    fn start(&self, curl: &mut std::process::Command) -> Result<Curl, String> {
        let mut curls = self.curls.lock().unwrap_or_else(|e| e.into_inner());
        if self.have_ended() { return Err(Watch::STOPPED.into()); }
        let curl = std::sync::Arc::new(std::sync::Mutex::new(curl.spawn().map_err(|e| format!("curl: {e}"))?));
        curls.retain(|curl| curl.strong_count() > 0);
        curls.push(std::sync::Arc::downgrade(&curl));
        Ok(curl)
    }

    fn end(&self) {
        self.ended.store(true, std::sync::atomic::Ordering::SeqCst);
        let curls = std::mem::take(&mut *self.curls.lock().unwrap_or_else(|e| e.into_inner()));
        for curl in curls.iter().filter_map(std::sync::Weak::upgrade) { let _ = curl.lock().unwrap_or_else(|e| e.into_inner()).kill(); }
    }
}

/// The end of a download that nobody waits for any more.
#[derive(Default)]
struct End {
    is_here: std::sync::atomic::AtomicBool,
    /// The transfers that run, which it ends: one may wait for a server that sends nothing.
    curls: std::sync::Mutex<Vec<std::sync::Weak<std::sync::Mutex<std::process::Child>>>>,
    /// The download that this one is a part of, whose end is this one's too.
    whole: Option<std::sync::Arc<End>>,
}

impl Gate {
    fn closed() -> std::sync::Arc<Gate> { std::sync::Arc::new(Gate(std::sync::Mutex::new(Some(Vec::new())))) }
}

impl End {
    fn with_whole(&self) -> impl Iterator<Item = &End> { std::iter::successors(Some(self), |end| end.whole.as_deref()) }
}

impl Watch {
    const STOPPED: &str = "a download that was stopped";

    /// The same download's, with or without a bar.
    pub(crate) fn showing(&self, progress: bool) -> Watch { Watch { progress, ..self.clone() } }

    /// Of downloads that begin by a guess: each package's ([`Watch::of_package`]) waits to be asked for ([`Watch::accept`]).
    pub(crate) fn guess() -> Watch { Watch { gate: Gate::closed(), ..Watch::default() } }

    /// A part's, which can end before the rest.
    fn part(&self) -> Watch { Watch { end: std::sync::Arc::new(End { whole: Some(self.end.clone()), ..End::default() }), ..self.clone() } }

    /// A package's, which can end before the others' and be asked for without them.
    pub(crate) fn of_package(&self) -> Watch {
        if self.is_asked_for() { self.part() } else { Watch { gate: Gate::closed(), ..self.part() } }
    }

    pub(crate) fn is_asked_for(&self) -> bool { self.gate.0.lock().expect("a download's gate").is_none() }

    /// Somebody asks for it: what it put off is done.
    pub(crate) fn accept(&self) {
        let mut put_off = self.gate.0.lock().expect("a download's gate");
        for effect in put_off.take().into_iter().flatten() { effect(); }
    }

    /// Do `effect`, which others see, now or once the download is asked for, if that comes.
    pub(crate) fn once_asked_for(&self, effect: impl FnOnce() + Send + 'static) {
        match &mut *self.gate.0.lock().expect("a download's gate") {
            Some(put_off) => put_off.push(Box::new(effect)),
            None => effect(),
        }
    }

    /// Wait until somebody asks for it: an error when it ends before.
    fn asked_for(&self) -> Result<(), String> {
        while !self.is_asked_for() { self.wait(std::time::Duration::from_millis(50))?; }
        self.goes_on()
    }

    /// End the download, whose result nobody takes: it fails now.
    pub(crate) fn stop(&self) {
        self.end.is_here.store(true, std::sync::atomic::Ordering::SeqCst);
        let curls = std::mem::take(&mut *self.end.curls.lock().expect("the transfers"));
        for curl in curls.iter().filter_map(std::sync::Weak::upgrade) { let _ = curl.lock().expect("a transfer").kill(); }
    }

    /// Whether it goes on: an error once it is stopped.
    pub(crate) fn goes_on(&self) -> Result<(), String> {
        let is_here = |end: &std::sync::atomic::AtomicBool| end.load(std::sync::atomic::Ordering::SeqCst);
        if TRANSFERS.have_ended() || self.end.with_whole().any(|end| is_here(&end.is_here)) { Err(Self::STOPPED.into()) } else { Ok(()) }
    }

    /// Wait for `time`, unless the download ends.
    pub(super) fn wait(&self, time: std::time::Duration) -> Result<(), String> {
        let at = std::time::Instant::now();
        while let Some(left) = time.checked_sub(at.elapsed()).filter(|left| !left.is_zero()) {
            self.goes_on()?;
            std::thread::sleep(left.min(std::time::Duration::from_millis(50)));
        }
        self.goes_on()
    }

    /// Start the transfer `curl`, which ends with the download and with this process.
    pub(super) fn start(&self, curl: &mut std::process::Command) -> Result<Curl, String> {
        static AT_EXIT: std::sync::Once = std::sync::Once::new();
        AT_EXIT.call_once(|| leap_sys::process::run_at_exit(|| TRANSFERS.end()));
        self.goes_on()?;
        leap_sys::process::die_with_parent_cmd(curl);
        let curl = TRANSFERS.start(curl)?;
        for end in self.end.with_whole() {
            let mut curls = end.curls.lock().expect("the transfers");
            curls.retain(|curl| curl.strong_count() > 0);
            curls.push(std::sync::Arc::downgrade(&curl));
        }
        // It may have been stopped before it knew of this one.
        if self.goes_on().is_err() { let _ = curl.lock().expect("a transfer").kill(); }
        Ok(curl)
    }
}

/// What [`download`] found.
pub(crate) enum Fetched {
    /// The server's manifest and packs, checked and staged ([`Staged::admit_artifacts`], [`Staged::admit`]).
    Staged(Staged),
    /// The user's cache holds the manifest's build already.
    Had,
    /// The server has no manifest of the key.
    Missing,
    /// It did not come, and why.
    Failed(String),
}

/// An artifact of a staged pack, checked against its hash: of the module its header names, a prefix with its record
/// ([`super::partial`]) or whole, at `rel` under its pack's directory `root`.
struct StagedArtifact {
    root: PathBuf,
    rel: PathBuf,
    hash: Hash,
    module: String,
    record: Option<super::partial::Record>,
}

/// An index entry of a manifest, staged under its [`super::user_cache::published_key`].
struct StagedEntry {
    key: Hash,
    artifact: Hash,
    /// [`super::user_cache::looks_outside`].
    looks_outside: bool,
}

/// The name in an index of the entry of `key` as the archive `archive` published it.
fn published_name(key: &Hash, archive: &Hash) -> String { crate::artifact::hex(&super::user_cache::published_key(key, archive)) }

/// A downloaded manifest with its packs, each checked against its SHA-256, its artifacts against their hashes and its
/// index entries for their form, beside the user's cache, not yet in it: its artifacts enter first
/// ([`Staged::admit_artifacts`]), then its index entries ([`Staged::admit`]), and after them the pack of what the build
/// derived from the dependency set ([`Staged::admit_derived`]).
pub(crate) struct Staged {
    url: String,
    staging: Staging,
    /// The manifest's index entries (`index/KEY` under `staging/files`), each its key and the artifact it names: none when
    /// the user's cache had the manifest's packages and this stages what the build derived alone.
    entries: Vec<StagedEntry>,
    /// The manifest's key.
    archive: Hash,
    artifacts: Vec<StagedArtifact>,
    artifacts_admitted: bool,
    /// The artifacts, each with its module, of the entries that are staged again: an earlier get left them out ([`Taken::left_out`]).
    again: std::collections::HashMap<Hash, String>,
    /// The modules whose entries an admission left out, each with its artifact.
    left_out: std::collections::BTreeMap<String, String>,
    bytes: u64,
    marker: PathBuf,
    /// What the marker comes to say besides what it says once the artifacts are admitted: none when the user's cache had all that is needed of the
    /// package.
    taken: Option<Taken>,
    /// The manifest's file, when it came from the server, and its place in the user's cache, where it goes once what it names is admitted.
    manifest: Option<(PathBuf, PathBuf)>,
    derived: DerivedDownload,
}

/// What a staged manifest's build derived from its dependency set.
enum DerivedDownload {
    /// Not asked for: the manifest is not of the workspace's top package, or the user's cache has it.
    NotAsked,
    /// Asked for, and the manifest names none: its marker (`downloads/VERSION/KEY.derived`) says so.
    Absent(PathBuf),
    /// Asked for: what the workspace takes of what the manifest names, its packs downloading ([`DerivedFetch`]), with the marker its admission
    /// writes when each is in the cache or not named, and what that says, all that the manifest names.
    Staged(DerivedRefs, DerivedFetch, PathBuf, Vec<DerivedRefs>),
    /// Why it could not be had, which leaves the package as it is and its marker unwritten, so that a later get asks again.
    Failed(String),
}

/// The packs of what the build derived from the dependency set, the snapshot's and then the image's, each staged under
/// `staging/snapshot` and `staging/image` on a thread of their own while the package's artifacts are admitted, the image made whole
/// while it comes ([`super::slim_image::rebuild_file`]): each one's size, or why it did not come, once it ends; none when it is not needed (the cache has it, or the snapshot is of
/// another set than the workspace's). Dropping it ends what still downloads, which nobody takes then, and waits for the thread, which writes under the
/// staging directory.
struct DerivedFetch {
    image: Option<std::sync::mpsc::Receiver<Result<u64, String>>>,
    snapshot: Option<std::sync::mpsc::Receiver<Result<u64, String>>>,
    thread: Option<std::thread::JoinHandle<()>>,
    watch: Watch,
}

impl DerivedFetch {
    /// The packs `image` and `snapshot` (their ids) of the manifest at `url`, on the server directory `server`, downloading
    /// into `staging`, one after the other: one connection carries each whole. The image comes with the user's snapshot cache and the
    /// toolchain image it is slim over. Refused when the thread cannot start.
    fn start(server: &str, url: &str, staging: &Path, image: Option<(String, PathBuf, ToolchainImage)>, snapshot: Option<String>, watch: &Watch) -> Result<Self, String> {
        let (image_sent, image_received) = image.as_ref().map(|_| std::sync::mpsc::channel()).unzip();
        let (snapshot_sent, snapshot_received) = snapshot.as_ref().map(|_| std::sync::mpsc::channel()).unzip();
        let refused = |e: std::io::Error| format!("{url}: the download of what the build derived: {e}");
        let (server, url, staging, watch) = (server.to_string(), url.to_string(), staging.to_path_buf(), watch.part());
        let own = watch.clone();
        let fetching = image.is_some() || snapshot.is_some();
        let thread = fetching.then(|| std::thread::Builder::new().spawn(move || {
            let fetch = |id: &str, dir: &str, role: Role<'_>| -> Result<u64, String> {
                if !is_sha256(id) { return Err(format!("{url}: a pack not named by a SHA-256: {id}")); }
                stream_pack(&format!("{server}/{}", pack_path(id)), id, &staging, &staging.join(dir), role, &watch).map(|(_, b)| b)
            };
            if let (Some(id), Some(sent)) = (snapshot, snapshot_sent) { let _ = sent.send(fetch(&id, "snapshot", Role::Snapshot)); }
            if let (Some((id, root, toolchain)), Some(sent)) = (image, image_sent) {
                let fetched = watch.goes_on().and_then(|()| base_image(&root, toolchain, &watch)).map_err(|e| format!("the kernel image: {e}"))
                    .and_then(|(base, _lease)| fetch(&id, "image", Role::Image(&base)));
                let _ = sent.send(fetched);
            }
        })).transpose().map_err(refused)?;
        Ok(DerivedFetch { image: image_received, snapshot: snapshot_received, thread, watch: own })
    }

    /// The image pack, once its download ended and its image is whole: none when it is not needed.
    fn image(&mut self) -> Option<Result<u64, String>> {
        self.image.take().map(|r| r.recv().unwrap_or_else(|_| Err("the kernel image: its download ended without it".into())))
    }

    /// The snapshot pack, once its download ended: none when it is not needed.
    fn snapshot(&mut self) -> Option<Result<u64, String>> {
        self.snapshot.take().map(|r| r.recv().unwrap_or_else(|_| Err("the snapshot: its download ended without it".into())))
    }
}

impl Drop for DerivedFetch {
    fn drop(&mut self) {
        if let Some(thread) = self.thread.take() {
            self.watch.stop();
            let _ = thread.join();
        }
    }
}

impl Staged {
    /// The directory of the manifest's index entries, which [`super::user_cache::UserCache::with_staged`] reads.
    pub(crate) fn index(&self) -> PathBuf {
        self.staging.join("files/index")
    }

    /// The keys of the manifest's index entries, each with the module of its artifact: none for one that names another artifact than came.
    pub(crate) fn index_keys(&self) -> Vec<(Hash, Option<&str>)> {
        let modules = self.entry_modules();
        self.entries.iter().map(|entry| (entry.key, modules.get(&entry.artifact).copied())).collect()
    }

    /// The module of each artifact that an entry may name.
    fn entry_modules(&self) -> std::collections::HashMap<Hash, &str> {
        self.artifacts.iter().map(|a| (a.hash, a.module.as_str())).chain(self.again.iter().map(|(hash, module)| (*hash, module.as_str()))).collect()
    }

    /// The modules that [`Staged::admit`] left out.
    pub(crate) fn left_out(&self) -> impl Iterator<Item = &str> { self.left_out.keys().map(String::as_str) }

    /// The staged index entry of the module `module`.
    pub(crate) fn entry(&self, module: &str) -> Option<serde_json::Value> {
        let modules = self.entry_modules();
        let entry = self.entries.iter().find(|entry| modules.get(&entry.artifact) == Some(&module))?;
        serde_json::from_slice(&std::fs::read(self.index().join(published_name(&entry.key, &self.archive))).ok()?).ok()
    }

    /// The modules of the packs' artifacts, as their headers, which their hashes bind, name them.
    pub(crate) fn modules(&self) -> impl Iterator<Item = &str> {
        self.artifacts.iter().map(|a| a.module.as_str())
    }

    /// The hashes of its artifacts.
    pub(crate) fn artifacts(&self) -> impl Iterator<Item = &Hash> { self.artifacts.iter().map(|a| &a.hash) }

    /// The roots of the closure that the derived files are of, when they are staged.
    pub(crate) fn derived_roots(&self) -> Option<&[String]> {
        match &self.derived {
            DerivedDownload::Staged(refs, ..) => Some(&refs.roots),
            _ => None,
        }
    }

    /// Admit the packs' artifacts into the user's cache `cache`, which content-addresses them: refused whole, none
    /// entering, when one is of a module that `owns` does not hold, its caller's of the manifest's package. The cache
    /// takes an artifact's prefix with its record, which it checks no further than its hash binds it, from the manifest of
    /// the artifact's own package alone.
    pub(crate) fn admit_artifacts(&mut self, cache: &Path, owns: impl Fn(&str) -> bool) -> Result<(), String> {
        if let Some(module) = self.entry_modules().into_values().find(|module| !owns(module)) {
            return Err(format!("{}: an artifact of module {module}, not one of the package's", self.url));
        }
        move_artifacts(&self.artifacts, &self.url, cache)?;
        self.artifacts_admitted = true;
        Ok(())
    }

    /// Admit the manifest's index entries into the user's cache `cache`, its artifacts there ([`Staged::admit_artifacts`]),
    /// and record it: those under a key of `keys`, which its caller computed for the package's own modules, each with its module. An entry under
    /// another key is of a module that was built from something else than the workspace has: it does not enter, and its module is left out
    /// ([`Staged::left_out`]). Refused whole when an entry names no artifact of its module among the
    /// manifest's. `Had` when the cache had the manifest's packages already.
    pub(crate) fn admit(&mut self, cache: &Path, keys: &std::collections::HashMap<Hash, String>) -> Result<Got, String> {
        assert!(self.artifacts_admitted, "a manifest's artifacts admitted before its entries");
        let index = self.index();
        let Some(taken) = &mut self.taken else { return Ok(Got::Had) };
        let modules: std::collections::HashMap<Hash, &str> =
            self.artifacts.iter().map(|a| (a.hash, a.module.as_str())).chain(self.again.iter().map(|(hash, module)| (*hash, module.as_str()))).collect();
        let (mut fitting, mut left_out) = (Vec::new(), std::collections::BTreeMap::new());
        for entry in &self.entries {
            let named = || format!("{}: the index entry under {}", self.url, crate::artifact::hex(&entry.key));
            let of = modules.get(&entry.artifact).ok_or_else(|| format!("{} names no artifact in the package's packs", named()))?;
            match keys.get(&entry.key) {
                Some(module) if module == of => fitting.push(entry),
                Some(module) => return Err(format!("{}, a key of module {module}, names an artifact of {of}", named())),
                None => { left_out.insert(of.to_string(), crate::artifact::hex(&entry.artifact)); }
            }
        }
        for entry in &fitting { left_out.remove(modules[&entry.artifact]); }
        admit_entries(&fitting, &self.archive, &index, &cache.join("index"))?;
        // The marker names the manifest and the artifacts it brought, which `get --full` completes.
        super::partial::step(false)?;
        taken.left_out.clone_from(&left_out);
        let mut entries: std::collections::HashMap<&str, Vec<&StagedEntry>> = Default::default();
        for entry in &self.entries { entries.entry(modules[&entry.artifact]).or_default().push(entry); }
        let is_admitted = |module: &str| entries.get(module).is_some_and(|entries| entries.iter().any(|entry| {
            // Another build may have the module's own place.
            let names_it = |name: String| std::fs::read(cache.join("index").join(name)).ok().and_then(|text| serde_json::from_slice::<serde_json::Value>(&text).ok())
                .is_some_and(|there| there["artifact"] == crate::artifact::hex(&entry.artifact));
            names_it(published_name(&entry.key, &self.archive)) || !entry.looks_outside && names_it(crate::artifact::hex(&entry.key))
        }));
        taken.add_to(is_admitted, &self.staging, &self.marker)?;
        if let Some((file, kept)) = &self.manifest { std::fs::rename(file, kept).map_err(|e| format!("{}: {e}", kept.display()))?; }
        let came = self.artifacts.iter().filter(|a| !left_out.contains_key(&a.module)).count();
        self.left_out = left_out;
        if self.artifacts.is_empty() { return Ok(Got::Had); }
        Ok(Got::Unpacked { bytes: self.bytes, modules: came })
    }

    /// Admit what the build derived from its dependency set into the user's cache `cache`, after the package
    /// ([`Staged::admit`]) and those it depends on: only for the set `reconstruct` makes itself of the roots the manifest
    /// names ([`VerifiedSet`]) when that set's key is the one the manifest names, its kernel image sealed under the name
    /// this binary computes for that set and loaded once against the set's modules, its snapshot only under that set's
    /// name and when it loads over the set, the set recorded first as the top package's ([`DownloadedSet`]). The size of what came, or why it did not, which leaves the package's admission as it is; none when it was not
    /// asked for or the manifest names none. Once each part is in the cache, `downloads/VERSION/KEY.derived` names them.
    pub(crate) fn admit_derived(&mut self, cache: &Path, reconstruct: impl FnOnce(&DerivedRefs) -> Result<VerifiedSet, String>, before_image: &mut dyn FnMut()) -> Option<Result<u64, String>> {
        let (refs, mut fetch, marker, named) = match std::mem::replace(&mut self.derived, DerivedDownload::NotAsked) {
            DerivedDownload::NotAsked => return None,
            DerivedDownload::Absent(marker) => return write_marker(&self.staging, &marker, "[]").err().map(Err),
            DerivedDownload::Failed(e) => return Some(Err(e)),
            DerivedDownload::Staged(refs, fetch, marker, named) => (refs, fetch, marker, named),
        };
        let set = match reconstruct(&refs) {
            Ok(set) => set,
            Err(e) => {
                // It is of artifacts that the workspace does not take, as is said of them.
                return self.left_out.is_empty().then(|| Err(format!("{}: {e}", self.url)));
            }
        };
        if crate::artifact::hex(&set.key) != refs.set {
            return Some(Err(format!("{}: the dependency set it names is not the one its packages' artifacts make here", self.url)));
        }
        if let Err(e) = record_downloaded_set(cache, &self.staging, &set) { return Some(Err(format!("{}: {e}", self.url))); }
        let root = cache.join("snapshots");
        let mut bytes = 0;
        let mut failed = Vec::new();
        // A snapshot not staged is in the cache, or of another set than the workspace's: the marker names it, and a later
        // get of a workspace of its set, which finds it missing, takes it.
        if let Some(snapshot) = fetch.snapshot() {
            match snapshot.and_then(|b| install_snapshot(&self.staging.join("snapshot"), &set, &root).map(|()| b)) {
                Ok(b) => bytes += b,
                Err(e) => failed.push(e),
            }
        }
        if fetch.image.is_some() { before_image(); }
        if let Some(image) = fetch.image() {
            match image.and_then(|b| install_image(&self.staging.join("image"), &set, &root).map(|()| b)) {
                Ok(b) => bytes += b,
                Err(e) => failed.push(e),
            }
        }
        if failed.is_empty() {
            let text = serde_json::to_string(&named).expect("what a build derived");
            if let Err(e) = write_marker(&self.staging, &marker, &text) { failed.push(e); }
        }
        match failed.is_empty() {
            true => Some(Ok(bytes)),
            false => Some(Err(format!("{}: {}", self.url, failed.join("; ")))),
        }
    }
}

/// Whether the user's snapshot cache `root` has the kernel image of the dependency set `set` (its key) complete.
fn image_present(root: &Path, set: &Hash) -> bool {
    let name = super::cache::KernelImageKeys::dependencies().key(set);
    super::cache::snapshot_complete(&root.join(&name), &name)
}

/// Whether the user's snapshot cache `root` has the dependency snapshot of the set `set` complete.
fn snapshot_present(root: &Path, set: &Hash) -> bool {
    let name = super::cache::dependency_set(set);
    super::cache::snapshot_complete(&root.join(&name), &name)
}

/// The kernel image staged in `dir` ([`IMAGE_FILES`]) into the user's snapshot cache `root` as the
/// image of the set `set`, sealed here under the name this binary computes for it: when its section order replays each
/// of the set's modules once, by its kernel section, it loads as a replay of those sections over this binary's toolchain, and its manifest, when it has one, is of the set's toolchain and modules.
fn install_image(dir: &Path, set: &VerifiedSet, root: &Path) -> Result<(), String> {
    let what = |e: String| format!("the kernel image: {e}");
    let read = |name: &str| std::fs::read(dir.join(name)).map_err(|e| what(format!("{name}: {e}")));
    let sections = super::driver::decode_kernel_sections(&read(super::driver::KERNEL_SECTIONS_FILE)?)
        .ok_or_else(|| what("not a section order".into()))?;
    let mut seen = vec![false; set.modules.len()];
    let replays = sections.len() == set.modules.len() && sections.iter().all(|&(slot, hash)| {
        let slot = slot as usize;
        slot < seen.len() && !std::mem::replace(&mut seen[slot], true) && set.modules[slot].kernel == hash
    });
    if !replays { return Err(what("its sections are not the set's modules', each once".into())); }
    if dir.join(super::checkpoint::WS_MANIFEST_FILE).exists() {
        let manifest: super::checkpoint::WsKernelManifest = bincode::deserialize(&read(super::checkpoint::WS_MANIFEST_FILE)?)
            .map_err(|e| what(format!("its manifest: {e}")))?;
        let toolchain = &sections[..set.toolchain.min(sections.len())];
        let modules: Vec<(u32, &str, Hash, Hash)> = manifest.modules.iter().map(|m| (m.index, m.name.as_str(), m.artifact, m.kernel_hash)).collect();
        let expected: Vec<(u32, &str, Hash, Hash)> = set.modules.iter().enumerate().skip(set.toolchain)
            .map(|(k, m)| (k as u32, m.name.as_str(), m.artifact, m.kernel)).collect();
        if manifest.version != super::checkpoint::WS_MANIFEST_VERSION
            || manifest.dep_count != set.toolchain
            || toolchain.iter().any(|&(slot, _)| slot as usize >= set.toolchain)
            || manifest.dep_sections_hash != super::checkpoint::hash_dep_sections(toolchain)
            || manifest.base_artifacts != set.toolchain_artifacts
            || modules != expected
        {
            return Err(what("its manifest is not of the set".into()));
        }
    }
    let image = dir.join("kernel.image");
    let file = std::fs::File::open(&image).map_err(|e| what(format!("kernel.image: {e}")))?;
    if !file.metadata().is_ok_and(|m| m.is_file() && m.len() > 0) { return Err(what("kernel.image: not a nonempty file".into())); }
    let map = crate::artifact::map_immutable(&file).map_err(|e| what(format!("kernel.image: {e}")))?;
    let threads = std::thread::available_parallelism().map_or(std::num::NonZeroUsize::MIN, |n| n.min(std::num::NonZeroUsize::new(4).expect("4")));
    leap_kernel::snapshot::load_bootstrap_mapped(std::sync::Arc::new(map), &sections, crate::artifact::toolchain(), threads)
        .map_err(|e| what(format!("kernel.image: {e}")))?;
    let name = super::cache::KernelImageKeys::dependencies().key(&set.key);
    let staged = dir.with_file_name("image-sealed").join(&name);
    std::fs::create_dir_all(&staged).map_err(|e| what(format!("{}: {e}", staged.display())))?;
    for file in IMAGE_FILES {
        if dir.join(file).exists() {
            std::fs::rename(dir.join(file), staged.join(file)).map_err(|e| what(format!("{file}: {e}")))?;
        }
    }
    super::cache::seal(&staged, &name).map_err(|e| what(e.to_string()))?;
    match super::cache::install(root, &staged).map_err(|e| what(format!("install {}: {e}", root.join(&name).display())))? {
        true => Ok(()),
        false => Err(what("not complete".into())),
    }
}

/// The dependency snapshot staged in `dir` (a pack of `snapshots/NAME/`) into the user's snapshot cache `root`: when NAME
/// is the name of the set `set`'s snapshot, it holds the files a build writes and seals alone
/// ([`super::driver::SNAPSHOT_FILES`]), its producer's parser import plan ([`is_parser_cache`]) and the visibility cache its
/// producer's build added when it is of the set's modules and their imports, is
/// complete under that name, and is the snapshot of the set's modules as a build writes and loads one
/// ([`super::driver::snapshot_loads`]).
fn install_snapshot(dir: &Path, set: &VerifiedSet, root: &Path) -> Result<(), String> {
    let name = super::cache::dependency_set(&set.key);
    let names: Vec<_> = std::fs::read_dir(dir.join("snapshots")).map_err(|e| format!("the snapshot: {e}"))?.flatten().map(|e| e.file_name()).collect();
    if names.len() != 1 || names[0] != *name {
        return Err("the snapshot: not the set's".into());
    }
    let staged = dir.join("snapshots").join(&name);
    // The files of a snapshot alone ([`super::driver::SNAPSHOT_FILES`]), each a file, and its seal of them, read before
    // any path it names is.
    let mut files = Vec::new();
    for entry in std::fs::read_dir(&staged).map_err(|e| format!("the snapshot: {e}"))? {
        let entry = entry.map_err(|e| format!("the snapshot: {e}"))?;
        let file = entry.file_name().to_string_lossy().into_owned();
        if !entry.file_type().is_ok_and(|t| t.is_file()) { return Err(format!("the snapshot: {file} is not a file")); }
        if file != "snapshot.json" { files.push(file); }
    }
    // The parser import plan the producer's build added after the seal, which a build here loads under the key it
    // computes and makes again when it does not read.
    files.retain(|f| !is_parser_cache(f));
    // The visibility cache the producer's build added after the seal, read as a build here reads it, of the set's
    // modules and their imports.
    if let Some(at) = files.iter().position(|f| f == crate::modules::VISIBILITY_CACHE) {
        files.remove(at);
        let bytes = std::fs::read(staged.join(crate::modules::VISIBILITY_CACHE)).map_err(|e| format!("the snapshot: {e}"))?;
        let imports: Vec<Vec<(u32, bool, bool, bool)>> = set.modules.iter()
            .map(|m| m.imports.iter().map(|(j, f)| (*j as u32, f.contains('p'), f.contains('a'), f.contains('m'))).collect()).collect();
        if !crate::modules::Modules::visibility_cache_is_of(&bytes, &imports) {
            return Err(format!("the snapshot: {} is not the visibility of the set's modules", crate::modules::VISIBILITY_CACHE));
        }
    }
    files.sort();
    let mut expected: Vec<String> = super::driver::SNAPSHOT_FILES.iter().map(|f| f.to_string()).collect();
    if files.iter().any(|f| f == super::driver::BASE_PREFIX_META) { expected.push(super::driver::BASE_PREFIX_META.into()); }
    expected.sort();
    if files != expected { return Err("the snapshot: not the files a build writes".into()); }
    let mut sealed = super::cache::seal_names(&staged, &name).map_err(|e| format!("the snapshot: {e}"))?
        .ok_or("the snapshot: not sealed")?;
    sealed.sort();
    if sealed != files { return Err("the snapshot: a seal of other files".into()); }
    let modules: Vec<super::driver::SnapshotModule> = set.modules.iter()
        .map(|m| super::driver::SnapshotModule { artifact: m.artifact, path: m.path.clone(), constants: m.constants }).collect();
    let names: String = set.modules.iter().map(|m| format!("{}\n", m.name)).collect();
    let imports: String = set.modules.iter()
        .map(|m| m.imports.iter().map(|(j, f)| format!("{j}{f}")).collect::<Vec<_>>().join(" ") + "\n").collect();
    if !super::driver::snapshot_loads(&staged, &modules, &names, &imports) {
        return Err("the snapshot: it does not load over the set".into());
    }
    match super::cache::install(root, &staged).map_err(|e| format!("the snapshot: install {}: {e}", root.join(&name).display()))? {
        true => Ok(()),
        false => Err("the snapshot: not complete".into()),
    }
}

/// `text` into `marker`, written whole beside it in `staging` and renamed into place: a marker read is never one being
/// written.
fn write_marker(staging: &Path, marker: &Path, text: &str) -> Result<(), String> {
    let staged = staging.join("marker");
    std::fs::write(&staged, text).map_err(|e| format!("{}: {e}", staged.display()))?;
    std::fs::rename(&staged, marker).map_err(|e| format!("{}: {e}", marker.display()))
}

impl Drop for Staged {
    fn drop(&mut self) {
        // The derived packs' download, which writes under the staging directory, ends first.
        self.derived = DerivedDownload::NotAsked;
    }
}

/// Whether `cache` has the manifest of `key` unpacked.
pub(crate) fn had(key: &Hash, cache: &Path) -> bool {
    download_marker(cache, key).exists()
}

/// Whether `cache` has the manifest of `key` unpacked without what its build derived from the dependency set that a
/// workspace of dependency modules `graph` takes: a get took it for a workspace whose top package it was not, the cache
/// let the derived files go since, or the workspace's set is the one whose snapshot a get skipped.
pub(crate) fn derived_missing(key: &Hash, cache: &Path, graph: &DependencyGraph) -> bool {
    had(key, cache) && !derived_had(key, cache, graph)
}

/// What the manifest of `key` names its build derived from dependency sets, once `cache` has taken some of it
/// (`downloads/VERSION/KEY.derived`): none when it has not, or the manifest names none.
pub(crate) fn derived_refs(key: &Hash, cache: &Path) -> Vec<DerivedRefs> { recorded_derived(key, cache).unwrap_or_default() }

/// [`derived_refs`], with none apart from no record.
fn recorded_derived(key: &Hash, cache: &Path) -> Option<Vec<DerivedRefs>> {
    serde_json::from_slice(&std::fs::read(download_marker(cache, key).with_extension("derived")).ok()?).ok()
}

/// Whether `cache` has what a workspace of dependency modules `graph` takes ([`choice`]) of what the manifest of `key` names its build derived:
/// the manifest's names of it, which an admission recorded (`downloads/VERSION/KEY.derived`), each in the user's snapshot cache, the snapshot
/// when it is of the workspace's set.
fn derived_had(key: &Hash, cache: &Path, graph: &DependencyGraph) -> bool {
    let Some(named) = recorded_derived(key, cache) else { return false };
    let Some(refs) = choice(&named, graph) else { return true };
    let Some(set) = crate::artifact::of_hex(&refs.set).ok() else { return false };
    let root = cache.join("snapshots");
    (refs.image.is_none() || image_present(&root, &set))
        && (refs.snapshot.is_none() || !graph.takes_set_of(&refs.roots) || snapshot_present(&root, &set))
}

/// The modules of a dependency set whose artifacts are not in the user's cache, by their headers alone, from the archives of their packages:
/// what tells which artifacts the set has, for the files that a build derived from it. It is in a directory of its own, which goes with it.
pub(crate) struct Headers {
    staging: Staging,
    /// The package whose manifest has an index entry, by the entry's key.
    packages: std::collections::HashMap<Hash, String>,
}

impl Headers {
    /// The headers of the modules `lacking`, by package with the package's key, and their index entries. Refused when one has none.
    pub(crate) fn fetch(cache: &Path, lacking: &[(String, Hash, std::collections::BTreeSet<String>)]) -> Result<Headers, String> {
        Self::fetch_from(&url(), cache, lacking)
    }

    fn fetch_from(server: &str, cache: &Path, lacking: &[(String, Hash, std::collections::BTreeSet<String>)]) -> Result<Headers, String> {
        let staging = tempdir(cache, DOWNLOAD)?;
        for dir in ["index", "headers"] { std::fs::create_dir_all(staging.join(dir)).map_err(|e| format!("{}: {e}", staging.display()))?; }
        let unpacked = std::sync::atomic::AtomicU64::new(0);
        let fetched = leap_sys::process::scope(|s| {
            let unpacked = &unpacked;
            let fetches: Vec<_> = lacking.iter().enumerate().map(|(i, (package, key, modules))| {
                let staging = &staging;
                s.spawn_join(move || Self::of_package(server, cache, staging, i, key, modules, unpacked).map_err(|e| format!("{package}: {e}")))
            }).collect();
            fetches.into_iter().map(|f| f.join().expect("a download of headers")).collect::<Result<Vec<Vec<Hash>>, String>>()
        })?;
        let packages = lacking.iter().zip(fetched).flat_map(|((package, ..), keys)| keys.into_iter().map(|key| (key, package.clone()))).collect();
        Ok(Headers { staging, packages })
    }

    /// The headers of the modules `modules` of the package of `key`, the `i`th, with their index entries: the entries' keys. `unpacked` counts the
    /// bytes of all packages' headers. No two packages have a header or an entry of one name.
    fn of_package(server: &str, cache: &Path, staging: &Path, i: usize, key: &Hash, modules: &std::collections::BTreeSet<String>,
        unpacked: &std::sync::atomic::AtomicU64) -> Result<Vec<Hash>, String>
    {
        let url = format!("{server}/{}", manifest_path(key));
        let (manifest, _) = manifest_of(server, key, cache, staging, &Watch::default())?.ok_or_else(|| format!("{url}: not on the server"))?;
        let singles = manifest.singles.as_ref().ok_or_else(|| format!("{url}: no single artifacts"))?;
        let (hashes, pieces) = singles.places().map_err(|e| format!("{url}: {e}"))?;
        let wanted: Vec<usize> = (0..hashes.len()).filter(|&i| modules.contains(&singles.modules[i])).collect();
        let first = singles.piece(super::singles::Part::Header, 0);
        super::stretches::fetch(&format!("{server}/{}", singles_path(&singles.id)), &pieces, wanted.iter().map(|&i| first + i), &staging.join(format!("curl-{i}.err")), &Watch::default(), |n, piece| {
            let hash = &hashes[n - first];
            let to = staging.join("headers").join(crate::artifact::hex(hash));
            let header = super::singles::header(&piece, hash)?;
            if unpacked.fetch_add(header.len() as u64, std::sync::atomic::Ordering::Relaxed) + header.len() as u64 > HEADERS { return Err(format!("headers of more than {HEADERS} bytes")); }
            write_new(&to, &header)
        })?;
        let came: std::collections::HashSet<String> = wanted.iter().map(|&i| crate::artifact::hex(&hashes[i])).collect();
        stage_entries(&manifest, &url, key, &staging.join("index"), |artifact| came.contains(artifact)).map(|entries| entries.into_iter().map(|entry| entry.key).collect())
    }

    /// The user's cache with these headers and entries where it has no others.
    pub(crate) fn lookup(&self) -> super::user_cache::UserCache {
        super::user_cache::UserCache::with_headers(self.staging.join("index"), self.staging.join("headers"))
    }

    /// The package whose manifest has the entry of `key`: none when it is none of these entries'.
    pub(crate) fn package(&self, key: &Hash) -> Option<&str> { self.packages.get(key).map(String::as_str) }

    /// The header and directory of the artifact `hash`.
    pub(crate) fn header(&self, hash: &Hash) -> Result<(crate::artifact::Header, crate::artifact::Directory), String> {
        let path = self.staging.join("headers").join(crate::artifact::hex(hash));
        crate::artifact::Artifact::header_alone(&std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?, hash)
    }
}

/// The index entries of the manifest `manifest`, at `url`, whose artifact (its hash in hex) `takes` takes, each of an entry's form, under its key
/// in the directory `index`: their keys and artifacts.
fn stage_entries(manifest: &Manifest, url: &str, archive: &Hash, index: &Path, takes: impl Fn(&str) -> bool + Sync) -> Result<Vec<StagedEntry>, String> {
    #[derive(serde::Deserialize)]
    struct OfArtifact { artifact: Option<String> }
    let taken: Vec<_> = manifest.index.0.iter()
        .filter(|(_, entry)| serde_json::from_str::<OfArtifact>(entry.get()).ok().and_then(|e| e.artifact).is_none_or(|artifact| takes(&artifact))).collect();
    super::par::map_paths(&taken, |(name, entry)| {
        let mut entry: serde_json::Value = serde_json::from_str(entry.get()).map_err(|e| format!("{url}: {name}: {e}"))?;
        let key = crate::artifact::of_hex(name).ok().filter(|key| crate::artifact::hex(key) == **name)
            .ok_or_else(|| format!("{url}: an index entry not named by its key: {name}"))?;
        let artifact = entry["artifact"].as_str().and_then(|h| crate::artifact::of_hex(h).ok())
            .filter(|_| entry["reads"].is_array() && entry["messages"].is_string())
            .ok_or_else(|| format!("{url}: {name}: not an index entry"))?;
        super::user_cache::Facts::remove(&mut entry);
        write_new(&index.join(published_name(&key, archive)), &serde_json::to_vec(&entry).expect("an index entry"))?;
        Ok(StagedEntry { key, artifact, looks_outside: super::user_cache::looks_outside(&entry) })
    }).into_iter().collect()
}

/// `bytes` into the new file `to`: refused when there is one.
fn write_new(to: &Path, bytes: &[u8]) -> Result<(), String> {
    std::fs::File::create_new(to).and_then(|mut file| file.write_all(bytes)).map_err(|e| format!("{}: {e}", to.display()))
}

/// [`download`] from the server directory `server`.
fn download_from(server: &str, key: &Hash, cache: &Path, needed: Needed, mut derived: Option<DerivedAsk<'_>>, watch: &Watch, downloading: impl FnOnce()) -> Result<Fetched, String> {
    let url = format!("{server}/{}", manifest_path(key));
    let marker = download_marker(cache, key);
    // What the build derived, asked for, is had apart: a get that took the package for another workspace took none.
    let mut taken = Taken::read(&marker)?;
    let recorded = if taken.is_some() { recorded_derived(key, cache) } else { None };
    let again = taken.as_mut().map(|taken| taken.again(cache, &needed)).unwrap_or_default();
    // What a build derived from modules that did not fit here doesn't either, and the packages below, which wait to hear of it, may bring theirs.
    if !again.is_empty() && let Some(ask) = derived.take() { (ask.taken)(false); }
    let needed = needed.past(taken.as_ref());
    if let Some(refs) = &recorded {
        derived = derived.filter(|ask| (ask.taken)(!refs.is_empty()) && !refs.is_empty() && !derived_had(key, cache, &ask.graph));
    }
    if needed.is_none() && derived.is_none() && again.is_empty() { return Ok(Fetched::Had); }
    let missing = marker.with_extension("missing");
    let recent = |m: std::fs::Metadata| m.modified().ok().and_then(|t| t.elapsed().ok()).is_some_and(|age| age < MISSING_FOR);
    if std::fs::metadata(&missing).is_ok_and(recent) { return Ok(Fetched::Missing); }
    let (downloads, all) = (marker.parent().expect("the downloads' directory").to_path_buf(), cache.to_path_buf());
    watch.once_asked_for(move || {
        // Where it can't be made, the marker that goes there tells.
        let _ = std::fs::create_dir_all(downloads);
        remove_abandoned_downloads(&all);
    });
    let staging = tempdir(cache, DOWNLOAD)?;
    let result = (|| {
        // The manifest first, small: a package the server lacks is known before anything large downloads.
        let Some((manifest, file)) = manifest_of(server, key, cache, &staging, watch)? else {
            // Where it can't be written, the server is asked again sooner.
            let said = format!("{url}\n");
            watch.once_asked_for(move || { let _ = std::fs::write(&missing, said); });
            return Ok(None);
        };
        if recorded.is_none() { derived = derived.filter(|ask| (ask.taken)(!manifest.derived.is_empty()) || manifest.derived.is_empty()); }
        let derived_marker = derived.map(|ask| (marker.with_extension("derived"), ask.graph, ask.toolchain));
        watch.goes_on()?;
        downloading();
        let mut artifacts = Vec::new();
        let mut entries = Vec::new();
        let mut bytes = 0;
        // The packs stream in first, one after the other, and the derived packs right after them: the link carries them
        // while the packs' artifacts are checked.
        let all = needed == Some(Needed::All);
        // What stands between here and the server may not pass on a request for many ranges or its answer: the pack comes by a plain one, when the
        // single artifacts do not come or are not what their hashes say, and nothing more is taken of them.
        let whole_instead = |why: String| watch.once_asked_for(move || eprintln!("warning: the leap cache: {why}: downloading the whole package instead"));
        let mut singles = manifest.singles.as_ref().map(|singles| Ok((singles, singles.places()?))).transpose().unwrap_or_else(|e: String| {
            whole_instead(format!("{url}: {e}"));
            None
        });
        let mut one_by_one = None;
        if let (Some(some), Some(places)) = (&needed, &singles) && let Some(some) = chosen(places, some) {
            match stream_singles(server, &some, &staging, watch) {
                Ok(came) => one_by_one = Some(came),
                Err(e) if unreachable(&e).is_some() || watch.goes_on().is_err() => return Err(e),
                Err(e) => {
                    whole_instead(e);
                    let _ = std::fs::remove_dir_all(staging.join("singles"));
                    singles = None;
                }
            }
        }
        let streamed = if needed.is_some() && one_by_one.is_none() { Some(stream_packs(server, &url, &manifest.packs, &staging, watch)?) } else { None };
        // Of the package whose closure the workspace's set is, the pack of what the build derived from the set: one that
        // cannot be had leaves the package as it is.
        let derived = match derived_marker.map(|(marker, graph, toolchain)| (marker, choice(&manifest.derived, &graph), graph, toolchain)) {
            None => DerivedDownload::NotAsked,
            Some((marker, None, ..)) => DerivedDownload::Absent(marker),
            Some((marker, Some(refs), graph, toolchain)) => match crate::artifact::of_hex(&refs.set).ok().filter(|k| crate::artifact::hex(k) == refs.set) {
                None => DerivedDownload::Failed(format!("{url}: a dependency set not named by its key: {}", refs.set)),
                Some(set) => {
                    let root = cache.join("snapshots");
                    let image = refs.image.clone().filter(|_| !image_present(&root, &set)).map(|id| (id, root.clone(), toolchain));
                    // The snapshot is of one set alone.
                    let applies = graph.takes_set_of(&refs.roots);
                    let snapshot = refs.snapshot.clone().filter(|_| applies && !snapshot_present(&root, &set));
                    match DerivedFetch::start(server, &url, &staging, image, snapshot, watch) {
                        Ok(fetch) => DerivedDownload::Staged(refs.clone(), fetch, marker, manifest.derived.clone()),
                        Err(e) => DerivedDownload::Failed(e),
                    }
                }
            },
        };
        if needed.is_some() || !again.is_empty() {
            (artifacts, bytes) = match (one_by_one, streamed) {
                (Some(came), _) => came,
                (None, Some((packs, bytes))) => (check_packs(packs, &url, server)?, bytes),
                (None, None) => Default::default(),
            };
            // Of a pack too, only what is needed: the package's other modules may import packages that the workspace has nothing of.
            if let Some(Needed::Some(modules)) = &needed { artifacts.retain(|a| modules.contains(&a.module)); }
            if let Some((singles, _)) = &singles { singles.kernels_of(&format!("{server}/{}", singles_path(&singles.id)), artifacts.iter_mut().filter_map(|a| Some((a.hash, a.record.as_mut()?))))?; }
            // The index entries, which the manifest holds, each of an entry's form, under its key.
            let index = staging.join("files/index");
            std::fs::create_dir_all(&index).map_err(|e| format!("{}: {e}", index.display()))?;
            let again: std::collections::HashSet<String> = again.keys().map(crate::artifact::hex).collect();
            let came: std::collections::HashSet<String> = artifacts.iter().map(|a| crate::artifact::hex(&a.hash)).collect();
            entries = stage_entries(&manifest, &url, key, &index, |artifact| all || came.contains(artifact) || again.contains(artifact))?;
            let named: std::collections::HashSet<String> = entries.iter().map(|entry| crate::artifact::hex(&entry.artifact)).collect();
            if let Some(artifact) = again.iter().find(|artifact| !named.contains(*artifact)) { return Err(format!("{url}: no index entry of the artifact {artifact}")); }
        }
        // What was asked for and what came.
        let taken = (needed.is_some() || !again.is_empty()).then(|| Taken {
            url: url.clone(), all,
            modules: match needed { Some(Needed::Some(modules)) => modules, _ => Default::default() },
            artifacts: artifacts.iter().map(|a: &StagedArtifact| crate::artifact::hex(&a.hash)).collect(),
            left_out: Default::default(),
        });
        Ok(Some((entries, artifacts, bytes, derived, taken, file.map(|file| (file, kept_manifest(cache, key))))))
    })();
    // A manifest that does not hold what it names is asked for again; without a connection, and when nobody waits for the rest, it says what there is.
    if result.as_ref().is_err_and(|e| unreachable(e).is_none()) && watch.goes_on().is_ok() {
        let kept = kept_manifest(cache, key);
        watch.once_asked_for(move || { let _ = std::fs::remove_file(kept); });
    }
    match result {
        Ok(Some((entries, artifacts, bytes, derived, taken, manifest))) => Ok(Fetched::Staged(Staged {
            url, staging, entries, archive: *key, artifacts, artifacts_admitted: false, bytes, marker, taken, manifest, derived,
            again, left_out: Default::default(),
        })),
        Ok(None) => Ok(Fetched::Missing),
        Err(e) => Err(e),
    }
}

/// A pack of artifacts streamed in and checked against its SHA-256 ([`stream_pack`]), its artifacts not yet
/// ([`check_packs`]): its URL, its directory and its files there.
struct StreamedPack {
    url: String,
    root: PathBuf,
    files: Vec<PathBuf>,
}

/// The packs of the manifest `manifest` (at `url` on the server directory `server`) streamed into `staging` one after the
/// other, each in a directory of its own and checked against its SHA-256: they and their size.
fn stream_packs(server: &str, url: &str, ids: &[String], staging: &Path, watch: &Watch) -> Result<(Vec<StreamedPack>, u64), String> {
    let mut packs = Vec::new();
    let mut bytes = 0;
    for (i, id) in ids.iter().enumerate() {
        if !is_sha256(id) { return Err(format!("{url}: a pack not named by a SHA-256: {id}")); }
        let pack_url = format!("{server}/{}", pack_path(id));
        let root = staging.join(format!("pack-{i}"));
        let (files, pack_bytes) = stream_pack(&pack_url, id, staging, &root, Role::Artifacts, watch)?;
        packs.push(StreamedPack { url: pack_url, root, files });
        bytes += pack_bytes;
    }
    Ok((packs, bytes))
}

/// Single artifacts to download: the file that has them, where its pieces lie, the artifacts' hashes and the numbers of those taken.
struct SomeOf<'a> {
    singles: &'a super::singles::Singles,
    pieces: &'a super::stretches::Pieces,
    hashes: &'a [Hash],
    taken: Vec<usize>,
}

/// The single artifacts of the modules `needed` among a manifest's, whose places are given: none when its packs are to be taken, as all is needed
/// or they are no more to download.
fn chosen<'a>((singles, (hashes, pieces)): &'a (&'a super::singles::Singles, (Vec<Hash>, super::stretches::Pieces)), needed: &Needed) -> Option<SomeOf<'a>> {
    let Needed::Some(modules) = needed else { return None };
    let taken: Vec<usize> = (0..hashes.len()).filter(|&i| modules.contains(&singles.modules[i])).collect();
    let some = SomeOf { singles, pieces, hashes, taken };
    let bytes: u64 = some.pieces.stretches(some.wanted()).iter().map(|s| s.end - s.start).sum();
    (bytes < singles.packs).then_some(some)
}

impl SomeOf<'_> {
    /// The numbers of the pieces that a download takes: the dictionary, which comes first, and the artifacts' first parts.
    fn wanted(&self) -> impl Iterator<Item = usize> + Clone + '_ {
        std::iter::once(super::singles::Singles::DICTIONARY_PIECE).chain(self.taken.iter().map(|&i| self.singles.piece(super::singles::Part::First, i)))
    }
}

/// How much of a download has come, on standard error, a line that goes when the download ends.
struct Progress {
    /// Its bytes: none when they aren't known.
    all: Option<u64>,
    came: u64,
    /// When it was last drawn: none when it isn't shown.
    drawn: Option<std::time::Instant>,
    watch: Watch,
}

impl Progress {
    /// Of a download of `all` bytes, when `watch` wants it and standard error is a terminal: not before the download is asked for.
    fn of(watch: &Watch, all: Option<u64>) -> Self {
        Progress { all, came: 0, drawn: (watch.progress && std::io::IsTerminal::is_terminal(&std::io::stderr())).then(std::time::Instant::now), watch: watch.clone() }
    }

    fn came(&mut self, bytes: u64) {
        self.came += bytes;
        let Some(drawn) = self.drawn.as_mut().filter(|drawn| drawn.elapsed().as_millis() >= 100 && self.watch.is_asked_for()) else { return };
        *drawn = std::time::Instant::now();
        let of = self.all.map_or(String::new(), |all| format!(" of {}", all / 1_000_000));
        let _ = write!(std::io::stderr(), "\r{}{of} MB", self.came / 1_000_000);
    }
}

impl Drop for Progress {
    fn drop(&mut self) {
        if self.drawn.is_some() && self.watch.is_asked_for() { let _ = write!(std::io::stderr(), "\r\x1b[K"); }
    }
}

/// The single artifacts `some`, from the server directory `server` into `staging`, unpacked and checked ([`check_artifact`]) while they arrive, and
/// the size of what was asked for.
/// With `watch.progress`, how much has come on standard error when it is a terminal.
fn stream_singles(server: &str, some: &SomeOf<'_>, staging: &Path, watch: &Watch) -> Result<(Vec<StagedArtifact>, u64), String> {
    use std::sync::{atomic::{AtomicBool, AtomicU64, Ordering}, mpsc::sync_channel, Mutex};
    if some.taken.is_empty() { return Ok((Vec::new(), 0)); }
    let url = format!("{server}/{}", singles_path(&some.singles.id));
    let deferred_url = some.singles.deferred.as_ref().map(|id| format!("{server}/{}", deferred_path(id)));
    let root = staging.join("singles");
    let store = root.join("artifacts");
    std::fs::create_dir_all(&store).map_err(|e| format!("{}: {e}", store.display()))?;
    let unpacked = AtomicU64::new(0);
    // Here before any first part is unpacked.
    let dictionary = std::sync::OnceLock::new();
    if some.singles.dictionary == 0 { let _ = dictionary.set(super::singles::Dictionary(Vec::new())); }
    let unpack = |i: usize, piece: &[u8]| -> Result<StagedArtifact, String> {
        let hash = &some.hashes[i];
        let (first, record) = super::singles::first_part(piece, dictionary.get().ok_or("a first part before the dictionary")?)?;
        if unpacked.fetch_add(first.len() as u64, Ordering::Relaxed) + first.len() as u64 > FIRST_PARTS { return Err(format!("artifacts of more than {FIRST_PARTS} bytes")); }
        let rel = crate::artifact::path(Path::new("artifacts"), hash);
        write_new(&root.join(&rel), &first)?;
        let artifact = check_artifact(&root, rel, hash, &first, record, deferred_url.as_deref())?;
        if artifact.module != some.singles.modules[i] { return Err(format!("an artifact of {}", artifact.module)); }
        Ok(artifact)
    };
    let (send, receive) = sync_channel::<(usize, Vec<u8>)>(DECODERS);
    let receive = Mutex::new(receive);
    // The artifacts unpacked and checked, or the first failure, with which the download ends.
    let artifacts: Mutex<Result<Vec<StagedArtifact>, String>> = Mutex::new(Ok(Vec::with_capacity(some.taken.len())));
    let failed = AtomicBool::new(false);
    let fetched = leap_sys::process::scope(|s| {
        for _ in 0..DECODERS {
            s.spawn(|| loop {
                let next = receive.lock().expect("the pieces").recv();
                let Ok((i, piece)) = next else { return };
                if failed.load(Ordering::Acquire) { continue; }
                let result = unpack(i, &piece).map_err(|e| format!("{url}: {}: {e}", some.singles.modules[i]));
                failed.fetch_or(result.is_err(), Ordering::AcqRel);
                let mut artifacts = artifacts.lock().expect("the artifacts");
                match (&mut *artifacts, result) {
                    (Ok(artifacts), Ok(artifact)) => artifacts.push(artifact),
                    (Ok(_), Err(e)) => *artifacts = Err(e),
                    (Err(_), _) => {}
                }
            });
        }
        let send = send;
        let wanted = some.wanted();
        let mut shown = Progress::of(watch, Some(wanted.clone().map(|i| some.pieces.place(i)).map(|(start, end)| end - start).sum()));
        super::stretches::fetch(&url, some.pieces, wanted, &staging.join("curl-singles.err"), watch, |i, piece| {
            if failed.load(Ordering::Acquire) { return Err("a piece that is not what it should be".into()); }
            shown.came(piece.len() as u64);
            if i == super::singles::Singles::DICTIONARY_PIECE {
                let _ = dictionary.set(super::singles::Dictionary(piece));
                return Ok(());
            }
            let i = i - some.singles.piece(super::singles::Part::First, 0);
            send.send((i, piece)).map_err(|_| "no reader of the pieces".into())
        })
    });
    // A bad piece ended the download: it is the cause.
    let artifacts = artifacts.into_inner().expect("the artifacts")?;
    Ok((artifacts, fetched?))
}

/// The artifacts of the streamed packs `packs` of the manifest at `url`, on the server directory `server`, each checked
/// ([`stage_pack`]), no artifact in two of them.
fn check_packs(packs: Vec<StreamedPack>, url: &str, server: &str) -> Result<Vec<StagedArtifact>, String> {
    let mut seen = std::collections::HashSet::new();
    let mut artifacts = Vec::new();
    for pack in packs {
        for a in stage_pack(pack.files, &pack.url, &pack.root, server)? {
            if !seen.insert(a.hash) { return Err(format!("{url}: artifact {} in two packs", crate::artifact::hex(&a.hash))); }
            artifacts.push(a);
        }
    }
    Ok(artifacts)
}

/// A published build of a binary that `leap cache get --baseline=ID` takes the dependencies of
/// (`FORMAT/producers/ID.json` on the server, written with each release and nightly build of main): its build identity,
/// which ID is, its toolchain set's key and its Lean core (`leap-elab cache-identity`). Its baseline manifests are under
/// [`baseline_key`]s, apart from the manifests a binary takes under its own keys.
#[derive(serde::Deserialize)]
pub(crate) struct Producer {
    #[serde(rename = "buildId")]
    pub build_id: String,
    #[serde(rename = "baseKey")]
    pub base_key: String,
    #[serde(rename = "coreId")]
    pub core_id: String,
}

impl Producer {
    /// The key of the producer's baseline manifest of package `package` ([`baseline_key`]) for a workspace pinning
    /// `pins`, of its modules `modules`.
    pub(crate) fn key(&self, pins: &[(String, String)], package: &str, rev: &str, modules: &[BaselineModule]) -> Result<Hash, String> {
        let base = crate::artifact::of_hex(&self.base_key).ok().filter(|b| crate::artifact::hex(b) == self.base_key)
            .ok_or_else(|| format!("producer {}: a base key not in hex: {}", self.build_id, self.base_key))?;
        Ok(baseline_key(&self.build_id, &base, pins, package, rev, modules))
    }
}

/// A module of a baseline's package ([`baseline_key`]): its name, its Lake settings as the plan has them, and the
/// fingerprint of the native libraries it takes (empty when it takes none).
#[derive(serde::Serialize, serde::Deserialize, Clone, PartialEq, Debug)]
pub(crate) struct BaselineModule {
    pub name: String,
    pub settings: String,
    pub native: String,
}

/// The key of a baseline manifest (`FORMAT/baselines/KEY.json.zst`, [`baseline_path`]): of the producer of build
/// identity `build_id` over the toolchain set `base`, a workspace pinning the git packages `pins` (name and revision:
/// those it overrides too), and package `package` at revision `rev` with its modules of the workspace's plan `modules`,
/// each with its settings and native fingerprint. Each field is length-prefixed and each list counted, pins and
/// modules sorted, so that equal keys are of equal inputs (release/cache-key.py `--baseline` computes it too).
pub(crate) fn baseline_key(build_id: &str, base: &Hash, pins: &[(String, String)], package: &str, rev: &str, modules: &[BaselineModule]) -> Hash {
    let mut h = blake3::Hasher::new_derive_key("leap dependency baseline v1");
    let field = |h: &mut blake3::Hasher, bytes: &[u8]| { h.update(&(bytes.len() as u64).to_le_bytes()); h.update(bytes); };
    field(&mut h, build_id.as_bytes());
    h.update(base);
    let mut pins = pins.to_vec();
    pins.sort();
    h.update(&(pins.len() as u64).to_le_bytes());
    for (name, rev) in &pins { field(&mut h, name.as_bytes()); field(&mut h, rev.as_bytes()); }
    field(&mut h, package.as_bytes());
    field(&mut h, rev.as_bytes());
    let mut modules: Vec<&BaselineModule> = modules.iter().collect();
    modules.sort_by(|a, b| a.name.cmp(&b.name));
    h.update(&(modules.len() as u64).to_le_bytes());
    for m in modules {
        field(&mut h, m.name.as_bytes());
        field(&mut h, m.settings.as_bytes());
        field(&mut h, m.native.as_bytes());
    }
    *h.finalize().as_bytes()
}

/// The path on the server of the baseline manifest of `key`: `FORMAT/baselines/KEY.json.zst`, apart from the manifests
/// a binary takes under its own keys.
pub(crate) fn baseline_path(key: &Hash) -> String {
    format!("{}/baselines/{}.json.zst", crate::artifact::hex(&crate::artifact::toolchain()), crate::artifact::hex(key))
}

/// The baseline manifest `manifest` of `key` into `out` (`OUT/FORMAT/baselines/KEY.json.zst`): its packs alone, no index
/// entry and nothing derived. Refused when `out` has one.
pub(crate) fn write_baseline(key: &Hash, packs: Vec<String>, out: &Path) -> Result<PathBuf, String> {
    let path = out.join(baseline_path(key));
    let dir = path.parent().expect("the baselines' directory");
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let manifest = Baseline { packs, index: Default::default(), derived: None };
    let staging = path.with_extension(format!("zst.{}.tmp", leap_sys::fs::unique_name()));
    let bytes = zstd::encode_all(&serde_json::to_vec(&manifest).expect("a manifest")[..], 19).map_err(|e| format!("{}: {e}", staging.display()))?;
    std::fs::write(&staging, bytes).map_err(|e| format!("{}: {e}", staging.display()))?;
    if !put(&staging, &path)? { return Err(format!("{}: packed already", path.display())); }
    Ok(path)
}

/// The producer `id` on the server ([`Producer`]), its metadata staged beside the user's cache `cache`.
pub(crate) fn producer(id: &str, cache: &Path) -> Result<Producer, String> {
    let named = !id.is_empty() && !id.starts_with('.') && id.bytes().all(|b| b.is_ascii_alphanumeric() || b"-_.".contains(&b));
    if !named { return Err(format!("a producer not named by a build identity: {id}")); }
    let url = format!("{}/{}/producers/{id}.json", url(), crate::artifact::hex(&crate::artifact::toolchain()));
    let staging = tempdir(cache, "producer")?;
    let path = staging.join("producer.json");
    let result = match fetch(&url, &path, &Watch::default()) {
        Ok(true) => std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))
            .and_then(|bytes| serde_json::from_slice::<Producer>(&bytes).map_err(|e| format!("{url}: {e}"))),
        Ok(false) => Err(format!("{url}: the server has no producer {id} of this binary's artifact format")),
        Err(e) => Err(e),
    };
    let producer = result?;
    if producer.build_id != id { return Err(format!("{url}: the metadata of producer {}", producer.build_id)); }
    Ok(producer)
}

/// The artifacts of the server's baseline manifest of `key` ([`baseline_path`]) of the modules `select` takes, checked against their hashes and moved
/// into the user's cache `cache` (`store`, content-addressed, with the records of partial ones), each with the module
/// its header names: none when the server has no manifest of the key. Refused when it holds two artifacts of a module
/// taken. Its index entries, of the binary that built it, and its other artifacts are not taken.
pub(crate) fn fetch_artifacts(key: &Hash, cache: &Path, select: impl Fn(&str) -> bool, progress: bool) -> Result<Option<Vec<(String, Hash)>>, String> {
    let server = url();
    let url = format!("{server}/{}", baseline_path(key));
    remove_abandoned_downloads(cache);
    let staging = tempdir(cache, DOWNLOAD)?;
    let result = (|| {
        let compressed = staging.join("manifest.json.zst");
        if !fetch(&url, &compressed, &Watch::default())? { return Ok(None); }
        let file = std::fs::File::open(&compressed).map_err(|e| format!("{}: {e}", compressed.display()))?;
        let manifest: Baseline = read_manifest(file).map_err(|e| format!("{url}: {e}"))?;
        if !manifest.index.0.is_empty() || manifest.derived.is_some() { return Err(format!("{url}: not a baseline manifest of packs alone")); }
        let (packs, _) = stream_packs(&server, &url, &manifest.packs, &staging, &Watch { progress, ..Watch::default() })?;
        let artifacts = check_packs(packs, &url, &server)?;
        let selected: Vec<StagedArtifact> = artifacts.into_iter().filter(|a| select(&a.module)).collect();
        let mut modules = std::collections::HashSet::new();
        if let Some(a) = selected.iter().find(|a| !modules.insert(a.module.as_str())) {
            return Err(format!("{url}: two artifacts of module {}", a.module));
        }
        move_artifacts(&selected, &url, cache)?;
        Ok(Some(selected.into_iter().map(|a| (a.module, a.hash)).collect()))
    })();
    result
}

/// Whether `name` is a SHA-256 in lowercase hex, as packs are named.
pub(super) fn is_sha256(name: &str) -> bool {
    name.len() == 64 && name.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// A pack's bytes from the server, as curl brings them. A transfer that breaks off goes on where it stopped: a build without
/// the pack converts or builds the package's modules, which takes many times the download.
struct Transfer {
    url: String,
    /// Where curl's errors go, when it draws no progress bar.
    errors: PathBuf,
    /// Whether curl draws its bar.
    progress: bool,
    /// What is drawn where curl has no bar, as it began before the download was asked for.
    shown: Option<Progress>,
    watch: Watch,
    curl: Curl,
    out: std::process::ChildStdout,
    bytes: u64,
    /// The attempts since a byte came.
    attempts: u32,
    /// Why the transfer ended, when it failed.
    failure: Option<String>,
}

impl Transfer {
    /// The attempts in a row without a byte after which the transfer has failed, when none came before and when some did, each twice as long
    /// after the one before it as that one.
    const ATTEMPTS: [u32; 2] = [2, 5];
    const WAIT: std::time::Duration = std::time::Duration::from_millis(if cfg!(test) { 5 } else { 1000 });

    /// With `watch.progress`, curl's progress bar on standard error when it is a terminal, or how much has come when it isn't asked for yet.
    fn start(url: &str, errors: PathBuf, watch: &Watch) -> Result<Self, String> {
        let is_asked_for = watch.is_asked_for();
        let progress = is_asked_for && watch.progress && std::io::IsTerminal::is_terminal(&std::io::stderr());
        let (curl, out) = Self::curl(url, &errors, progress, 0, watch)?;
        let shown = (!is_asked_for).then(|| Progress::of(watch, None));
        Ok(Transfer { url: url.to_string(), errors, progress, shown, watch: watch.clone(), curl, out, bytes: 0, attempts: 0, failure: None })
    }

    fn curl(url: &str, errors: &Path, progress: bool, from: u64, watch: &Watch) -> Result<(Curl, std::process::ChildStdout), String> {
        let mut curl = super::partial::curl();
        // Without retries of curl's own, also where the user's configuration of curl asks for them: it would begin again where it began after
        // it has written some of the bytes.
        curl.args([if progress { "--progress-bar" } else { "--silent" }, "--fail", "--retry", "0", "--output", "-"]).stdout(std::process::Stdio::piped());
        if from > 0 { curl.args(["--continue-at", &from.to_string()]); }
        curl.args(["--", url]);
        curl.stderr(if progress { std::process::Stdio::inherit() } else {
            std::fs::File::create(errors).map_err(|e| format!("{}: {e}", errors.display()))?.into()
        });
        let curl = watch.start(&mut curl)?;
        let out = curl.lock().expect("a transfer").stdout.take().expect("curl's output");
        Ok((curl, out))
    }

    /// End the transfer before its last byte.
    fn stop(&mut self) {
        let mut curl = self.curl.lock().expect("a transfer");
        let _ = curl.kill();
        let _ = curl.wait();
    }

    /// Go on after curl ended with `status`, or say why not.
    fn resume(&mut self, status: std::process::ExitStatus) -> Result<(), String> {
        let error = std::fs::read_to_string(&self.errors).unwrap_or_default();
        let failed = match error.trim() {
            "" => format!("{}: curl {status}", self.url),
            error => format!("{}: {error} ({status})", self.url),
        };
        // What curl cannot go on with: its output failed (23), or the server sends no ranges (33).
        if self.attempts == Self::ATTEMPTS[usize::from(self.bytes > 0)] || matches!(status.code(), None | Some(23 | 33)) { return Err(failed); }
        self.watch.wait(Self::WAIT * 2u32.pow(self.attempts))?;
        self.attempts += 1;
        (self.curl, self.out) = Self::curl(&self.url, &self.errors, self.progress, self.bytes, &self.watch)?;
        Ok(())
    }
}

impl Read for Transfer {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        if buf.is_empty() { return Ok(0); }
        loop {
            self.watch.goes_on().map_err(std::io::Error::other)?;
            let n = self.out.read(buf)?;
            if n > 0 {
                self.bytes += n as u64;
                self.attempts = 0;
                if let Some(shown) = &mut self.shown { shown.came(n as u64); }
                return Ok(n);
            }
            let status = self.curl.lock().expect("a transfer").wait()?;
            self.watch.goes_on().map_err(std::io::Error::other)?;
            if status.success() { return Ok(0); }
            if let Err(e) = self.resume(status) {
                self.failure = Some(e.clone());
                return Err(std::io::Error::other(e));
            }
        }
    }
}

/// The pack `id` at `url`, of the role `role`, unpacked into `root` as it streams in and checked against its SHA-256,
/// which `id` is: its files and its size. With `watch.progress`, curl's progress bar on standard error when it is a terminal.
fn stream_pack(url: &str, id: &str, staging: &Path, root: &Path, role: Role<'_>, watch: &Watch) -> Result<(Vec<PathBuf>, u64), String> {
    let transfer = Transfer::start(url, staging.join(format!("curl-{id}.err")), watch)?;
    let mut reader = Hashing::new(std::io::BufReader::with_capacity(1 << 20, transfer));
    // The pack streams from curl through the SHA-256 into the decoder and the untar, so that it is unpacked when it has
    // arrived. Its files enter the cache only after the whole pack matched its SHA-256. The rest of the stream, which the
    // untar does not need, still counts for it.
    let files = extract(&mut reader, url, root, role).and_then(|files| {
        std::io::copy(&mut reader, &mut std::io::sink()).map(|_| files).map_err(|e| format!("{url}: {e}"))
    });
    let files = files.map_err(|e| {
        let transfer = reader.inner.get_mut();
        transfer.stop();
        // A transfer that failed ended the stream early: its error is the cause.
        transfer.failure.take().unwrap_or(e)
    })?;
    let (actual, bytes) = reader.finish();
    if actual != id { return Err(format!("{url}: SHA-256 {actual}, not the pack's")); }
    Ok((files, bytes))
}

/// `url` into `to` with curl: false when the server has none (404).
fn fetch(url: &str, to: &Path, watch: &Watch) -> Result<bool, String> {
    let mut curl = super::partial::curl();
    curl.args(["--silent", "--retry", "2", "--max-filesize", &MANIFEST.to_string(), "--write-out", "%{http_code}", "--output"]).arg(to).args(["--", url])
        .stdin(std::process::Stdio::null()).stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped());
    let curl = watch.start(&mut curl)?;
    let (out, errors) = { let mut curl = curl.lock().expect("a transfer"); (curl.stdout.take().expect("curl's output"), curl.stderr.take().expect("curl's errors")) };
    // A few lines each, which the pipes hold.
    let [code, errors] = [&mut std::io::BufReader::new(out) as &mut dyn Read, &mut std::io::BufReader::new(errors)].map(|from| {
        let mut text = Vec::new();
        from.read_to_end(&mut text).map(|_| String::from_utf8_lossy(&text).trim().to_string())
    });
    let (code, errors) = (code.map_err(|e| format!("curl: {e}"))?, errors.map_err(|e| format!("curl: {e}"))?);
    let status = curl.lock().expect("a transfer").wait().map_err(|e| format!("curl: {e}"))?;
    watch.goes_on()?;
    match code.as_str() {
        "200" if status.success() => Ok(true),
        "404" => Ok(false),
        _ => Err(format!("{url}: {errors} (HTTP {code})")),
    }
}

/// A reader that hashes, with SHA-256, and counts every byte read through it.
struct Hashing<R> {
    inner: R,
    hash: sha2::Sha256,
    bytes: u64,
}

impl<R: Read> Hashing<R> {
    fn new(inner: R) -> Self {
        use sha2::Digest;
        Self { inner, hash: sha2::Sha256::new(), bytes: 0 }
    }

    /// The SHA-256 (hex) and the count of the bytes read.
    fn finish(self) -> (String, u64) {
        use sha2::Digest;
        (self.hash.finalize().iter().map(|b| format!("{b:02x}")).collect(), self.bytes)
    }
}

impl<R: Read> Read for Hashing<R> {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        use sha2::Digest;
        let n = self.inner.read(buf)?;
        self.hash.update(&buf[..n]);
        self.bytes += n as u64;
        Ok(n)
    }
}

fn sha256(file: &Path) -> Result<String, String> {
    use sha2::Digest;
    let mut f = std::fs::File::open(file).map_err(|e| format!("{}: {e}", file.display()))?;
    let mut h = sha2::Sha256::new();
    let mut buf = vec![0u8; 1 << 20];
    loop {
        let n = f.read(&mut buf).map_err(|e| format!("{}: {e}", file.display()))?;
        if n == 0 { break; }
        h.update(&buf[..n]);
    }
    Ok(h.finalize().iter().map(|b| format!("{b:02x}")).collect())
}

/// What a pack holds: a package's artifacts, or what a build derived from a dependency set.
#[derive(Clone, Copy, PartialEq)]
enum Role<'a> {
    /// `groups/N`, of artifacts ([`group`]), `artifacts/NAME`, one too large for a group, `partial/NAME` and `deferred`, which names its deferred
    /// pack.
    Artifacts,
    /// A kernel image's files ([`PACKED_IMAGE_FILES`]), under no name, over the toolchain image that is given: unpacked, they are [`IMAGE_FILES`].
    Image(&'a Path),
    /// A dependency snapshot's files, under `snapshots/NAME/`.
    Snapshot,
}

/// The zstd-compressed tar archive of a pack of the role `role`, `archive` (named `what` in errors), unpacked into
/// `staging`: its files' paths. A pack holds regular files of its role's paths, each once, and artifacts in groups
/// ([`group`]), which decode here while the pack streams in.
fn extract(archive: impl Read, what: &str, staging: &Path, role: Role<'_>) -> Result<Vec<PathBuf>, String> {
    if role != Role::Artifacts { return extract_with(archive, what, staging, role, || true, |_| unreachable!("a group in a pack of artifacts alone")); }
    let store = staging.join("artifacts");
    std::fs::create_dir_all(&store).map_err(|e| format!("{}: {e}", store.display()))?;
    let (sent, received) = std::sync::mpsc::sync_channel::<Vec<u8>>(1);
    // The decoders' alone: when the last of them has ended, however it did, nothing more can be sent.
    let received = std::sync::Arc::new(std::sync::Mutex::new(received));
    let failed = std::sync::atomic::AtomicBool::new(false);
    leap_sys::process::scope(|scope| {
        let failed = &failed;
        let mut decoders = Vec::new();
        // It goes before the decoders, which end once it has and are waited for when they go, also in a panic, be it while they start.
        let sent = sent;
        for received in std::iter::repeat_n(received, DECODERS) { decoders.push(scope.spawn_join(move || -> Result<Vec<PathBuf>, String> {
            let mut files = Vec::new();
            let mut result = Ok(());
            loop {
                let next = received.lock().expect("the groups").recv();
                let Ok(group) = next else { return result.map(|()| files) };
                // After a failure, the groups still on their way are let go, so that the stream never waits for a decoder.
                if failed.load(std::sync::atomic::Ordering::Acquire) { continue; }
                result = ungroup(&group, staging, &mut files).map_err(|e| format!("{what}: {e}"));
                if result.is_err() { failed.store(true, std::sync::atomic::Ordering::Release); }
            }
        })); }
        let files = extract_with(archive, what, staging, role, || !failed.load(std::sync::atomic::Ordering::Acquire), |group| sent.send(group).is_ok());
        drop(sent);
        // A decoder's failure ended the stream: it is the cause.
        let mut decoded = Vec::new();
        for d in decoders { decoded.extend(d.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic))?); }
        let mut files = files?;
        files.extend(decoded);
        let mut seen = std::collections::HashSet::new();
        if let Some(twice) = files.iter().find(|rel| !seen.insert(rel.as_path())) { return Err(format!("{what}: {} twice", twice.display())); }
        Ok(files)
    })
}

/// The artifacts `files` (their hashes and bytes) as a pack's group: their number, their hashes, and their columns.
fn group(files: &[(Hash, &[u8])]) -> Vec<u8> {
    let mut out = u32::try_from(files.len()).expect("a group's artifacts").to_le_bytes().to_vec();
    for (hash, _) in files { out.extend_from_slice(hash); }
    out.extend_from_slice(&super::columns::encode(&files.iter().map(|&(_, bytes)| bytes).collect::<Vec<_>>()));
    out
}

/// The artifacts of the pack's group `group` ([`group`]) into `staging/artifacts`, their paths added to `files`.
fn ungroup(group: &[u8], staging: &Path, files: &mut Vec<PathBuf>) -> Result<(), String> {
    let short = || "a group that ends early".to_string();
    let (count, rest) = group.split_at_checked(4).ok_or_else(short)?;
    let count = u32::from_le_bytes(count.try_into().expect("4 bytes")) as usize;
    let (hashes, columns) = rest.split_at_checked(count.checked_mul(32).ok_or_else(short)?).ok_or_else(short)?;
    let mut hashes = hashes.chunks_exact(32);
    super::columns::decode(columns, GROUP, |bytes| {
        let hash: Hash = hashes.next().ok_or("a group of more artifacts than it names")?.try_into().expect("32 bytes");
        let rel = crate::artifact::path(Path::new("artifacts"), &hash);
        let to = staging.join(&rel);
        std::fs::File::create_new(&to).and_then(|mut file| file.write_all(bytes)).map_err(|e| format!("{}: {e}", to.display()))?;
        files.push(rel);
        Ok(())
    })?;
    if hashes.next().is_some() { return Err("a group of fewer artifacts than it names".into()); }
    Ok(())
}

/// [`extract`]'s files but those in groups, each group's bytes given to `decode`, which says whether it took them; as long as `goes_on`.
fn extract_with(archive: impl Read, what: &str, staging: &Path, role: Role<'_>, goes_on: impl Fn() -> bool, mut decode: impl FnMut(Vec<u8>) -> bool) -> Result<Vec<PathBuf>, String> {
    let mut decoder = zstd::stream::read::Decoder::new(archive).map_err(|e| format!("{what}: {e}"))?;
    decoder.window_log_max(WINDOW_LOG).map_err(|e| format!("{what}: {e}"))?;
    let mut tar = tar::Archive::new(decoder.take(if matches!(role, Role::Image(_)) { IMAGE } else { u64::MAX }));
    let mut files = Vec::new();
    let mut seen = std::collections::HashSet::new();
    for entry in tar.entries().map_err(|e| format!("{what}: {e}"))? {
        if !goes_on() { return Err(format!("{what}: a group that does not decode")); }
        let mut entry = entry.map_err(|e| format!("{what}: {e}"))?;
        let rel = entry.path().map_err(|e| format!("{what}: {e}"))?.into_owned();
        let depth = rel.components().count();
        let safe = rel.components().all(|c| matches!(c, std::path::Component::Normal(_)))
            && match (role, rel.components().next().map(|c| c.as_os_str())) {
                (Role::Artifacts, Some(d)) if d == "groups" || d == "artifacts" || d == "partial" => depth == 2,
                (Role::Artifacts, Some(d)) if d == "deferred" => depth == 1,
                (Role::Image(_), Some(d)) => depth == 1 && PACKED_IMAGE_FILES.iter().any(|f| d == *f),
                (Role::Snapshot, Some(d)) if d == "snapshots" => depth >= 3,
                _ => false,
            };
        if !safe || !entry.header().entry_type().is_file() {
            return Err(format!("{what}: unexpected entry {}", rel.display()));
        }
        if !seen.insert(rel.clone()) { return Err(format!("{what}: {} twice", rel.display())); }
        if role == Role::Artifacts && rel.starts_with("groups") {
            // The entry's size, which an extension before it can say instead of its header.
            let size = entry.size();
            if size > GROUP_COLUMNS { return Err(format!("{what}: a group of {size} bytes")); }
            let mut group = Vec::with_capacity(size as usize);
            entry.by_ref().take(GROUP_COLUMNS).read_to_end(&mut group).map_err(|e| format!("{what}: {e}"))?;
            if group.len() as u64 != size { return Err(format!("{what}: a group of {size} bytes has others")); }
            if !decode(group) { return Err(format!("{what}: a group that does not decode")); }
            continue;
        }
        let to = staging.join(&rel);
        std::fs::create_dir_all(to.parent().expect("an entry's directory")).map_err(|e| format!("{}: {e}", to.display()))?;
        if let Role::Image(base) = role && rel == Path::new(SLIM_IMAGE) {
            super::slim_image::rebuild_file(&mut entry, base, &staging.join(IMAGE_FILES[0])).map_err(|e| format!("{what}: {}: {e}", rel.display()))?;
            files.push(IMAGE_FILES[0].into());
            continue;
        }
        entry.unpack(&to).map_err(|e| format!("{}: {e}", to.display()))?;
        files.push(rel);
    }
    Ok(files)
}

/// The artifact `hash`, at `rel` under `root`, checked: whole against its hash, or, with the record `record` that came with it, its prefix `bytes`
/// against its hash and the record, its deferred part then in the deferred pack at `deferred_url`. What a record says of places on the server
/// is told here alone.
fn check_artifact(root: &Path, rel: PathBuf, hash: &Hash, bytes: &[u8], record: Option<super::partial::Record>, deferred_url: Option<&str>) -> Result<StagedArtifact, String> {
    let (root, hash) = (root.to_path_buf(), *hash);
    let Some(mut record) = record else {
        let a = crate::artifact::Artifact::open(&root.join("artifacts"), &hash)?;
        a.verify()?;
        return Ok(StagedArtifact { module: a.header.module.clone(), root, rel, hash, record: None });
    };
    super::partial::check_prefix(bytes, &hash, &record)?;
    if record.deferred.url != DEFERRED || record.kernel.is_some() { return Err("its record names places on the server itself".into()); }
    record.deferred.url = deferred_url.ok_or("a prefix without a deferred pack")?.to_owned();
    let module = crate::artifact::Artifact::head(bytes)?.module;
    Ok(StagedArtifact { root, rel, hash, module, record: Some(record) })
}

/// The artifacts of a pack of artifacts (named `what` in errors) whose files `files` are under `root`, checked: each
/// against its hash, a prefix against its hash and its record, which the pack holds beside it, its deferred part in the
/// deferred pack the pack names, on `server` ([`deferred_path`]). A pack names a deferred pack exactly when it holds a
/// record, and a record only of an artifact it holds. Each is checked while its bytes are fresh: the sets made from the
/// store take its artifacts as they are ([`super::deps::DependencySet::write`]).
fn stage_pack(files: Vec<PathBuf>, what: &str, root: &Path, server: &str) -> Result<Vec<StagedArtifact>, String> {
    let hash_of = |name: &Path, ext: &str| name.to_str().and_then(|n| n.strip_suffix(ext)).and_then(|h| crate::artifact::of_hex(h).ok());
    let held: std::collections::HashSet<Hash> = files.iter().filter_map(|rel| hash_of(rel.strip_prefix("artifacts").ok()?, ".oleap")).collect();
    let mut records = 0;
    for rel in &files {
        let Ok(name) = rel.strip_prefix("partial") else { continue };
        if !hash_of(name, ".json").is_some_and(|h| held.contains(&h)) {
            return Err(format!("{what}: a record of no artifact it holds: {}", rel.display()));
        }
        records += 1;
    }
    let deferred_url = match files.iter().any(|rel| rel == Path::new("deferred")) {
        true => {
            let named = std::fs::read_to_string(root.join("deferred")).map_err(|e| format!("{what}: {e}"))?;
            if !is_sha256(&named) { return Err(format!("{what}: a deferred pack not named by a SHA-256: {named}")); }
            Some(format!("{server}/{}", deferred_path(&named)))
        }
        false => None,
    };
    if deferred_url.is_some() != (records > 0) {
        return Err(format!("{what}: a deferred pack named {}", if records > 0 { "by no file of records' pack" } else { "with no record" }));
    }
    let checked = super::par::map(&files, |rel| {
        let Ok(name) = rel.strip_prefix("artifacts") else { return Ok(None) };
        let hash = hash_of(name, ".oleap").ok_or_else(|| format!("{what}: an artifact not named by its hash: {}", rel.display()))?;
        let record = super::partial::record(root, &hash).map_err(|e| format!("{what}: {e}"))?;
        let bytes = if record.is_some() { std::fs::read(root.join(rel)).map_err(|e| format!("{}: {e}", rel.display()))? } else { Vec::new() };
        check_artifact(root, rel.clone(), &hash, &bytes, record, deferred_url.as_deref()).map(Some).map_err(|e| format!("{what}: {}: {e}", rel.display()))
    });
    Ok(checked.into_iter().collect::<Result<Vec<_>, String>>()?.into_iter().flatten().collect())
}

/// The checked artifacts `artifacts` of a manifest's packs (named `what` in errors) into the user's cache `cache`, which
/// content-addresses them, unless it has them: each prefix with its record, which admits it, first.
fn move_artifacts(artifacts: &[StagedArtifact], what: &str, cache: &Path) -> Result<(), String> {
    let (partial, whole): (Vec<_>, Vec<_>) = artifacts.iter().partition(|a| a.record.is_some());
    super::par::try_paths(&partial, |a| {
        super::partial::step(false)?;
        super::partial::admit(cache, &a.hash, a.record.as_ref().expect("a prefix's record"), &a.root.join(&a.rel)).map_err(|e| format!("{what}: {e}"))
    })?;
    super::par::try_paths(&whole, |a| move_in(&a.root.join(&a.rel), &cache.join(&a.rel)))
}

/// The staged file `from` to its place `to` in the user's cache, unless it has it.
fn move_in(from: &Path, to: &Path) -> Result<(), String> {
    if to.exists() { return Ok(()); }
    std::fs::create_dir_all(to.parent().expect("a cache directory")).map_err(|e| format!("{}: {e}", to.display()))?;
    std::fs::rename(from, to).map_err(|e| format!("{}: {e}", to.display()))
}

/// The index entries `entries` of a staged manifest of the key `archive`, whose files are in `staged` and whose artifacts are in the user's cache
/// ([`move_artifacts`]), into its index `index`: as the entry of any build of the module, whose conditions every lookup checks, and, where it is
/// another than that as the archive's, or a build of another source has the place already, as the archive's too ([`super::user_cache::published_key`]).
fn admit_entries(entries: &[&StagedEntry], archive: &Hash, staged: &Path, index: &Path) -> Result<(), String> {
    super::par::try_paths(entries, |entry| {
        super::partial::step(false)?;
        let name = published_name(&entry.key, archive);
        let (from, shared) = (staged.join(&name), index.join(crate::artifact::hex(&entry.key)));
        if !entry.looks_outside && !shared.exists() { return move_in(&from, &shared); }
        let published = index.join(name);
        move_in(&from, &published)?;
        match std::fs::hard_link(&published, &shared) {
            Err(e) if e.kind() != std::io::ErrorKind::AlreadyExists => Err(format!("{}: {e}", shared.display())),
            _ => Ok(()),
        }
    })
}

/// What a build derived from the dependency set `set` (its key) that the user's cache `cache` has complete, for a pack
/// each: the kernel image's directory with its files ([`IMAGE_FILES`], under no name), and the dependency snapshot's
/// sealed files relative to `cache` with the visibility cache and parser import plan a build added to it. The startup caches stay:
/// the images' ones, keyed by the images' content, cost more to download than a first build takes to make them
/// (Mathlib's: 47 MB compressed against 0.4 s), and the others are keyed by this machine's files.
pub(crate) struct DerivedFiles {
    pub image: Option<(PathBuf, Vec<PathBuf>)>,
    pub snapshot: Option<Vec<PathBuf>>,
}

/// [`DerivedFiles`] of the set `set` in the user's cache `cache`.
pub(crate) fn derived_files(cache: &Path, set: &Hash) -> Result<DerivedFiles, String> {
    let snapshots = cache.join("snapshots");
    let image_name = super::cache::KernelImageKeys::dependencies().key(set);
    let image = super::cache::snapshot_complete(&snapshots.join(&image_name), &image_name).then(|| {
        let dir = snapshots.join(&image_name);
        let files = IMAGE_FILES.iter().map(PathBuf::from).filter(|f| dir.join(f).is_file()).collect();
        (dir, files)
    });
    // The snapshot's sealed files, and the visibility cache the first process loading it added
    // ([`crate::modules::VISIBILITY_CACHE`]), which its directory keys by the set and the binary: the other caches a
    // process adds to it are this machine's.
    let snapshot_name = super::cache::dependency_set(set);
    let rel = Path::new("snapshots").join(&snapshot_name);
    let visibility = cache.join(&rel).join(crate::modules::VISIBILITY_CACHE).is_file();
    let parsers: Vec<String> = match std::fs::read_dir(cache.join(&rel)) {
        Ok(entries) => entries.flatten().filter_map(|e| e.file_name().into_string().ok()).filter(|n| is_parser_cache(n)).collect(),
        Err(_) => Vec::new(),
    };
    let snapshot = super::cache::sealed_files(&cache.join(&rel), &snapshot_name).map_err(|e| format!("{}: {e}", rel.display()))?
        .map(|mut files| {
            if visibility { files.push(crate::modules::VISIBILITY_CACHE.into()); }
            files.extend(parsers);
            files.sort();
            files.into_iter().map(|f| rel.join(f)).collect()
        });
    Ok(DerivedFiles { image, snapshot })
}

/// Whether `name` is the parser cache a build adds to a dependency snapshot after its seal that travels with it: the
/// parser import plan (`parser-plan-KEY.bin`), under a key of its inputs' contents and the set, which a build over the
/// same set and binary computes alike on any machine, and which a build reading it checks whole before it interns its
/// names, making it again when it does not read. The base parsers (`parsers-base-KEY.bin`) stay: a build reads them
/// trusting them whole.
fn is_parser_cache(name: &str) -> bool {
    name.strip_prefix("parser-plan-").and_then(|rest| rest.strip_suffix(".bin"))
        .is_some_and(|key| key.len() == 64 && key.bytes().all(|b| b.is_ascii_hexdigit()))
}

/// The manifest `manifest` of `key`, as `OUT/FORMAT/manifests/KEY.json.zst`: refused when `OUT` has one, a manifest of
/// another workspace's build that its consumers rely on, also when two packers write it at once. Its path.
pub(crate) fn write_manifest(key: &Hash, manifest: &Manifest, out: &Path) -> Result<PathBuf, String> {
    let path = out.join(manifest_path(key));
    let dir = path.parent().expect("the manifests' directory");
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let staging = path.with_extension(format!("zst.{}.tmp", leap_sys::fs::unique_name()));
    let bytes = zstd::encode_all(&serde_json::to_vec(manifest).expect("a manifest")[..], 19).map_err(|e| format!("{}: {e}", staging.display()))?;
    std::fs::write(&staging, bytes).map_err(|e| format!("{}: {e}", staging.display()))?;
    if !put(&staging, &path)? { return Err(format!("{}: packed already", path.display())); }
    Ok(path)
}

/// The manifest of `key` as the user's cache `cache` keeps it (`downloads/VERSION/KEY.manifest`), once a get has admitted what it named, for the
/// modules that a workspace comes to need later.
fn kept_manifest(cache: &Path, key: &Hash) -> PathBuf { download_marker(cache, key).with_extension("manifest") }

/// The manifest of `key` from the user's cache `cache` ([`kept_manifest`]), or from the server directory `server`, by way of `staging`, with its
/// file there: none when that has none. It never changes under its key.
fn manifest_of(server: &str, key: &Hash, cache: &Path, staging: &Path, watch: &Watch) -> Result<Option<(Manifest, Option<PathBuf>)>, String> {
    let bounded = |manifest: Manifest| if manifest.derived.len() <= DERIVED { Ok(manifest) } else { Err(format!("more than {DERIVED} dependency sets")) };
    if let Ok(file) = std::fs::File::open(kept_manifest(cache, key)) && let Ok(manifest) = read_manifest(file).and_then(bounded) { return Ok(Some((manifest, None))); }
    let url = format!("{server}/{}", manifest_path(key));
    let compressed = staging.join(format!("manifest-{}.json.zst", leap_sys::fs::unique_name()));
    if !fetch(&url, &compressed, watch)? { return Ok(None); }
    let manifest = std::fs::File::open(&compressed).map_err(|e| e.to_string()).and_then(read_manifest).and_then(bounded).map_err(|e| format!("{url}: {e}"))?;
    Ok(Some((manifest, Some(compressed))))
}

/// The manifest that `file`, from the server, holds compressed.
fn read_manifest<M: serde::de::DeserializeOwned>(file: std::fs::File) -> Result<M, String> {
    let mut decoder = zstd::stream::read::Decoder::new(file).map_err(|e| e.to_string())?;
    decoder.window_log_max(WINDOW_LOG).map_err(|e| e.to_string())?;
    serde_json::from_reader(std::io::BufReader::new(decoder.take(MANIFEST))).map_err(|e| e.to_string())
}

/// The pack of the cache files `files` (paths relative to the user's cache `cache`): zstd at level 19 with a window of
/// 2^`WINDOW_LOG`, compressed on `threads` threads, its files in the order `files` gives them and their tar headers
/// without owner or time, so that the same files make the same bytes. It goes to `OUT/FORMAT/packs/ID.tar.zst`, ID its
/// SHA-256, with its artifacts' deferred parts beside it in a deferred pack named by its own SHA-256, which the pack's
/// `deferred` file names; `OUT` keeps either when it has it. The artifacts go in as `form` says.
pub(crate) fn write_pack(cache: &Path, files: &[PathBuf], out: &Path, threads: u32, form: Form) -> Result<Packed, String> {
    let dir = out.join(pack_path("x")).parent().expect("the packs' directory").to_path_buf();
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let staging = dir.join(format!(".pack-{}.tmp", leap_sys::fs::unique_name()));
    let file = std::fs::File::create(&staging).map_err(|e| format!("{}: {e}", staging.display()))?;
    let mut encoder = zstd::stream::write::Encoder::new(file, 19).map_err(|e| format!("{}: {e}", staging.display()))?;
    encoder.long_distance_matching(true).and_then(|_| encoder.window_log(WINDOW_LOG)).and_then(|_| encoder.multithread(threads))
        .map_err(|e| format!("{}: {e}", staging.display()))?;
    // Each artifact's cut. One that has nothing past it goes whole; the others' suffixes go to the deferred pack in
    // frames of FRAME artifacts in the pack's order, compressed in parallel and written in order.
    let artifacts: Vec<(&PathBuf, Hash)> = files.iter().filter_map(|rel| {
        let name = rel.strip_prefix("artifacts").ok()?.to_str()?.strip_suffix(".oleap")?;
        Some((rel, crate::artifact::of_hex(name).ok()?))
    }).collect();
    let cuts = super::par::map(&artifacts, |(rel, hash)| {
        // A partial artifact of the packer's cache, which a `get` put there, completes first: a pack holds artifacts
        // whole, cut here.
        let path = super::partial::whole(&cache.join(rel), hash).map_err(|e| format!("{}: {e}", rel.display()))?;
        let a = crate::artifact::Artifact::map(&path, hash).map_err(|e| format!("{}: {e}", rel.display()))?;
        let cut = super::partial::cut(&a).map_err(|e| format!("{}: {e}", rel.display()))?;
        let len = a.file.metadata().map_err(|e| format!("{}: {e}", rel.display()))?.len() as usize;
        if cut == len { return Ok(None); }
        // The cold extensions the module data names, which a reader of the prefix maps the cold entries for alone.
        #[derive(serde::Deserialize)]
        struct Cold { #[serde(default)] cold_entries_exts: Option<Vec<String>> }
        if !a.has_section(crate::artifact::Section::Module) { return Ok(Some((cut, None))); }
        let module = a.section(crate::artifact::Section::Module).map_err(|e| format!("{}: {e}", rel.display()))?;
        let cold: Cold = crate::json::from_slice_deep(module).map_err(|e| format!("{}: its module data: {e}", rel.display()))?;
        Ok(Some((cut, cold.cold_entries_exts)))
    }).into_iter().collect::<Result<Vec<Option<(usize, Option<Vec<String>>)>>, String>>()?;
    let split: Vec<(&PathBuf, Hash, usize, Option<Vec<String>>)> = artifacts.iter().zip(cuts)
        .filter_map(|(&(rel, hash), cut)| { let (cut, cold) = cut?; Some((rel, hash, cut, cold)) }).collect();
    let frames: Vec<&[(&PathBuf, Hash, usize, Option<Vec<String>>)]> = split.chunks(FRAME).collect();
    let compressed = super::par::map(&frames, |frame| -> Result<(Vec<u8>, Vec<super::partial::Record>), String> {
        let mut bytes = Vec::new();
        let mut records = Vec::with_capacity(frame.len());
        for (rel, _, cut, cold) in frame.iter() {
            let cut = *cut;
            let whole = std::fs::read(cache.join(rel)).map_err(|e| format!("{}: {e}", rel.display()))?;
            let (prefix, suffix) = whole.split_at(cut);
            records.push(super::partial::Record {
                cut: cut as u64,
                prefix: blake3::hash(prefix).to_hex().to_string(),
                suffix: blake3::hash(suffix).to_hex().to_string(),
                deferred: super::partial::Deferred { url: DEFERRED.to_string(), frame_at: 0, frame: 0, offset: bytes.len() as u64, len: suffix.len() as u64 },
                cold_exts: cold.clone(),
                kernel: None,
            });
            bytes.extend_from_slice(suffix);
        }
        let mut encoder = zstd::stream::write::Encoder::new(Vec::new(), 19).map_err(|e| e.to_string())?;
        encoder.long_distance_matching(true).and_then(|_| encoder.window_log(WINDOW_LOG)).map_err(|e| e.to_string())?;
        encoder.write_all(&bytes).map_err(|e| e.to_string())?;
        Ok((encoder.finish().map_err(|e| e.to_string())?, records))
    });
    let deferred_staging = staging.with_extension("deferred.tmp");
    let fail = |e: std::io::Error| format!("{}: {e}", deferred_staging.display());
    let mut pack_file = std::io::BufWriter::new(std::fs::File::create(&deferred_staging).map_err(fail)?);
    let mut records = std::collections::HashMap::with_capacity(split.len());
    let mut at = 0u64;
    for (frame, result) in frames.iter().zip(compressed) {
        let (bytes, frame_records) = result?;
        pack_file.write_all(&bytes).map_err(fail)?;
        for (&(_, hash, _, _), mut record) in frame.iter().zip(frame_records) {
            (record.deferred.frame_at, record.deferred.frame) = (at, bytes.len() as u64);
            records.insert(hash, record);
        }
        at += bytes.len() as u64;
    }
    pack_file.into_inner().map_err(|e| fail(e.into_error()))?.sync_all().map_err(fail)?;
    let mut tar = tar::Builder::new(encoder);
    tar.mode(tar::HeaderMode::Deterministic);
    let entry = |tar: &mut tar::Builder<_>, rel: &Path, bytes: &[u8]| -> Result<(), String> {
        let mut header = tar::Header::new_gnu();
        header.set_size(bytes.len() as u64);
        header.set_mode(0o644);
        header.set_mtime(0);
        header.set_entry_type(tar::EntryType::Regular);
        tar.append_data(&mut header, rel, bytes).map_err(|e| format!("{}: {e}", rel.display()))
    };
    // The artifacts, each up to its cut, in groups of about GROUP bytes in the pack's order, encoded in parallel, a few
    // at a time, and written in order.
    let mut groups: Vec<Vec<(&Path, Hash, usize)>> = Vec::new();
    let mut large: Vec<(&Path, usize)> = Vec::new();
    let mut size = 0;
    for &(rel, hash) in &artifacts {
        let len = match records.get(&hash) {
            Some(record) => record.cut as usize,
            None => std::fs::metadata(cache.join(rel)).map_err(|e| format!("{}: {e}", rel.display()))?.len() as usize,
        };
        if form == Form::Files || len > GROUP {
            large.push((rel, len));
            continue;
        }
        if groups.is_empty() || size + len > GROUP {
            groups.push(Vec::new());
            size = 0;
        }
        size += len;
        groups.last_mut().expect("a group").push((rel, hash, len));
    }
    let mut n = 0;
    for some in groups.chunks(super::par::threads()) {
        let encoded = super::par::map(some, |files| -> Result<Vec<u8>, String> {
            let bytes = files.iter().map(|&(rel, _, _)| std::fs::read(cache.join(rel)).map_err(|e| format!("{}: {e}", rel.display())))
                .collect::<Result<Vec<_>, String>>()?;
            Ok(group(&files.iter().zip(&bytes).map(|(&(_, hash, len), bytes)| (hash, &bytes[..len])).collect::<Vec<_>>()))
        });
        for (files, bytes) in some.iter().zip(encoded) {
            let bytes = bytes?;
            // Columns need not be smaller than their files: a group that a reader would refuse goes as its files.
            if bytes.len() as u64 > GROUP_COLUMNS {
                large.extend(files.iter().map(|&(rel, _, len)| (rel, len)));
                continue;
            }
            entry(&mut tar, &Path::new("groups").join(n.to_string()), &bytes)?;
            n += 1;
        }
    }
    for (rel, len) in large {
        let bytes = std::fs::read(cache.join(rel)).map_err(|e| format!("{}: {e}", rel.display()))?;
        entry(&mut tar, rel, &bytes[..len])?;
    }
    for rel in files.iter().filter(|rel| !rel.starts_with("artifacts")) {
        // A file that is no artifact streams in under a header of a regular file of its size alone, as the others do.
        let file = std::fs::File::open(cache.join(rel)).map_err(|e| format!("{}: {e}", rel.display()))?;
        let mut header = tar::Header::new_gnu();
        header.set_size(file.metadata().map_err(|e| format!("{}: {e}", rel.display()))?.len());
        header.set_mode(0o644);
        header.set_mtime(0);
        header.set_entry_type(tar::EntryType::Regular);
        tar.append_data(&mut header, rel, file).map_err(|e| format!("{}: {e}", rel.display()))?;
    }
    for &(_, hash, _, _) in &split {
        let path = Path::new("partial").join(format!("{}.json", crate::artifact::hex(&hash)));
        entry(&mut tar, &path, &serde_json::to_vec(&records[&hash]).expect("a record"))?;
    }
    // The deferred pack, by its SHA-256, which the pack's own then covers.
    let deferred_id = (!split.is_empty()).then(|| sha256(&deferred_staging)).transpose()?;
    if let Some(deferred_id) = &deferred_id { entry(&mut tar, Path::new("deferred"), deferred_id.as_bytes())?; }
    let encoder = tar.into_inner().map_err(|e| format!("{}: {e}", staging.display()))?;
    let mut file = encoder.finish().map_err(|e| format!("{}: {e}", staging.display()))?;
    file.flush().map_err(|e| format!("{}: {e}", staging.display()))?;
    drop(file);
    let id = sha256(&staging)?;
    let pack = out.join(pack_path(&id));
    // Each goes in unless `OUT` has it, the same bytes: the deferred pack first, which the pack names.
    match &deferred_id {
        Some(deferred_id) => { put(&deferred_staging, &out.join(deferred_path(deferred_id)))?; }
        None => { let _ = std::fs::remove_file(&deferred_staging); }
    }
    put(&staging, &pack)?;
    Ok(Packed { id, path: pack, deferred: deferred_id, records })
}

/// A pack that was written: its ID and path, its deferred pack's ID and the records of the artifacts whose rest that one has.
pub(crate) struct Packed {
    pub id: String,
    pub path: PathBuf,
    pub deferred: Option<String>,
    pub records: std::collections::HashMap<Hash, super::partial::Record>,
}

/// The file of the single artifacts `artifacts`, those of the pack `packed` of the user's cache `cache` in the order it has them, in
/// `OUT/FORMAT/packs/ID.singles`: what the manifest says of it, and its path.
pub(crate) fn write_singles(cache: &Path, packed: &Packed, artifacts: &[Hash], out: &Path) -> Result<(super::singles::Singles, PathBuf), String> {
    let dir = out.join(singles_path("x")).parent().expect("the packs' directory").to_path_buf();
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let staging = dir.join(format!(".singles-{}.tmp", leap_sys::fs::unique_name()));
    let mut singles = super::singles::write(&cache.join("artifacts"), artifacts, &packed.records, packed.deferred.clone(), &staging)?;
    singles.id = sha256(&staging)?;
    singles.packs = std::fs::metadata(&packed.path).map_err(|e| format!("{}: {e}", packed.path.display()))?.len();
    let path = out.join(singles_path(&singles.id));
    put(&staging, &path)?;
    Ok((singles, path))
}

/// The file `staged` in place at `path` unless a file is there, which stays: whether it went in. A link, so that two
/// writers of one path never both succeed, nor does either replace the other's.
fn put(staged: &Path, path: &Path) -> Result<bool, String> {
    let linked = std::fs::hard_link(staged, path);
    let _ = std::fs::remove_file(staged);
    match linked {
        Ok(()) => Ok(true),
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => Ok(false),
        Err(e) => Err(format!("{}: {e}", path.display())),
    }
}

/// A staging directory ([`tempdir`]). Its process has it locked, which tells [`remove_abandoned_downloads`] that it is in
/// use. It goes when this is dropped, or as the process exits, and while it is locked: another process can take its path
/// from then on.
struct Staging {
    dir: PathBuf,
    _lock: std::fs::File,
}

impl std::ops::Deref for Staging {
    type Target = Path;
    fn deref(&self) -> &Path { &self.dir }
}

impl Drop for Staging {
    fn drop(&mut self) {
        if leap_sys::process::forget_dir_at_exit(&self.dir) { let _ = std::fs::remove_dir_all(&self.dir); }
    }
}

/// What the staging directories of downloads are named for (`.downloading-PID-NUMBER`). A `.download-PID-N` is of leap 0.16 or before,
/// which locks none and removes those of PIDs that it doesn't find.
const DOWNLOAD: &str = "downloading";

/// Remove the staging directories in `cache` that downloads left behind (killed by a signal, which skips the cleanup), so
/// that they do not accumulate.
fn remove_abandoned_downloads(cache: &Path) {
    let Ok(entries) = std::fs::read_dir(cache) else { return };
    for entry in entries.flatten() {
        let name = entry.file_name();
        let numbers = name.to_str().and_then(|n| n.strip_prefix('.')?.strip_prefix(DOWNLOAD)?.strip_prefix('-')?.split_once('-'));
        if !numbers.is_some_and(|(pid, n)| pid.parse::<u64>().is_ok() && n.parse::<u64>().is_ok()) { continue; }
        if let Ok(Some(_lock)) = super::cache::left_over(&entry.path()) { let _ = std::fs::remove_dir_all(entry.path()); }
    }
}

/// A new directory in `dir` of this process, apart from all others: a `get` stages each package's manifest and packs.
fn tempdir(dir: &Path, what: &str) -> Result<Staging, String> {
    let failed = |path: &Path, e: std::io::Error| format!("{}: {e}", path.display());
    std::fs::create_dir_all(dir).map_err(|e| failed(dir, e))?;
    loop {
        let t = dir.join(format!(".{what}-{}", leap_sys::fs::unique_name()));
        std::fs::create_dir(&t).map_err(|e| failed(&t, e))?;
        let locked = std::fs::File::open(&t).and_then(|lock| {
            super::cache::lock(&lock, libc::LOCK_EX)?;
            Ok(super::cache::same_inode(&lock, &t)?.then_some(lock))
        });
        match locked {
            Ok(Some(lock)) => {
                leap_sys::process::remove_dir_at_exit(t.clone());
                return Ok(Staging { dir: t, _lock: lock });
            }
            // Removed before it was locked.
            Ok(None) => {}
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(failed(&t, e)),
        }
    }
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;

    /// [`baseline_key`] of `a_baseline_key_is_of_its_inputs`'s inputs.
    const BASELINE_KEY_VECTOR: &str = "675836fe22c37b19d45bad1e8d5700941a7b4c5c3eaeb93127a446fe98694ec3";

    /// The keys `staged` has entries under, each as one of the module whose artifact its entry names: a workspace's that
    /// takes the whole manifest.
    fn all_keys(staged: &Staged) -> std::collections::HashMap<Hash, String> {
        let module = |hash: &Hash| staged.artifacts.iter().find(|a| a.hash == *hash).expect("an entry of an artifact of the manifest's").module.clone();
        staged.entries.iter().map(|entry| (entry.key, module(&entry.artifact))).collect()
    }

    /// A download from `server` admitted with every module its artifacts are of and every index key it stages.
    fn get_from(server: &str, key: &Hash, cache: &Path, derived: bool, downloading: impl FnOnce()) -> Result<Got, String> {
        let none = DependencyGraph(Vec::new());
        get_with(server, key, cache, derived.then_some(&none), |_| Err("no set here".into()), downloading)
    }

    /// [`get_from`] for a workspace of the dependency modules `graph`, whose admission of what the build derived takes
    /// the set `reconstruct` makes, in a cache that never needs to make its toolchain image.
    fn get_with(server: &str, key: &Hash, cache: &Path, graph: Option<&DependencyGraph>,
        reconstruct: impl FnOnce(&DerivedRefs) -> Result<VerifiedSet, String>, downloading: impl FnOnce()) -> Result<Got, String>
    {
        get_making(server, key, cache, graph, reconstruct, || Err("a toolchain image made".into()), downloading)
    }

    /// The toolchain image of [`fixture_set`]'s toolchain, which `make` makes.
    fn toolchain_made_by(make: impl FnOnce() -> Result<(), String> + Send + 'static) -> ToolchainImage {
        ToolchainImage { artifacts: fixture_set().toolchain_artifacts, make: Box::new(make) }
    }

    /// What is asked for a workspace of the dependency modules `graph` in which no package is above the one it is asked of.
    fn asked(graph: &DependencyGraph, make: impl FnOnce() -> Result<(), String> + Send + 'static) -> DerivedAsk<'static> {
        DerivedAsk { graph: graph.clone(), toolchain: toolchain_made_by(make), taken: &|has| has }
    }

    /// [`get_with`], making the toolchain image with `make_toolchain_image` when an image to install needs it.
    fn get_making(server: &str, key: &Hash, cache: &Path, graph: Option<&DependencyGraph>,
        reconstruct: impl FnOnce(&DerivedRefs) -> Result<VerifiedSet, String>, make_toolchain_image: impl FnOnce() -> Result<(), String> + Send + 'static,
        downloading: impl FnOnce()) -> Result<Got, String>
    {
        match download_from(server, key, cache, Needed::All, graph.map(|graph| asked(graph, make_toolchain_image)), &Watch::default(), downloading)? {
            Fetched::Staged(mut staged) => {
                staged.admit_artifacts(cache, |_| true)?;
                let keys = all_keys(&staged);
                let got = staged.admit(cache, &keys)?;
                if let Some(derived) = staged.admit_derived(cache, reconstruct, &mut || {}) { derived?; }
                Ok(got)
            }
            Fetched::Had => Ok(Got::Had),
            Fetched::Missing => Ok(Got::Missing),
            Fetched::Failed(e) => Err(e),
        }
    }

    /// The artifacts of the files `files` a pack (named `what`) unpacked into `staging`, checked, into the cache `cache`.
    fn admit_artifacts(files: &[PathBuf], what: &str, staging: &Path, cache: &Path) -> Result<(), String> {
        move_artifacts(&stage_pack(files.to_vec(), what, staging, "")?, what, cache)
    }

    /// The index entry of an artifact `hash`, as a build writes it.
    fn entry(hash: &Hash) -> serde_json::Value {
        serde_json::json!({"artifact": crate::artifact::hex(hash), "reads": [], "messages": ""})
    }

    /// A pack of `files` of `from` taken whole, as `write_pack` would were they not artifacts it cuts, each artifact in a
    /// group of its own, in `out` under its SHA-256: for inputs `write_pack` refuses. Its ID.
    fn pack_of(from: &Path, files: &[PathBuf], out: &Path) -> String {
        let staging = out.join("pack.tmp");
        std::fs::create_dir_all(out).unwrap();
        let mut tar = tar::Builder::new(zstd::stream::write::Encoder::new(std::fs::File::create(&staging).unwrap(), 3).unwrap());
        for (i, rel) in files.iter().enumerate() {
            let hash = rel.strip_prefix("artifacts").ok().and_then(|name| crate::artifact::of_hex(name.to_str()?.strip_suffix(".oleap")?).ok());
            let Some(hash) = hash else {
                tar.append_path_with_name(from.join(rel), rel).unwrap();
                continue;
            };
            let bytes = group(&[(hash, &std::fs::read(from.join(rel)).unwrap())]);
            let mut header = tar::Header::new_gnu();
            header.set_size(bytes.len() as u64);
            header.set_mode(0o644);
            tar.append_data(&mut header, Path::new("groups").join(i.to_string()), &bytes[..]).unwrap();
        }
        tar.into_inner().unwrap().finish().unwrap();
        let id = sha256(&staging).unwrap();
        let pack = out.join(pack_path(&id));
        std::fs::create_dir_all(pack.parent().unwrap()).unwrap();
        std::fs::rename(&staging, &pack).unwrap();
        id
    }

    /// What the gets, completions and builds of [`whatever_the_order_the_cache_keeps_what_it_has`] are of.
    #[derive(Clone)]
    struct Orders {
        /// The modules' artifacts, in the store under `from`.
        from: PathBuf,
        hashes: [Hash; 5],
        server: String,
        cache: PathBuf,
    }

    /// The modules by name, each with what its artifact holds and its key: S differs between the revisions, which share the others.
    const MODULES: [(&str, u8, Hash); 5] = [("P", 4, [1; 32]), ("Q", 5, [2; 32]), ("R", 6, [3; 32]), ("S", 7, [4; 32]), ("S", 8, [5; 32])];
    /// The package's revisions, each its manifest's key and its modules.
    const REVISIONS: [(Hash, [usize; 4]); 2] = [([7; 32], [0, 1, 2, 3]), ([8; 32], [0, 1, 2, 4])];
    /// The workspaces, each the revision it pins and the modules it imports.
    const WORKSPACES: [(usize, &[usize]); 5] = [(0, &[0]), (0, &[1, 3]), (1, &[1]), (1, &[0, 4]), (0, &[0, 1, 2, 3])];

    /// What a workspace does.
    #[derive(Clone, Copy, Debug)]
    enum Do { Get(usize), Complete(usize), Build(usize) }

    impl Orders {
        fn artifact(&self, i: usize) -> PathBuf { crate::artifact::path(&self.cache.join("artifacts"), &self.hashes[i]) }
        fn entry(&self, i: usize) -> PathBuf { self.cache.join("index").join(crate::artifact::hex(&MODULES[i].2)) }
        fn original(&self, i: usize) -> Vec<u8> { std::fs::read(crate::artifact::path(&self.from.join("artifacts"), &self.hashes[i])).unwrap() }
        fn is_whole(&self, i: usize) -> bool { std::fs::read(self.artifact(i)).is_ok_and(|file| file == self.original(i)) }

        fn run(&self, action: Do) -> Result<(), String> {
            let cache = &self.cache;
            let (Do::Get(w) | Do::Complete(w) | Do::Build(w)) = action;
            let (revision, of) = WORKSPACES[w];
            let key = &REVISIONS[revision].0;
            match action {
                Do::Get(_) => {
                    // A package comes whole, whatever the workspace imports of it.
                    if let Fetched::Staged(mut staged) = download_from(&self.server, key, cache, Needed::All, None, &Watch::default(), || {}).unwrap() {
                        staged.admit_artifacts(cache, |_| true)?;
                        staged.admit(cache, &REVISIONS[revision].1.iter().map(|&i| (MODULES[i].2, MODULES[i].0.to_string())).collect())?;
                    }
                }
                Do::Complete(_) => {
                    let mut hashes = admitted(cache, key).unwrap();
                    hashes.extend(of.iter().filter(|&&i| self.entry(i).exists()).map(|&i| self.hashes[i]));
                    super::super::partial::complete_all(cache, &hashes).map_err(|e| e.cause)?;
                }
                // From source, what the cache lacks: a build stores an artifact without a lock, then its entry.
                Do::Build(_) => for &i in of.iter().filter(|&&i| !self.entry(i).exists()) {
                    super::super::partial::tests::artifact_of(MODULES[i].0, &cache.join("artifacts"), b"records", &[MODULES[i].1; 5000]);
                    std::fs::create_dir_all(cache.join("index")).unwrap();
                    std::fs::write(self.entry(i), entry(&self.hashes[i]).to_string()).unwrap();
                },
            }
            Ok(())
        }

        /// What the index has is in the store, whole or as the prefix its record names, and what was `whole` is, and in the index.
        fn check(&self, whole: &std::sync::Mutex<std::collections::BTreeSet<usize>>, done: &[String]) {
            let mut whole = whole.lock().unwrap();
            for i in 0..MODULES.len() {
                let (is_whole, indexed) = (self.is_whole(i), self.entry(i).exists());
                let prefix = || super::super::partial::record(&self.cache, &self.hashes[i]).unwrap()
                    .is_some_and(|r| std::fs::read(self.artifact(i)).is_ok_and(|file| file == self.original(i)[..r.cut as usize]));
                assert!(!indexed || is_whole || prefix(), "{}: module {i} is in the index and not in the store after {done:?}", self.cache.display());
                if indexed && is_whole { whole.insert(i); }
                assert!(!whole.contains(&i) || is_whole && indexed, "{}: module {i} was whole and is not after {done:?}", self.cache.display());
            }
        }

        fn one(&self, seed: u64) {
            let mut state = seed;
            let mut below = move |n: usize| {
                state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                (state >> 33) as usize % n
            };
            let mut action = || {
                let w = below(WORKSPACES.len());
                ([Do::Get(w), Do::Get(w), Do::Complete(w), Do::Build(w)][below(4)], below(12), below(2) == 0)
            };
            let (whole, mut done) = (std::sync::Arc::new(std::sync::Mutex::new(std::collections::BTreeSet::new())), Vec::new());
            for _ in 0..12 {
                // Stopped at a step, or with another in between there: under an artifact's lock, a build, which takes none.
                let ((first, mut at, stop), (second, ..)) = (action(), action());
                done.push(format!("{first:?} {} step {at}", if stop { "stopped at".into() } else { format!("with {second:?} at") }));
                let (world, whole_there, done_there, mut passed) = (self.clone(), whole.clone(), done.clone(), false);
                let result = super::super::partial::tests::at_steps(move |locked| {
                    if passed || at > 0 {
                        at = at.saturating_sub(1);
                        return Ok(());
                    }
                    passed = true;
                    if stop { return Err("stopped".into()); }
                    world.run(match second { Do::Get(w) | Do::Complete(w) if locked => Do::Build(w), second => second }).unwrap();
                    world.check(&whole_there, &done_there);
                    Ok(())
                }, || self.run(first));
                // A completion of a package that a get brought completes all of it, whatever else wrote its marker.
                if let (Do::Complete(w), Ok(()), true) = (first, &result, stop) {
                    let (key, of) = REVISIONS[WORKSPACES[w].0];
                    let of_package = download_marker(&self.cache, &key).exists();
                    assert!(!of_package || of.iter().all(|&i| self.is_whole(i)), "{}: a prefix is left after {done:?}", self.cache.display());
                }
                assert!(result.is_ok() || stop && result.as_ref().is_err_and(|e| e.ends_with("stopped")), "{}: {result:?} after {done:?}", self.cache.display());
                self.check(&whole, &done);
            }
            // Nothing stands in the way of a workspace: what it wants comes, and whole.
            for (w, (_, of)) in WORKSPACES.iter().enumerate() {
                self.run(Do::Get(w)).unwrap();
                assert!(of.iter().all(|&i| self.entry(i).exists()), "{}: workspace {w} lacks a module after {done:?}", self.cache.display());
                self.run(Do::Complete(w)).unwrap();
                assert!(of.iter().all(|&i| self.is_whole(i)), "{}: workspace {w} has a prefix after {done:?}", self.cache.display());
            }
            self.check(&whole, &done);
        }
    }

    /// The rule of the user's cache under gets, completions and builds of several workspaces, of two revisions of a package, in any
    /// order, each stopped at any of its steps or with another in between: what the index has is in the store, whole or as the
    /// prefix its record names; what was whole once stays whole, and in the index; and a module that a workspace wants comes with
    /// its next get. After a completion that ran to its end, the store has no prefix of the package it is of.
    #[test]
    fn whatever_the_order_the_cache_keeps_what_it_has() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-orders-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let (from, out) = (root.join("from"), root.join("out"));
        let hashes = MODULES.map(|(name, part, _)| super::super::partial::tests::artifact_of(name, &from.join("artifacts"), b"records", &[part; 5000]));
        for (key, of) in REVISIONS {
            let files = of.map(|i| crate::artifact::path(Path::new("artifacts"), &hashes[i]));
            let Packed { id, .. } = write_pack(&from, &files, &out, 1, Form::Columns).unwrap();
            let index = of.iter().map(|&i| (crate::artifact::hex(&MODULES[i].2), entry(&hashes[i]))).collect();
            write_manifest(&key, &Manifest { packs: vec![id], index, ..Default::default() }, &out).unwrap();
        }
        let server = serve(out);
        std::thread::scope(|s| for first in 1..=8u64 {
            let (root, from, server) = (&root, &from, &server);
            s.spawn(move || for seed in (first..=64).step_by(8) {
                Orders { from: from.clone(), hashes, server: server.clone(), cache: root.join(format!("cache-{seed}")) }.one(seed);
            });
        });
        let _ = std::fs::remove_dir_all(&root);
    }

    /// Of two gets that end in either order, a module that fitted one is not left out for the other's sake, and each one's own stay.
    #[test]
    fn a_module_that_fitted_once_is_not_left_out() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-sticky-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).unwrap();
        let leaving = |modules: &[&str]| Taken { left_out: modules.iter().map(|m| (m.to_string(), "00".to_string())).collect(), ..Taken::default() };
        let gets = [leaving(&["P", "R"]), leaving(&["Q", "R"])];
        for (k, order) in [[0, 1], [1, 0]].into_iter().enumerate() {
            let marker = root.join(format!("marker-{k}"));
            leaving(&["P", "Q", "R"]).add_to(|_| false, &root, &marker).unwrap();
            // The first has Q's entry in the index before it comes to the marker, the second P's.
            let mut index = Vec::new();
            for get in order {
                index.push(["Q", "P"][get]);
                gets[get].add_to(|module| index.contains(&module), &root, &marker).unwrap();
            }
            assert_eq!(Taken::read(&marker).unwrap().unwrap().left_out.into_keys().collect::<Vec<_>>(), ["R"]);
        }
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// A module that fits nobody's workspace yet is asked for once: its artifact stays, a later get stages its entry again without a server, and it
    /// enters once the workspace computes its key. Another module that is needed is still downloaded.
    #[test]
    fn what_does_not_fit_is_kept_for_a_workspace_that_it_fits() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-fits-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let (from, out, cache) = (root.join("from"), root.join("out"), root.join("cache"));
        let hash = super::super::partial::tests::artifact(&from.join("artifacts"), b"records");
        let (own, key) = ([1u8; 32], [7; 32]);
        let Packed { id, .. } = write_pack(&from, &[crate::artifact::path(Path::new("artifacts"), &hash)], &out, 2, Form::Columns).unwrap();
        write_manifest(&key, &Manifest { packs: vec![id], index: [(crate::artifact::hex(&own), entry(&hash))].into_iter().collect(), ..Default::default() }, &out).unwrap();
        let get = |server: &str, keys: &[([u8; 32], &str)]| match download_from(server, &key, &cache, Needed::Some(["P".to_string()].into()), None, &Watch::default(), || {}).unwrap() {
            Fetched::Staged(mut staged) => {
                staged.admit_artifacts(&cache, |m| m == "P").unwrap();
                let got = staged.admit(&cache, &keys.iter().map(|(key, module)| (*key, module.to_string())).collect()).unwrap();
                Some((got, staged.left_out().map(str::to_owned).collect::<Vec<_>>()))
            }
            Fetched::Had => None,
            _ => panic!("neither staged nor had"),
        };
        let index = cache.join("index").join(crate::artifact::hex(&own));
        let marker = download_marker(&cache, &key);
        let server = serve(out);
        let first = || {
            let (got, left_out) = get(&server, &[]).unwrap();
            assert!(matches!(got, Got::Unpacked { modules: 0, .. }) && left_out == ["P"] && !index.exists());
        };
        first();
        // What the marker says of an artifact is checked: one of another module, one that is not there or no hash is downloaded again.
        let other = super::super::partial::tests::artifact_of("Q", &cache.join("artifacts"), b"records", b"q");
        for artifact in [crate::artifact::hex(&other), crate::artifact::hex(&[9; 32]), "x".into()] {
            let mut taken = Taken::read(&marker).unwrap().unwrap();
            taken.left_out.insert("P".into(), artifact);
            std::fs::write(&marker, serde_json::to_string(&taken).unwrap()).unwrap();
            first();
            assert_eq!(Taken::read(&marker).unwrap().unwrap().left_out["P"], crate::artifact::hex(&hash));
        }
        // A kept manifest without the entry is refused, and asked for again.
        let kept = kept_manifest(&cache, &key);
        write_manifest(&key, &Manifest::default(), &root.join("empty")).unwrap();
        std::fs::copy(root.join("empty").join(manifest_path(&key)), &kept).unwrap();
        assert!(download_from(&server, &key, &cache, Needed::Some(["P".to_string()].into()), None, &Watch::default(), || {}).is_err());
        assert!(!kept.exists());
        assert!(matches!(get(&server, &[]), Some((Got::Had, left_out)) if left_out == ["P"]));
        let nowhere = "http://127.0.0.1:1";
        let (got, left_out) = get(nowhere, &[([2; 32], "P")]).unwrap();
        assert!(matches!(got, Got::Had) && left_out == ["P"] && !index.exists());
        let (got, left_out) = get(nowhere, &[(own, "P")]).unwrap();
        assert!(matches!(got, Got::Had) && left_out.is_empty());
        assert!(index.exists());
assert!(get(nowhere, &[]).is_none(), "had");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// An entry of a module that looked for a file by a relative path has a place of its archive's own, which neither another archive's nor a build made
    /// here takes, whatever comes first. Any other entry has the module's alone, unless a build made here is in it.
    #[test]
    fn an_archive_has_entries_of_its_own() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-own-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let (from, out) = (root.join("from"), root.join("out"));
        let [hash, other] = [&b"records"[..], b"other"].map(|records| super::super::partial::tests::artifact(&from.join("artifacts"), records));
        let (looking, plain) = ([1u8; 32], [2u8; 32]);
        let archives = [([7; 32], hash, "a"), ([8; 32], other, "b")];
        for (key, hash, text) in &archives {
            let Packed { id, .. } = write_pack(&from, &[crate::artifact::path(Path::new("artifacts"), hash)], &out, 2, Form::Columns).unwrap();
            let of = |reads: serde_json::Value| { let mut entry = entry(hash); (entry["reads"], entry["messages"]) = (reads, (*text).into()); entry };
            let index = [(looking, of(serde_json::json!([{"kind": "cwd", "path": "docs/a.bib", "hash": null}]))), (plain, of(serde_json::json!([])))];
            write_manifest(key, &Manifest { packs: vec![id], index: index.into_iter().map(|(key, entry)| (crate::artifact::hex(&key), entry)).collect(), ..Default::default() }, &out).unwrap();
        }
        let server = serve(out);
        let messages = |cache: &Path, name: String| std::fs::read(cache.join("index").join(name)).ok().map(|text| serde_json::from_slice::<serde_json::Value>(&text).unwrap()["messages"].as_str().unwrap().to_owned());
        for (k, (order, built)) in [([0, 1], false), ([1, 0], false), ([0, 1], true)].into_iter().enumerate() {
            let cache = root.join(format!("cache-{k}"));
            if built {
                std::fs::create_dir_all(cache.join("index")).unwrap();
                for key in [looking, plain] { std::fs::write(cache.join("index").join(crate::artifact::hex(&key)), serde_json::json!({"artifact": "", "messages": "here", "reads": []}).to_string()).unwrap(); }
            }
            for i in order {
                let (key, ..) = &archives[i];
                let Fetched::Staged(mut staged) = download_from(&server, key, &cache, Needed::All, None, &Watch::default(), || {}).unwrap() else { panic!("not staged") };
                staged.admit_artifacts(&cache, |_| true).unwrap();
                staged.admit(&cache, &[(looking, "P".to_string()), (plain, "P".to_string())].into()).unwrap();
            }
            for (key, _, text) in &archives { assert_eq!(messages(&cache, published_name(&looking, key)).as_deref(), Some(*text)); }
            let first = archives[order[0]].2;
            for key in [looking, plain] { assert_eq!(messages(&cache, crate::artifact::hex(&key)).as_deref(), Some(if built { "here" } else { first })); }
            for (i, (key, _, text)) in archives.iter().enumerate() {
                assert_eq!(messages(&cache, published_name(&plain, key)).as_deref(), (built || i != order[0]).then_some(*text));
            }
        }
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// A manifest's packs' artifacts enter only when they are of its package's modules, and its index entries only under
    /// the keys its caller computed for them, each of the artifact of its key's module: an artifact of another module refuses
    /// the manifest, nothing of it entering; an entry under another key stays out alone; one under the key of a module whose artifact it does not name
    /// refuses the manifest, its entries, derived files and marker kept out, its artifacts, which the store content-addresses, in. An entry not named by its key, or not of an entry's form, refuses it at download.
    #[test]
    fn a_manifest_enters_under_its_keys_alone() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-keys-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let from = root.join("from");
        let hash = super::super::partial::tests::artifact(&from.join("artifacts"), b"records");
        let artifact = crate::artifact::path(Path::new("artifacts"), &hash);
        let (own, other) = ([1u8; 32], [2u8; 32]);
        let key = [7; 32];
        let out = root.join("out");
        let Packed { id, .. } = write_pack(&from, std::slice::from_ref(&artifact), &out, 2, Form::Columns).unwrap();
        let claiming = {
            let mut entry = entry(&hash);
            (entry["stand_in"], entry["facts"]) = (true.into(), "00".into());
            entry
        };
        let index = [own, other].iter().map(|k| (crate::artifact::hex(k), claiming.clone())).collect();
        write_manifest(&key, &Manifest { packs: vec![id.clone()], index, ..Default::default() }, &out).unwrap();
        // A manifest once written stays: another under its key is refused.
        assert!(write_manifest(&key, &Manifest::default(), &out).is_err());
        let server = serve(out.clone());
        let admitted = |cache: &Path, module: &str, keys: &[([u8; 32], &str)]| match download_from(&server, &key, cache, Needed::All, Some(asked(&other_graph(), || Err("a toolchain image made".into()))), &Watch::default(), || {}).unwrap() {
            Fetched::Staged(mut staged) => {
                assert_eq!(staged.modules().collect::<Vec<_>>(), ["P"]);
                staged.admit_artifacts(cache, |m| m == module)?;
                staged.admit(cache, &keys.iter().map(|(key, module)| (*key, module.to_string())).collect())
            }
            _ => panic!("not staged"),
        };
        let foreign = root.join("foreign");
        assert!(admitted(&foreign, "Q", &[(own, "P"), (other, "P")]).is_err());
        assert!(!foreign.join(&artifact).exists());
        assert!(!crate::artifact::partial_record(&foreign, &hash).exists());
        assert!(!foreign.join("index").join(crate::artifact::hex(&own)).exists());
        let refused = root.join("another-module");
        assert!(admitted(&refused, "P", &[(own, "P"), (other, "Q")]).is_err());
        assert!(!refused.join("index").exists());
        assert!(!download_marker(&refused, &key).exists());
        assert!(refused.join(&artifact).exists());
        let some = root.join("another-key");
        assert!(matches!(admitted(&some, "P", &[(own, "P")]), Ok(Got::Unpacked { modules: 1, .. })));
        assert_eq!(std::fs::read_dir(some.join("index")).unwrap().map(|f| f.unwrap().file_name()).collect::<Vec<_>>(), [std::ffi::OsString::from(crate::artifact::hex(&own))]);
        assert!(Taken::read(&download_marker(&some, &key)).unwrap().unwrap().left_out.is_empty(), "another entry of the module fits");
        let taken = root.join("taken");
        assert!(matches!(admitted(&taken, "P", &[(own, "P"), (other, "P")]), Ok(Got::Unpacked { .. })));
        let kept: serde_json::Value = serde_json::from_slice(&std::fs::read(taken.join("index").join(crate::artifact::hex(&other))).unwrap()).unwrap();
        assert_eq!(kept, entry(&hash), "what a package says of its artifacts is not taken");
        let lettered = crate::artifact::hex(&[0xab; 32]);
        for (name, value) in [(lettered.to_uppercase(), entry(&hash)), ("k".to_string(), entry(&hash)), ("../../x".to_string(), entry(&hash)), (lettered, serde_json::json!({"artifact": "a"}))] {
            let out = root.join("out-bad");
            let _ = std::fs::remove_dir_all(&out);
            write_manifest(&[8; 32], &Manifest { packs: vec![id.clone()], index: [(name.clone(), value)].into_iter().collect(), ..Default::default() }, &out).unwrap();
            std::fs::create_dir_all(out.join(pack_path(&id)).parent().unwrap()).unwrap();
            std::fs::copy(root.join("out").join(pack_path(&id)), out.join(pack_path(&id))).unwrap();
            let into = root.join("into");
            assert!(download_from(&serve(out), &[8; 32], &into, Needed::All, Some(asked(&other_graph(), || Err("a toolchain image made".into()))), &Watch::default(), || {}).is_err(), "{name}");
            assert!(!into.join("index").join(&name).exists(), "{name}");
        }
        let _ = std::fs::remove_dir_all(&root);
    }

    /// A pack unpacks into another cache as the files it was packed from; the same files make the same pack, whatever
    /// the threads that compress it. A pack holds no index entries, and an artifact not named by its hash, or whose bytes
    /// are not its hash's, enters no store.
    #[test]
    fn pack_then_unpack() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let (from, to, out) = (root.join("from"), root.join("to"), root.join("out"));
        let hash = super::super::partial::tests::artifact(&from.join("artifacts"), b"records");
        let artifact = crate::artifact::path(Path::new("artifacts"), &hash);
        let files = [artifact.clone()];
        let Packed { id, path: pack, .. } = write_pack(&from, &files, &out, 2, Form::Columns).unwrap();
        assert_eq!(id, sha256(&pack).unwrap());
        for threads in [1, 4] {
            assert_eq!(write_pack(&from, &files, &root.join(format!("out-{threads}")), threads, Form::Columns).unwrap().id, id, "{threads} threads");
        }
        assert_eq!(write_pack(&from, &files, &out, 2, Form::Columns).unwrap().id, id, "packed again");
        // What the entries of a pack are named for, and that its groups are of a size that a reader takes.
        let kinds = |pack: &Path| -> std::collections::BTreeSet<String> {
            let mut tar = tar::Archive::new(zstd::stream::read::Decoder::new(std::fs::File::open(pack).unwrap()).unwrap());
            tar.entries().unwrap().map(|entry| {
                let entry = entry.unwrap();
                let kind = entry.path().unwrap().components().next().unwrap().as_os_str().to_str().unwrap().to_owned();
                assert!(kind != "groups" || entry.header().size().unwrap() <= GROUP_COLUMNS);
                kind
            }).collect()
        };
        assert_eq!(kinds(&pack).into_iter().collect::<Vec<_>>(), ["deferred", "groups", "partial"]);
        let staging = tempdir(&to, "test").unwrap();
        let unpack = |pack: &Path, staging: &Path, cache: &Path| -> Result<usize, String> {
            let what = pack.display().to_string();
            let files = extract(std::fs::File::open(pack).unwrap(), &what, staging, Role::Artifacts)?;
            admit_artifacts(&files, &what, staging, cache)?;
            Ok(files.len())
        };
        // The artifact's prefix, its record and the name of the deferred pack, which is beside the pack.
        assert_eq!(unpack(&pack, &staging, &to).unwrap(), 3);
        let deferred = std::fs::read_to_string(staging.join("deferred")).unwrap();
        assert_eq!(deferred, sha256(&out.join(deferred_path(&deferred))).unwrap());
        let record = super::super::partial::record(&to, &hash).unwrap().unwrap();
        assert_eq!(record.cold_exts, Some(vec!["Lean.declRangeExt".to_string()]), "the cold extensions the module data names");
        let whole = std::fs::read(from.join(&artifact)).unwrap();
        assert_eq!(std::fs::read(to.join(&artifact)).unwrap(), &whole[..record.cut as usize]);
        // A pack of files, which a baseline is, brings the same.
        let Packed { path: as_files, .. } = write_pack(&from, &files, &root.join("out-files"), 2, Form::Files).unwrap();
        assert_eq!(kinds(&as_files).into_iter().collect::<Vec<_>>(), ["artifacts", "deferred", "partial"]);
        let other = root.join("to-files");
        assert_eq!(unpack(&as_files, &tempdir(&other, "test").unwrap(), &other).unwrap(), 3);
        assert_eq!(std::fs::read(other.join(&artifact)).unwrap(), std::fs::read(to.join(&artifact)).unwrap());
        std::fs::create_dir_all(from.join("index")).unwrap();
        std::fs::write(from.join("index/k"), "{}").unwrap();
        for (name, bytes) in [("a.oleap", std::fs::read(from.join(&artifact)).unwrap()), (artifact.file_name().unwrap().to_str().unwrap(), b"other".to_vec()), ("k", b"{}".to_vec())] {
            let bad = root.join("bad");
            let _ = std::fs::remove_dir_all(&bad);
            let rel = if name == "k" { PathBuf::from("index/k") } else { PathBuf::from("artifacts").join(name) };
            std::fs::create_dir_all(bad.join(rel.parent().unwrap())).unwrap();
            std::fs::write(bad.join(&rel), bytes).unwrap();
            let out = root.join("out-bad").join(name);
            let id = pack_of(&bad, std::slice::from_ref(&rel), &out);
            let into = root.join("into");
            let staging = tempdir(&into, "test").unwrap();
            assert!(unpack(&out.join(pack_path(&id)), &staging, &into).is_err(), "{name}");
            assert!(!into.join(&rel).exists(), "{name}");
        }
        let _ = std::fs::remove_dir_all(&root);
    }

    /// A producer cache with what a build derived from a two-module set (one toolchain module, `Init`, then `B`): its
    /// kernel image and its snapshot, sealed under their names, neither of which loads, and a startup cache, which stays.
    /// The set as a consumer makes it.
    fn derived_fixture(from: &Path) -> VerifiedSet {
        let set = fixture_set();
        let key = set.key;
        let image = from.join("snapshots").join(super::super::cache::KernelImageKeys::dependencies().key(&key));
        std::fs::create_dir_all(&image).unwrap();
        std::fs::write(image.join("kernel.image"), super::super::slim_image::fixture_image(&[(8, b"toolchainrestof B".repeat(8))])).unwrap();
        seed_toolchain_image(from, &set);
        std::fs::write(image.join(super::super::driver::KERNEL_SECTIONS_FILE),
            super::super::driver::encode_kernel_sections_pairs(&[(0, [0x11; 32]), (1, [0x22; 32])])).unwrap();
        super::super::cache::seal(&image, image.file_name().unwrap().to_str().unwrap()).unwrap();
        let snapshot = from.join("snapshots").join(super::super::cache::dependency_set(&key));
        std::fs::create_dir_all(&snapshot).unwrap();
        std::fs::write(snapshot.join("data.bin"), b"a snapshot").unwrap();
        super::super::cache::seal(&snapshot, snapshot.file_name().unwrap().to_str().unwrap()).unwrap();
        std::fs::create_dir_all(from.join("startup/abc")).unwrap();
        std::fs::write(from.join("startup/abc/olean-entries.bin"), b"entries").unwrap();
        set
    }

    /// The toolchain image of [`derived_fixture`]'s set in the user's cache `cache`, over which its image is slim.
    fn seed_toolchain_image(cache: &Path, set: &VerifiedSet) {
        let root = cache.join("snapshots");
        let name = super::super::cache::KernelImageKeys::dependencies().key(&set.toolchain_artifacts);
        let staged = cache.join("toolchain-image").join(&name);
        std::fs::create_dir_all(&staged).unwrap();
        std::fs::create_dir_all(&root).unwrap();
        std::fs::write(staged.join("kernel.image"), super::super::slim_image::fixture_image(&[(8, b"toolchain".repeat(8))])).unwrap();
        super::super::cache::seal(&staged, &name).unwrap();
        assert!(super::super::cache::install(&root, &staged).unwrap());
    }

    /// The image pack's files of the image directory `dir` of a producer cache `from` ([`derived_files`]), in `to`: the
    /// image in its slim form over the toolchain image of `set`.
    fn slim_files(from: &Path, dir: &Path, files: &[PathBuf], set: &VerifiedSet, to: &Path) -> Vec<PathBuf> {
        std::fs::create_dir_all(to).unwrap();
        let (base, _lease) = toolchain_image(&from.join("snapshots"), &set.toolchain_artifacts).expect("the toolchain image");
        files.iter().map(|f| {
            if f == Path::new("kernel.image") {
                super::super::slim_image::write_file(&dir.join(f), &base, &to.join(SLIM_IMAGE)).unwrap();
                PathBuf::from(SLIM_IMAGE)
            } else {
                std::fs::copy(dir.join(f), to.join(f)).unwrap();
                f.clone()
            }
        }).collect()
    }

    /// The set of [`derived_fixture`], as a consumer makes it.
    fn fixture_set() -> VerifiedSet {
        let module = |name: &str, artifact: u8, kernel: u8| SetModule {
            name: name.into(), artifact: [artifact; 32], path: PathBuf::from("/nonexistent"), constants: (0, 0), kernel: [kernel; 32], imports: vec![],
        };
        let modules = vec![module("Init", 1, 0x11), module("B", 2, 0x22)];
        let key = super::super::deps::DependencySet::key_of(modules.iter().map(|m| &m.artifact));
        VerifiedSet { key, toolchain: 1, toolchain_artifacts: super::super::deps::DependencySet::key_of(&[[1u8; 32]]), modules, authority: vec![[2; 32]] }
    }

    /// The set of [`fixture_set`]'s modules but another key.
    fn other_set() -> VerifiedSet {
        VerifiedSet { key: [9; 32], ..fixture_set() }
    }

    /// A workspace of the fixture's set, `B` alone, and one of no dependency module.
    fn set_graph() -> DependencyGraph { DependencyGraph(vec![("B".into(), vec![])]) }
    fn other_graph() -> DependencyGraph { DependencyGraph(vec![("A".into(), vec![])]) }

    /// The parser cache a snapshot ships is the import plan under a full key, and nothing else.
    #[test]
    fn parser_caches_are_named_by_their_keys() {
        let key = "a".repeat(64);
        assert!(is_parser_cache(&format!("parser-plan-{key}.bin")));
        for name in [format!("parser-plan-{}.bin", &key[1..]), format!("parser-plan-{key}.bin.tmp"), format!("parsers-base-{key}.bin"),
                     "parser-plan-.bin".to_string(), format!("parser-plan-{}.bin", "g".repeat(64)), "nodes.bin".to_string()] {
            assert!(!is_parser_cache(&name), "{name}");
        }
    }

    /// A baseline key of fixed inputs: release/cache-key.py `--baseline` computes the same (deferred-tier.sh checks it).
    #[test]
    fn a_baseline_key_is_of_its_inputs() {
        let modules = [BaselineModule { name: "B".into(), settings: "[]".into(), native: String::new() },
            BaselineModule { name: "A".into(), settings: "{}".into(), native: "n".into() }];
        let pins = [("dep".to_string(), "2".repeat(40)), ("base".to_string(), "1".repeat(40))];
        let key = baseline_key("build", &[7; 32], &pins, "dep", &"2".repeat(40), &modules);
        assert_eq!(crate::artifact::hex(&key), BASELINE_KEY_VECTOR);
        let reordered = [modules[1].clone(), modules[0].clone()];
        assert_eq!(baseline_key("build", &[7; 32], &[pins[1].clone(), pins[0].clone()], "dep", &"2".repeat(40), &reordered), key);
        assert_ne!(baseline_key("build", &[7; 32], &pins, "dep", &"2".repeat(40), &modules[..1]), key);
        assert_ne!(baseline_key("build", &[7; 32], &pins[..1], "dep", &"2".repeat(40), &modules), key);
    }

    /// The closure of roots: the modules they import, transitively, and themselves, and no other.
    #[test]
    fn a_graph_is_the_closure_of_its_roots_alone() {
        let graph = DependencyGraph(vec![("A".into(), vec![]), ("B".into(), vec!["A".into()]), ("C".into(), vec!["B".into()])]);
        assert!(graph.takes_set_of(&["C".into()]));
        assert!(graph.takes_set_of(&["B".into(), "C".into()]));
        assert!(!graph.takes_set_of(&["B".into()]));
        assert!(!graph.takes_set_of(&["D".into()]));
        assert!(!graph.takes_set_of(&[]));
        assert!(DependencyGraph(Vec::new()).takes_set_of(&["C".into()]));
    }

    /// What a build derived from a set travels in packs of their own, the startup caches staying, and enters a consumer's
    /// cache only for the set it makes itself when that is the set the manifest names, and only when it loads: an image
    /// without its file, an empty one, one whose sections are not the set's or one that does not load, and a snapshot that
    /// does not load, each install nothing and leave the marker unwritten. A workspace of other modules than the set's
    /// does not download the snapshot.
    #[test]
    fn derived_files_install_for_their_set_alone() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-derived-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let (from, out) = (root.join("from"), root.join("out"));
        let set = derived_fixture(&from);
        let derived = derived_files(&from, &set.key).unwrap();
        let (dir, files) = derived.image.expect("the image");
        assert_eq!(files, [PathBuf::from("kernel.image"), PathBuf::from(super::super::driver::KERNEL_SECTIONS_FILE)]);
        let slim = root.join("slim");
        let files = slim_files(&from, &dir, &files, &set, &slim);
        let dir = slim;
        let snapshot_files = derived.snapshot.expect("the snapshot");
        assert!(snapshot_files.iter().all(|f| f.starts_with("snapshots")), "{snapshot_files:?}");
        let snapshot = write_pack(&from, &snapshot_files, &out, 2, Form::Columns).unwrap().id;
        let image_name = super::super::cache::KernelImageKeys::dependencies().key(&set.key);
        let snapshot_name = super::super::cache::dependency_set(&set.key);
        let installed = |cache: &Path, name: &str| super::super::cache::snapshot_complete(&cache.join("snapshots").join(name), name);
        // A manifest of key `n` whose image pack holds `files` of `dir`.
        let publish = |n: u8, dir: &Path, files: &[PathBuf]| {
            let image = write_pack(dir, files, &out, 2, Form::Columns).unwrap().id;
            let refs = DerivedRefs { set: crate::artifact::hex(&set.key), roots: vec!["B".into()], image: Some(image), image_bytes: 0, modules: vec!["B".into()], snapshot: Some(snapshot.clone()) };
            write_manifest(&[n; 32], &Manifest { packs: vec![], index: Default::default(), derived: vec![refs], singles: None, ..Default::default() }, &out).unwrap();
            [n; 32]
        };
        let key = publish(7, &dir, &files);
        let server = serve(out.clone());
        let made = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
        // A get into the cache `cache` with its toolchain image, of a workspace of `graph` that makes `set`, refused.
        let refused = |cache: &str, key: &Hash, graph: &DependencyGraph, set: VerifiedSet| -> String {
            let cache = root.join(cache);
            seed_toolchain_image(&cache, &fixture_set());
            let e = get_with(&server, key, &cache, Some(graph), |_| Ok(set), || {}).map(|_| ()).unwrap_err();
            assert!(!installed(&cache, &image_name) && !installed(&cache, &snapshot_name), "{e}");
            assert!(derived_missing(key, &cache, graph), "{e}");
            e
        };
        // Another set than the named one.
        let e = refused("other", &key, &set_graph(), other_set());
        assert!(e.contains("not the one"), "{e}");
        // The named set, whose image and snapshot do not load.
        let e = refused("to", &key, &set_graph(), fixture_set());
        assert!(e.contains("kernel.image") && e.contains("the snapshot: not the files a build writes"), "{e}");
        // A workspace of other modules: the image alone.
        let e = refused("fewer", &key, &other_graph(), fixture_set());
        assert!(e.contains("kernel.image") && !e.contains("the snapshot"), "{e}");
        // A cache without this binary's toolchain image, over which the image is slim: it makes it for the image alone,
        // and a failure to make it refuses the image, while the package and the snapshot's own admission stand.
        let bare = root.join("bare");
        let makes = |made_it: Result<(), String>| { let made = made.clone(); move || { made.fetch_add(1, std::sync::atomic::Ordering::Relaxed); made_it } };
        let times_made = || made.load(std::sync::atomic::Ordering::Relaxed);
        let e = get_making(&server, &key, &bare, Some(&set_graph()), |_| Ok(fixture_set()), makes(Err("no toolchain here".into())), || {}).map(|_| ()).unwrap_err();
        assert!(e.contains("the kernel image: no toolchain here") && e.contains("the snapshot: not the files a build writes"), "{e}");
        assert_eq!(times_made(), 1);
        assert!(had(&key, &bare) && derived_missing(&key, &bare, &set_graph()), "{e}");
        let unmade = root.join("unmade");
        let e = get_making(&server, &key, &unmade, Some(&other_graph()), |_| Ok(fixture_set()), makes(Ok(())), || {})
            .map(|_| ()).unwrap_err();
        assert!(e.contains("toolchain image is not here"), "{e}");
        assert_eq!(times_made(), 2);
        // An image whose sections replay a module's other section.
        let mut wrong = fixture_set();
        wrong.modules[1].kernel = [0x33; 32];
        let e = refused("wrong", &key, &set_graph(), wrong);
        assert!(e.contains("its sections are not the set's"), "{e}");
        // An image of its section order alone, and one whose slim image is damaged.
        let sections = publish(8, &dir, &files[1..]);
        let e = refused("sections", &sections, &set_graph(), fixture_set());
        assert!(e.contains("kernel.image: No such file"), "{e}");
        let damaged = root.join("damaged");
        std::fs::create_dir_all(&damaged).unwrap();
        let mut bytes = std::fs::read(dir.join(SLIM_IMAGE)).unwrap();
        *bytes.last_mut().unwrap() ^= 1;
        std::fs::write(damaged.join(SLIM_IMAGE), bytes).unwrap();
        std::fs::copy(dir.join(&files[1]), damaged.join(&files[1])).unwrap();
        let damaged = publish(9, &damaged, &files);
        let e = refused("damaged", &damaged, &set_graph(), fixture_set());
        assert!(e.contains("not the image it was made of"), "{e}");
        assert!(!root.join("to/startup").exists());
        let _ = std::fs::remove_dir_all(&root);
    }

    /// Without a connection an error says so, in curl's words; an answer that is no good, or a connection that broke off, is another error.
    #[test]
    fn an_error_says_whether_there_was_a_connection() {
        for (error, why) in [
            ("http://h/x: curl: (7) Failed to connect to h port 80 after 0 ms: Could not connect to server (exit status: 7)", Some("curl: (7) Failed to connect to h port 80 after 0 ms: Could not connect to server")),
            ("http://h/x: curl: (6) Could not resolve host: h (HTTP 000)", Some("curl: (6) Could not resolve host: h")),
            ("http://h/x: curl exit status: 28", Some("curl exit status: 28")),
            ("http://h/x: curl: (22) The requested URL returned error: 404 (exit status: 22)", None),
            ("http://h/x: curl: (56) Recv failure: Connection reset by peer", None),
            ("http://h/x: curl exit status: 70", None),
            ("http://h/x: SHA-256 7, not the pack's", None),
        ] { assert_eq!(super::unreachable(error).as_deref(), why, "{error}"); }
    }

    /// A manifest of two packs of cut artifacts, each with its own deferred pack: both download, and `get --full`'s
    /// completion completes the artifacts of each from its own deferred pack. A pack is refused whole when it holds a
    /// record without naming a deferred pack, a file twice, or a file of another role, and a manifest when it names an
    /// artifact in two packs.
    #[test]
    fn packs_hold_their_own_role_and_deferred_parts() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-packs-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let (from, out) = (root.join("from"), root.join("out"));
        // Two artifacts whose deferred parts differ, so that their packs name two deferred packs.
        let hashes = [(b"records one".as_slice(), 4u8), (b"records two", 5)].map(|(r, c)| super::super::partial::tests::artifact_with(&from.join("artifacts"), r, &[c; 5000]));
        let rels = hashes.map(|h| crate::artifact::path(Path::new("artifacts"), &h));
        let ids: Vec<String> = rels.iter().map(|rel| write_pack(&from, std::slice::from_ref(rel), &out, 2, Form::Columns).unwrap().id).collect();
        let index = hashes.iter().enumerate().map(|(i, h)| (crate::artifact::hex(&[i as u8 + 1; 32]), entry(h))).collect();
        let key = [7; 32];
        write_manifest(&key, &Manifest { packs: ids.clone(), index, ..Default::default() }, &out).unwrap();
        let server = serve(out.clone());
        let full = root.join("full");
        assert!(matches!(get_from(&server, &key, &full, false, || {}), Ok(Got::Unpacked { modules: 2, .. })));
        let urls: std::collections::HashSet<String> = hashes.iter().map(|h| super::super::partial::record(&full, h).unwrap().unwrap().deferred.url).collect();
        assert_eq!(urls.len(), 2, "each pack's own deferred pack");
        assert_eq!(super::super::partial::complete_all(&full, &hashes).unwrap(), 2);
        for (h, rel) in hashes.iter().zip(&rels) { assert_eq!(std::fs::read(full.join(rel)).unwrap(), std::fs::read(from.join(rel)).unwrap(), "{}", crate::artifact::hex(h)); }
        // The files of the first pack, to pack again wrongly.
        let unpacked = root.join("unpacked");
        let files = extract(std::fs::File::open(out.join(pack_path(&ids[0]))).unwrap(), "pack", &unpacked, Role::Artifacts).unwrap();
        std::fs::create_dir_all(unpacked.join("snapshots/s")).unwrap();
        std::fs::write(unpacked.join("snapshots/s/data.bin"), b"x").unwrap();
        let without_deferred: Vec<PathBuf> = files.iter().filter(|f| *f != Path::new("deferred")).cloned().collect();
        let twice: Vec<PathBuf> = files.iter().chain(files.first()).cloned().collect();
        let mixed: Vec<PathBuf> = files.iter().cloned().chain([PathBuf::from("snapshots/s/data.bin")]).collect();
        for (name, files) in [("without its deferred pack", without_deferred), ("a file twice", twice), ("a derived file", mixed)] {
            let bad = root.join("bad").join(name.replace(' ', "-"));
            let id = pack_of(&unpacked, &files, &bad);
            std::fs::create_dir_all(bad.join(deferred_path("x")).parent().unwrap()).unwrap();
            for d in std::fs::read_dir(out.join(pack_path(&ids[0])).parent().unwrap()).unwrap().flatten() {
                if d.file_name().to_string_lossy().ends_with(".deferred") { std::fs::copy(d.path(), bad.join(pack_path("x")).with_file_name(d.file_name())).unwrap(); }
            }
            write_manifest(&key, &Manifest { packs: vec![id], index: Default::default(), ..Default::default() }, &bad).unwrap();
            assert!(get_from(&serve(bad), &key, &root.join("into"), false, || {}).is_err(), "{name}");
        }
        let twice = root.join("twice");
        std::fs::create_dir_all(twice.join(pack_path("x")).parent().unwrap()).unwrap();
        for d in std::fs::read_dir(out.join(pack_path(&ids[0])).parent().unwrap()).unwrap().flatten() { std::fs::copy(d.path(), twice.join(pack_path("x")).with_file_name(d.file_name())).unwrap(); }
        write_manifest(&key, &Manifest { packs: vec![ids[0].clone(), ids[0].clone()], index: Default::default(), ..Default::default() }, &twice).unwrap();
        let e = get_from(&serve(twice), &key, &root.join("into-twice"), false, || {}).map(|_| ()).unwrap_err();
        assert!(e.contains("in two packs"), "{e}");
        let _ = std::fs::remove_dir_all(&root);
    }

    /// A pack whose groups say more than they hold, or hold more than a reader takes, is refused; so is one that holds another file than it
    /// names, by the file's hash.
    #[test]
    fn a_pack_of_bad_groups_is_refused() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-groups-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).unwrap();
        let hash = super::super::partial::tests::artifact_with(&root.join("artifacts"), b"records", &[4; 5000]);
        let artifact = std::fs::read(crate::artifact::path(&root.join("artifacts"), &hash)).unwrap();
        let good = group(&[(hash, &artifact)]);
        let mut left = 0;
        let mut taken = |entries: Vec<(&str, u64, Box<dyn Read>)>| -> Result<(), String> {
            let mut tar = tar::Builder::new(zstd::stream::write::Encoder::new(Vec::new(), 1).unwrap());
            for (name, size, bytes) in entries {
                let mut header = tar::Header::new_gnu();
                header.set_size(size);
                header.set_mode(0o644);
                tar.append_data(&mut header, name, bytes.take(size)).unwrap();
            }
            let pack = tar.into_inner().unwrap().finish().unwrap();
            left += 1;
            let staging = root.join(left.to_string());
            stage_pack(extract(&pack[..], "pack", &staging, Role::Artifacts)?, "pack", &staging, "").map(|_| ())
        };
        let of = |bytes: &[u8]| -> (u64, Box<dyn Read>) { (bytes.len() as u64, Box::new(std::io::Cursor::new(bytes.to_vec()))) };
        let one = |bytes: &[u8]| { let (size, bytes) = of(bytes); vec![("groups/0", size, bytes)] };
        assert_eq!(taken(one(&good)), Ok(()));
        // By itself, as a pack has one too large for a group.
        let (size, bytes) = of(&artifact);
        let name = format!("artifacts/{}.oleap", crate::artifact::hex(&hash));
        assert_eq!(taken(vec![(&name, size, bytes)]), Ok(()));
        let e = taken(vec![("groups/0", GROUP_COLUMNS + 1, Box::new(std::io::repeat(0)))]).unwrap_err();
        assert!(e.contains("a group of"), "{e}");
        assert!(taken(one(&good[..good.len() - 1])).is_err());
        // More artifacts than it has names of, and another file under the name.
        for (at, x) in [(0, 2), (0, 255), (4, good[4] ^ 1), (good.len() - 1, good[good.len() - 1] ^ 1)] {
            let mut bad = good.clone();
            bad[at] = x;
            assert!(taken(one(&bad)).is_err(), "byte {at}");
        }
        let twice = [("groups/0", of(&good)), ("groups/1", of(&good))].into_iter().map(|(name, (size, bytes))| (name, size, bytes)).collect();
        assert!(taken(twice).is_err());
        // One whose header says that it is empty, and an extension before it that it is larger than any.
        let mut tar = tar::Builder::new(zstd::stream::write::Encoder::new(Vec::new(), 1).unwrap());
        let size = GROUP_COLUMNS + 1;
        tar.append_pax_extensions([("size", size.to_string().as_bytes())]).unwrap();
        let mut header = tar::Header::new_ustar();
        header.set_path("groups/0").unwrap();
        header.set_size(0);
        header.set_mode(0o644);
        header.set_cksum();
        tar.append(&header, std::io::repeat(0).take(size)).unwrap();
        let pack = tar.into_inner().unwrap().finish().unwrap();
        let e = extract(&pack[..], "pack", &root.join("extended"), Role::Artifacts).unwrap_err();
        assert!(e.contains(&format!("a group of {size} bytes")), "{e}");
        // Nothing more is unpacked once a group has failed.
        let mut tar = tar::Builder::new(zstd::stream::write::Encoder::new(Vec::new(), 1).unwrap());
        let mut header = tar::Header::new_gnu();
        header.set_size(1);
        header.set_mode(0o644);
        tar.append_data(&mut header, &name, &b"a"[..]).unwrap();
        let pack = tar.into_inner().unwrap().finish().unwrap();
        let staging = root.join("stopped");
        assert!(extract_with(&pack[..], "pack", &staging, Role::Artifacts, || false, |_| true).is_err() && !staging.exists());
        assert_eq!(extract_with(&pack[..], "pack", &staging, Role::Artifacts, || true, |_| true).unwrap().len(), 1);
        let _ = std::fs::remove_dir_all(&root);
    }

    /// What the build derived is had apart: a manifest taken without it, as a package a top package depends on, is asked
    /// for it as the top package's. A workspace of other modules than the set's takes no snapshot, and once the manifest's
    /// derived files are in the cache as far as it takes them, its next get asks the server nothing; a workspace of the
    /// set's then asks for the snapshot. A part of them the cache lets go is asked for again.
    #[test]
    fn the_derived_pack_is_had_apart() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-derived-apart-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let (from, out) = (root.join("from"), root.join("out"));
        let hash = super::super::partial::tests::artifact(&from.join("artifacts"), b"records");
        let artifact = crate::artifact::path(Path::new("artifacts"), &hash);
        let set = derived_fixture(&from);
        let Packed { id, .. } = write_pack(&from, std::slice::from_ref(&artifact), &out, 2, Form::Columns).unwrap();
        let snapshot_files = derived_files(&from, &set.key).unwrap().snapshot.unwrap();
        let Packed { id: snapshot_id, .. } = write_pack(&from, &snapshot_files, &out, 2, Form::Columns).unwrap();
        let key = [7; 32];
        let index = [(crate::artifact::hex(&[1; 32]), entry(&hash))].into_iter().collect();
        let refs = DerivedRefs { set: crate::artifact::hex(&set.key), roots: vec!["B".into()], image: None, image_bytes: 0, modules: vec!["B".into()], snapshot: Some(snapshot_id) };
        write_manifest(&key, &Manifest { packs: vec![id], index, derived: vec![refs.clone()], singles: None, ..Default::default() }, &out).unwrap();
        let server = serve(out.clone());
        let offline = "http://127.0.0.1:1";
        let cache = root.join("cache");
        let fixture = || Ok(fixture_set());
        // Beside those of a package above it: asked once, after its manifest says that it has some, and not taken.
        let told = std::cell::Cell::new(None);
        let below = DerivedAsk { graph: set_graph(), toolchain: toolchain_made_by(|| Err("a toolchain image made".into())), taken: &|has| { assert!(told.replace(Some(has)).is_none()); false } };
        let Ok(Fetched::Staged(mut staged)) = download_from(&server, &key, &root.join("below"), Needed::All, Some(below), &Watch::default(), || {}) else { panic!("a staged download") };
        assert_eq!(told.get(), Some(true));
        assert!(staged.admit_derived(&root.join("below"), |_| fixture(), &mut || {}).is_none());
        drop(staged);
        // As a package another depends on: nothing derived.
        assert!(matches!(get_with(&server, &key, &cache, None, |_| fixture(), || {}), Ok(Got::Unpacked { .. })));
        assert!(derived_missing(&key, &cache, &other_graph()));
        // As the top package of a workspace of other modules: no snapshot, and had, offline too.
        assert!(matches!(get_with(&server, &key, &cache, Some(&other_graph()), |_| fixture(), || {}), Ok(Got::Had)));
        assert!(!derived_missing(&key, &cache, &other_graph()));
        assert!(matches!(get_with(offline, &key, &cache, Some(&other_graph()), |_| fixture(), || {}), Ok(Got::Had)));
        // A workspace of the set's asks for its snapshot.
        assert!(derived_missing(&key, &cache, &set_graph()));
        assert!(get_with(offline, &key, &cache, Some(&set_graph()), |_| fixture(), || {}).is_err());
        // The snapshot and an image in the cache, as the marker names them: had; each let go, missing.
        let refs = DerivedRefs { image: Some("i".into()), ..refs };
        std::fs::create_dir_all(download_marker(&cache, &key).parent().unwrap()).unwrap();
        std::fs::write(download_marker(&cache, &key).with_extension("derived"), serde_json::to_string(&[&refs]).unwrap()).unwrap();
        let snapshots = cache.join("snapshots");
        let image_name = super::super::cache::KernelImageKeys::dependencies().key(&set.key);
        let snapshot_name = super::super::cache::dependency_set(&set.key);
        for name in [&image_name, &snapshot_name] {
            std::fs::create_dir_all(snapshots.join(name)).unwrap();
            std::fs::write(snapshots.join(name).join("data.bin"), b"x").unwrap();
            super::super::cache::seal(&snapshots.join(name), name).unwrap();
        }
        assert!(!derived_missing(&key, &cache, &set_graph()));
        std::fs::remove_dir_all(snapshots.join(&snapshot_name)).unwrap();
        assert!(derived_missing(&key, &cache, &set_graph()) && !derived_missing(&key, &cache, &other_graph()));
        std::fs::remove_dir_all(snapshots.join(&image_name)).unwrap();
        assert!(derived_missing(&key, &cache, &other_graph()));
        let _ = std::fs::remove_dir_all(&root);
    }

    /// The derived packs download while the package is admitted, into its staging, which stays until their download ends. One that
    /// nobody takes, past a refused admission or of a set that is not reconstructed, ends at once, though the server sends nothing.
    #[test]
    fn the_derived_packs_download_within_their_staging() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-derived-staging-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let (from, out) = (root.join("from"), root.join("out"));
        let hash = super::super::partial::tests::artifact(&from.join("artifacts"), b"records");
        let artifact = crate::artifact::path(Path::new("artifacts"), &hash);
        let set = derived_fixture(&from);
        let Packed { id, .. } = write_pack(&from, std::slice::from_ref(&artifact), &out, 2, Form::Columns).unwrap();
        let snapshot_files = derived_files(&from, &set.key).unwrap().snapshot.unwrap();
        let Packed { id: snapshot_id, .. } = write_pack(&from, &snapshot_files, &out, 2, Form::Columns).unwrap();
        let key = [7; 32];
        let index_key = [1; 32];
        let index = [(crate::artifact::hex(&index_key), entry(&hash))].into_iter().collect();
        let refs = DerivedRefs { set: crate::artifact::hex(&set.key), roots: vec!["B".into()], image: None, image_bytes: 0, modules: vec!["B".into()], snapshot: Some(snapshot_id.clone()) };
        write_manifest(&key, &Manifest { packs: vec![id], index, derived: vec![refs], singles: None, ..Default::default() }, &out).unwrap();
        let gate = PathBuf::from(format!("{}.gate", out.join(pack_path(&snapshot_id)).display()));
        let cache = root.join("cache");
        // Each from a server of its own, as one answers a request after the other, and a gate holds up the next.
        let staged = || match download_from(&serve(out.clone()), &key, &cache, Needed::All, Some(asked(&set_graph(), || Err("a toolchain image made".into()))), &Watch::default(), || {}).unwrap() {
            Fetched::Staged(staged) => staged,
            _ => panic!("a staged download"),
        };
        // The server holds the snapshot back until the gate goes, which here it never does.
        let begun = || std::thread::sleep(std::time::Duration::from_millis(200));
        let ends = |thread: std::thread::JoinHandle<()>| {
            let at = std::time::Instant::now();
            // Sooner than the server lets go of a gate.
            while !thread.is_finished() { assert!(at.elapsed().as_secs() < 15, "a download that nobody takes goes on"); std::thread::sleep(std::time::Duration::from_millis(5)); }
            thread.join().unwrap();
        };
        std::fs::write(&gate, b"").unwrap();
        let mut refused = staged();
        let staging = refused.staging.to_path_buf();
        assert!(refused.admit_artifacts(&cache, |_| false).is_err());
        begun();
        assert!(staging.is_dir());
        ends(std::thread::spawn(move || drop(refused)));
        assert!(!staging.exists());
        let mut admitted = staged();
        let staging = admitted.staging.to_path_buf();
        let into = cache.clone();
        begun();
        ends(std::thread::spawn(move || {
            admitted.admit_artifacts(&into, |_| true).unwrap();
            assert!(matches!(admitted.admit(&into, &all_keys(&admitted)), Ok(Got::Unpacked { .. })));
            let derived = admitted.admit_derived(&into, |_| Err("no set".into()), &mut || {});
            assert!(matches!(derived, Some(Err(e)) if e.contains("no set")));
            assert!(admitted.staging.is_dir());
        }));
        assert!(!staging.exists());
        let _ = std::fs::remove_dir_all(&root);
    }

    /// Of packers writing one manifest at once, one writes it and the others are refused.
    #[test]
    fn one_of_racing_packers_writes_a_manifest() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-race-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let written = std::thread::scope(|s| {
            let racers: Vec<_> = (0..8u8).map(|i| {
                let root = &root;
                s.spawn(move || write_manifest(&[9; 32], &Manifest { packs: vec![format!("{i}")], ..Default::default() }, root).is_ok())
            }).collect();
            racers.into_iter().map(|r| r.join().unwrap()).filter(|&ok| ok).count()
        });
        assert_eq!(written, 1);
        let _ = std::fs::remove_dir_all(&root);
    }

    /// A download that began by a guess leaves no trace and says nothing until it is asked for, and none at all when it is stopped.
    #[test]
    fn a_guessed_download_does_nothing_before_it_is_asked_for() {
        let root = std::env::temp_dir().join(format!("leap-guessed-{}", leap_sys::fs::unique_name()));
        let (out, cache, key) = (root.join("out"), root.join("cache"), [3; 32]);
        std::fs::create_dir_all(&out).unwrap();
        let server = serve(out.clone());
        let get = |watch: &Watch, said: &std::sync::Arc<std::sync::atomic::AtomicUsize>| {
            let (own, said) = (watch.clone(), said.clone());
            download_from(&server, &key, &cache, Needed::Some(["P".to_string()].into()), None, watch, move || own.once_asked_for(move || { said.fetch_add(1, std::sync::atomic::Ordering::SeqCst); }))
        };
        let missing = download_marker(&cache, &key).with_extension("missing");
        // Left behind by a process that is gone.
        let abandoned = cache.join(format!(".{DOWNLOAD}-1234-1"));
        std::fs::create_dir_all(&abandoned).unwrap();
        for is_asked_for in [false, true] {
            let whole = Watch::guess();
            let watch = whole.of_package();
            assert!(matches!(get(&watch, &Default::default()), Ok(Fetched::Missing)) && abandoned.exists() && !cache.join("downloads").exists());
            if is_asked_for { watch.accept() } else { watch.stop() }
            assert_eq!((missing.exists(), abandoned.exists(), cache.join("downloads").exists()), (is_asked_for, !is_asked_for, is_asked_for));
            assert!(!whole.is_asked_for() && !whole.of_package().is_asked_for());
        }
        std::fs::remove_file(&missing).unwrap();
        // A manifest here whose pack the server does not have: it goes when the download that found it so is asked for.
        write_manifest(&key, &Manifest { packs: vec!["0".repeat(64)], index: Default::default(), derived: vec![], singles: None, ..Default::default() }, &out).unwrap();
        let kept = kept_manifest(&cache, &key);
        for is_asked_for in [false, true] {
            std::fs::copy(out.join(manifest_path(&key)), &kept).unwrap();
            let (watch, said) = (Watch::guess().of_package(), Default::default());
            assert!(get(&watch, &said).is_err() && kept.exists() && said.load(std::sync::atomic::Ordering::SeqCst) == 0);
            if is_asked_for { watch.accept() } else { watch.stop() }
            assert_eq!((kept.exists(), said.load(std::sync::atomic::Ordering::SeqCst)), (!is_asked_for, usize::from(is_asked_for)));
        }
        let _ = std::fs::remove_dir_all(&root);
    }

    /// None of the transfers that several threads start outlives their end.
    #[test]
    fn no_transfer_outlives_the_end_of_all() {
        for _ in 0..20 {
            let transfers = Transfers::new();
            let started = std::thread::scope(|s| {
                let threads: Vec<_> = (0..4).map(|_| s.spawn(|| {
                    let mut started = Vec::new();
                    while let Ok(sleep) = transfers.start(std::process::Command::new("sleep").arg("60")) { started.push(sleep); }
                    started
                })).collect();
                std::thread::sleep(std::time::Duration::from_millis(10));
                transfers.end();
                threads.into_iter().flat_map(|t| t.join().unwrap()).collect::<Vec<_>>()
            });
            for sleep in &started { assert!(!sleep.lock().unwrap().wait().unwrap().success()); }
        }
    }

    /// A server that takes a request and never answers holds up nobody who stops the download: of a manifest, of pieces and of a pack.
    #[test]
    fn a_stopped_download_leaves_a_silent_server() {
        let root = std::env::temp_dir().join(format!("leap-silent-{}", leap_sys::fs::unique_name()));
        std::fs::create_dir_all(&root).unwrap();
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let server = format!("http://{}", listener.local_addr().unwrap());
        let (asked, requests) = std::sync::mpsc::channel();
        std::thread::spawn(move || for stream in listener.incoming() { let _ = asked.send(stream); });
        let pieces = super::super::stretches::Pieces::at([(0, 8)].into_iter(), 8).unwrap();
        let downloads: [(&str, &(dyn Fn(&Watch) -> bool + Sync)); 3] = [
            ("manifest", &|watch| fetch(&server, &root.join("manifest"), watch).is_err()),
            ("pieces", &|watch| super::super::stretches::fetch(&server, &pieces, [0], &root.join("errors"), watch, |_, _| Ok(())).is_err()),
            ("pack", &|watch| stream_pack(&server, &"0".repeat(64), &root, &root.join("pack"), Role::Artifacts, watch).is_err()),
        ];
        for (what, download) in downloads {
            let whole = Watch::guess();
            let watch = whole.of_package();
            std::thread::scope(|s| {
                let ended = s.spawn(|| download(&watch));
                let held = requests.recv_timeout(std::time::Duration::from_secs(60)).expect(what);
                let at = std::time::Instant::now();
                whole.stop();
                // Before curl gives up by itself ([`super::super::partial::stalled_after`]), with room for a busy machine.
                assert!(ended.join().unwrap() && at.elapsed().as_secs() < 25, "{what}");
                drop(held);
            });
            assert!(requests.try_recv().is_err(), "{what}: asked again");
        }
        let _ = std::fs::remove_dir_all(&root);
    }

    /// An HTTP server, on its own thread, of the files under `dir`: 404 for a file it lacks, a range of one when asked. A
    /// file with a `.cut` beside it (holding a number N) is announced whole and sent only in its first N bytes, whatever
    /// is asked of it, a connection that always drops there; one with a `.drop`, in pieces of at most N bytes, each on
    /// a connection of its own; one with a `.stall`, likewise, each but the last on a connection that then brings nothing.
    /// One with a `.busy` is refused with HTTP 503 as often as it says.
    pub(in crate::build) fn serve(dir: PathBuf) -> String {
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let address = listener.local_addr().unwrap();
        std::thread::spawn(move || {
            for stream in listener.incoming() {
                let Ok(mut stream) = stream else { continue };
                let mut request = Vec::new();
                let mut buf = [0u8; 4096];
                while !request.windows(4).any(|w| w == b"\r\n\r\n") {
                    match stream.read(&mut buf) {
                        Ok(0) | Err(_) => break,
                        Ok(n) => request.extend_from_slice(&buf[..n]),
                    }
                }
                let request = String::from_utf8_lossy(&request).into_owned();
                let file = dir.join(request.split_whitespace().nth(1).unwrap_or("/").trim_start_matches('/'));
                // A file with a gate beside it (`FILE.gate`) is answered once the gate is gone, and missing when the gate
                // stays for 25 s, so that a test whose download waits on its own gate fails instead of hanging.
                let gate = PathBuf::from(format!("{}.gate", file.display()));
                let opened = std::time::Instant::now();
                while gate.exists() && opened.elapsed() < std::time::Duration::from_secs(25) { std::thread::sleep(std::time::Duration::from_millis(10)); }
                let held = gate.exists();
                // A range request (`Range: bytes=A-B`) gets those bytes.
                let asked = request.lines().find_map(|l| l.to_ascii_lowercase().strip_prefix("range: bytes=").map(str::to_owned));
                // One that names several gets each as a part.
                if let (Some(asked), Ok(body)) = (asked.as_ref().filter(|r| r.contains(',')), std::fs::read(&file)) {
                    let mut parts = Vec::new();
                    for range in asked.split(',') {
                        let (from, last) = range.split_once('-').map(|(a, b)| (a.parse::<usize>().unwrap(), b.parse::<usize>().unwrap())).unwrap();
                        parts.extend(format!("\r\n--x\r\nContent-Range: bytes {from}-{last}/{}\r\n\r\n", body.len()).into_bytes());
                        parts.extend(&body[from..=last]);
                    }
                    parts.extend(b"\r\n--x--\r\n");
                    let head = format!("HTTP/1.1 206 Partial Content\r\nContent-Type: multipart/byteranges; boundary=x\r\nContent-Length: {}\r\nConnection: close\r\n\r\n", parts.len());
                    let _ = stream.write_all(head.as_bytes()).and_then(|()| stream.write_all(&parts));
                    continue;
                }
                let range = asked
                    .and_then(|r| r.split_once('-').map(|(a, b)| (a.trim().parse::<usize>().unwrap(), b.trim().parse::<usize>().ok())));
                let number = |ext: &str| std::fs::read_to_string(file.with_extension(ext)).ok().map(|n| n.trim().parse::<usize>().unwrap());
                let read = if held { Err(std::io::ErrorKind::NotFound.into()) } else { std::fs::read(&file) };
                let _ = match read {
                    Ok(body) => {
                        let (from, to) = range.map_or((0, body.len()), |(a, b)| (a, b.map_or(body.len(), |b| b + 1)));
                        if let Some(n) = number("busy").filter(|n| *n > 0) {
                            std::fs::write(file.with_extension("busy"), (n - 1).to_string()).unwrap();
                            let _ = stream.write_all(b"HTTP/1.1 503 Service Unavailable\r\nContent-Length: 0\r\nConnection: close\r\n\r\n");
                            continue;
                        }
                        let stall = number("stall");
                        let cut = number("cut").or(number("drop").or(stall).map(|n| from + n)).map_or(to, |n| n.clamp(from, to));
                        let status = if range.is_some() { format!("206 Partial Content\r\nContent-Range: bytes {from}-{}/{}", to - 1, body.len()) } else { "200 OK".into() };
                        let head = format!("HTTP/1.1 {status}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n", to - from);
                        let sent = stream.write_all(head.as_bytes()).and_then(|()| stream.write_all(&body[from..cut]));
                        if stall.is_some() && cut < to { std::thread::spawn(move || { std::thread::sleep(std::time::Duration::from_secs(20)); drop(stream); }); }
                        sent
                    }
                    Err(_) => stream.write_all(b"HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"),
                };
            }
        });
        format!("http://{address}")
    }

    #[test]
    fn the_image_that_costs_the_least_is_taken() {
        let of = |image_bytes: u64, modules: std::ops::Range<usize>| DerivedRefs {
            set: String::new(), roots: vec![], image: Some(image_bytes.to_string()), image_bytes, modules: modules.map(|i| i.to_string()).collect(), snapshot: None,
        };
        let derived = [of(1000 * LACKING, 0..1000), of(400 * LACKING, 0..400)];
        let taken = |modules: &[usize]| {
            let graph = DependencyGraph(modules.iter().map(|m| (m.to_string(), vec![])).collect());
            choice(&derived, &graph).unwrap().image_bytes / LACKING
        };
        let past = |n: usize| (0..400 + n).collect::<Vec<_>>();
        assert_eq!([taken(&[1, 2]), taken(&past(0)), taken(&past(599)), taken(&past(601))], [400, 400, 400, 1000]);
        // A project that imports nothing yet takes the whole one.
        assert_eq!(taken(&[]), 1000);
        assert_eq!(choice(&[], &DependencyGraph(vec![])), None);
        // One without an image costs as much as making it: a smaller image is taken before it, and it when there is no other.
        let bare = DerivedRefs { image: None, image_bytes: 0, ..of(0, 0..1000) };
        let graph = DependencyGraph(vec![("999".into(), vec![])]);
        assert_eq!(choice(&[bare.clone(), derived[1].clone()], &graph), Some(&derived[1]));
        assert_eq!(choice(std::slice::from_ref(&bare), &graph), Some(&bare));
    }

    /// The binaries that read a baseline may be older or newer than the one that wrote it.
    #[test]
    fn a_baseline_manifest_has_one_form() {
        let out = std::env::temp_dir().join(format!("leap-dependency-cache-baseline-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&out);
        let path = write_baseline(&[7; 32], vec!["ab".into()], &out).unwrap();
        let text = r#"{"packs":["ab"],"index":{},"derived":null}"#;
        assert_eq!(String::from_utf8(zstd::decode_all(&std::fs::read(path).unwrap()[..]).unwrap()).unwrap(), text);
        assert_eq!(serde_json::from_str::<Baseline>(text).unwrap().packs, ["ab"]);
        let _ = std::fs::remove_dir_all(&out);
    }

    #[test]
    fn an_index_of_bad_entries_is_refused() {
        let key = "a".repeat(64);
        let read = |entries: &str| serde_json::from_str::<Index>(entries).map(|index| index.0.len());
        assert_eq!(read(&format!(r#"{{"{key}":{{}}}}"#)).unwrap(), 1);
        for bad in [format!(r#"{{"{key}":{{}},"{key}":{{}}}}"#), r#"{"a":{}}"#.into(), format!(r#"{{"{key}":"{}"}}"#, "x".repeat(ENTRY))] {
            assert!(read(&bad).is_err(), "{}", &bad[..bad.len().min(200)]);
        }
    }

    /// Two artifacts that name places on the server in their records, which are the client's to tell.
    #[test]
    fn a_record_names_no_place_on_the_server() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-record-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let hash = super::super::partial::tests::artifact(&root.join("artifacts"), b"records");
        let rel = crate::artifact::path(Path::new("artifacts"), &hash);
        let Packed { records, .. } = write_pack(&root, std::slice::from_ref(&rel), &root.join("out"), 1, Form::Columns).unwrap();
        let record = &records[&hash];
        let first = std::fs::read(root.join(&rel)).unwrap()[..record.cut as usize].to_vec();
        let check = |record: super::super::partial::Record| check_artifact(&root, rel.clone(), &hash, &first, Some(record), Some("there")).map(|a| a.record.unwrap().deferred.url);
        assert_eq!(check(record.clone()).unwrap(), "there");
        let mut bad = [record.clone(), record.clone()];
        bad[0].kernel = Some(super::super::partial::KernelPiece { url: "--output".into(), total: 1, at: 0, len: 1 });
        bad[1].deferred.url = "http://elsewhere".into();
        for bad in bad { assert!(check(bad).is_err()); }
        let _ = std::fs::remove_dir_all(&root);
    }

    /// Of a package of which a workspace needs some modules, those come, one by one; a second workspace gets what the first did not take, and
    /// one that needs all the pack. What no longer fits its hash is refused, and nothing enters.
    #[test]
    fn some_modules_come_one_by_one() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-some-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let (from, out) = (root.join("from"), root.join("out"));
        let names: Vec<String> = (0..40).map(|i| format!("M{i}")).collect();
        // Incompressible and long, so that a module lies apart from the one after the next.
        let mut dice = super::super::columns::tests::Dice(7);
        let hashes: Vec<Hash> = names.iter().map(|name| {
            let records: Vec<u8> = (0..70_000).map(|_| dice.below(256) as u8).collect();
            super::super::partial::tests::artifact_of(name, &from.join("artifacts"), &records, b"cold")
        }).collect();
        let files: Vec<PathBuf> = hashes.iter().map(|h| crate::artifact::path(Path::new("artifacts"), h)).collect();
        let packed = write_pack(&from, &files, &out, 2, Form::Columns).unwrap();
        let (singles, file) = write_singles(&from, &packed, &hashes, &out).unwrap();
        let entry_key = |i: usize| [i as u8 + 1; 32];
        let index = hashes.iter().enumerate().map(|(i, h)| (crate::artifact::hex(&entry_key(i)), entry(h))).collect();
        let key = [7; 32];
        write_manifest(&key, &Manifest { packs: vec![packed.id.clone()], index, derived: vec![], singles: Some(singles.clone()), ..Default::default() }, &out).unwrap();
        let server = serve(out.clone());
        let get = |cache: &Path, needed: Needed| -> Result<Got, String> {
            match download_from(&server, &key, cache, needed, None, &Watch::default(), || {})? {
                Fetched::Staged(mut staged) => {
                    staged.admit_artifacts(cache, |_| true)?;
                    let keys = all_keys(&staged);
                    staged.admit(cache, &keys)
                }
                Fetched::Had => Ok(Got::Had),
                Fetched::Missing => Ok(Got::Missing),
                Fetched::Failed(e) => Err(e),
            }
        };
        let some = |modules: &[usize]| Needed::Some(modules.iter().map(|i| format!("M{i}")).collect());
        let has = |cache: &Path| -> Vec<usize> { (0..40).filter(|&i| {
            let at = cache.join(&files[i]);
            let entry = cache.join("index").join(crate::artifact::hex(&entry_key(i))).exists();
            assert_eq!(at.exists(), entry);
            entry && super::super::partial::record(cache, &hashes[i]).unwrap().is_some()
        }).collect() };
        let cache = root.join("cache");
        let Got::Unpacked { bytes, modules: 3 } = get(&cache, some(&[0, 5, 30])).unwrap() else { panic!("three modules") };
        assert!(bytes < 4 * 80_000 && has(&cache) == [0, 5, 30]);
        assert_eq!(admitted(&cache, &key).unwrap().len(), 3);
        // The rest of a prefix comes from the pack's deferred one.
        for i in [0, 5, 30] { assert!(super::super::partial::record(&cache, &hashes[i]).unwrap().unwrap().deferred.url.ends_with(&deferred_path(packed.deferred.as_ref().unwrap()))); }
        assert!(matches!(get(&cache, some(&[0, 30])).unwrap(), Got::Had));
        // One of the modules that are lacking is none of the package's: it isn't asked for again.
        assert!(matches!(get(&cache, Needed::Some(["M0", "M7", "Other"].map(str::to_owned).into())).unwrap(), Got::Unpacked { modules: 1, .. }));
        assert!(matches!(get(&cache, Needed::Some(["Other".to_owned()].into())).unwrap(), Got::Had));
        assert!(matches!(get(&cache, Needed::Some(["Another".to_owned()].into())).unwrap(), Got::Had));
        assert_eq!(has(&cache), [0, 5, 7, 30]);
        // As much to download as the pack, and all.
        let whole = root.join("whole");
        assert!(matches!(get(&whole, some(&(0..40).collect::<Vec<_>>())).unwrap(), Got::Unpacked { modules: 40, .. }));
        // Of the pack, only the modules needed: all but one.
        let most = root.join("most");
        assert!(matches!(get(&most, some(&(1..40).collect::<Vec<_>>())).unwrap(), Got::Unpacked { modules: 39, .. }));
        assert_eq!(has(&most), (1..40).collect::<Vec<_>>());
        assert!(matches!(get(&most, some(&[0])).unwrap(), Got::Unpacked { modules: 1, .. }));
        assert!(matches!(get(&cache, Needed::All).unwrap(), Got::Unpacked { modules: 40, .. }));
        assert!(matches!(get(&cache, some(&[8])).unwrap(), Got::Had));
        assert_eq!((has(&cache).len(), admitted(&cache, &key).unwrap().len()), (40, 40));
        // Two gets for different modules at one time: what each took is noted.
        let both = root.join("both");
        let staged = [1, 2].map(|i| match download_from(&server, &key, &both, some(&[i]), None, &Watch::default(), || {}).unwrap() { Fetched::Staged(staged) => staged, _ => panic!("not staged") });
        for mut staged in staged {
            staged.admit_artifacts(&both, |_| true).unwrap();
            let keys = all_keys(&staged);
            staged.admit(&both, &keys).unwrap();
        }
        assert_eq!((has(&both), admitted(&both, &key).unwrap().len()), (vec![1, 2], 2));
        assert!(matches!(get(&both, some(&[1, 2])).unwrap(), Got::Had));
        // The kernel sections of prefixes come by themselves, into files that stay when their artifacts are completed: a replay may have chosen them.
        let at = |i: usize| {
            let (offset, len, hash) = crate::artifact::Artifact::open(&from.join("artifacts"), &hashes[i]).unwrap().place(crate::artifact::Section::Kernel).unwrap();
            crate::kernel::worker::SectionAt { path: cache.join(&files[i]), offset: offset as u64, len: len as u64, hash }
        };
        let mut ats = [at(30), at(0)];
        super::super::partial::alone(&cache, &mut ats);
        for at in &ats { assert_eq!((std::fs::read(&at.path).unwrap(), at.offset, at.path.parent()), (b"kernel".to_vec(), 0, Some(&*cache.join("kernels")))); }
        assert!(std::fs::metadata(cache.join(&files[0])).unwrap().len() < std::fs::metadata(from.join(&files[0])).unwrap().len(), "a prefix was completed");
        super::super::partial::complete_all(&cache, &[hashes[0]]).unwrap();
        assert_eq!(std::fs::read(&ats[1].path).unwrap(), b"kernel");
        // One of as many other bytes comes again.
        std::fs::write(&ats[0].path, b"damage").unwrap();
        let mut again = [at(30)];
        super::super::partial::alone(&cache, &mut again);
        assert_eq!((std::fs::read(&again[0].path).unwrap(), &again[0].path), (b"kernel".to_vec(), &ats[0].path));
        // Of a module that isn't here, the header and the index entry alone.
        let lacking = |module: &str| [("p".to_owned(), key, std::collections::BTreeSet::from([module.to_owned()]))];
        let headers = Headers::fetch_from(&server, &root.join("other"), &lacking("M3")).unwrap();
        assert_eq!((headers.package(&entry_key(3)), headers.package(&entry_key(4))), (Some("p"), None));
        let (header, directory) = headers.header(&hashes[3]).unwrap();
        let whole = crate::artifact::Artifact::open(&from.join("artifacts"), &hashes[3]).unwrap();
        assert_eq!(header.module, "M3");
        for section in [crate::artifact::Section::Constants, crate::artifact::Section::Kernel] { assert_eq!(directory.place(section).unwrap(), whole.place(section).unwrap()); }
        assert!(headers.header(&hashes[4]).is_err() && !root.join("other/artifacts").exists() && !root.join("other/index").exists());
        assert!(Headers::fetch_from(&server, &root.join("other"), &lacking("Other")).unwrap().packages.is_empty());
        // Two packages that both have the module.
        assert!(Headers::fetch_from(&server, &root.join("other"), &[lacking("M3"), lacking("M3")].concat()).is_err());
        drop(headers);
        let left: Vec<_> = std::fs::read_dir(root.join("other")).unwrap().map(|e| e.unwrap().file_name()).collect();
        assert!(left.is_empty(), "the headers' directory or the manifest stays: {left:?}");
        // The manifest is kept once artifacts that it names were admitted, and is not asked for again.
        for (cache, kept) in [("cache", true), ("other", false)] { assert_eq!(Headers::fetch_from("http://127.0.0.1:1", &root.join(cache), &lacking("Other")).is_ok(), kept, "{cache}"); }
        // Another byte in a piece, and none of the file.
        let (_, pieces) = singles.places().unwrap();
        let (at, _) = pieces.place(singles.piece(super::super::singles::Part::First, 5));
        let mut bytes = std::fs::read(&file).unwrap();
        bytes[at as usize + 40_000] ^= 1;
        std::fs::remove_file(&file).unwrap();
        std::fs::write(&file, &bytes).unwrap();
        for what in ["damaged", "missing"] {
            // They come out of the pack then, and no others.
            let cache = root.join(what);
            assert!(matches!(get(&cache, some(&[0, 5, 30])).unwrap(), Got::Unpacked { modules: 3, .. }), "{what}");
            assert_eq!(has(&cache), [0, 5, 30], "{what}");
            let _ = std::fs::remove_file(&file);
        }
        // A dictionary that is none, of a file that is what its hash says.
        let (key, mut hostile) = ([9; 32], [&[0x37, 0xa4, 0x30, 0xec][..], &[0xff; 60]].concat());
        let dictionary = hostile.len() as u64;
        bytes[at as usize + 40_000] ^= 1;
        hostile.extend(&bytes);
        std::fs::write(&file, &hostile).unwrap();
        let mut singles = singles;
        (singles.id, singles.dictionary) = (sha256(&file).unwrap(), dictionary);
        std::fs::rename(&file, out.join(singles_path(&singles.id))).unwrap();
        let index = hashes.iter().enumerate().map(|(i, h)| (crate::artifact::hex(&entry_key(i)), entry(h))).collect();
        write_manifest(&key, &Manifest { packs: vec![packed.id.clone()], index, derived: vec![], singles: Some(singles), ..Default::default() }, &out).unwrap();
        let cache = root.join("dictionary");
        let Fetched::Staged(staged) = download_from(&server, &key, &cache, some(&[0, 5, 30]), None, &Watch::default(), || {}).unwrap() else { panic!("not staged") };
        assert_eq!(staged.modules().collect::<std::collections::BTreeSet<_>>(), ["M0", "M5", "M30"].into());
        assert!(staged.artifacts.iter().all(|a| a.root.file_name() == Some("pack-0".as_ref()) && a.record.as_ref().unwrap().kernel.is_none()), "taken from the single artifacts");
        drop(staged);
        let key = [7; 32];
        std::fs::remove_file(&packed.path).unwrap();
        let cache = root.join("neither");
        assert!(get(&cache, some(&[0, 5, 30])).is_err() && has(&cache).is_empty() && !had(&key, &cache));
        let _ = std::fs::remove_dir_all(&root);
    }

    /// A served manifest's pack streams into the cache; a manifest the server lacks is missing, and a pack the server
    /// lacks, that arrives cut off, or whose bytes are not its SHA-256's leaves nothing in the cache and no staging behind,
    /// and says why. A dead process's staging goes.
    #[test]
    fn get_streams_and_fails_closed() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-get-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let from = root.join("from");
        // Incompressible, so that the pack is still arriving when a corrupt start fails the untar.
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let records: Vec<u8> = (0..4 << 20).map(|_| { state ^= state << 13; state ^= state >> 7; state ^= state << 17; state as u8 }).collect();
        let hash = super::super::partial::tests::artifact(&from.join("artifacts"), &records);
        let artifact = crate::artifact::path(Path::new("artifacts"), &hash);
        let entry_key = [1; 32];
        let key = [7; 32];
        let good = root.join("good");
        let Packed { id, path: pack, .. } = write_pack(&from, std::slice::from_ref(&artifact), &good, 2, Form::Columns).unwrap();
        let manifest = Manifest { packs: vec![id.clone()], index: [(crate::artifact::hex(&entry_key), entry(&hash))].into_iter().collect(), ..Default::default() };
        write_manifest(&key, &manifest, &good).unwrap();
        let bytes = std::fs::read(&pack).unwrap();
        // A server like the good one, with its pack as given or none.
        let server = |name: &str, pack: Option<&[u8]>| {
            let dir = root.join(name);
            write_manifest(&key, &manifest, &dir).unwrap();
            let at = dir.join(pack_path(&id));
            std::fs::create_dir_all(at.parent().unwrap()).unwrap();
            if let Some(pack) = pack { std::fs::write(&at, pack).unwrap(); }
            (dir, at)
        };
        let staged = |cache: &Path| std::fs::read_dir(cache).unwrap().flatten().any(|e| e.file_name().to_string_lossy().starts_with(".download"));

        let cache = root.join("cache-good");
        // Left behind; in use, whatever process its name gives; and of a leap that locks none.
        let [left, used, older] = [".downloading-4294967295-0", ".downloading-4294967294-0", ".download-4294967293-0"].map(|name| cache.join(name));
        for dir in [&left, &used, &older] { std::fs::create_dir_all(dir).unwrap(); }
        let user = std::fs::File::open(&used).unwrap();
        user.lock().unwrap();
        let good_server = serve(good.clone());
        assert!(matches!(get_from(&good_server, &key, &cache, true, || {}), Ok(Got::Unpacked { modules: 1, .. })));
        // The artifact's prefix and its record, which names the deferred pack the server has beside the pack; the
        // artifact completes from it.
        let whole = std::fs::read(from.join(&artifact)).unwrap();
        let record = super::super::partial::record(&cache, &hash).unwrap().unwrap();
        let deferred = std::fs::read_dir(good.join(pack_path(&id)).parent().unwrap()).unwrap().flatten()
            .find_map(|e| e.file_name().to_str()?.strip_suffix(".deferred").map(str::to_owned)).unwrap();
        assert_eq!(record.deferred.url, format!("{good_server}/{}", deferred_path(&deferred)));
        assert_eq!(std::fs::read(cache.join(&artifact)).unwrap(), &whole[..record.cut as usize]);
        super::super::partial::complete(&cache, &hash, &cache.join(&artifact)).unwrap();
        assert_eq!(std::fs::read(cache.join(&artifact)).unwrap(), whole);
        assert!(download_marker(&cache, &key).is_file());
        for dir in [&used, &older] { std::fs::remove_dir(dir).unwrap(); }
        assert!(!staged(&cache));
        // A connection that drops or stalls: the transfer goes on where it stopped. A server that is busy at first is asked again.
        for (how, n) in [("drop", bytes.len() / 7), ("stall", bytes.len() * 2 / 3), ("busy", 2)] {
            let (dir, at) = server(how, Some(bytes.as_slice()));
            std::fs::write(at.with_extension(how), n.to_string()).unwrap();
            let resumed = root.join(format!("cache-{how}"));
            std::fs::create_dir_all(&resumed).unwrap();
            let get = || get_from(&serve(dir), &key, &resumed, true, || {});
            // The pack's first request, after the manifest's.
            let got = if how == "stall" { super::super::partial::tests::stalling(1..2, get) } else { get() };
            assert!(matches!(got, Ok(Got::Unpacked { modules: 1, bytes: b }) if b == bytes.len() as u64), "{how}: {:?}", got.err());
            assert_eq!(std::fs::read(resumed.join(&artifact)).unwrap(), &whole[..record.cut as usize], "{how}");
        }
        // `get --full`'s completion: the deferred frames downloaded together, the artifacts completed from them.
        let full = root.join("cache-full");
        assert!(matches!(get_from(&good_server, &key, &full, true, || {}), Ok(Got::Unpacked { modules: 1, .. })));
        assert_eq!(admitted(&full, &key).unwrap(), vec![hash], "the marker names the manifest's artifacts");
        assert_eq!(super::super::partial::complete_all(&full, &[hash]).unwrap(), 1);
        assert_eq!(std::fs::read(full.join(&artifact)).unwrap(), whole);
        assert_eq!(super::super::partial::complete_all(&full, &[hash]).unwrap(), 0);
        // A server without the manifest: missing, and not asked again for a while.
        let none = root.join("cache-none");
        assert!(matches!(get_from(&serve(root.join("empty")), &key, &none, true, || {}), Ok(Got::Missing)));
        assert!(download_marker(&none, &key).with_extension("missing").is_file());

        let mut corrupt = bytes.clone();
        corrupt[64] ^= 0xff;
        let (cut, at) = server("cut", Some(bytes.as_slice()));
        std::fs::write(at.with_extension("cut"), (bytes.len() / 2).to_string()).unwrap();
        for (name, dir, from_curl) in [
            ("missing", server("missing", None).0, Some("404")),
            ("cut", cut, Some("curl: (18)")),
            ("corrupt", server("corrupt", Some(corrupt.as_slice())).0, None),
        ] {
            let cache = root.join(format!("cache-{name}"));
            std::fs::create_dir_all(&cache).unwrap();
            let e = get_from(&serve(dir), &key, &cache, true, || {}).map(|_| ()).unwrap_err();
            match from_curl {
                Some(says) => assert!(e.contains(says), "{name}: {e}"),
                None => assert!(!e.contains("curl"), "{name}: {e}"),
            }
            assert!(!cache.join(&artifact).exists(), "{name}");
            assert!(!cache.join("index").join(crate::artifact::hex(&entry_key)).exists(), "{name}");
            assert!(!download_marker(&cache, &key).exists(), "{name}");
            assert!(!staged(&cache), "{name}");
        }
        let _ = std::fs::remove_dir_all(&root);
    }

    /// The key covers the package, its revision, what its manifest pins and the base set, not the pins' order.
    #[test]
    fn key_covers_the_package() {
        let base = [1; 32];
        let pins = |v: &[(&str, &str)]| v.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect::<Vec<_>>();
        let a = key(&base, "mathlib", "r1", &pins(&[("batteries", "b1"), ("aesop", "a1")]));
        assert_eq!(a, key(&base, "mathlib", "r1", &pins(&[("aesop", "a1"), ("batteries", "b1")])));
        assert_ne!(a, key(&base, "mathlib", "r2", &pins(&[("batteries", "b1"), ("aesop", "a1")])));
        assert_ne!(a, key(&base, "mathlib", "r1", &pins(&[("batteries", "b2"), ("aesop", "a1")])));
        assert_ne!(a, key(&[2; 32], "mathlib", "r1", &pins(&[("batteries", "b1"), ("aesop", "a1")])));
        let manifest = r#"{"packages": [{"name": "batteries", "rev": "b1", "type": "git"}, {"name": "local", "type": "path"}]}"#;
        assert_eq!(pinned(manifest).unwrap(), pins(&[("batteries", "b1")]));
    }

    /// release/cache-key.py computes the same key: its VECTOR.
    #[test]
    fn key_matches_cache_key_py() {
        let pins = |p: &[(&str, &str)]| p.iter().map(|(n, r)| (n.to_string(), r.to_string())).collect::<Vec<_>>();
        let k = key_of("test-build", &[1; 32], "mathlib", "r1", &pins(&[("batteries", "b1"), ("aesop", "a1")]));
        assert_eq!(crate::artifact::hex(&k), "75b4caedf709636bf27b93b018e90536272e9fc8cae1b3a327e5303a40b54a33");
    }
}
