//! Partial artifacts, the leap cache's base tier: an artifact whose file ends at its first theorem-proof node
//! ([`cut`]). The artifact format puts the Constants section's proof nodes, the Kernel section, the ColdEntries
//! section and the Ilean section last (`artifact::FILE_ORDER`), so the prefix holds everything an importing build reads but
//! theorem proofs, the kernel's declarations, cold entries and references; the rest, the artifact's deferred suffix, is a frame of the archive's
//! deferred pack on the server. `leap cache get` writes a partial artifact at its place in the user's store with its
//! record beside the store (`partial/HASH.json`, [`Record`]), from the archive, whose SHA-256 the server's `.sha256`
//! names: the record binds the artifact, its cut and the digests of its prefix and suffix. The record admits the prefix
//! wherever a hard link puts it (a build's store, a dependency set's, `artifact::recorded_cut`), and stays when the
//! artifact is completed. A reader of a deferred part completes the artifact first ([`complete`]): the suffix fetched
//! and checked against the record, the whole file checked against the artifact's hash, and renamed over the partial
//! file in the user's store as a new inode, so that what a reader mapped of the partial file, and its other links, stay
//! as they were. A completion that fails ends the process with [`EXIT`] ([`fatal`]): a cache failure, no verdict on the
//! Lean input, which the build's supervisor and the language server report as such.
use crate::artifact::{Artifact, Hash, Section};
use std::path::{Path, PathBuf};

/// Where an artifact's deferred suffix is: `len` bytes from `offset` of a frame of the deferred pack at `url`, the frame
/// `frame` bytes of the pack from `frame_at` (an independent zstd frame).
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct Deferred {
    pub url: String,
    pub frame_at: u64,
    pub frame: u64,
    pub offset: u64,
    pub len: u64,
}

/// A partial artifact's record: its cut, the BLAKE3 of its prefix and of its suffix, and where the suffix is.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct Record {
    pub cut: u64,
    pub prefix: String,
    pub suffix: String,
    pub deferred: Deferred,
    /// The extensions whose entries the artifact's ColdEntries section holds, as its module data names them
    /// (`ModuleData::cold_entries_exts`): none when it does not, an empty list when it holds none.
    pub cold_exts: Option<Vec<String>>,
    /// Where the artifact's kernel section is by itself ([`super::singles`]), which adds the module to a kernel image without its proofs.
    pub kernel: Option<KernelPiece>,
}

/// The piece that has a kernel section by itself: `len` bytes from `at` of the file at `url`, of `total` bytes.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(crate) struct KernelPiece {
    pub url: String,
    pub total: u64,
    pub at: u64,
    pub len: u64,
}

/// Why an artifact could not be completed: no verdict on the Lean input, a cache failure the build reports as such. It
/// names the artifact's module, when its header was read, and the theorem whose proof was to be read, when known.
#[derive(Clone, Debug)]
pub(crate) struct CacheError {
    pub artifact: Hash,
    pub module: Option<String>,
    pub theorem: Option<String>,
    pub cause: String,
}

/// What the first line of a cache failure's message begins with ([`fatal`]), by which the build's supervisor, `leap
/// build` and the language server find it in a process's error output.
pub(crate) const MESSAGE: &str = "error: the leap cache: ";

/// The beginning of the message a process leaves when it ends at a limit ([`at_limit`]).
const LIMIT_MESSAGE: &str = "error: leap reached a limit of this system: ";

impl std::fmt::Display for CacheError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let module = self.module.as_deref().map_or_else(|| format!("artifact {}", crate::artifact::hex(&self.artifact)),
            |m| format!("module {m} (artifact {})", crate::artifact::hex(&self.artifact)));
        let theorem = self.theorem.as_deref().map_or_else(String::new, |t| format!(", for the proof of theorem {t},"));
        write!(f, "{}{module} is not complete here{theorem} and could not be completed: {}; \
                   `leap cache get --full` downloads every artifact whole", &MESSAGE["error: ".len()..], self.cause)
    }
}

/// The exit status of a process that ended on a cache failure ([`fatal`], [`refused`]).
pub(crate) const EXIT: i32 = 76;

/// The file of a build process's recovery directory (`LEAP_BUILD_RECOVERY`) where [`fatal`] leaves its message.
pub(crate) const FAILURE_FILE: &str = "cache-failure.txt";

/// The variable naming the file where [`fatal`] leaves its message for the process that supervises this one: the
/// build's supervisor ([`FAILURE_FILE`] in its recovery directory), the language server's watchdog.
pub(crate) const FAILURE_VAR: &str = "LEAP_CACHE_FAILURE";

/// The files where [`fatal`] leaves its message and records its artifact, when this process's are not the ones
/// [`FAILURE_VAR`] and [`EVICT_VAR`] name: a language server's worker forked from its template, which another worker
/// started.
static FAILURE_FILE_OF: std::sync::Mutex<Option<(PathBuf, PathBuf)>> = std::sync::Mutex::new(None);

/// Leave the message of a cache failure this process ends on in `file`, and its artifact in `evict` ([`fatal`]).
pub(crate) fn report_failures_to(file: PathBuf, evict: PathBuf) {
    *FAILURE_FILE_OF.lock().unwrap_or_else(|e| e.into_inner()) = Some((file, evict));
}

/// End the process on the cache failure `e`: its message in this process's failure file ([`report_failures_to`], else
/// [`FAILURE_VAR`]'s), its artifact recorded for the command that evicts it ([`EVICT_VAR`]), which tells of it, else its
/// message on standard error, beginning with [`MESSAGE`], and the exit status [`EXIT`]. The process
/// exits at once, without unwinding: no Lean code catches a cache failure, and no stand-in or cache entry is made of the
/// module.
pub(crate) fn fatal(e: &CacheError) -> ! {
    fatal_all(std::slice::from_ref(e))
}

/// [`fatal`] on the first of the cache failures `errors`, recording the artifact of each for the command that evicts
/// them ([`EVICT_VAR`]): failures a batch of completions met together, so that one run again builds all their modules.
pub(crate) fn fatal_all(errors: &[CacheError]) -> ! {
    let failures: Vec<Failed> = errors.iter()
        .map(|e| Failed { artifact: crate::artifact::hex(&e.artifact), module: e.module.clone(), cause: e.cause.clone(), message: format!("error: {e}"), refused: false, limit: false }).collect();
    end(&failures)
}

/// End the process as [`fatal`] does, on the artifact `artifact`, of `module` when known, which is no part of one but cannot be used,
/// because of `cause`: its file cannot be read or has other bytes, or the kernel refuses its section. The command that
/// runs this build removes it from the user's cache ([`forget`]) and runs again.
pub(crate) fn refused(artifact: &Hash, module: Option<&str>, cause: &str) -> ! {
    refused_all(&[(*artifact, module.map(str::to_owned), cause.to_owned())])
}

/// [`refused`] on the first of the artifacts `artifacts`, each with its module and the cause, recording them all, so that
/// one run again builds all their modules.
pub(crate) fn refused_all(artifacts: &[(Hash, Option<String>, String)]) -> ! {
    let failures: Vec<Failed> = artifacts.iter().map(|(artifact, module, cause)| {
        let artifact = crate::artifact::hex(artifact);
        let of = module.as_ref().map_or_else(|| format!("artifact {artifact}"), |m| format!("module {m} (artifact {artifact})"));
        let message = format!("{MESSAGE}{of} cannot be used: {cause}");
        Failed { artifact, module: module.clone(), cause: cause.clone(), message, refused: true, limit: false }
    }).collect();
    end(&failures)
}

/// End the process at a limit of the process or the system ([`leap_sys::mmap::unless_limit`]), as [`fatal`] does: the command that runs
/// this build ends with what `cause` tells the user. It says nothing of the artifact that was read, which stays in the user's cache.
pub(crate) fn at_limit(cause: String) -> ! {
    end(&[Failed { artifact: String::new(), module: None, message: format!("{LIMIT_MESSAGE}{cause}"), cause, refused: false, limit: true }])
}

/// End the process on the cache failures `failures`, told and recorded as [`fatal`] says.
fn end(failures: &[Failed]) -> ! {
    use std::io::Write;
    let message = &failures.first().expect("a cache failure").message;
    let own = FAILURE_FILE_OF.lock().ok().and_then(|f| f.clone());
    let file = own.as_ref().map(|(f, _)| f.clone()).or_else(|| std::env::var_os(FAILURE_VAR).map(PathBuf::from));
    if let Some(file) = file {
        let _ = std::fs::write(&file, message);
    }
    // The command that set it evicts the artifacts and runs again, and tells of them, or of the failure when it stands; a
    // failure to record them leaves the failure to this process's message.
    let recorded = own.map(|(_, e)| e.into_os_string()).or_else(|| std::env::var_os(EVICT_VAR)).is_some_and(|file| {
        failures.iter().all(|f| record_failure(Path::new(&file), f).is_ok())
    });
    let _ = std::io::stdout().flush();
    if !recorded { let _ = writeln!(std::io::stderr(), "{message}"); }
    leap_sys::process::exit_now(EXIT)
}

/// The variable naming the file where [`fatal`] records the artifact it could not complete, for the outermost command
/// of a build ([`EVICT_VAR`]'s setter), which evicts it from the user's store ([`evict`]) and runs again: the module then
/// builds from source, as the build would without the cache. The processes the command starts inherit it.
pub(crate) const EVICT_VAR: &str = "LEAP_CACHE_EVICT";

/// The mark beside the failures' file `file` ([`EVICT_VAR`]) that a build which restored modules over a baseline ended on
/// a module it could not restore ([`restart_without_baselines`]), whose name it holds.
fn baseline_mark(file: &Path) -> PathBuf {
    let mut mark = file.as_os_str().to_owned();
    mark.push(".baseline");
    mark.into()
}

/// Whether this build may restore modules over a baseline: a command runs it again without one if it must
/// ([`restart_without_baselines`]), and has not yet.
pub(crate) fn may_take_baselines() -> bool {
    std::env::var_os(EVICT_VAR).is_some_and(|file| !baseline_mark(Path::new(&file)).exists())
}

/// End this build, which restored modules over a baseline ([`may_take_baselines`]) and could not restore `module`, so
/// that the command that started it runs it again over the present artifacts alone.
pub(crate) fn restart_without_baselines(module: &str) -> ! {
    let mark = baseline_mark(Path::new(&std::env::var_os(EVICT_VAR).expect("a build over a baseline is run again")));
    std::fs::write(&mark, module).unwrap_or_else(|e| super::output::fatal(format_args!("write {}", mark.display()), e));
    leap_sys::process::exit_now(EXIT)
}

/// The module that a build over a baseline ended on ([`restart_without_baselines`]), if one did, whose command records
/// its failures in `file`.
pub(crate) fn baseline_failed(file: &Path) -> Option<String> {
    std::fs::read_to_string(baseline_mark(file)).ok()
}

/// Remove the failures' file `file` ([`EVICT_VAR`]) and its mark, at the command's end.
pub(crate) fn forget_failures(file: &Path) {
    let _ = std::fs::remove_file(file);
    let _ = std::fs::remove_file(baseline_mark(file));
}

/// A cache failure [`fatal`] or [`refused`] recorded ([`EVICT_VAR`]).
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(crate) struct Failed {
    pub artifact: String,
    pub module: Option<String>,
    pub cause: String,
    pub message: String,
    /// Whether the artifact cannot be used as it is ([`refused`]), rather than not be completed.
    pub refused: bool,
    /// Whether the process or the system had no more of something ([`at_limit`]): no artifact is meant, and the build ends.
    pub limit: bool,
}

/// Append `failed` to the file `file` of recorded failures, one JSON line each, under its lock.
fn record_failure(file: &Path, failed: &Failed) -> std::io::Result<()> {
    use std::io::Write;
    let mut f = std::fs::OpenOptions::new().create(true).append(true).open(file)?;
    f.lock()?;
    f.write_all(format!("{}\n", serde_json::to_string(failed).expect("a failure")).as_bytes())
}

/// The failures recorded in `file` ([`record_failure`]), which it then forgets.
pub(crate) fn take_failures(file: &Path) -> Result<Vec<Failed>, String> {
    read_failures(file, true)
}

/// The failures recorded in `file` ([`record_failure`]), forgotten with `take`; else kept for the other readers of a
/// file that a process they share recorded its failures in (a language server's template's).
pub(crate) fn read_failures(file: &Path, take: bool) -> Result<Vec<Failed>, String> {
    let f = match std::fs::OpenOptions::new().read(true).write(true).open(file) {
        Ok(f) => f,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(format!("{}: {e}", file.display())),
    };
    f.lock().map_err(|e| format!("{}: {e}", file.display()))?;
    let text = std::io::read_to_string(&f).map_err(|e| format!("{}: {e}", file.display()))?;
    if take { f.set_len(0).map_err(|e| format!("{}: {e}", file.display()))?; }
    text.lines().map(|l| serde_json::from_str(l).map_err(|e| format!("{}: {e}", file.display()))).collect()
}

/// What evicting an artifact found ([`evict`], [`forget`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Eviction {
    /// The artifact is marked evicted, by this eviction or another's, or removed: its module builds from source.
    Marked,
    /// The artifact is whole in the store, or gone from it: another process completed, rebuilt or removed it.
    Settled,
    /// Its mark cannot be written, or it cannot be removed (a read-only cache): the artifact stays as it is.
    Stuck,
}

/// The failures recorded in `file`, a language server's template's, which other workers of it read too
/// ([`read_failures`]), recorded as this process's own ([`EVICT_VAR`]'s file, or [`report_failures_to`]'s): whether
/// there were any, which the command that set it evicts.
pub(crate) fn forward_failures(file: &Path) -> bool {
    let own = FAILURE_FILE_OF.lock().ok().and_then(|f| f.clone()).map(|(_, e)| e.into_os_string()).or_else(|| std::env::var_os(EVICT_VAR));
    let (Some(own), Ok(failures)) = (own, read_failures(file, false)) else { return false };
    !failures.is_empty() && failures.iter().all(|f| record_failure(Path::new(&own), f).is_ok())
}

/// Evict the partial artifact `hash` of the user's cache `cache`: marked evicted beside its record
/// (`partial/HASH.evicted`), its prefix and record kept. While it stays partial, a lookup of the module whose artifact it
/// is misses ([`evicted`]), and the module builds from source; a build that makes the artifact again puts it whole at its
/// place in the user's store (`user_cache::link`), which the record's other links then become ([`whole`]). A file that is
/// neither the record's prefix nor the whole artifact, which another process may have put there, is forgotten
/// ([`forget`]).
pub(crate) fn evict(cache: &Path, hash: &Hash) -> Result<Eviction, String> {
    let lock = lock(cache, hash)?;
    let path = crate::artifact::path(&cache.join("artifacts"), hash);
    let cut = record(cache, hash)?.map(|r| r.cut);
    if cut.is_none() || std::fs::metadata(&path).map(|m| m.len()).ok() != cut {
        if !is_whole(&path, hash) { return forget_locked(cache, hash, &lock); }
        // The one that could not be completed may be a set's.
        log_eviction(cache, hash)?;
        return Ok(Eviction::Settled);
    }
    let mark = evicted_mark(cache, hash);
    if mark.exists() { return Ok(Eviction::Marked); }
    if std::fs::write(&mark, b"").is_err() { return Ok(Eviction::Stuck); }
    log_eviction(cache, hash)?;
    Ok(Eviction::Marked)
}

/// Remove the artifact `hash`, which cannot be used ([`refused`]), from the user's cache `cache`: the file at its place, or
/// the link there, not what that names. A lookup of the module misses, and what the build makes of it takes the place, and
/// that of the links that sets have to the file ([`given_up`]): it may be one of those that cannot be used.
fn forget(cache: &Path, hash: &Hash) -> Result<Eviction, String> {
    forget_locked(cache, hash, &lock(cache, hash)?)
}

/// [`forget`], under the artifact's lock.
fn forget_locked(cache: &Path, hash: &Hash, _lock: &super::cache::ExclusiveLock) -> Result<Eviction, String> {
    log_eviction(cache, hash)?;
    match std::fs::remove_file(crate::artifact::path(&cache.join("artifacts"), hash)) {
        Ok(()) => Ok(Eviction::Marked),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(Eviction::Settled),
        Err(_) => Ok(Eviction::Stuck),
    }
}

/// Whether the file at `path`, no link, is the whole artifact `hash`, each of its bytes checked.
pub(crate) fn is_whole(path: &Path, hash: &Hash) -> bool {
    std::fs::symlink_metadata(path).is_ok_and(|m| m.is_file()) && Artifact::map(path, hash).is_ok_and(|a| !a.is_partial() && a.verify().is_ok())
}

/// Count the eviction of the artifact `hash` ([`evictions`]): what a build chose from the cache before (a dependency set it
/// remembers) may hold it, and the count makes it choose again.
fn log_eviction(cache: &Path, hash: &Hash) -> Result<(), String> {
    let log = records(cache).join(EVICTIONS);
    let mut f = std::fs::OpenOptions::new().create(true).append(true).open(&log).map_err(|e| format!("{}: {e}", log.display()))?;
    std::io::Write::write_all(&mut f, format!("{}\n", crate::artifact::hex(hash)).as_bytes()).map_err(|e| format!("{}: {e}", log.display()))
}

/// The mark of the evicted partial artifact `hash` of the user's cache `cache` ([`evict`]).
fn evicted_mark(cache: &Path, hash: &Hash) -> PathBuf {
    records(cache).join(format!("{}.evicted", crate::artifact::hex(hash)))
}

/// Whether the artifact `hash` at `stored` in the user's store is a partial artifact that was evicted ([`evict`]): a lookup
/// of its module misses.
pub(crate) fn evicted(hash: &Hash, stored: &Path) -> bool {
    let cache = crate::artifact::user_cache();
    if !evicted_mark(&cache, hash).exists() { return false; }
    record(&cache, hash).ok().flatten().is_some_and(|r| std::fs::metadata(stored).is_ok_and(|m| m.len() == r.cut))
}

/// The log of the evictions from the user's store ([`evict`]), in its records' directory.
const EVICTIONS: &str = "evictions";

/// The artifacts the user's cache `cache` gave up ([`evict`], [`forget`]), of which a set may hold a link to the file it had:
/// none, as a rule.
pub(crate) fn given_up(cache: &Path) -> std::collections::BTreeSet<Hash> {
    if evictions(cache) == 0 { return Default::default(); }
    let text = std::fs::read_to_string(records(cache).join(EVICTIONS)).unwrap_or_default();
    text.lines().filter_map(|l| crate::artifact::of_hex(l).ok()).collect()
}

/// How many evictions the user's cache `cache` has seen ([`evict`]): an input of what a build remembers it chose from
/// the cache, which an eviction changes.
pub(crate) fn evictions(cache: &Path) -> u64 {
    std::fs::metadata(records(cache).join(EVICTIONS)).map_or(0, |m| m.len())
}

/// Evict the artifacts of the failures recorded in `file` ([`take_failures`], [`evict`], [`forget`]) that `retried` does not hold yet,
/// telling of each marked one with `tell`: whether any was evicted or settled, which `retried` then holds, so that
/// running again makes progress; else the message of the last failure, which stands. Each artifact counts once, so that
/// running again ends. A limit ([`at_limit`]) stands at once, and nothing is evicted.
pub(crate) fn evict_failed(file: &Path, retried: &mut std::collections::BTreeSet<String>, tell: impl FnMut(&str)) -> Result<(), Option<String>> {
    let failures = take_failures(file).map_err(|e| Some(format!("error: the leap cache: {e}")))?;
    evict_failures(&failures, retried, tell)
}

/// [`evict_failed`] of the failures `failures`.
pub(crate) fn evict_failures(failures: &[Failed], retried: &mut std::collections::BTreeSet<String>, mut tell: impl FnMut(&str)) -> Result<(), Option<String>> {
    if let Some(f) = failures.iter().find(|f| f.limit) { return Err(Some(f.message.clone())); }
    let cache = crate::artifact::user_cache();
    let mut progress = false;
    for f in failures {
        if retried.contains(&f.artifact) { continue; }
        let Ok(hash) = crate::artifact::of_hex(&f.artifact) else { continue };
        match if f.refused { forget(&cache, &hash) } else { evict(&cache, &hash) } {
            Ok(Eviction::Marked) => {
                let module = f.module.as_deref().map_or_else(String::new, |m| format!("{m} "));
                let why = if f.refused { "cannot be used" } else { "could not be completed" };
                tell(&format!("the leap cache: {module}(artifact {}) {why} ({}): building it from source", f.artifact, f.cause));
            }
            Ok(Eviction::Settled) => {}
            Ok(Eviction::Stuck) | Err(_) => continue,
        }
        retried.insert(f.artifact.clone());
        progress = true;
    }
    if progress { Ok(()) } else { Err(failures.last().map(|f| f.message.clone())) }
}

/// The message a process left in its error output `text` when it ended on a cache failure ([`fatal`]) or at a limit ([`at_limit`]).
pub(crate) fn failure_in(text: &str) -> Option<&str> {
    text.lines().rev().find(|l| l.starts_with(MESSAGE) || l.starts_with(LIMIT_MESSAGE))
}

/// Check `bytes`, the prefix of the partial artifact `hash` its record names ([`crate::artifact::Artifact::check_prefix`]).
pub(crate) fn check_prefix(bytes: &[u8], hash: &Hash, record: &Record) -> Result<(), String> {
    if blake3::hash(bytes).to_hex().as_str() != record.prefix { return Err("not the prefix its record names".into()); }
    let cut = usize::try_from(record.cut).map_err(|_| "a cut past memory")?;
    Artifact::check_prefix(bytes, hash, cut, super::const_section::ConstSectionLayout::proof_nodes_at)
}

/// Where the artifact `a`'s deferred suffix begins: its Constants section's first theorem-proof node, which the Kernel,
/// ColdEntries and Ilean sections follow to the end of the file.
pub(crate) fn cut(a: &Artifact) -> Result<usize, String> {
    let (at, len, _) = a.place(Section::Constants)?;
    let proofs = super::const_section::ConstSectionLayout::proof_nodes_at(a.section_lazy(Section::Constants)?, len)?;
    assert!(proofs <= len, "proof nodes within the Constants section");
    Ok(at + proofs)
}

/// The directory of partial artifacts' records in the user's cache `cache`.
pub(crate) fn records(cache: &Path) -> PathBuf {
    cache.join("partial")
}

/// The record of the artifact `hash` that `leap cache get` wrote partial in the user's cache `cache`, which stays when
/// it is completed: none for an artifact that came whole.
pub(crate) fn record(cache: &Path, hash: &Hash) -> Result<Option<Record>, String> {
    let path = crate::artifact::partial_record(cache, hash);
    let bytes = match std::fs::read(&path) {
        Ok(bytes) => bytes,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(format!("{}: {}", path.display(), leap_sys::mmap::unless_limit(e))),
    };
    serde_json::from_slice(&bytes).map(Some).map_err(|e| format!("{}: {e}", path.display()))
}

/// A name for a file written beside its place in `dir` and renamed into it, of the artifact `hash`: one of its own in
/// this process, so that two writers of the same artifact never share one.
fn temp(dir: &Path, what: &str, hash: &Hash) -> PathBuf {
    dir.join(format!(".{what}-{}-{}", crate::artifact::hex(hash), leap_sys::fs::unique_name()))
}

/// Write `record`, the record of the partial artifact `hash`, into the user's cache `cache`, replacing it by rename.
pub(crate) fn write(cache: &Path, hash: &Hash, record: &Record) -> Result<(), String> {
    let dir = records(cache);
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let path = dir.join(format!("{}.json", crate::artifact::hex(hash)));
    let temp = temp(&dir, "record", hash);
    let written = std::fs::write(&temp, serde_json::to_vec(record).expect("a record")).and_then(|()| std::fs::rename(&temp, &path));
    if let Err(e) = written {
        let _ = std::fs::remove_file(&temp);
        return Err(format!("{}: {e}", path.display()));
    }
    Ok(())
}

/// The lock on the artifact `hash` in the user's cache `cache`, under which its place in the store changes: one
/// completion or admission of it at a time.
fn lock(cache: &Path, hash: &Hash) -> Result<super::cache::ExclusiveLock, String> {
    let dir = records(cache);
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let lock = dir.join(format!("{}.lock", crate::artifact::hex(hash)));
    super::cache::lock_exclusive_path(&lock, false).map_err(|e| format!("{}: {e}", lock.display()))
}

/// Admit the prefix at `staged` of the partial artifact `hash`, whose record is `record`, into the user's cache `cache`
/// (`leap cache get`): the record, then the prefix, at the artifact's place in the store, unless the store has the
/// artifact, a prefix or whole, which it keeps: a whole artifact never goes back to a prefix.
pub(crate) fn admit(cache: &Path, hash: &Hash, record: &Record, staged: &Path) -> Result<(), String> {
    let _lock = lock(cache, hash)?;
    let path = crate::artifact::path(&cache.join("artifacts"), hash);
    if path.try_exists().map_err(|e| format!("{}: {e}", path.display()))? { return Ok(()); }
    write(cache, hash, record)?;
    std::fs::create_dir_all(path.parent().expect("the store")).map_err(|e| format!("{}: {e}", path.display()))?;
    step(true)?;
    // Linked, not renamed: a build stores the artifact whole without the lock, and a link never replaces it.
    match std::fs::hard_link(staged, &path) {
        Err(e) if e.kind() != std::io::ErrorKind::AlreadyExists => Err(format!("{}: {e}", path.display())),
        _ => Ok(()),
    }
}

/// A place between two changes to the user's cache, where the process may end or another change it: a test does either there
/// ([`tests::at_steps`]). `locked` when an artifact's lock is held.
#[cfg(not(test))]
#[inline(always)]
pub(crate) fn step(_locked: bool) -> Result<(), String> { Ok(()) }
#[cfg(test)]
pub(crate) fn step(locked: bool) -> Result<(), String> { tests::at_step(locked) }

/// The variable that forbids this process and those it starts to download from the leap cache (`--offline`,
/// `--no-cache`): a deferred part it needs is then a cache failure.
pub(crate) const NO_FETCH_VAR: &str = "LEAP_NO_CACHE_FETCH";

/// Whether this process may download a deferred part ([`NO_FETCH_VAR`]).
fn fetch_allowed() -> Result<(), String> {
    match std::env::var_os(NO_FETCH_VAR) {
        Some(_) => Err("this build does not download from the leap cache (--offline or --no-cache)".into()),
        None => Ok(()),
    }
}

/// By deferred pack, why a fetch of it by this process failed, after which none of it is tried again ([`fetch_frame`]).
static FETCH_FAILED: std::sync::Mutex<Vec<(String, String)>> = std::sync::Mutex::new(Vec::new());

/// The decompressed frame of the deferred pack that `d` names, fetched by range: refused when this process may not
/// download ([`fetch_allowed`]) or a fetch from the pack failed before, so that completions from a pack that cannot be
/// fetched fail at once.
fn fetch_frame(d: &Deferred) -> Result<Vec<u8>, String> {
    fetch_allowed()?;
    let failed = |url: &str| FETCH_FAILED.lock().unwrap_or_else(|e| e.into_inner()).iter().find(|(u, _)| u == url).map(|(_, c)| c.clone());
    if let Some(cause) = failed(&d.url) { return Err(cause); }
    let compressed = fetch_range(&d.url, d.frame_at, d.frame).inspect_err(|cause| {
        FETCH_FAILED.lock().unwrap_or_else(|e| e.into_inner()).push((d.url.clone(), cause.clone()));
    })?;
    decode_frame(&d.url, &compressed)
}

/// curl for a download from the leap cache's server: by HTTP alone, also where it redirects, and given up when it stalls. Its URL goes last, after
/// a `--`: one that a record names is no option.
pub(super) fn curl() -> std::process::Command {
    let mut curl = std::process::Command::new("curl");
    let stalled = stalled_after();
    curl.args(["--proto", "=http,https", "--proto-redir", "=http,https", "--max-redirs", "5", "--connect-timeout", stalled,
        "--speed-limit", "1", "--speed-time", stalled, "--show-error", "--location"]);
    curl
}

/// For how many seconds a download may bring nothing before it is given up.
const STALLED: &str = "30";
#[cfg(not(test))]
pub(super) fn stalled_after() -> &'static str { STALLED }
/// A test's own, for the download that is started now, which may be to stall.
#[cfg(test)]
pub(super) fn stalled_after() -> &'static str { tests::stalled_after() }
/// How often [`fetch_range`] asks; how long it waits after the first time, twice as long after the second, unless the server says how long;
/// and the longest that it waits for a server.
const RANGE_ATTEMPTS: u32 = 3;
const RANGE_WAIT: std::time::Duration = std::time::Duration::from_millis(if cfg!(test) { 5 } else { 1000 });
const RANGE_LONGEST: std::time::Duration = std::time::Duration::from_secs(120);

/// The bytes `at..at + len` of `url`, by an HTTP range request, however slow, but given up when it stalls ([`stalled_after`]), and made again when
/// that or a failure of the server or the connection ends it.
fn fetch_range(url: &str, at: u64, len: u64) -> Result<Vec<u8>, String> {
    let mut attempt = 0;
    loop {
        let (error, wait) = match request_range(url, at, len) {
            Ok(bytes) => return Ok(bytes),
            Err(failed) => failed,
        };
        attempt += 1;
        let Some(wait) = wait.filter(|_| attempt < RANGE_ATTEMPTS) else { return Err(error) };
        std::thread::sleep(wait.max(RANGE_WAIT * attempt));
    }
}

/// [`fetch_range`] by one request: an error with how long to wait at least before another request, none when that is no use.
fn request_range(url: &str, at: u64, len: u64) -> Result<Vec<u8>, (String, Option<std::time::Duration>)> {
    let mut curl = curl();
    // Without retries of curl's own, also where the user's configuration of curl asks for them: it would write the range again after what it has
    // written of it.
    curl.args(["--silent", "--fail", "--no-buffer", "--retry", "0", "--dump-header", "/dev/stderr", "--range"])
        .arg(format!("{at}-{}", at + len - 1))
        .args(["--", url]);
    // Nothing is set up in the child, whose start would otherwise fork this process and copy its page tables: 40 ms for one with
    // Mathlib loaded, and a search makes hundreds of requests. A `curl` that outlives this process ends at its closed pipe with the
    // next bytes that come, which it doesn't hold back (`--no-buffer`), or when it stalls.
    let out = curl.output().map_err(|e| (format!("curl: {e}"), None))?;
    if !out.status.success() {
        let said = String::from_utf8_lossy(&out.stderr);
        // What curl says itself, and the last answer's head: those before it are redirections and a proxy's.
        let (error, heads): (Vec<&str>, Vec<&str>) = said.lines().partition(|l| l.starts_with("curl: "));
        let last = heads.iter().rposition(|l| l.starts_with("HTTP/")).unwrap_or(heads.len());
        return Err((format!("{url}: {} ({})", error.join(" "), out.status), again_after(&heads[last..])));
    }
    if out.stdout.len() as u64 != len {
        // Fewer are an answer without a length that broke off; more are another answer than the range, which a server gives each time.
        let again = ((out.stdout.len() as u64) < len).then_some(std::time::Duration::ZERO);
        return Err((format!("{url}: {} bytes for the range of {len}", out.stdout.len()), again));
    }
    Ok(out.stdout)
}

/// How long to wait at least before a request is made again that failed after the answer with the head `head`, empty without an answer:
/// what its `Retry-After` says in seconds. None when the server refuses the request itself, or for longer than [`RANGE_LONGEST`].
fn again_after(head: &[&str]) -> Option<std::time::Duration> {
    let status = head.first().and_then(|l| l.split_ascii_whitespace().nth(1)).unwrap_or("");
    if status.starts_with('4') && !matches!(status, "408" | "429") { return None; }
    let after = head.iter().filter_map(|l| l.split_once(':')).find(|(name, _)| name.eq_ignore_ascii_case("retry-after"));
    let wait = std::time::Duration::from_secs(after.and_then(|(_, seconds)| seconds.trim().parse().ok()).unwrap_or(0));
    (wait <= RANGE_LONGEST).then_some(wait)
}

/// The decompressed frame `compressed` of the deferred pack at `url`.
fn decode_frame(url: &str, compressed: &[u8]) -> Result<Vec<u8>, String> {
    let mut decoder = zstd::stream::read::Decoder::new(compressed).map_err(|e| format!("{url}: {e}"))?;
    decoder.window_log_max(super::dependency_cache::WINDOW_LOG).map_err(|e| format!("{url}: {e}"))?;
    let mut bytes = Vec::new();
    std::io::Read::read_to_end(&mut decoder, &mut bytes).map_err(|e| format!("{url}: a frame of the deferred pack: {e}"))?;
    Ok(bytes)
}

/// The artifact `hash` of the user's cache `cache` complete at its place in the user's store: as it is when complete,
/// else its deferred suffix fetched, checked and joined to its prefix, the whole checked against `hash` and renamed
/// over the partial file. The prefix is the store's, or `prefix_from`'s, a link of it elsewhere (a dependency set's), when
/// the store has none. Its path.
pub(crate) fn complete(cache: &Path, hash: &Hash, prefix_from: &Path) -> Result<PathBuf, CacheError> {
    let _lock = lock(cache, hash).map_err(|cause| CacheError { artifact: *hash, module: None, theorem: None, cause })?;
    complete_locked(cache, hash, prefix_from, fetch_frame)
}

/// [`complete`] under the artifact's lock ([`lock`]), `frame` giving the decompressed frame of the deferred pack a
/// record names.
fn complete_locked<F: AsRef<[u8]>>(cache: &Path, hash: &Hash, prefix_from: &Path, frame: impl FnOnce(&Deferred) -> Result<F, String>) -> Result<PathBuf, CacheError> {
    let fail = |cause: String| CacheError { artifact: *hash, module: None, theorem: None, cause };
    let store = cache.join("artifacts");
    let path = crate::artifact::path(&store, hash);
    let Some(record) = record(cache, hash).map_err(&fail)? else {
        return Err(fail(format!("{}: no record of a partial artifact", path.display())));
    };
    let len = |p: &Path| match std::fs::metadata(p) {
        Ok(m) => Ok(Some(m.len())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(fail(format!("{}: {e}", p.display()))),
    };
    let source = match len(&path)? {
        // A completion renamed the whole over the prefix, which only a verified whole replaces.
        Some(n) if n != record.cut => {
            Artifact::map(&path, hash).map_err(|e| fail(format!("neither the partial artifact its record names nor complete: {e}")))?;
            return Ok(path);
        }
        Some(_) => path.clone(),
        None => prefix_from.to_path_buf(),
    };
    let prefix = std::fs::read(&source).map_err(|e| fail(format!("{}: {e}", source.display())))?;
    let module = Artifact::head(&prefix).ok().map(|h| h.module);
    let fail = |cause: String| CacheError { artifact: *hash, module: module.clone(), theorem: None, cause };
    if prefix.len() as u64 != record.cut || blake3::hash(&prefix).to_hex().as_str() != record.prefix {
        return Err(fail(format!("{}: not the partial artifact its record names", source.display())));
    }
    let d = &record.deferred;
    let bytes = frame(d).map_err(&fail)?;
    let bytes = bytes.as_ref();
    let suffix = usize::try_from(d.offset).ok().zip(usize::try_from(d.len).ok())
        .and_then(|(at, len)| bytes.get(at..at.checked_add(len)?))
        .ok_or_else(|| fail(format!("{}: the frame holds no bytes {}..+{}", d.url, d.offset, d.len)))?;
    if blake3::hash(suffix).to_hex().as_str() != record.suffix {
        return Err(fail(format!("{}: the deferred suffix is not the one its record names", d.url)));
    }
    std::fs::create_dir_all(&store).map_err(|e| fail(format!("{}: {e}", store.display())))?;
    let temp = temp(&store, "complete", hash);
    let written = (|| {
        let mut file = std::fs::File::create(&temp).map_err(|e| e.to_string())?;
        std::io::Write::write_all(&mut file, &prefix).map_err(|e| e.to_string())?;
        std::io::Write::write_all(&mut file, suffix).map_err(|e| e.to_string())?;
        file.sync_all().map_err(|e| e.to_string())?;
        Artifact::map(&temp, hash).and_then(|a| a.verify())?;
        step(true)?;
        std::fs::rename(&temp, &path).map_err(|e| format!("{}: {e}", path.display()))
    })();
    if let Err(e) = written {
        let _ = std::fs::remove_file(&temp);
        return Err(fail(format!("{}: {e}", temp.display())));
    }
    Ok(path)
}

/// Complete the partial artifacts among `hashes` in the user's cache `cache` (`leap cache get --full`, a workspace's
/// dependency set's, the sections a kernel image is written from): the frames of the deferred packs their records name
/// downloaded once each, a run of frames adjacent in a pack by one range request, one run after another, each frame
/// decompressed once, the frames of a run in parallel, and the artifacts completed from them. How many it completed.
pub(crate) fn complete_all(cache: &Path, hashes: &[Hash]) -> Result<usize, CacheError> {
    complete_batch(cache, hashes, false)
}

/// Unlike an arbitrary set of modules, every hash requested by the decoder must have a record.
pub(super) fn complete_requested(cache: &Path, hashes: &[Hash]) -> Result<(), CacheError> {
    complete_batch(cache, hashes, true).map(|_| ())
}

fn complete_batch(cache: &Path, hashes: &[Hash], require_records: bool) -> Result<usize, CacheError> {
    let fail = |hash: &Hash, cause: String| CacheError { artifact: *hash, module: None, theorem: None, cause };
    // By pack, by frame, the artifacts still partial.
    let mut by_pack: std::collections::BTreeMap<String, std::collections::BTreeMap<(u64, u64), Vec<Hash>>> = Default::default();
    let hashes: std::collections::BTreeSet<&Hash> = hashes.iter().collect();
    for hash in hashes {
        let Some(record) = record(cache, hash).map_err(|e| fail(hash, e))? else {
            if require_records {
                return Err(fail(hash, "no record of a partial artifact in the user's cache".into()));
            }
            continue;
        };
        let path = crate::artifact::path(&cache.join("artifacts"), hash);
        let len = std::fs::metadata(&path).map_err(|e| fail(hash, format!("{}: {e}", path.display())))?.len();
        if len == record.cut {
            let d = record.deferred;
            by_pack.entry(d.url).or_default().entry((d.frame_at, d.frame)).or_default().push(*hash);
        }
    }
    let mut completed = 0;
    for (url, frames) in by_pack {
        for run in frame_runs(frames) {
            let first = run[0].1[0];
            fetch_allowed().map_err(|e| fail(&first, e))?;
            let (start, end) = (run[0].0.0, run.last().map(|&((at, len), _)| at + len).expect("a run's frame"));
            let range = temp(&records(cache), "frames", &first);
            let downloaded = (|| {
                let mut curl = curl();
                curl.args(["--silent", "--fail", "--retry", "2", "--range"])
                    .arg(format!("{start}-{}", end - 1)).arg("--output").arg(&range).args(["--", &url]);
                leap_sys::process::die_with_parent_cmd(&mut curl);
                let out = curl.output().map_err(|e| format!("curl: {e}"))?;
                if !out.status.success() {
                    return Err(format!("{url}: {} ({})", String::from_utf8_lossy(&out.stderr).trim(), out.status));
                }
                let file = std::fs::File::open(&range).map_err(|e| format!("{}: {e}", range.display()))?;
                let got = file.metadata().map_err(|e| format!("{}: {e}", range.display()))?.len();
                if got != end - start { return Err(format!("{url}: {got} bytes for the range of {}", end - start)); }
                Ok(file)
            })();
            let file = match downloaded {
                Ok(file) => file,
                Err(e) => {
                    let _ = std::fs::remove_file(&range);
                    return Err(fail(&first, e));
                }
            };
            let results = super::par::map(&run, |&((at, len), ref hashes)| -> Result<usize, CacheError> {
                use std::os::unix::fs::FileExt;
                let mut compressed = vec![0; usize::try_from(len).map_err(|_| fail(&hashes[0], format!("{url}: a frame past memory")))?];
                file.read_exact_at(&mut compressed, at - start).map_err(|e| fail(&hashes[0], format!("{url}: {e}")))?;
                let bytes = decode_frame(&url, &compressed).map_err(|e| fail(&hashes[0], e))?;
                for hash in hashes {
                    step(false).map_err(|e| fail(hash, e))?;
                    let _lock = lock(cache, hash).map_err(|e| fail(hash, e))?;
                    let path = crate::artifact::path(&cache.join("artifacts"), hash);
                    complete_locked(cache, hash, &path, |_| Ok(&bytes[..]))?;
                }
                Ok(hashes.len())
            });
            let _ = std::fs::remove_file(&range);
            for result in results { completed += result?; }
        }
    }
    Ok(completed)
}

/// The frames `frames` of a deferred pack (by where each lies, `(at, len)`) in runs, each frame of a run beginning where
/// the one before ends: what one range request fetches.
fn frame_runs<T>(frames: std::collections::BTreeMap<(u64, u64), T>) -> Vec<Vec<((u64, u64), T)>> {
    let mut runs: Vec<Vec<((u64, u64), T)>> = Vec::new();
    for (frame, value) in frames {
        match runs.last_mut() {
            Some(run) if run.last().is_some_and(|&((at, len), _)| at + len == frame.0) => run.push((frame, value)),
            _ => runs.push(vec![(frame, value)]),
        }
    }
    runs
}

/// What the downloads of a workspace brought and is to be completed: a note of its own for each download, which stays as it is until a completion
/// that has read it removes it.
pub(crate) struct ToComplete {
    state: PathBuf,
}

impl ToComplete {
    /// In the workspace's `.lake/leap` directory `state`.
    pub(crate) fn of(state: &Path) -> Self { ToComplete { state: state.to_path_buf() } }

    fn dir(&self) -> PathBuf { self.state.join("to-complete") }

    /// Note the artifacts `hashes`. The note is whole when it is there.
    pub(crate) fn add(&self, hashes: &[Hash]) -> Result<(), String> {
        let (dir, name) = (self.dir(), leap_sys::fs::unique_name().to_string());
        let staged = self.state.join(format!("to-complete-{name}.tmp"));
        let text: String = hashes.iter().map(|hash| crate::artifact::hex(hash) + "\n").collect();
        let result = std::fs::create_dir_all(&dir).and_then(|()| std::fs::write(&staged, text)).and_then(|()| std::fs::rename(&staged, dir.join(name)));
        result.map_err(|e| {
            let _ = std::fs::remove_file(&staged);
            format!("{}: {e}", dir.display())
        })
    }

    fn notes(&self) -> std::io::Result<Vec<PathBuf>> {
        match std::fs::read_dir(self.dir()) {
            Ok(notes) => notes.map(|note| Ok(note?.path())).collect(),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(Vec::new()),
            Err(e) => Err(e),
        }
    }

    /// Whether there is a note, or what may be one, which cannot be read.
    pub(crate) fn is_pending(&self) -> bool { self.notes().map_or(true, |notes| !notes.is_empty()) }

    /// The notes there are now, for the caller to remove once their artifacts are complete, and the artifacts that they name.
    pub(crate) fn read(&self) -> Result<(Vec<PathBuf>, Vec<Hash>), String> {
        let (all, mut notes, mut hashes) = (self.notes().map_err(|e| format!("{}: {e}", self.dir().display()))?, Vec::new(), Vec::new());
        for note in all {
            let text = match std::fs::read_to_string(&note) {
                Ok(text) => text,
                // Another completion removed it.
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                Err(e) => return Err(format!("{}: {e}", note.display())),
            };
            for line in text.lines() { hashes.push(crate::artifact::of_hex(line).map_err(|e| format!("{}: {e}", note.display()))?); }
            notes.push(note);
        }
        Ok((notes, hashes))
    }
}

/// The kernel section of the partial artifact `hash` by itself, under the artifact's name, by which a failure to read it is one of that
/// artifact. It stays when the artifact is completed, as a replay may be about to read it, for [`KERNELS_STAY`].
fn kernel_alone(cache: &Path, hash: &Hash) -> PathBuf { cache.join("kernels").join(format!("{}.kernel", crate::artifact::hex(hash))) }

/// How long after its last use a kernel section by itself goes: no replay takes as long.
const KERNELS_STAY: std::time::Duration = std::time::Duration::from_secs(24 * 3600);

/// The lock under which a kernel section by itself comes into its place, is found there and used again, or goes: held for as long as that takes,
/// and not while anything is downloaded.
fn lock_kernels(cache: &Path) -> Result<super::cache::ExclusiveLock, String> {
    let lock = cache.join("kernels.lock");
    super::cache::lock_exclusive_path(&lock, false).map_err(|e| format!("{}: {e}", lock.display()))
}

/// Remove the kernel sections by themselves that nothing has used for `unused`.
fn remove_kernels(cache: &Path, unused: std::time::Duration) {
    if !cache.join("kernels").exists() { return; }
    let Ok(_lock) = lock_kernels(cache) else { return };
    for file in std::fs::read_dir(cache.join("kernels")).into_iter().flatten().flatten() {
        let is_old = file.metadata().and_then(|m| m.modified()).is_ok_and(|t| t.elapsed().is_ok_and(|age| age > unused));
        if is_old { let _ = std::fs::remove_file(file.path()); }
    }
}

/// `ats` with the kernel sections of partial artifacts that are pieces by themselves ([`KernelPiece`]) downloaded and in their own files, each
/// checked against its hash. One that does not come so stays as it is, past its artifact's end, for [`complete_sections`].
pub(crate) fn kernel_sections_alone(mut ats: Vec<crate::kernel::worker::SectionAt>) -> Vec<crate::kernel::worker::SectionAt> {
    if fetch_allowed().is_err() || crate::elab::lean_meta::cache_base_dir().is_some() { return ats; }
    let cache = crate::artifact::user_cache();
    remove_kernels(&cache, KERNELS_STAY);
    alone(&cache, &mut ats);
    ats
}

pub(super) fn alone(cache: &Path, ats: &mut [crate::kernel::worker::SectionAt]) {
    let dir = cache.join("kernels");
    let mut by_file: std::collections::BTreeMap<(String, u64), Vec<(u64, u64, usize)>> = Default::default();
    let Ok(lock) = lock_kernels(cache) else { return };
    for (i, at) in ats.iter_mut().enumerate() {
        if std::fs::metadata(&at.path).is_ok_and(|m| at.offset.checked_add(at.len).is_some_and(|end| end <= m.len())) { continue; }
        let Some(artifact) = crate::artifact::hash_of(&at.path) else { continue };
        let own = kernel_alone(cache, &artifact);
        // One that another replay left, if it is what it was, used again now.
        if std::fs::read(&own).is_ok_and(|bytes| bytes.len() as u64 == at.len && blake3::hash(&bytes).as_bytes() == &at.hash)
            && std::fs::File::open(&own).and_then(|f| f.set_modified(std::time::SystemTime::now())).is_ok()
        {
            (at.path, at.offset) = (own, 0);
            continue;
        }
        let Some(piece) = record(cache, &artifact).ok().flatten().and_then(|r| r.kernel) else { continue };
        by_file.entry((piece.url, piece.total)).or_default().push((piece.at, piece.len, i));
    }
    drop(lock);
    if by_file.is_empty() || std::fs::create_dir_all(&dir).is_err() { return; }
    for ((url, total), mut places) in by_file {
        places.sort_unstable();
        places.dedup_by_key(|&mut (at, ..)| at);
        let Ok(pieces) = super::stretches::Pieces::at(places.iter().map(|&(at, len, _)| (at, len)), total) else { continue };
        let errors = temp(&dir, "errors", &ats[places[0].2].hash);
        // What came stays when the rest does not.
        let _ = super::stretches::fetch(&url, &pieces, 0..places.len(), &errors, &Default::default(), |n, piece| {
            let at = &mut ats[places[n].2];
            let bytes = super::singles::kernel(&piece, &at.hash)?;
            if bytes.len() != at.len as usize { return Err("a kernel section of another length".into()); }
            let own = kernel_alone(cache, &crate::artifact::hash_of(&at.path).ok_or("a section of no artifact")?);
            let staged = temp(&dir, "kernel", &at.hash);
            std::fs::write(&staged, bytes).map_err(|e| format!("{}: {e}", staged.display()))?;
            let _lock = lock_kernels(cache)?;
            std::fs::rename(&staged, &own).map_err(|e| format!("{}: {e}", own.display()))?;
            (at.path, at.offset) = (own, 0);
            Ok(())
        });
        let _ = std::fs::remove_file(&errors);
    }
}

/// Complete together the partial artifacts whose kernel sections among `ats` lie past their files' ends
/// ([`complete_all`]), when this process may download and the user's cache can be written: so that
/// [`try_kernel_section`] finds each whole, rather than fetching its frame by a range of its own, a frame of 16 artifacts
/// up to 16 times. One that this leaves partial, [`try_kernel_section`] completes or reports.
pub(crate) fn complete_sections(ats: &[crate::kernel::worker::SectionAt]) {
    if fetch_allowed().is_err() || crate::elab::lean_meta::cache_base_dir().is_some() { return; }
    let hashes: Vec<Hash> = ats.iter()
        .filter(|at| !std::fs::metadata(&at.path).is_ok_and(|m| at.offset.checked_add(at.len).is_some_and(|end| end <= m.len())))
        .filter_map(|at| crate::artifact::hash_of(&at.path))
        .collect();
    if hashes.is_empty() { return; }
    let _ = complete_all(&crate::artifact::user_cache(), &hashes);
}

/// The file of the artifact `hash` at `path` complete: as it is when whole, else, a partial artifact's prefix, the
/// artifact completed in the user's store ([`complete`]) and linked in its place, by rename as a new inode, so that what
/// a reader mapped of the prefix stays as it was and its store (a dependency set's, a build's) holds the artifact whole.
/// A file that is neither, shorter than its directory names with no record of that cut, is as it is: its readers
/// refuse it.
pub(crate) fn whole(path: &Path, hash: &Hash) -> Result<PathBuf, CacheError> {
    let fail = |cause: String| CacheError { artifact: *hash, module: None, theorem: None, cause };
    let cache = crate::artifact::user_cache();
    let partial = |path: &Path| -> Result<bool, CacheError> {
        let len = std::fs::metadata(path).map_err(|e| fail(format!("{}: {e}", path.display())))?.len();
        Ok(crate::artifact::recorded_cut(hash).map_err(&fail)?.is_some_and(|cut| cut as u64 == len))
    };
    if !partial(path)? { return Ok(path.to_path_buf()); }
    let _lock = lock(&cache, hash).map_err(&fail)?;
    // Another completion may have linked the whole here meanwhile.
    if !partial(path)? { return Ok(path.to_path_buf()); }
    let completed = complete_locked(&cache, hash, path, fetch_frame)?;
    if completed != path {
        let dir = path.parent().expect("an artifact's store");
        let temp = temp(dir, "whole", hash);
        let linked = std::fs::hard_link(&completed, &temp).or_else(|e| match e.kind() {
            std::io::ErrorKind::CrossesDevices => std::fs::copy(&completed, &temp).map(|_| ()),
            _ => Err(e),
        }).and_then(|()| std::fs::rename(&temp, path));
        // A rename of one link of an inode over another of it leaves both.
        let _ = std::fs::remove_file(&temp);
        linked.map_err(|e| fail(format!("{}: {e}", path.display())))?;
    }
    Ok(path.to_path_buf())
}

/// The file of the artifact `hash` at `path`, of the directory `directory`, open, with its section `section` in it: as it is when it
/// reaches so far, whatever the cache has beside it, else once the artifact is completed ([`whole`]).
pub(crate) fn open_with(path: &Path, hash: &Hash, directory: &crate::artifact::Directory, section: Section) -> Result<std::fs::File, CacheError> {
    let fail = |cause: String| CacheError { artifact: *hash, module: None, theorem: None, cause: format!("{}: {cause}", path.display()) };
    let open = |path: &Path| -> Result<(std::fs::File, usize), CacheError> {
        let file = std::fs::File::open(path).map_err(|e| fail(leap_sys::mmap::unless_limit(e).to_string()))?;
        let len = file.metadata().map_err(|e| fail(e.to_string()))?.len() as usize;
        Ok((file, len))
    };
    let (file, len) = open(path)?;
    if directory.within(section, len) { return Ok(file); }
    // The very file that is read: a record that was removed meanwhile leaves the prefix.
    let (file, len) = open(&whole(path, hash)?)?;
    if !directory.within(section, len) { return Err(fail(format!("{len} bytes, without its {section:?}, and no record admits it as a prefix"))); }
    Ok(file)
}

/// [`whole`], ending the process on a cache failure ([`fatal`]).
pub(crate) fn whole_or_exit(path: &Path, hash: &Hash) -> PathBuf {
    whole(path, hash).unwrap_or_else(|e| fatal(&e))
}

/// The artifact `a`, complete: `a` when its file is whole, else mapped again once completed ([`whole`]).
pub(crate) fn whole_artifact(a: Artifact) -> Result<Artifact, CacheError> {
    if !a.is_partial() { return Ok(a); }
    let path = whole(&a.path, &a.hash)?;
    Artifact::remap(&path, &a.hash, &a.header, a.directory())
        .map_err(|cause| CacheError { artifact: a.hash, module: Some(a.header.module.clone()), theorem: None, cause })
}

/// Complete any partial artifacts among `items` (`(path_in_set, hash, module_name)`): first batch-complete
/// those still partial in the user's cache (`complete_all`, fetching each deferred frame once), then link
/// or complete each partial file in place via [`whole`].
pub(crate) fn complete_set_artifacts(items: &[(PathBuf, Hash, Option<String>)]) -> Result<(), String> {
    if items.is_empty() {
        return Ok(());
    }
    let cache = crate::artifact::user_cache();
    if fetch_allowed().is_ok() && crate::elab::lean_meta::cache_base_dir().is_none() {
        let store = cache.join("artifacts");
        let batch_hashes: Vec<Hash> = items
            .iter()
            .map(|(_, hash, _)| *hash)
            .filter(|hash| crate::artifact::path(&store, hash).is_file())
            .collect();
        if !batch_hashes.is_empty() {
            let _ = complete_all(&cache, &batch_hashes);
        }
    }
    for (path, hash, module) in items {
        whole(path, hash).map_err(|mut e| {
            if e.module.is_none() {
                e.module = module.clone();
            }
            e.to_string()
        })?;
    }
    Ok(())
}

/// Complete any partial artifacts among `modules` whose file is shorter than their directory's end.
pub(crate) fn complete_modules(modules: &[&super::deps::Module]) -> Result<(), String> {
    let items: Vec<(PathBuf, Hash, Option<String>)> = modules
        .iter()
        .filter(|m| !std::fs::metadata(&m.path).is_ok_and(|meta| meta.len() >= m.directory.end() as u64))
        .map(|m| (m.path.clone(), m.hash, Some(m.header.module.clone())))
        .collect();
    complete_set_artifacts(&items)
}

/// Check the artifact `a` against its hash ([`Artifact::verify`]); a partial artifact's prefix against its record
/// ([`Artifact::verify_prefix`]), its suffix checked as it is completed.
pub(crate) fn verify(a: &Artifact) -> Result<(), String> {
    verify_with_buf(a, &mut vec![0; crate::artifact::VERIFY_BUF])
}

/// [`verify`], with the scratch buffer `buf` ([`Artifact::verify_with_buf`]).
pub(crate) fn verify_with_buf(a: &Artifact, buf: &mut [u8]) -> Result<(), String> {
    if !a.is_partial() { return a.verify_with_buf(buf); }
    let record = record(&crate::artifact::user_cache(), &a.hash)?
        .ok_or_else(|| format!("{}: a partial artifact without its record", a.path.display()))?;
    a.verify_prefix(&record.prefix)
}

/// The file at `path`, of an artifact named by its hash, with the bytes `offset..offset + len` of a section in it: as
/// it is when it has them, else, a partial artifact's prefix, completed in its place first ([`whole`]). A failure to
/// complete it, or a file that still lacks them, ends the process ([`fatal`]).
pub(crate) fn with_section(path: &Path, offset: u64, len: u64) -> PathBuf {
    try_with_section(path, offset, len).unwrap_or_else(|e| fatal(&e))
}

/// [`with_section`], its cache failure returned.
fn try_with_section(path: &Path, offset: u64, len: u64) -> Result<PathBuf, CacheError> {
    let readable = |path: &Path| std::fs::metadata(path).is_ok_and(|m| offset.checked_add(len).is_some_and(|end| end <= m.len()));
    if readable(path) { return Ok(path.to_path_buf()); }
    let hash = crate::artifact::hash_of(path)
        .unwrap_or_else(|| panic!("{}: a section past its file's end, not of an artifact named by its hash", path.display()));
    let whole = whole(path, &hash)?;
    if !readable(&whole) {
        return Err(CacheError { artifact: hash, module: None, theorem: None,
            cause: format!("{}: the bytes {offset}..+{len} lie past its end, and no record admits it as a prefix", whole.display()) });
    }
    Ok(whole)
}

/// The kernel section `at` with its bytes in its file ([`with_section`]): a partial artifact lacks its Kernel section,
/// which a kernel process reads by its path.
pub(crate) fn kernel_section(at: &crate::kernel::worker::SectionAt) -> crate::kernel::worker::SectionAt {
    try_kernel_section(at).unwrap_or_else(|e| fatal(&e))
}

/// [`kernel_section`], its cache failure returned.
pub(crate) fn try_kernel_section(at: &crate::kernel::worker::SectionAt) -> Result<crate::kernel::worker::SectionAt, CacheError> {
    Ok(crate::kernel::worker::SectionAt { path: try_with_section(&at.path, at.offset, at.len)?, ..at.clone() })
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::env::{Block, Const, Env, Kind, Store};

    /// An artifact whose Constants section has a theorem, so proof nodes end it, with the Records section `records` and
    /// Kernel, ColdEntries and Ilean sections.
    pub(in crate::build) fn artifact(store: &Path, records: &[u8]) -> Hash {
        artifact_with(store, records, &[4u8; 5000])
    }

    /// A server for a test at `address`, stopped when this is dropped.
    struct Served { address: std::net::SocketAddr, stop: std::sync::Arc<std::sync::atomic::AtomicBool>, thread: Option<std::thread::JoinHandle<()>> }

    impl Drop for Served {
        fn drop(&mut self) {
            self.stop.store(true, std::sync::atomic::Ordering::SeqCst);
            // The connection it waits for.
            let _ = std::net::TcpStream::connect(self.address);
            let _ = self.thread.take().expect("the server's thread").join();
        }
    }

    /// A range that breaks off, stalls or meets a failing server is asked for again, no sooner than the server says, and is then the range
    /// alone; one that the server hasn't, that it is busy for too long to give or that it answers with more is not.
    #[test]
    fn a_range_that_fails_once_is_had_again() {
        use std::io::{Read, Write};
        use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let (address, stop, asked) = (listener.local_addr().unwrap(), std::sync::Arc::new(AtomicBool::new(false)), std::sync::Arc::new(AtomicUsize::new(0)));
        let (stopped, count) = (stop.clone(), asked.clone());
        let thread = std::thread::spawn(move || for stream in listener.incoming() {
            if stopped.load(SeqCst) { return; }
            let mut stream = stream.unwrap();
            let mut request = [0u8; 4096];
            let n = stream.read(&mut request).unwrap();
            let is_first = count.fetch_add(1, SeqCst) == 0;
            let path = String::from_utf8_lossy(&request[..n]).split(' ').nth(1).unwrap().to_owned();
            let head = "HTTP/1.1 206 Partial Content\r\nContent-Length: 8\r\nContent-Range: bytes 0-7/8\r\nConnection: close\r\n\r\n";
            let _ = match (&path[..], is_first) {
                ("/none", _) => stream.write_all(b"HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"),
                ("/fails", true) => stream.write_all(b"HTTP/1.1 503 Service Unavailable\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"),
                ("/busy", true) => stream.write_all(b"HTTP/1.1 429 Too Many Requests\r\nretry-after: 2\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"),
                ("/closed", _) => stream.write_all(b"HTTP/1.1 503 Service Unavailable\r\nRetry-After: 3600\r\nVia: HTTP/1.1 a\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"),
                ("/stalls", true) => {
                    let _ = stream.write_all(format!("{head}123").as_bytes());
                    let _ = stream.set_read_timeout(Some(std::time::Duration::from_secs(10)));
                    stream.read(&mut request).map(|_| ())
                }
                ("/ends", true) => stream.write_all(b"HTTP/1.0 206 Partial Content\r\nContent-Range: bytes 0-7/8\r\n\r\n123"),
                ("/whole", _) => stream.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 10\r\nConnection: close\r\n\r\n1234567890"),
                ("/breaks", true) => stream.write_all(format!("{head}123").as_bytes()),
                _ => stream.write_all(format!("{head}12345678").as_bytes()),
            };
        });
        let server = Served { address, stop, thread: Some(thread) };
        for path in ["fails", "busy", "stalls", "breaks", "ends"] {
            asked.store(0, SeqCst);
            let start = std::time::Instant::now();
            let fetch = || fetch_range(&format!("http://{}/{path}", server.address), 0, 8);
            let stalls = path == "stalls";
            assert_eq!(if stalls { stalling(0..1, fetch) } else { fetch() }.as_deref(), Ok(&b"12345678"[..]), "{path}");
            assert_eq!(asked.load(SeqCst), 2, "{path}");
            assert!(path != "busy" || start.elapsed() >= std::time::Duration::from_secs(2), "asked again after {:?}", start.elapsed());
        }
        for (path, why) in [("none", "404"), ("closed", "503"), ("whole", "10 bytes for the range of 8")] {
            asked.store(0, SeqCst);
            let error = fetch_range(&format!("http://{}/{path}", server.address), 0, 8).unwrap_err();
            assert!(error.contains(why) && asked.load(SeqCst) == 1, "{error}, asked {} times", asked.load(SeqCst));
        }
    }

    /// A range whose server falls silent after its headers is given up, and one that trickles in is not.
    #[test]
    fn a_stalled_range_is_given_up_and_a_slow_one_is_not() {
        use std::io::{Read, Write};
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let (address, stop) = (listener.local_addr().unwrap(), std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false)));
        let stopped = stop.clone();
        let thread = std::thread::spawn(move || for stream in listener.incoming() {
            if stopped.load(std::sync::atomic::Ordering::SeqCst) { return; }
            let mut stream = stream.unwrap();
            std::thread::spawn(move || {
                let mut request = [0u8; 4096];
                let n = stream.read(&mut request).unwrap();
                let _ = stream.write_all(b"HTTP/1.1 206 Partial Content\r\nContent-Length: 8\r\nContent-Range: bytes 0-7/8\r\n\r\n");
                if request[..n].starts_with(b"GET /slow") {
                    // Longer than a stall may take in all, each pause with room for a busy machine.
                    for byte in b"12345678" {
                        std::thread::sleep(std::time::Duration::from_millis(500));
                        let _ = stream.write_all(&[*byte]);
                    }
                }
                // Silent until the client goes, but not for ever: a client that does not give up gets a range cut short.
                let _ = stream.set_read_timeout(Some(std::time::Duration::from_secs(10)));
                let _ = stream.read(&mut request);
            });
        });
        let server = Served { address, stop, thread: Some(thread) };
        std::thread::scope(|s| {
            let stalled = s.spawn(|| stalling(0..u32::MAX, || fetch_range(&format!("http://{}/stalled", server.address), 0, 8)));
            // With the short limit on each try, so that one on the whole time would show.
            assert_eq!(stalling(0..u32::MAX, || fetch_range(&format!("http://{}/slow", server.address), 0, 8)).unwrap(), b"12345678");
            let error = stalled.join().unwrap().unwrap_err();
            assert!(error.contains("too slow"), "{error}");
        });
    }

    /// [`artifact`] with the ColdEntries section `cold`, which its deferred part holds.
    pub(in crate::build) fn artifact_with(store: &Path, records: &[u8], cold: &[u8]) -> Hash { artifact_of("P", store, records, cold) }

    thread_local! {
        /// Which of the downloads that this thread starts from now on are given up soon ([`stalling`]): the first of them, and the one after the last.
        static STALLS: std::cell::Cell<(u32, u32)> = const { std::cell::Cell::new((0, 0)) };
        /// What this thread does at each step ([`step`]).
        static AT_STEPS: std::cell::RefCell<Option<Box<dyn FnMut(bool) -> Result<(), String>>>> = const { std::cell::RefCell::new(None) };
    }

    /// `run`, of whose downloads on this thread those of the numbers `which`, counted from 0 as they start, are given up after 3 seconds that bring
    /// nothing. The others, and other tests', have as long as a user's: on a busy machine, one that doesn't stall can bring nothing for that long too.
    pub(in crate::build) fn stalling<T>(which: std::ops::Range<u32>, run: impl FnOnce() -> T) -> T {
        STALLS.set((which.start, which.end));
        let result = run();
        STALLS.set((0, 0));
        result
    }

    /// Called once for each download, as it starts.
    pub(super) fn stalled_after() -> &'static str {
        let (first, end) = STALLS.get();
        STALLS.set((first.saturating_sub(1), end.saturating_sub(1)));
        if first == 0 && end > 0 { "3" } else { super::STALLED }
    }

    /// `run`, with `at` at each of its steps ([`step`]), but for those of `at` itself.
    pub(in crate::build) fn at_steps<T>(at: impl FnMut(bool) -> Result<(), String> + 'static, run: impl FnOnce() -> T) -> T {
        AT_STEPS.set(Some(Box::new(at)));
        let result = run();
        AT_STEPS.set(None);
        result
    }

    pub(super) fn at_step(locked: bool) -> Result<(), String> {
        let Some(mut at) = AT_STEPS.take() else { return Ok(()) };
        let result = at(locked);
        AT_STEPS.set(Some(at));
        result
    }

    /// [`artifact_with`] of the module `module`.
    pub(in crate::build) fn artifact_of(module: &str, store: &Path, records: &[u8], cold: &[u8]) -> Hash {
        let mut st = Store::empty();
        let (name, proof) = (st.names.of("thm"), st.names.of("proof"));
        let c = Const { name, lparams: vec![], ty: st.prop(), unsafe_: false, kind: Kind::Thm { value: st.cnst(proof, &[]).into(), all: Block::Alone } };
        let nat = st.names.of("Nat");
        let hidden = Const {
            name: st.names.of("hidden"), lparams: vec![], ty: st.cnst(nat, &[]), unsafe_: false,
            kind: Kind::Def { value: st.nat_lit(0), hints: crate::env::Hints::Abbrev, all: Block::Alone, partial: false },
        };
        let constants = super::super::const_section::write(&st, &[&c, &hidden], &Env::new(vec![]));
        let header = crate::artifact::Header { module: module.into(), origin: crate::artifact::Origin::Built, base: [0; 32], direct: vec![] };
        crate::kernel::recorded::store_for_test(store, &header, &[], &[(Section::Constants, &constants), (Section::Records, records),
            (Section::Module, br#"{"cold_entries_exts":["Lean.declRangeExt"]}"#), (Section::Kernel, b"kernel"), (Section::ColdEntries, cold),
            // Its two rows the other way round: `hidden`, then `thm`.
            (Section::Rows, &[2u32, 2, 0, 0, 1, 1, 0].map(u32::to_le_bytes).concat()),
            (Section::Ilean, &super::super::ilean::encode_section(b"{}"))]).unwrap()
    }

    /// Frames of a deferred pack each beginning where the one before ends make one run, fetched by one range request.
    #[test]
    fn adjacent_frames_run_together() {
        let frames: std::collections::BTreeMap<(u64, u64), char> = [((30, 5), 'c'), ((0, 10), 'a'), ((10, 20), 'b'), ((40, 1), 'd'), ((41, 2), 'e')].into();
        let runs: Vec<Vec<char>> = frame_runs(frames).into_iter().map(|run| run.into_iter().map(|(_, c)| c).collect()).collect();
        assert_eq!(runs, [vec!['a', 'b', 'c'], vec!['d', 'e']]);
    }

    /// A partial artifact's prefix checks against its hash and cut; a prefix with another cut or another byte does not;
    /// completion joins the suffix its record names, served, and refuses a suffix that is not it.
    #[test]
    fn a_prefix_checks_and_completes() {
        let root = std::env::temp_dir().join(format!("leap-partial-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = root.join("cache");
        let store = cache.join("artifacts");
        let hash = artifact(&store, b"records");
        let path = crate::artifact::path(&store, &hash);
        let whole = std::fs::read(&path).unwrap();
        let at = cut(&Artifact::map(&path, &hash).unwrap()).unwrap();
        assert!(at < whole.len());
        let (prefix, suffix) = whole.split_at(at);
        let proof_at = super::super::const_section::ConstSectionLayout::proof_nodes_at;
        Artifact::check_prefix(prefix, &hash, at, proof_at).unwrap();
        assert!(Artifact::check_prefix(&whole[..at - 20], &hash, at - 20, proof_at).is_err());
        assert!(Artifact::check_prefix(&whole[..at + 20], &hash, at + 20, proof_at).is_err());
        let mut other = prefix.to_vec();
        let records_at = Artifact::map(&path, &hash).unwrap().place(Section::Records).unwrap().0;
        other[records_at] ^= 1;
        assert!(Artifact::check_prefix(&other, &hash, at, proof_at).is_err());
        // The deferred pack: a frame holding another artifact's suffix, then this one's.
        let served = root.join("served");
        std::fs::create_dir_all(&served).unwrap();
        let frame_bytes = [&[9u8; 100][..], suffix].concat();
        let frame = zstd::encode_all(&frame_bytes[..], 3).unwrap();
        std::fs::write(served.join("pack"), [&[0u8; 7][..], &frame].concat()).unwrap();
        let url = format!("{}/pack", super::super::dependency_cache::tests::serve(served.clone()));
        let record = |suffix_digest: String| Record {
            cut: at as u64, prefix: blake3::hash(prefix).to_hex().to_string(), suffix: suffix_digest,
            deferred: Deferred { url: url.clone(), frame_at: 7, frame: frame.len() as u64, offset: 100, len: suffix.len() as u64 },
            cold_exts: None,
            kernel: None,
        };
        let write_record = |r: &Record| {
            std::fs::create_dir_all(records(&cache)).unwrap();
            std::fs::write(records(&cache).join(format!("{}.json", crate::artifact::hex(&hash))), serde_json::to_vec(r).unwrap()).unwrap();
        };
        let partial = || std::fs::write(&path, prefix).unwrap();
        // A suffix that is not the record's: the artifact stays partial.
        partial();
        write_record(&record(blake3::hash(b"other").to_hex().to_string()));
        assert!(complete(&cache, &hash, &path).is_err());
        assert_eq!(std::fs::read(&path).unwrap(), prefix);
        // The record's suffix: complete, a link of the prefix elsewhere the prefix still, the record kept for it.
        write_record(&record(blake3::hash(suffix).to_hex().to_string()));
        check_prefix(prefix, &hash, &self::record(&cache, &hash).unwrap().unwrap()).unwrap();
        let link = root.join("link.oleap");
        std::fs::hard_link(&path, &link).unwrap();
        assert_eq!(complete(&cache, &hash, &path).unwrap(), path);
        assert_eq!(std::fs::read(&path).unwrap(), whole);
        assert_eq!(std::fs::read(&link).unwrap(), prefix);
        assert!(self::record(&cache, &hash).unwrap().is_some());
        assert_eq!(complete(&cache, &hash, &link).unwrap(), path);
        // A store without the artifact completes it from a link of its prefix elsewhere.
        std::fs::remove_file(&path).unwrap();
        assert_eq!(complete(&cache, &hash, &link).unwrap(), path);
        assert_eq!(std::fs::read(&path).unwrap(), whole);
        // A frame the server does not have: a cache failure that names the module.
        partial();
        let mut gone = record(blake3::hash(suffix).to_hex().to_string());
        gone.deferred.url = format!("{url}-gone");
        write_record(&gone);
        let e = complete(&cache, &hash, &path).unwrap_err();
        assert_eq!(e.module.as_deref(), Some("P"));
        assert!(e.to_string().starts_with(&MESSAGE["error: ".len()..]) && e.to_string().contains("leap cache get --full"), "{e}");
        let _ = std::fs::remove_dir_all(&root);
    }

    /// Run the test `name` again in a child process whose home is a new directory, so that the user's cache, whose
    /// records admit partial artifacts, is the test's: `body` runs in the child. The parent checks that the child exited
    /// with `exit` and gives its error output.
    pub(crate) fn in_home(name: &str, exit: i32, envs: &[(&str, &str)], body: impl FnOnce()) -> Option<String> {
        if std::env::var_os("LEAP_TEST_IN_HOME").is_some() {
            body();
            return None;
        }
        let home = std::env::temp_dir().join(format!("leap-home-{}-{}", std::process::id(), name.replace("::", "-")));
        let _ = std::fs::remove_dir_all(&home);
        std::fs::create_dir_all(&home).unwrap();
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args([name, "--exact", "--nocapture", "--test-threads=1"])
            .env("HOME", &home).env("LEAP_TEST_IN_HOME", "1").env_remove(FAILURE_VAR).env_remove(NO_FETCH_VAR).env_remove(EVICT_VAR).envs(envs.iter().copied())
            .output().unwrap();
        let _ = std::fs::remove_dir_all(&home);
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert_eq!(out.status.code(), Some(exit), "{name}: {}\n{stderr}", String::from_utf8_lossy(&out.stdout));
        Some(stderr)
    }

    /// A partial artifact in the user's store (`artifact`, cut), with its record, whose deferred suffix the frame at
    /// `url` holds, `offset` bytes into it: its path, the whole file's bytes and the frame.
    pub(in crate::build) fn install(cache: &Path, hash: &Hash, url: &str, corrupt: bool) -> (PathBuf, Vec<u8>, Vec<u8>) {
        let path = crate::artifact::path(&cache.join("artifacts"), hash);
        let whole = std::fs::read(&path).unwrap();
        let at = cut(&Artifact::map(&path, hash).unwrap()).unwrap();
        let (prefix, suffix) = whole.split_at(at);
        let mut served = suffix.to_vec();
        if corrupt { served[0] ^= 1; }
        let frame = zstd::encode_all(&served[..], 3).unwrap();
        write(cache, hash, &Record {
            cut: at as u64, prefix: blake3::hash(prefix).to_hex().to_string(), suffix: blake3::hash(suffix).to_hex().to_string(),
            deferred: Deferred { url: url.into(), frame_at: 0, frame: frame.len() as u64, offset: 0, len: suffix.len() as u64 },
            cold_exts: None,
            kernel: None,
        }).unwrap();
        std::fs::write(&path, prefix).unwrap();
        (path, whole, frame)
    }

    /// A limit of the system ends the build with what to do about it, and the artifact it was met on stays: the command neither
    /// evicts it nor runs again. An error of the artifact's own is given back.
    #[test]
    fn a_limit_ends_the_build_and_evicts_nothing() {
        let error = std::io::Error::from_raw_os_error;
        let name = "build::partial::tests::a_limit_ends_the_build_and_evicts_nothing";
        let Some(stderr) = in_home(name, EXIT, &[], || {
            let (cache, hash) = user_cache_with_artifact();
            leap_sys::mmap::end_at_limit(at_limit);
            assert_eq!(leap_sys::mmap::unless_limit(error(libc::ENOENT)).raw_os_error(), Some(libc::ENOENT));
            // The failures as the command that runs the build reads them, beside one of another artifact.
            let file = cache.join("failures");
            report_failures_to(cache.join("message"), file.clone());
            let recorded = |limit| Failed { artifact: crate::artifact::hex(&hash), module: None, cause: "cause".into(), message: "message".into(), refused: true, limit };
            record_failure(&file, &recorded(false)).unwrap();
            record_failure(&file, &recorded(true)).unwrap();
            let told = evict_failed(&file, &mut Default::default(), |line| panic!("{line}"));
            assert_eq!(told, Err(Some("message".into())));
            assert!(is_whole(&crate::artifact::path(&cache.join("artifacts"), &hash), &hash));
            // Without a command to record it for, its message goes to standard error.
            *FAILURE_FILE_OF.lock().unwrap() = None;
            leap_sys::mmap::unless_limit(error(libc::ENOMEM));
        }) else { return };
        assert!(stderr.lines().any(|l| l.starts_with(LIMIT_MESSAGE) && l.contains("no memory left")), "{stderr}");
    }

    /// A process that has as many files open as it may still leaves its message, and records the failure, for the command and the
    /// language server.
    #[test]
    fn a_limit_on_open_files_is_reported() {
        const DIR: &str = "LEAP_TEST_LIMIT_REPORT";
        let dir = std::env::temp_dir().join(format!("leap-limit-report-{}", std::process::id()));
        let of_child = std::env::var_os(DIR).map(PathBuf::from);
        if of_child.is_none() { std::fs::create_dir_all(&dir).unwrap(); }
        let name = "build::partial::tests::a_limit_on_open_files_is_reported";
        let stderr = in_home(name, EXIT, &[(DIR, dir.to_str().unwrap())], || {
            let dir = of_child.clone().expect("the directory");
            #[cfg(target_os = "macos")]
            if std::env::var_os("LEAP_TEST_NOFILE_LOWERED").is_none() {
                let exe = std::env::current_exe().unwrap();
                let status = std::process::Command::new("/bin/sh")
                    .args(["-c", "ulimit -n 64 && exec \"$@\"", "sh"])
                    .arg(&exe)
                    .args([name, "--exact", "--nocapture", "--test-threads=1"])
                    .env("LEAP_TEST_NOFILE_LOWERED", "1")
                    .status()
                    .unwrap();
                std::process::exit(status.code().unwrap_or(1));
            }
            leap_sys::mmap::end_at_limit(at_limit);
            report_failures_to(dir.join("message"), dir.join("failures"));
            #[cfg(not(target_os = "macos"))]
            {
                let lowered = std::process::Command::new("prlimit").args(["--pid", &std::process::id().to_string(), "--nofile=64:64"]).status().unwrap();
                assert!(lowered.success());
            }
            let mut open = Vec::new();
            let e = loop {
                match std::fs::File::open("/dev/null") { Ok(f) => open.push(f), Err(e) => break e }
            };
            leap_sys::mmap::unless_limit(e);
        });
        let Some(stderr) = stderr else { return };
        assert!(!stderr.contains(LIMIT_MESSAGE), "{stderr}");
        let message = std::fs::read_to_string(dir.join("message")).unwrap();
        assert!(message.starts_with(LIMIT_MESSAGE) && message.contains("ulimit -n"), "{message}");
        assert_eq!(evict_failed(&dir.join("failures"), &mut Default::default(), |line| panic!("{line}")), Err(Some(message)));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// The user's cache of the test's home, with the artifact `artifact` in its store.
    fn user_cache_with_artifact() -> (PathBuf, Hash) {
        let cache = crate::artifact::user_cache();
        let hash = artifact(&cache.join("artifacts"), b"records");
        (cache, hash)
    }

    /// The comparison of a listing with its kernel section finds the constants of the modules the module's imports import too,
    /// a toolchain's among them, in a partial artifact's prefix, and of each module in the artifact it has at the time.
    #[test]
    fn rows_are_named_by_a_partial_artifact_s_prefix_and_by_a_stand_in() {
        use crate::kernel::recorded::row_is;
        in_home("build::partial::tests::rows_are_named_by_a_partial_artifact_s_prefix_and_by_a_stand_in", 0, &[], || {
            let (cache, hash) = user_cache_with_artifact();
            let (path, whole, _) = install(&cache, &hash, "http://127.0.0.1:1/none", false);
            let (header, directory) = Artifact::header(&path, &hash).unwrap();
            // N imports W, which imports the toolchain's module P.
            let layout = crate::build::layout::Layout {
                deps: 1, dep_end: 1, names: ["P", "W", "N"].map(String::from).to_vec(), imports: vec![vec![], vec![(0, "p")], vec![(1, "p")]],
                stock: vec![0; 3], files: vec![PathBuf::new(); 3], module: vec![true; 3], unbuildable: Default::default(), missing: Default::default(), plugins: Default::default(), sourceless: vec![false; 3], oleans: vec![None; 3],
            };
            let set = crate::build::deps::DependencySet {
                dir: cache.clone(), modules: vec![crate::build::deps::Module { header, hash, path: path.clone(), directory, cold_exts: None }], layers: None, lossy_modules: vec![], reader_lease: None,
            };
            assert_eq!(set.toolchain_len(), 1);
            let build = cache.join("build");
            let mut artifacts = crate::build::artifacts::Artifacts::new(build.clone(), &set, &layout, vec![], Default::default());
            let kernel = *blake3::hash(b"kernel").as_bytes();
            let is = |artifacts: &crate::build::artifacts::Artifacts, module: &str, row, name: &str| row_is(&mut artifacts.import_rows(2), module, &kernel, row, name);
            for (row, name) in [(0, "hidden"), (1, "thm")] {
                assert_eq!(is(&artifacts, "P", row, name), Ok(true));
                assert_eq!(is(&artifacts, "P", 1 - row, name), Ok(false));
            }
            assert!(is(&artifacts, "P", 2, "thm").unwrap_err().ends_with("which has no such row"));
            assert!(row_is(&mut artifacts.import_rows(2), "P", &[0; 32], 0, "hidden").unwrap_err().contains("another kernel section of P"));
            assert!(is(&artifacts, "Q", 0, "thm").unwrap_err().ends_with("which the module doesn't import"));
            assert_eq!(std::fs::metadata(&path).unwrap().len(), Artifact::map(&path, &hash).unwrap().section_prefix(Section::Constants).unwrap().len() as u64
                + Artifact::map(&path, &hash).unwrap().place(Section::Constants).unwrap().0 as u64);
            assert!((std::fs::metadata(&path).unwrap().len() as usize) < whole.len(), "nothing completed it");

            // W, and then its stand-in, whose rows are at other positions.
            let mut st = Store::empty();
            let constants = ["a", "b"].map(|n| { let name = st.names.of(n); Const { name, lparams: vec![], ty: st.prop(), unsafe_: false, kind: Kind::Axiom } });
            let constants = super::super::const_section::write(&st, &constants.iter().collect::<Vec<_>>(), &Env::new(vec![]));
            let mut store = |origin, rows: &[u32]| {
                let rows: Vec<u8> = rows.iter().flat_map(|w| w.to_le_bytes()).collect();
                let hash = crate::kernel::recorded::store_for_test(&build, &artifacts.header(1, origin), &[], &[(Section::Constants, &constants), (Section::Kernel, b"kernel"), (Section::Rows, &rows)]).unwrap();
                artifacts.set(1, hash, origin);
                ["a", "b"].map(|name| is(&artifacts, "W", 0, name))
            };
            assert_eq!(store(crate::artifact::Origin::Built, &[2, 0, 0]), [Ok(true), Ok(false)]);
            assert_eq!(store(crate::artifact::Origin::StandIn, &[2, 2, 0, 0, 1, 1, 0]), [Ok(false), Ok(true)]);
        });
    }

    /// The readers of a partial artifact read what its prefix has and refuse what lies past its cut, and only the prefix
    /// its record names is admitted, wherever a link puts it.
    #[test]
    fn readers_take_a_partial_artifact_s_prefix() {
        in_home("build::partial::tests::readers_take_a_partial_artifact_s_prefix", 0, &[], || {
            let (cache, hash) = user_cache_with_artifact();
            let (path, whole, _) = install(&cache, &hash, "http://127.0.0.1:1/none", false);
            let prefix_len = std::fs::metadata(&path).unwrap().len() as usize;
            let a = Artifact::map(&path, &hash).unwrap();
            assert!(a.is_partial());
            assert_eq!(a.section(Section::Records).unwrap(), b"records");
            for s in [Section::Constants, Section::Kernel, Section::ColdEntries, Section::Ilean] {
                assert!(a.section(s).is_err() && a.section_lazy(s).is_err(), "{s:?}");
            }
            let (offset, _, _) = a.place(Section::Constants).unwrap();
            assert_eq!(a.section_prefix(Section::Constants).unwrap().len(), prefix_len - offset);
            assert!(a.contains_bytes(b"records").is_err());
            assert!(a.verify().is_err(), "a prefix is not the artifact");
            let record = record(&cache, &hash).unwrap().unwrap();
            a.verify_prefix(&record.prefix).unwrap();
            assert!(a.verify_prefix(&blake3::hash(b"other").to_hex().to_string()).is_err());
            verify(&a).unwrap();
            // The Constants section's prefix: its tables and the nodes before the proofs.
            let sec = super::super::const_section::ConstSection::of_artifact(&a).unwrap();
            assert_eq!(sec.const_count(), 2);
            let visibility = serde_json::json!({"axioms": [["hidden"], ["thm"]]});
            assert_eq!(super::super::artifacts::artifact_unexposed(&a, &visibility).unwrap(),
                vec![vec![crate::kernel::worker::Component::Str("hidden".into())]]);
            assert_eq!(std::fs::metadata(&path).unwrap().len() as usize, prefix_len);
            assert!(sec.non_proof_node_count() < sec.total_node_count());
            let (header, directory) = Artifact::header(&path, &hash).unwrap();
            assert_eq!(header.module, "P");
            Artifact::remap(&path, &hash, &header, &directory).unwrap();
            // A link elsewhere, a dependency set's, is the same partial artifact.
            let link = cache.join("set.oleap");
            std::fs::hard_link(&path, &link).unwrap();
            assert!(Artifact::map(&link, &hash).unwrap().is_partial());
            // Another length than the record's cut, or no record: refused, as a truncated file is.
            std::fs::write(&link, &whole[..prefix_len - 1]).unwrap();
            assert!(Artifact::map(&link, &hash).is_err() && Artifact::header(&link, &hash).is_err());
            assert!(Artifact::remap(&link, &hash, &header, &directory).is_err());
            std::fs::remove_file(crate::artifact::partial_record(&cache, &hash)).unwrap();
            assert!(Artifact::map(&path, &hash).is_err() && Artifact::header(&path, &hash).is_err());
            assert!(Artifact::remap(&path, &hash, &header, &directory).is_err());
        });
    }

    /// A section of a whole file is read whatever the cache has beside it: a record that doesn't parse, of another cut, or none that can be
    /// read. Only a prefix without the section is completed, and one that no record admits is an error.
    #[test]
    fn a_whole_file_needs_no_record() {
        in_home("build::partial::tests::a_whole_file_needs_no_record", 0, &[], || {
            use std::io::Read;
            let (cache, hash) = user_cache_with_artifact();
            let served = cache.join("served");
            std::fs::create_dir_all(&served).unwrap();
            let url = format!("{}/deferred", super::super::dependency_cache::tests::serve(served.clone()));
            let path = crate::artifact::path(&cache.join("artifacts"), &hash);
            let (_, directory) = Artifact::header(&path, &hash).unwrap();
            let bytes = std::fs::read(&path).unwrap();
            let read = || open_with(&path, &hash, &directory, Section::ColdEntries).map(|mut f| { let mut b = Vec::new(); f.read_to_end(&mut b).unwrap(); b });
            let record = crate::artifact::partial_record(&cache, &hash);
            std::fs::create_dir_all(record.parent().unwrap()).unwrap();
            std::fs::write(&record, "no record").unwrap();
            assert_eq!(read().unwrap(), bytes);
            std::fs::remove_dir_all(record.parent().unwrap()).unwrap();
            std::fs::write(record.parent().unwrap(), "no directory").unwrap();
            assert_eq!(read().unwrap(), bytes);
            std::fs::remove_file(record.parent().unwrap()).unwrap();
            let (_, _, frame) = install(&cache, &hash, &url, false);
            std::fs::write(served.join("deferred"), &frame).unwrap();
            assert!(std::fs::metadata(&path).unwrap().len() < bytes.len() as u64);
            assert_eq!(read().unwrap(), bytes);
            let (offset, len, _) = directory.place(Section::ColdEntries).unwrap();
            let cut = offset + len - 1;
            std::fs::write(&path, &bytes[..cut]).unwrap();
            assert!(read().unwrap_err().cause.contains("without its ColdEntries"));
            assert_eq!(std::fs::metadata(&path).unwrap().len(), cut as u64, "left as it is");
        });
    }

    /// A partial artifact's theorem proof is read from the artifact completed on first use, its other constants from
    /// the prefix: the set's link of the prefix is replaced by the whole artifact, which the user's store has too, and a
    /// mapping of the prefix stays as it was.
    #[test]
    fn a_proof_completes_the_artifact() {
        in_home("build::partial::tests::a_proof_completes_the_artifact", 0, &[], || {
            let (cache, hash) = user_cache_with_artifact();
            let served = cache.join("served");
            std::fs::create_dir_all(&served).unwrap();
            let url = format!("{}/deferred", super::super::dependency_cache::tests::serve(served.clone()));
            let (path, whole, frame) = install(&cache, &hash, &url, false);
            std::fs::write(served.join("deferred"), &frame).unwrap();
            let set = cache.join("set");
            std::fs::create_dir_all(&set).unwrap();
            let link = crate::artifact::path(&set, &hash);
            std::fs::hard_link(&path, &link).unwrap();
            let prefix = std::fs::read(&link).unwrap();
            let a = Artifact::map(&link, &hash).unwrap();
            let (offset, len, _) = a.place(Section::Constants).unwrap();
            let mut env = Env::new(vec![]);
            let m = env.add_mapped_module(crate::env::MappedModule::deferred(link.clone(), offset, len, hash));
            let st = Store::empty();
            let c = {
                let sec = env.mapped_module(m).section();
                let mut memo = super::super::const_section::DecodeMemo::default();
                sec.decode_const(0, Some(m), &mut super::super::const_section::SharedStoreSink { st: &st }, &mut memo)
            };
            assert_eq!(st.names.display(c.name), "thm");
            assert_eq!(std::fs::read(&link).unwrap(), prefix, "decoding the theorem's statement reads the prefix alone");
            let Kind::Thm { value, .. } = &c.kind else { panic!("a theorem") };
            let proof = env.thm_value(&st, value).expect("completed theorem in artifact");
            let crate::expr::E::Const(n, _) = st.ex.get(proof) else { panic!("the proof, a constant") };
            assert_eq!(st.names.display(n), "proof");
            assert_eq!(std::fs::read(&link).unwrap(), whole);
            assert_eq!(std::fs::read(&path).unwrap(), whole);
            assert!(a.is_partial(), "a mapping of the prefix stays");
            // The kernel section of a partial link, completed in place.
            let kernel = crate::build::partial::kernel_section(&crate::kernel::worker::SectionAt {
                path: link.clone(), offset: 0, len: whole.len() as u64, hash: [0; 32],
            });
            assert_eq!(kernel.path, link);
        });
    }

    /// A proof that cannot be read, the server out of reach or its suffix another than the record's, ends the process
    /// on a cache failure, which names the module, the theorem and `leap cache get --full`.
    #[test]
    fn a_proof_offline_ends_the_process() {
        let stderr = in_home("build::partial::tests::a_proof_offline_ends_the_process", EXIT, &[], || read_the_proof(false)).unwrap();
        let line = failure_in(&stderr).unwrap_or_else(|| panic!("no cache failure in:\n{stderr}"));
        assert!(line.contains("module P") && line.contains("theorem thm") && line.contains("leap cache get --full"), "{line}");
    }

    #[test]
    fn a_proof_of_a_corrupt_suffix_ends_the_process() {
        let stderr = in_home("build::partial::tests::a_proof_of_a_corrupt_suffix_ends_the_process", EXIT, &[], || read_the_proof(true)).unwrap();
        let line = failure_in(&stderr).unwrap_or_else(|| panic!("no cache failure in:\n{stderr}"));
        assert!(line.contains("not the one its record names") && line.contains("theorem thm"), "{line}");
    }

    /// Under `--offline` or `--no-cache` ([`NO_FETCH_VAR`]), a proof whose suffix the server has is a cache failure,
    /// fetched from nowhere.
    #[test]
    fn a_proof_under_no_fetch_ends_the_process() {
        let stderr = in_home("build::partial::tests::a_proof_under_no_fetch_ends_the_process", EXIT, &[(NO_FETCH_VAR, "1")], || {
            let (cache, hash) = user_cache_with_artifact();
            let served = cache.join("served");
            std::fs::create_dir_all(&served).unwrap();
            let url = format!("{}/deferred", super::super::dependency_cache::tests::serve(served.clone()));
            let (path, _, frame) = install(&cache, &hash, &url, false);
            std::fs::write(served.join("deferred"), &frame).unwrap();
            whole_or_exit(&path, &hash);
            panic!("completed");
        }).unwrap();
        let line = failure_in(&stderr).unwrap_or_else(|| panic!("no cache failure in:\n{stderr}"));
        assert!(line.contains("--offline or --no-cache") && line.contains("leap cache get --full"), "{line}");
    }

    /// A record removed after a module's prefix was mapped (`leap cache clean` meanwhile) leaves a prefix no record
    /// admits: reading its proof is a cache failure, which names the theorem, not a fault.
    #[test]
    fn a_proof_after_its_record_went_ends_the_process() {
        let stderr = in_home("build::partial::tests::a_proof_after_its_record_went_ends_the_process", EXIT, &[], || {
            let (cache, hash) = user_cache_with_artifact();
            let (path, _, _) = install(&cache, &hash, "http://127.0.0.1:1/deferred", false);
            let a = Artifact::map(&path, &hash).unwrap();
            let (offset, len, _) = a.place(Section::Constants).unwrap();
            let mut env = Env::new(vec![]);
            let m = env.add_mapped_module(crate::env::MappedModule::deferred(path, offset, len, hash));
            let st = Store::empty();
            let c = {
                let sec = env.mapped_module(m).section();
                let mut memo = super::super::const_section::DecodeMemo::default();
                sec.decode_const(0, Some(m), &mut super::super::const_section::SharedStoreSink { st: &st }, &mut memo)
            };
            std::fs::remove_file(crate::artifact::partial_record(&cache, &hash)).unwrap();
            let Kind::Thm { value, .. } = &c.kind else { panic!("a theorem") };
            env.thm_value(&st, value).expect("completed theorem in artifact");
            panic!("the proof read");
        }).unwrap();
        let line = failure_in(&stderr).unwrap_or_else(|| panic!("no cache failure in:\n{stderr}"));
        assert!(line.contains("theorem thm") && line.contains("no partial artifact's prefix"), "{line}");
    }

    /// A failure's artifact is evicted once a run: marked, its prefix and record kept, so that its module's lookup misses
    /// and the evictions' count grows; the same failure again in that run names nothing to evict, and its message stands,
    /// so a rerun never loops, while another run (a concurrent build's) finds it marked and runs again once. A source
    /// build that makes the artifact again puts it whole at its place, which is then no longer evicted and which a set's
    /// link of the prefix becomes, with nothing fetched.
    #[test]
    fn eviction_progresses_once_and_a_rebuild_makes_links_whole() {
        in_home("build::partial::tests::eviction_progresses_once_and_a_rebuild_makes_links_whole", 0, &[], || {
            let (cache, hash) = user_cache_with_artifact();
            let (path, bytes, _) = install(&cache, &hash, "http://127.0.0.1:1/deferred", false);
            let set = cache.join("set");
            std::fs::create_dir_all(&set).unwrap();
            let link = crate::artifact::path(&set, &hash);
            std::fs::hard_link(&path, &link).unwrap();
            let failures = cache.join("evict");
            let failed = Failed { artifact: crate::artifact::hex(&hash), module: Some("P".into()), cause: "offline".into(), message: "error: the leap cache: P".into(), refused: false, limit: false };
            record_failure(&failures, &failed).unwrap();
            record_failure(&failures, &failed).unwrap();
            let (mut told, mut retried) = (Vec::new(), std::collections::BTreeSet::new());
            evict_failed(&failures, &mut retried, |l| told.push(l.to_string())).unwrap();
            assert_eq!(told.len(), 1, "one line per artifact: {told:?}");
            assert!(told[0].contains("P (artifact") && told[0].contains("(offline): building it from source"), "{told:?}");
            assert!(path.exists() && evicted(&hash, &path) && record(&cache, &hash).unwrap().is_some());
            assert!(evictions(&cache) > 0);
            assert!(take_failures(&failures).unwrap().is_empty(), "taken");
            record_failure(&failures, &failed).unwrap();
            assert_eq!(evict_failed(&failures, &mut retried, |_| panic!("nothing to evict")), Err(Some(failed.message.clone())));
            assert_eq!(evict_failed(&failures, &mut retried, |_| panic!("nothing to evict")), Err(None));
            record_failure(&failures, &failed).unwrap();
            assert_eq!(evict_failed(&failures, &mut std::collections::BTreeSet::new(), |_| {}), Ok(()), "another run's");
            // The rebuild's artifact at its place, by rename: no longer evicted, and the set's link becomes it, from the
            // store, with nothing fetched.
            let rebuilt = cache.join("rebuilt");
            std::fs::write(&rebuilt, &bytes).unwrap();
            std::fs::rename(&rebuilt, &path).unwrap();
            assert!(!evicted(&hash, &path));
            assert_eq!(evict(&cache, &hash).unwrap(), Eviction::Settled, "a whole artifact stays");
            assert_eq!(whole(&link, &hash).unwrap(), link);
            assert_eq!(std::fs::read(&link).unwrap(), bytes);
        });
    }

    /// An artifact that cannot be used leaves the user's cache once a run: a link at its place goes, and what it names stays.
    #[test]
    fn a_refused_artifact_is_forgotten() {
        in_home("build::partial::tests::a_refused_artifact_is_forgotten", 0, &[], || {
            let (cache, hash) = user_cache_with_artifact();
            let (path, elsewhere) = (crate::artifact::path(&cache.join("artifacts"), &hash), cache.join("elsewhere"));
            std::fs::rename(&path, &elsewhere).unwrap();
            std::os::unix::fs::symlink(&elsewhere, &path).unwrap();
            let failed = Failed { artifact: crate::artifact::hex(&hash), module: Some("P".into()), cause: "outside".into(), message: "error: the leap cache: P".into(), refused: true, limit: false };
            let (mut told, mut retried) = (Vec::new(), std::collections::BTreeSet::new());
            evict_failures(std::slice::from_ref(&failed), &mut retried, |l| told.push(l.to_string())).unwrap();
            assert!(told.len() == 1 && told[0].contains("cannot be used (outside): building it from source"), "{told:?}");
            assert!(path.symlink_metadata().is_err() && elsewhere.is_file() && evictions(&cache) > 0);
            assert_eq!(evict_failures(std::slice::from_ref(&failed), &mut retried, |_| panic!("told twice")), Err(Some(failed.message.clone())));
        });
    }

    /// Among the sections of a refused kernel image, those of partial artifacts under its base are as they should be: only
    /// the damaged ones are given up, among them a file cut short that no record admits as a prefix, which is forgotten
    /// also where completing it failed.
    #[test]
    fn a_partial_prefix_is_no_damaged_section() {
        in_home("build::partial::tests::a_partial_prefix_is_no_damaged_section", 0, &[], || {
            let (cache, partial) = user_cache_with_artifact();
            let store = cache.join("artifacts");
            let (short, other, whole) = (artifact(&store, b"short"), artifact(&store, b"other"), artifact(&store, b"whole"));
            let at = |hash: &Hash| {
                let path = crate::artifact::path(&store, hash);
                let (offset, len, section) = Artifact::map(&path, hash).unwrap().place(Section::Kernel).unwrap();
                (crate::artifact::hex(hash), crate::kernel::worker::SectionAt { path, offset: offset as u64, len: len as u64, hash: section })
            };
            let sections = [at(&partial), at(&short), at(&other), at(&whole)];
            let (path, _, _) = install(&cache, &partial, "http://127.0.0.1:1/deferred", false);
            let bytes = std::fs::read(&sections[1].1.path).unwrap();
            std::fs::write(&sections[1].1.path, &bytes[..sections[1].1.offset as usize]).unwrap();
            let mut bytes = std::fs::read(&sections[2].1.path).unwrap();
            bytes[sections[2].1.offset as usize] ^= 1;
            std::fs::write(&sections[2].1.path, bytes).unwrap();
            let damaged: Vec<Hash> = crate::kernel::worker::damaged_sections(&sections).into_iter().map(|(hash, _, _)| hash).collect();
            assert_eq!(damaged, [short, other]);

            // Neither a short file without a record nor one that ends elsewhere than its record says is a prefix.
            let prefix = std::fs::read(&path).unwrap();
            std::fs::write(&path, &prefix[..prefix.len() - 1]).unwrap();
            for (_, at) in &sections[..2] {
                let e = try_kernel_section(at).unwrap_err();
                let failed = Failed { artifact: crate::artifact::hex(&e.artifact), module: None, cause: e.cause, message: "error".into(), refused: false, limit: false };
                evict_failures(&[failed], &mut Default::default(), |_| {}).unwrap();
                assert!(!at.path.exists() && given_up(&cache).contains(&e.artifact));
            }
            assert!(record(&cache, &partial).unwrap().is_some() && sections[3].1.path.exists());
        });
    }

    /// A prefix enters the user's store with its record, unless the store has the artifact: a whole one stays whole.
    #[test]
    fn admission_never_replaces_a_whole_artifact() {
        let root = std::env::temp_dir().join(format!("leap-partial-admit-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = root.join("cache");
        let hash = artifact(&cache.join("artifacts"), b"records");
        let path = crate::artifact::path(&cache.join("artifacts"), &hash);
        let whole = std::fs::read(&path).unwrap();
        let at = cut(&Artifact::map(&path, &hash).unwrap()).unwrap();
        let record = Record { cut: at as u64, prefix: blake3::hash(&whole[..at]).to_hex().to_string(), suffix: blake3::hash(&whole[at..]).to_hex().to_string(),
            deferred: Deferred { url: "http://127.0.0.1:1/none".into(), frame_at: 0, frame: 1, offset: 0, len: 1 }, cold_exts: Some(Vec::new()), kernel: None };
        let staged = root.join("staged");
        std::fs::write(&staged, &whole[..at]).unwrap();
        admit(&cache, &hash, &record, &staged).unwrap();
        assert_eq!(std::fs::read(&path).unwrap(), whole);
        assert!(staged.exists());
        std::fs::remove_file(&path).unwrap();
        admit(&cache, &hash, &record, &staged).unwrap();
        assert_eq!(std::fs::read(&path).unwrap(), &whole[..at]);
        assert_eq!(self::record(&cache, &hash).unwrap(), Some(record));
        // A record that does not read is an error, not an artifact that came whole.
        std::fs::write(crate::artifact::partial_record(&cache, &hash), b"{").unwrap();
        assert!(self::record(&cache, &hash).is_err());
        let _ = std::fs::remove_dir_all(&root);
    }

    /// Read the theorem proof of a partial artifact whose suffix is not to be had: none is served when `corrupt` is
    /// false, another one when it is.
    fn read_the_proof(corrupt: bool) {
        let (cache, hash) = user_cache_with_artifact();
        let served = cache.join("served");
        std::fs::create_dir_all(&served).unwrap();
        let url = if corrupt { format!("{}/deferred", super::super::dependency_cache::tests::serve(served.clone())) } else { "http://127.0.0.1:1/deferred".into() };
        let (path, _, frame) = install(&cache, &hash, &url, corrupt);
        std::fs::write(served.join("deferred"), &frame).unwrap();
        let a = Artifact::map(&path, &hash).unwrap();
        let (offset, len, _) = a.place(Section::Constants).unwrap();
        let mut env = Env::new(vec![]);
        let m = env.add_mapped_module(crate::env::MappedModule::deferred(path, offset, len, hash));
        let st = Store::empty();
        let c = {
            let sec = env.mapped_module(m).section();
            let mut memo = super::super::const_section::DecodeMemo::default();
            sec.decode_const(0, Some(m), &mut super::super::const_section::SharedStoreSink { st: &st }, &mut memo)
        };
        let Kind::Thm { value, .. } = &c.kind else { panic!("a theorem") };
        env.thm_value(&st, value).expect("completed theorem in artifact");
        panic!("the proof read");
    }

    /// What a download notes while a completion runs is there after it.
    #[test]
    fn a_completion_takes_the_notes_that_it_read() {
        let state = std::env::temp_dir().join(format!("leap-to-complete-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&state);
        std::fs::create_dir_all(&state).unwrap();
        let noted = ToComplete::of(&state);
        assert!(!noted.is_pending() && noted.read().unwrap() == (vec![], vec![]));
        noted.add(&[[1; 32], [2; 32]]).unwrap();
        noted.add(&[]).unwrap();
        let (notes, hashes) = noted.read().unwrap();
        assert_eq!((notes.len(), hashes), (2, vec![[1; 32], [2; 32]]));
        noted.add(&[[3; 32]]).unwrap();
        for note in &notes { std::fs::remove_file(note).unwrap(); }
        assert!(noted.is_pending());
        let (notes, hashes) = noted.read().unwrap();
        assert_eq!((notes.len(), hashes), (1, vec![[3; 32]]));
        // One that cannot be read, or says something else, is no empty one.
        std::fs::create_dir(state.join("to-complete/directory")).unwrap();
        assert!(noted.read().is_err() && noted.is_pending());
        std::fs::remove_dir(state.join("to-complete/directory")).unwrap();
        std::fs::write(state.join("to-complete/other"), "x\n").unwrap();
        assert!(noted.read().is_err());
        let _ = std::fs::remove_dir_all(&state);
    }

    /// A kernel section by itself that is used again while the unused ones are removed stays.
    #[test]
    fn a_kernel_section_in_use_stays() {
        let cache = std::env::temp_dir().join(format!("leap-kernels-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&cache);
        std::fs::create_dir_all(cache.join("kernels")).unwrap();
        let file = kernel_alone(&cache, &[1; 32]);
        std::fs::write(&file, b"kernel").unwrap();
        let used = |ago| std::fs::File::open(&file).unwrap().set_modified(std::time::SystemTime::now() - ago).unwrap();
        used(2 * KERNELS_STAY);
        let lock = lock_kernels(&cache).unwrap();
        let removal = std::thread::spawn({ let cache = cache.clone(); move || remove_kernels(&cache, KERNELS_STAY) });
        std::thread::sleep(std::time::Duration::from_millis(50));
        used(std::time::Duration::ZERO);
        drop(lock);
        removal.join().unwrap();
        assert!(file.exists());
        used(2 * KERNELS_STAY);
        remove_kernels(&cache, KERNELS_STAY);
        assert!(!file.exists());
        let _ = std::fs::remove_dir_all(&cache);
    }
}
