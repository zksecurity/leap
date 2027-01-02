//! Pieces of one large file on the server, a few of which a download takes: where each lies, the stretches of the file that a request names
//! for those it takes, and the server's answer to it, taken apart by the lengths that were asked for.
//!
//! The table of the lengths and the answers come from the server and are not trusted: every number is bounded before anything of its size is
//! read or asked for. What a piece holds is checked by who takes it.
use std::{io::Read, path::Path};

/// The most pieces of a file, the longest and the most bytes of all.
const MOST_PIECES: usize = 1 << 18;
const LONGEST_PIECE: u64 = 32 << 20;
const MOST_BYTES: u64 = 8 << 30;
/// Pieces with fewer bytes than this between them are asked for as one stretch, whose bytes between them are dropped.
const BRIDGED: u64 = 64 << 10;
/// The most stretches that one request names: with two numbers of ten digits each their line stays below the 8 KiB that servers take.
const NAMED: usize = 350;
/// The longest line of a part's head, the most lines of one, and the longest head.
const LINE: usize = 1 << 10;
const LINES: usize = 16;
const HEAD: usize = 4 << 10;
/// The most lines of an answer's own head and their bytes, and the most redirections before it.
const ANSWER_LINES: usize = 100;
const ANSWER_HEAD: usize = 64 << 10;
const REDIRECTIONS: usize = 5;
/// The requests in a row that bring no piece after which a download has failed, and the wait before the second, doubled for each one after it.
const ATTEMPTS: u32 = 4;
/// The answers of one download that may break off, also after some pieces, before it has failed.
const BROKEN: u32 = 16;
const WAIT: std::time::Duration = std::time::Duration::from_millis(if cfg!(test) { 5 } else { 1000 });

/// Where pieces lie in a file of `total` bytes: the first byte of each and the one after its last, none before the end of the one before it.
pub(crate) struct Pieces {
    places: Vec<(u64, u64)>,
    total: u64,
}

impl Pieces {
    /// Pieces of the lengths `lens` that follow each other and are the whole file: refused when they are more, longer or more bytes than a file's.
    pub(crate) fn new(lens: impl IntoIterator<Item = u64>) -> Result<Self, String> {
        let mut places = Vec::new();
        let mut end = 0u64;
        for len in lens {
            if places.len() == MOST_PIECES { return Err(format!("more than {MOST_PIECES} pieces")); }
            if len > LONGEST_PIECE { return Err(format!("a piece of {len} bytes")); }
            places.push((end, end + len));
            end += len;
            if end > MOST_BYTES { return Err(format!("more than {MOST_BYTES} bytes")); }
        }
        Ok(Pieces { places, total: end })
    }

    /// Pieces at `places`, each its first byte and its length, of a file of `total` bytes: refused when one is before the end of the one before
    /// it or past the file's, or too long.
    pub(crate) fn at(places: impl IntoIterator<Item = (u64, u64)>, total: u64) -> Result<Self, String> {
        let mut end = 0;
        let places = places.into_iter().enumerate().map(|(i, (at, len))| {
            if i == MOST_PIECES { return Err(format!("more than {MOST_PIECES} pieces")); }
            if at < end || len > LONGEST_PIECE || total > MOST_BYTES || at.checked_add(len).is_none_or(|end| end > total) { return Err(format!("a piece at {at}+{len} of {total} bytes")); }
            end = at + len;
            Ok((at, end))
        }).collect::<Result<Vec<_>, String>>()?;
        Ok(Pieces { places, total })
    }

    /// The first byte of the piece `i` and the one after its last.
    pub(crate) fn place(&self, i: usize) -> (u64, u64) { self.places[i] }

    /// The bytes of the file.
    pub(crate) fn total(&self) -> u64 { self.total }

    /// The stretches that hold the pieces `wanted`, which ascend, in order, each with the pieces it holds: an empty piece is in none.
    pub(crate) fn stretches(&self, wanted: impl IntoIterator<Item = usize>) -> Vec<Stretch> {
        let mut stretches: Vec<Stretch> = Vec::new();
        for i in wanted {
            let (start, end) = self.place(i);
            if start == end { continue; }
            match stretches.last_mut() {
                Some(last) if start - last.end <= BRIDGED => {
                    last.end = end;
                    last.pieces.push(i);
                }
                _ => stretches.push(Stretch { start, end, pieces: vec![i] }),
            }
        }
        stretches
    }
}

/// The bytes from `start` to before `end` of a file, with the numbers of the pieces wanted of them.
#[derive(Debug, PartialEq)]
pub(crate) struct Stretch {
    pub start: u64,
    pub end: u64,
    pub pieces: Vec<usize>,
}

/// The stretches of each request that asks for `stretches`.
pub(crate) fn requests(stretches: &[Stretch]) -> impl Iterator<Item = &[Stretch]> { stretches.chunks(NAMED) }

/// The value of the `Range` header that names `stretches`.
pub(crate) fn range_header(stretches: &[Stretch]) -> String {
    let ranges: Vec<String> = stretches.iter().map(|s| format!("{}-{}", s.start, s.end - 1)).collect();
    format!("bytes={}", ranges.join(","))
}

/// The most bytes an answer to a request for `stretches` can have.
pub(crate) fn most_answered(stretches: &[Stretch]) -> u64 {
    stretches.iter().map(|s| s.end - s.start + (HEAD + LINE) as u64).sum::<u64>() + LINE as u64
}

/// Take the pieces of `stretches` of a file of `total` bytes from the server's answer `body`, a partial one (206), of the content type
/// `content_type` and, when that is of a single part, the content range `content_range`: each in order, whole, given to `take` with its number.
/// Refused unless the answer has exactly these stretches, each once and in this order.
pub(crate) fn take_answer(body: impl Read, content_type: &str, content_range: Option<&str>, pieces: &Pieces, stretches: &[Stretch],
    mut take: impl FnMut(usize, Vec<u8>) -> Result<(), String>) -> Result<(), String>
{
    let mut body = std::io::BufReader::new(body);
    let total = pieces.total();
    let mut stretch = |body: &mut std::io::BufReader<_>, s: &Stretch| -> Result<(), String> {
        let mut at = s.start;
        for &i in &s.pieces {
            let (start, end) = pieces.place(i);
            skip(body, start - at)?;
            let mut bytes = Vec::new();
            body.by_ref().take(end - start).read_to_end(&mut bytes).map_err(|e| e.to_string())?;
            if bytes.len() as u64 != end - start { return Err("an answer that ends early".into()); }
            take(i, bytes)?;
            at = end;
        }
        Ok(())
    };
    let Some(boundary) = boundary(content_type)? else {
        // A single stretch comes as it is.
        let [only] = stretches else { return Err(format!("one part for {} stretches", stretches.len())); };
        is_range(content_range.ok_or("a part without its range")?, only, total)?;
        stretch(&mut body, only)?;
        return ends(&mut body);
    };
    // The line before the first separator may be missing.
    let mut head = 0;
    let mut first = line(&mut body, &mut head)?;
    if first.is_empty() { first = line(&mut body, &mut head)?; }
    if first != format!("--{boundary}").as_bytes() { return Err("an answer that begins with no part".into()); }
    for (n, s) in stretches.iter().enumerate() {
        let mut range = None;
        let mut head = 0;
        for lines in 0.. {
            let line = line(&mut body, &mut head)?;
            if line.is_empty() { break; }
            if lines == LINES { return Err(format!("a part's head of more than {LINES} lines")); }
            let line = std::str::from_utf8(&line).map_err(|_| "a part's head that is no text")?;
            let (name, value) = line.split_once(':').ok_or("a line of a part's head without a name")?;
            if name.eq_ignore_ascii_case("content-range") && range.replace(value.trim().to_owned()).is_some() { return Err("a part with two ranges".into()); }
        }
        is_range(&range.ok_or("a part without its range")?, s, total)?;
        stretch(&mut body, s)?;
        // By the length alone: the bytes of a part can hold the separator.
        let mut head = 0;
        if !line(&mut body, &mut head)?.is_empty() { return Err("a part longer than its range".into()); }
        let last = n + 1 == stretches.len();
        if line(&mut body, &mut head)? != format!("--{boundary}{}", if last { "--" } else { "" }).as_bytes() { return Err(format!("another separator than expected after part {n}")); }
    }
    ends(&mut body)
}

/// The pieces `wanted`, which ascend, of the file at `url` whose pieces lie at `pieces`, each given to `take` with its number, in order: in as few
/// requests as name them, an answer that breaks off asked for again from the first piece it didn't bring. The bytes that were asked for.
/// curl's errors go to `errors`. A piece that `take` refuses ends the download, and so does `watch`.
pub(crate) fn fetch(url: &str, pieces: &Pieces, wanted: impl IntoIterator<Item = usize>, errors: &Path, watch: &super::dependency_cache::Watch, mut take: impl FnMut(usize, Vec<u8>) -> Result<(), String>) -> Result<u64, String> {
    let mut left: std::collections::VecDeque<usize> = wanted.into_iter().filter(|&i| { let (start, end) = pieces.place(i); start < end }).collect();
    let (mut bytes, mut tries) = (0, Tries::default());
    while !left.is_empty() {
        let stretches = pieces.stretches(left.iter().copied());
        let asked = requests(&stretches).next().expect("a stretch");
        let (mut came, mut refused) = (0, false);
        let answer = ask(url, pieces, asked, errors, watch, |i, piece| {
            debug_assert_eq!(left.get(came), Some(&i));
            take(i, piece).inspect_err(|_| refused = true)?;
            came += 1;
            Ok(())
        });
        left.drain(..came);
        watch.goes_on()?;
        match answer {
            Ok(()) => {
                bytes += asked.iter().map(|s| s.end - s.start).sum::<u64>();
                tries.came();
            }
            Err(e) => {
                if refused || tries.end(came, &e) { return Err(format!("{url}: {e}")); }
                watch.wait(WAIT * 2u32.pow(tries.in_a_row - 1))?;
            }
        }
    }
    Ok(bytes)
}

/// The requests of a download that failed so far.
#[derive(Default)]
struct Tries {
    /// Those in a row that brought no piece, with the one before them that brought some and broke off.
    in_a_row: u32,
    /// All that broke off.
    broken: u32,
    /// Those in a row that got no connection ([`super::dependency_cache::unreachable`]).
    offline: u32,
    /// Whether any brought a piece.
    any: bool,
}

impl Tries {
    /// A request went well.
    fn came(&mut self) { (self.in_a_row, self.offline, self.any) = (0, 0, true); }

    /// Whether the download ends with a request that failed with `error` after `came` pieces. Without a connection the second time in a row it does
    /// when it never brought anything: there is likely none to wait for.
    fn end(&mut self, came: usize, error: &str) -> bool {
        self.in_a_row = if came > 0 { 1 } else { self.in_a_row + 1 };
        self.broken += 1;
        self.any |= came > 0;
        self.offline = if came == 0 && super::dependency_cache::unreachable(error).is_some() { self.offline + 1 } else { 0 };
        !self.any && self.offline == 2 || self.in_a_row == ATTEMPTS || self.broken == BROKEN
    }
}

/// One request for `stretches` of the file at `url`, and its answer ([`take_answer`]).
fn ask(url: &str, pieces: &Pieces, stretches: &[Stretch], errors: &Path, watch: &super::dependency_cache::Watch, take: impl FnMut(usize, Vec<u8>) -> Result<(), String>) -> Result<(), String> {
    let mut curl = super::partial::curl();
    // The heads come before the body in the output, those of redirections first.
    curl.args(["--silent", "--include", "--suppress-connect-headers", "--fail", "--max-redirs", &REDIRECTIONS.to_string(), "--retry", "0",
        "--header", &format!("Range: {}", range_header(stretches)), "--output", "-", "--", url])
        .stdin(std::process::Stdio::null()).stdout(std::process::Stdio::piped())
        .stderr(std::fs::File::create(errors).map_err(|e| format!("{}: {e}", errors.display()))?);
    let child = watch.start(&mut curl)?;
    let most = most_answered(stretches) + ((REDIRECTIONS + 1) * ANSWER_HEAD) as u64;
    let mut out = std::io::BufReader::with_capacity(1 << 20, child.lock().expect("a transfer").stdout.take().expect("curl's output").take(most));
    let taken = answer_head(&mut out).and_then(|(kind, range)| take_answer(&mut out, &kind, range.as_deref(), pieces, stretches, take));
    // An answer that was taken whole has ended; curl is ended with any other.
    if taken.is_err() { let _ = child.lock().expect("a transfer").kill(); }
    drop(out);
    let status = child.lock().expect("a transfer").wait().map_err(|e| format!("curl: {e}"))?;
    match taken {
        Ok(()) if status.success() => Ok(()),
        taken => {
            let said = std::fs::read_to_string(errors).unwrap_or_default();
            Err(match (said.trim(), taken) { ("", Err(e)) => e, ("", Ok(())) => format!("curl {status}"), (said, _) => said.to_owned() })
        }
    }
}

/// The content type and the content range of the answer that `body` begins with, a partial one, after those that redirect.
fn answer_head(body: &mut impl std::io::BufRead) -> Result<(String, Option<String>), String> {
    for _ in 0..=REDIRECTIONS {
        let mut head = 0;
        let mut next = |body: &mut _| -> Result<String, String> {
            let mut line = Vec::new();
            std::io::BufRead::read_until(&mut Read::take(Read::by_ref(body), (ANSWER_HEAD - head) as u64), b'\n', &mut line).map_err(|e| e.to_string())?;
            head += line.len();
            let line = line.strip_suffix(b"\n").ok_or("an answer whose head doesn't end")?;
            String::from_utf8(line.strip_suffix(b"\r").unwrap_or(line).to_vec()).map_err(|_| "an answer's head that is no text".into())
        };
        let status = next(body)?;
        let code = status.strip_prefix("HTTP/").and_then(|s| s.split(' ').nth(1)).ok_or("an answer without a status")?.to_owned();
        let (mut kind, mut range) = (None, None);
        for lines in 0.. {
            let line = next(body)?;
            if line.is_empty() { break; }
            if lines == ANSWER_LINES { return Err(format!("an answer's head of more than {ANSWER_LINES} lines")); }
            let Some((name, value)) = line.split_once(':') else { continue };
            for (field, of) in [("content-type", &mut kind), ("content-range", &mut range)] {
                if name.eq_ignore_ascii_case(field) && of.replace(value.trim().to_owned()).is_some() { return Err(format!("an answer with two of {field}")); }
            }
        }
        match code.as_str() {
            "206" => return Ok((kind.unwrap_or_default(), range)),
            "301" | "302" | "303" | "307" | "308" => {}
            _ => return Err(format!("an answer of status {code}, not a partial one")),
        }
    }
    Err(format!("more than {REDIRECTIONS} redirections"))
}

/// The separator of a content type of several parts; none for another type.
fn boundary(content_type: &str) -> Result<Option<String>, String> {
    let mut fields = content_type.split(';');
    if !fields.next().unwrap_or("").trim().eq_ignore_ascii_case("multipart/byteranges") { return Ok(None); }
    let mut found = None;
    for field in fields {
        let Some((name, value)) = field.split_once('=') else { continue };
        if !name.trim().eq_ignore_ascii_case("boundary") { continue; }
        let value = value.trim();
        let value = value.strip_prefix('"').and_then(|v| v.strip_suffix('"')).unwrap_or(value);
        if value.is_empty() || value.len() > 70 || !value.bytes().all(|b| b.is_ascii_alphanumeric() || b"'()+_,-./:=? ".contains(&b)) { return Err("a separator of other signs than one has".into()); }
        if found.replace(value.to_owned()).is_some() { return Err("two separators".into()); }
    }
    found.map(Some).ok_or_else(|| "several parts without a separator".into())
}

/// Whether the content range `range` is that of `stretch` in a file of `total` bytes.
fn is_range(range: &str, stretch: &Stretch, total: u64) -> Result<(), String> {
    let expected = format!("bytes {}-{}/{total}", stretch.start, stretch.end - 1);
    if range.trim() == expected { Ok(()) } else { Err(format!("another range than {expected}")) }
}

/// The next line of `body` without its end; `head` counts the bytes of the lines of a head.
fn line(body: &mut impl std::io::BufRead, head: &mut usize) -> Result<Vec<u8>, String> {
    let mut line = Vec::new();
    std::io::BufRead::read_until(&mut body.by_ref().take(LINE as u64), b'\n', &mut line).map_err(|e| e.to_string())?;
    *head += line.len();
    if *head > HEAD { return Err(format!("a part's head of more than {HEAD} bytes")); }
    let end = line.strip_suffix(b"\r\n").ok_or("a line that doesn't end")?.len();
    line.truncate(end);
    Ok(line)
}

fn skip(body: &mut impl Read, bytes: u64) -> Result<(), String> {
    let skipped = std::io::copy(&mut body.by_ref().take(bytes), &mut std::io::sink()).map_err(|e| e.to_string())?;
    if skipped == bytes { Ok(()) } else { Err("an answer that ends early".into()) }
}

/// Nothing follows but a few bytes that say nothing.
fn ends(body: &mut impl Read) -> Result<(), String> {
    let mut rest = Vec::new();
    body.by_ref().take(257).read_to_end(&mut rest).map_err(|e| e.to_string())?;
    if rest.len() <= 256 { Ok(()) } else { Err("an answer longer than was asked for".into()) }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A file of pieces of these lengths, each byte told by its place.
    fn file(lens: &[u64]) -> (Pieces, Vec<u8>) {
        let pieces = Pieces::new(lens.iter().copied()).unwrap();
        let bytes = (0..pieces.total()).map(|i| (i % 251) as u8).collect();
        (pieces, bytes)
    }

    /// The answer of a server that has `bytes`, as nginx writes it.
    fn answer(bytes: &[u8], stretches: &[Stretch]) -> (String, Option<String>, Vec<u8>) {
        let range = |s: &Stretch| format!("bytes {}-{}/{}", s.start, s.end - 1, bytes.len());
        let of = |s: &Stretch| &bytes[s.start as usize..s.end as usize];
        if let [only] = stretches { return ("application/octet-stream".into(), Some(range(only)), of(only).to_vec()); }
        let mut body = Vec::new();
        for s in stretches { body.extend([format!("\r\n--00012\r\nContent-Type: application/octet-stream\r\nContent-Range: {}\r\n\r\n", range(s)).as_bytes(), of(s)].concat()); }
        body.extend(b"\r\n--00012--\r\n");
        ("multipart/byteranges; boundary=00012".into(), None, body)
    }

    fn taken(pieces: &Pieces, stretches: &[Stretch], (kind, range, body): &(String, Option<String>, Vec<u8>)) -> Result<Vec<(usize, Vec<u8>)>, String> {
        let mut taken = Vec::new();
        take_answer(&body[..], kind, range.as_deref(), pieces, stretches, |i, bytes| { taken.push((i, bytes)); Ok(()) })?;
        Ok(taken)
    }

    #[test]
    fn pieces_near_each_other_are_one_stretch_and_come_whole() {
        let (pieces, bytes) = file(&[10, 0, 100_000, 5, 60_000, 7, 70_000, 9]);
        let of = |i: usize| { let (a, b) = pieces.place(i); (i, bytes[a as usize..b as usize].to_vec()) };
        for (wanted, ends) in [(vec![0, 3], vec![(0, 10), (100_010, 100_015)]), (vec![3, 5, 7], vec![(100_010, 160_022), (230_022, 230_031)]),
            (vec![2], vec![(10, 100_010)]), (vec![0, 1, 2, 3, 4, 5, 6, 7], vec![(0, 230_031)])]
        {
            let stretches = pieces.stretches(wanted.iter().copied());
            assert_eq!(stretches.iter().map(|s| (s.start, s.end)).collect::<Vec<_>>(), ends);
            let answer = answer(&bytes, &stretches);
            assert!(answer.2.len() as u64 <= most_answered(&stretches));
            assert_eq!(taken(&pieces, &stretches, &answer), Ok(wanted.into_iter().filter(|&i| i != 1).map(of).collect()));
        }
        assert_eq!(range_header(&pieces.stretches([0, 3])), "bytes=0-9,100010-100014");
        assert!(pieces.stretches([1]).is_empty());
    }

    #[test]
    fn a_request_names_no_more_than_a_server_takes() {
        let pieces = Pieces::new((0..2000).map(|_| BRIDGED + 1)).unwrap();
        let stretches = pieces.stretches((0..1000).map(|i| 2 * i));
        assert_eq!(stretches.len(), 1000);
        assert_eq!(requests(&stretches).map(<[_]>::len).collect::<Vec<_>>(), [350, 350, 300]);
        let far = [Stretch { start: MOST_BYTES - 2, end: MOST_BYTES, pieces: vec![] }];
        assert!(NAMED * (range_header(&far).len() - "bytes=".len() + 1) < 8000);
    }

    /// A part can hold what separates the parts.
    #[test]
    fn a_separator_in_a_part_is_a_part_s() {
        let (pieces, mut bytes) = file(&[100, 100_000, 100]);
        bytes[20..33].copy_from_slice(b"\r\n--00012--\r\n");
        let stretches = pieces.stretches([0, 2]);
        assert_eq!(taken(&pieces, &stretches, &answer(&bytes, &stretches)).unwrap()[0].1, bytes[..100]);
    }

    #[test]
    fn a_table_of_too_much_is_refused() {
        assert_eq!(Pieces::at([(5, 10), (15, 0), (20, 1)], 21).unwrap().places, [(5, 15), (15, 15), (20, 21)]);
        for (places, total) in [(vec![(5, 10), (14, 1)], 21), (vec![(5, 10)], 14), (vec![(u64::MAX, 2)], u64::MAX), (vec![(0, LONGEST_PIECE + 1)], MOST_BYTES), (vec![(0, 1)], MOST_BYTES + 1)] {
            assert!(Pieces::at(places.iter().copied(), total).is_err(), "{places:?} of {total}");
        }
        assert!(Pieces::new([LONGEST_PIECE]).is_ok() && Pieces::new([LONGEST_PIECE + 1]).is_err() && Pieces::new([u64::MAX, u64::MAX]).is_err());
        assert!(Pieces::new((0..MOST_BYTES / LONGEST_PIECE).map(|_| LONGEST_PIECE)).is_ok() && Pieces::new((0..MOST_BYTES / LONGEST_PIECE + 1).map(|_| LONGEST_PIECE)).is_err());
        assert!(Pieces::new((0..=MOST_PIECES).map(|_| 0)).is_err());
    }

    #[test]
    fn an_answer_other_than_asked_is_refused() {
        let (pieces, bytes) = file(&[10, 100_000, 10, 100_000, 10]);
        let stretches = pieces.stretches([0, 2, 4]);
        let good = answer(&bytes, &stretches);
        assert_eq!(taken(&pieces, &stretches, &good).unwrap().len(), 3);
        let text = |s: &str| s.replace("\n", "\r\n").into_bytes();
        let with = |from: &str, to: &str| {
            let (from, to) = (text(from), text(to));
            let at = good.2.windows(from.len()).position(|w| w == from).expect("what to replace");
            (good.0.clone(), None, [&good.2[..at], &to[..], &good.2[at + from.len()..]].concat())
        };
        for (what, answer) in [
            ("another range", with("bytes 0-9/", "bytes 1-10/")), ("another length", with("bytes 0-9/", "bytes 0-8/")), ("another total", with("/200030", "/200031")),
            ("a range twice", with("Content-Range: bytes 0-9/200030\n", "Content-Range: bytes 0-9/200030\nContent-Range: bytes 0-9/200030\n")),
            ("no range", with("Content-Range: bytes 0-9/200030\n", "")), ("an open range", with("bytes 0-9/200030", "bytes 0-9/*")),
            ("a long line", with("Content-Type", &"x".repeat(LINE))), ("many lines", with("Content-Type", &format!("{}Content-Type", "a: b\n".repeat(LINES)))),
            ("another separator", with("--00012--", "--00013--")), ("a part more", with("--00012--", "--00012")), ("no name", with("Content-Type:", "Content-Type")),
            ("the parts in another order", answer(&bytes, &pieces.stretches([0]).into_iter().chain(pieces.stretches([4])).chain(pieces.stretches([2])).collect::<Vec<_>>())),
            ("a part twice", answer(&bytes, &[pieces.stretches([0]), pieces.stretches([0]), pieces.stretches([2])].into_iter().flatten().collect::<Vec<_>>())),
            ("a part less", answer(&bytes, &pieces.stretches([0, 2]))), ("one part", answer(&bytes, &pieces.stretches([0]))),
            ("much after the end", (good.0.clone(), None, [&good.2[..], &[b'x'; 300]].concat())),
            ("no separator", ("multipart/byteranges".into(), None, good.2.clone())), ("two separators", (format!("{}; boundary=1", good.0), None, good.2.clone())),
            ("a separator of other signs", ("multipart/byteranges; boundary=\"0\r\n1\"".into(), None, good.2.clone())),
        ] {
            assert!(taken(&pieces, &stretches, &answer).is_err(), "{what}");
        }
        for len in 0..good.2.len() - 2 { assert!(taken(&pieces, &stretches, &(good.0.clone(), None, good.2[..len].to_vec())).is_err(), "{len} bytes"); }
        // The whole file, as a server without ranges sends it, and a single stretch that is another.
        let one = pieces.stretches([2]);
        assert!(taken(&pieces, &one, &("application/octet-stream".into(), None, bytes.clone())).is_err());
        assert!(taken(&pieces, &one, &answer(&bytes, &pieces.stretches([4]))).is_err());
        // What takes a piece can refuse it.
        assert_eq!(take_answer(&good.2[..], &good.0, None, &pieces, &stretches, |i, _| if i == 2 { Err("no".into()) } else { Ok(()) }), Err("no".into()));
    }

    /// A server that gives each request the answer that `answer` makes of the value of its `Range` header and the number of the request, then hangs up.
    fn serve(answer: impl Fn(usize, &str) -> Vec<u8> + Send + 'static) -> String {
        use std::io::{BufRead, Write};
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}/file", listener.local_addr().unwrap());
        std::thread::spawn(move || for (n, stream) in listener.incoming().enumerate() {
            let mut stream = stream.unwrap();
            let mut range = String::new();
            for line in std::io::BufReader::new(stream.try_clone().unwrap()).lines() {
                let line = line.unwrap();
                if line.is_empty() { break; }
                if let Some(value) = line.strip_prefix("Range: ") { range = value.to_owned(); }
            }
            let _ = stream.write_all(&answer(n, &range));
        });
        url
    }

    /// An answer with its head.
    fn whole((kind, range, body): &(String, Option<String>, Vec<u8>)) -> Vec<u8> {
        let range = range.as_ref().map_or(String::new(), |r| format!("Content-Range: {r}\r\n"));
        [format!("HTTP/1.1 206 Partial Content\r\nContent-Type: {kind}\r\n{range}Content-Length: {}\r\nConnection: close\r\n\r\n", body.len()).as_bytes(), body].concat()
    }

    /// The stretches that a `Range` header names.
    fn named(range: &str) -> Vec<Stretch> {
        range.strip_prefix("bytes=").unwrap().split(',').map(|r| {
            let (start, last) = r.split_once('-').unwrap();
            Stretch { start: start.parse().unwrap(), end: last.parse::<u64>().unwrap() + 1, pieces: vec![] }
        }).collect()
    }

    fn fetched(url: &str, pieces: &Pieces, wanted: &[usize]) -> Result<Vec<(usize, Vec<u8>)>, String> {
        let errors = std::env::temp_dir().join(format!("leap-stretches-{}", leap_sys::fs::unique_name()));
        let mut taken = Vec::new();
        let result = fetch(url, pieces, wanted.iter().copied(), &errors, &Default::default(), |i, bytes| { taken.push((i, bytes)); Ok(()) });
        let _ = std::fs::remove_file(&errors);
        result.map(|_| taken)
    }

    #[test]
    fn pieces_come_in_as_many_requests_as_name_them() {
        let (pieces, bytes) = file(&(0..900).map(|i| if i % 2 == 0 { 3 } else { BRIDGED + 1 }).collect::<Vec<_>>());
        let wanted: Vec<usize> = (0..900).step_by(2).collect();
        let of: Vec<(usize, Vec<u8>)> = wanted.iter().map(|&i| { let (a, b) = pieces.place(i); (i, bytes[a as usize..b as usize].to_vec()) }).collect();
        let requests = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
        // Some answers break off, one before its first piece; the pieces that came are not asked for again.
        for broken in [false, true] {
            let (bytes, count) = (bytes.clone(), requests.clone());
            count.store(0, std::sync::atomic::Ordering::SeqCst);
            let url = serve(move |n, range| {
                count.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                let answer = whole(&answer(&bytes, &named(range)));
                let len = if broken && n == 0 { 400 } else if broken && n == 1 { 20 } else { answer.len() };
                answer[..len].to_vec()
            });
            assert_eq!(fetched(&url, &pieces, &wanted).unwrap(), of);
            assert_eq!(requests.load(std::sync::atomic::Ordering::SeqCst), if broken { 4 } else { 2 });
        }
    }

    /// A server whose every answer brings a piece and breaks off is not asked for ever.
    #[test]
    fn a_download_that_breaks_off_often_fails() {
        let (pieces, bytes) = file(&(0..200).map(|i| if i % 2 == 0 { 3 } else { BRIDGED + 1 }).collect::<Vec<_>>());
        let requests = std::sync::Arc::new(std::sync::atomic::AtomicU32::new(0));
        let count = requests.clone();
        let url = serve(move |_, range| {
            count.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            whole(&answer(&bytes, &named(range)))[..400].to_vec()
        });
        assert!(fetched(&url, &pieces, &(0..200).step_by(2).collect::<Vec<_>>()).is_err());
        assert_eq!(requests.load(std::sync::atomic::Ordering::SeqCst), BROKEN);
    }

    /// Two requests in a row without a connection end a download that brought nothing; another failure between them, or a piece that came, does not
    /// count as one.
    #[test]
    fn a_download_without_a_connection_ends_sooner() {
        let (offline, other) = ("curl: (7) Failed to connect to h port 80", "curl: (52) Empty reply from server");
        let ends = |failures: &[(usize, &str)]| { let mut tries = Tries::default(); failures.iter().position(|&(came, error)| tries.end(came, error)).map(|i| i + 1) };
        assert_eq!(ends(&[(0, offline), (0, offline)]), Some(2));
        assert_eq!(ends(&[(0, other), (0, offline)]), None);
        assert_eq!(ends(&[(0, other), (0, offline), (0, offline)]), Some(3));
        assert_eq!(ends(&[(0, offline), (0, other), (0, offline)]), None);
        assert_eq!(ends(&[(1, other), (0, offline), (0, offline)]), None);
        assert_eq!(ends(&[(1, other), (0, offline), (0, offline), (0, offline)]), Some(ATTEMPTS as usize));
        let mut tries = Tries::default();
        tries.came();
        assert!(!tries.end(0, offline) && !tries.end(0, offline));
    }

    #[test]
    fn an_answer_that_is_not_partial_is_refused() {
        let (pieces, bytes) = file(&[10, 100_000, 10]);
        let good = whole(&answer(&bytes, &pieces.stretches([0, 2])));
        let of = |answer: Vec<u8>| { let url = serve(move |_, _| answer.clone()); fetched(&url, &pieces, &[0, 2]) };
        assert_eq!(of(good.clone()).unwrap().len(), 2);
        let head = |status: &str, more: &str| format!("HTTP/1.1 {status}\r\nConnection: close\r\n{more}\r\n").into_bytes();
        for (what, bad) in [("the whole file", [head("200 OK", &format!("Content-Length: {}\r\n", bytes.len())), bytes.clone()].concat()), ("none", head("404 Not Found", "Content-Length: 0\r\n")),
            ("a long head", head("206 Partial Content", &format!("X: {}\r\n", "x".repeat(ANSWER_HEAD)))), ("many lines", head("206 Partial Content", &"X: x\r\n".repeat(ANSWER_LINES + 1))),
            ("nothing", Vec::new()), ("two types", head("206 Partial Content", "Content-Type: a\r\nContent-Type: b\r\n"))]
        {
            assert!(of(bad).is_err(), "{what}");
        }
        // A redirection to a file here is not followed; one to a server is.
        assert!(of(head("302 Found", "Location: file:///etc/hostname\r\nContent-Length: 0\r\n")).is_err());
        let there = serve(move |_, _| good.clone());
        assert_eq!(of(head("302 Found", &format!("Location: {there}\r\nContent-Length: 0\r\n"))).unwrap().len(), 2);
    }

    /// What takes the pieces ends the download, which isn't tried again.
    #[test]
    fn a_refused_piece_ends_the_download() {
        let (pieces, bytes) = file(&[10, 100_000, 10]);
        let url = serve(move |n, range| if n == 0 { whole(&answer(&bytes, &named(range))) } else { panic!("another request") });
        let errors = std::env::temp_dir().join(format!("leap-stretches-{}", leap_sys::fs::unique_name()));
        let result = fetch(&url, &pieces, [0, 2], &errors, &Default::default(), |i, _| if i == 2 { Err("no".into()) } else { Ok(()) });
        assert!(result.unwrap_err().ends_with(": no"));
        let _ = std::fs::remove_file(&errors);
    }
}
