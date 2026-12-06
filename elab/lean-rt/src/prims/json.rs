//! Lean JSON string parsing and compact printing.
use crate::obj::*;

mod printer;
pub use printer::register;

#[derive(Debug, PartialEq)]
enum Error { Eof, Other(&'static str) }

fn next(source: &str, at: &mut usize) -> Result<char, Error> {
    let Some(c) = source[*at..].chars().next() else { return Err(Error::Eof); };
    *at += c.len_utf8();
    Ok(c)
}

fn hex(source: &str, at: &mut usize) -> Result<u16, Error> {
    match next(source, at)? {
        c @ '0'..='9' => Ok(c as u16 - '0' as u16),
        c @ 'a'..='f' => Ok(c as u16 - 'a' as u16 + 10),
        c @ 'A'..='F' => Ok(c as u16 - 'A' as u16 + 10),
        _ => Err(Error::Other("invalid hex character")),
    }
}

fn surrogate(source: &str, at: &mut usize, low: u16) -> Result<char, Error> {
    if next(source, at)? != '\\' || next(source, at)? != 'u' { return Err(Error::Other("")); }
    if !matches!(next(source, at)?, 'd' | 'D') { return Err(Error::Other("")); }
    let value = (hex(source, at)? << 8) | (hex(source, at)? << 4) | hex(source, at)?;
    if value < 0xc00 { return Err(Error::Other("")); }
    let value = (((u32::from(low) & 0x3ff) << 10) | (u32::from(value) & 0x3ff)) + 0x10000;
    char::from_u32(value).ok_or(Error::Other(""))
}

fn escaped(source: &str, at: &mut usize) -> Result<char, Error> {
    Ok(match next(source, at)? {
        c @ ('\\' | '"' | '/') => c,
        'b' => '\u{8}', 'f' => '\u{c}', 'n' => '\n', 'r' => '\r', 't' => '\t',
        'u' => {
            let value = (hex(source, at)? << 12) | (hex(source, at)? << 8)
                | (hex(source, at)? << 4) | hex(source, at)?;
            if value < 0xd800 || value >= 0xe000 { char::from_u32(u32::from(value)).expect("non-surrogate UInt16") }
            else if value >= 0xdc00 { '\u{fffd}' }
            else {
                // Parsec.attempt resets the input on failure before choosing the replacement character.
                let saved = *at;
                match surrogate(source, at, value) {
                    Ok(c) => c,
                    Err(_) => { *at = saved; '\u{fffd}' }
                }
            }
        }
        _ => return Err(Error::Other("illegal \\u escape")),
    })
}

fn body(source: &str, at: &mut usize, acc: &str) -> Result<String, Error> {
    let mut result = String::from(acc);
    loop {
        match next(source, at)? {
            '"' => return Ok(result),
            '\\' => result.push(escaped(source, at)?),
            c if c >= ' ' => result.push(c),
            _ => return Err(Error::Other("unexpected character in string")),
        }
    }
}

/// Owned accumulator and `(String, String.Pos)` input, as strCore's IR ABI supplies them.
#[inline(never)]
pub fn string_body(acc: O, input: O) -> O {
    unsafe {
        let source = ctor_get(input, 0);
        let mut at = unbx(ctor_get(input, 1));
        let value = body(str_ref(source), &mut at, str_ref(acc));
        let state = if is_exclusive(input) { input } else { let copy = copy_ctor(input); dec(input); copy };
        dec(ctor_get(state, 1));
        ctor_set(state, 1, bx(at));
        dec(acc);
        let (kind, value) = match value {
            Ok(value) => (0, mk_string(&value)),
            Err(Error::Eof) => (1, bx(0)),
            Err(Error::Other(message)) => {
                let error = alloc_ctor(1, 1, 0);
                ctor_set(error, 0, mk_string(message));
                (1, error)
            }
        };
        let result = alloc_ctor(kind, 2, 0);
        ctor_set(result, 0, state);
        ctor_set(result, 1, value);
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    pub(super) struct NoHost;
    impl crate::interp::Host for NoHost {
        fn can_hold_local_handles(&self) -> bool { false }
        fn ext_tag(_: &mut crate::interp::Rt<Self>, _: O) -> crate::interp::R<usize> {
            crate::interp::trap("external object")
        }
        fn ext_proj(_: &mut crate::interp::Rt<Self>, _: O, _: usize) -> crate::interp::R<O> {
            crate::interp::trap("external object")
        }
        fn ext_sproj(_: &mut crate::interp::Rt<Self>, _: O, _: usize, _: usize) -> crate::interp::R<u64> {
            crate::interp::trap("external object")
        }
    }

    fn input(source: &str, at: usize) -> O {
        unsafe {
            let state = alloc_ctor(0, 2, 0);
            ctor_set(state, 0, mk_string(source));
            ctor_set(state, 1, bx(at));
            state
        }
    }

    unsafe fn result(value: O) -> (u8, usize, String, Option<String>) {
        unsafe {
            let state = ctor_get(value, 0);
            let parsed = ctor_get(value, 1);
            let text = if tag(value) == 0 { Some(str_ref(parsed).to_owned()) }
                else if is_scalar(parsed) { None }
                else { Some(str_ref(ctor_get(parsed, 0)).to_owned()) };
            (tag(value), unbx(ctor_get(state, 1)), str_ref(ctor_get(state, 0)).to_owned(), text)
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the Lean core images of elab/lean-meta/lean-toolchain"]
    fn string_parser_matches_lean_ir() {
        let search = std::env::var("LEAP_LEAN_PATH").unwrap().split(':').map(Into::into).collect();
        let root = crate::images::mk_name("Lean.Data.Json.Parser");
        let (mut rt, _images) = crate::load::load(NoHost, crate::images::Images::imported(search, &[root], &mut |_| None).unwrap(), &[], |_| {}).unwrap();
        dec(root);
        let name = crate::images::mk_name("Lean.Json.Parser.strCore");
        let f = rt.find(name).unwrap();
        dec(name);
        // Keep all recursive calls on the reference IR, including when the builtin is installed: its code is decoded,
        // its calls resolved by name, before it is renamed out of the builtin's reach.
        rt.code_of(f);
        let saved_name = rt.fns[f as usize].name;
        let reference_name = Obj::<crate::views::Name>::of_str("JsonStringReference").persist();
        rt.fns[f as usize].name = reference_name;
        let mut cases: Vec<String> = ["", "\"tail", "abc\"tail", "α😀\"", "a\n", "a\0", "\\q", "\\u0Z00", "\\u123", "\\", "\\\"\\\\\\/\\b\\f\\n\\r\\t\""]
            .into_iter().map(str::to_owned).collect();
        for value in [0, 1, 0x1f, 0x7f, 0xd7ff, 0xd800, 0xdbff, 0xdc00, 0xdfff, 0xe000, 0xffff] {
            for tail in ["\"rest", "", "x\"", "\\uDC00\"", "\\uDFFF\"", "\\udbff\"", "\\u0061\"", "\\q"] {
                cases.push(format!("\\u{value:04X}{tail}"));
            }
        }
        let atoms = ["a", "α", "😀", "\\uD800", "\\udc00", "\\u1234", "\\t", "\\q", "\n", "\\\""];
        for a in atoms { for b in atoms { cases.push(format!("{a}{b}\"suffix")); } }
        for case in cases {
            for prefix in ["", "skipα"] {
                let source = format!("{prefix}{case}");
                let state = input(&source, prefix.len());
                inc(state);
                let native = string_body(mk_string("accα"), state);
                let interpreted = rt.call(f, &[mk_string("accα") as u64, input(&source, prefix.len()) as u64]).unwrap() as O;
                unsafe {
                    assert_eq!(result(native), result(interpreted), "{source:?}");
                    assert_eq!(unbx(ctor_get(state, 1)), prefix.len(), "shared input was mutated");
                }
                dec(native);
                dec(interpreted);
                dec(state);
            }
        }
        rt.fns[f as usize].name = saved_name;
        let name = crate::images::mk_name("Lean.Json.Parser.str");
        let wrapper = rt.find(name).unwrap();
        dec(name);
        for source in ["abc\"rest", "\\ud800\\u0061\"", "\\q", "", "α😀\""] {
            let dispatched = rt.call(wrapper, &[input(source, 0) as u64]).unwrap() as O;
            let native = string_body(mk_string(""), input(source, 0));
            unsafe { assert_eq!(result(dispatched), result(native)); }
            dec(dispatched);
            dec(native);
        }
    }

    #[test]
    fn surrogate_attempt_restores_position_and_string_errors_consume_their_character() {
        for (source, value, position) in [
            ("plain\"rest", Ok("plain".into()), 6),
            ("α😀\"", Ok("α😀".into()), 7),
            ("\\ud800\\udc00\"", Ok("\u{10000}".into()), 13),
            ("\\ud800x\"", Ok("\u{fffd}x".into()), 8),
            ("\\ud800\\u0061\"", Ok("\u{fffd}a".into()), 13),
            ("\\udc00\"", Ok("\u{fffd}".into()), 7),
            ("\\ud800\\q", Err(Error::Other("illegal \\u escape")), 8),
            ("a\n", Err(Error::Other("unexpected character in string")), 2),
            ("\\u0Z00", Err(Error::Other("invalid hex character")), 4),
            ("no quote", Err(Error::Eof), 8),
        ] {
            let mut at = 0;
            assert_eq!(body(source, &mut at, ""), value, "{source:?}");
            assert_eq!(at, position, "{source:?}");
        }
    }
}
