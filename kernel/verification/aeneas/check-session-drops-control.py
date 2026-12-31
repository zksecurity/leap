#!/usr/bin/env python3
"""Exercise the Session ownership gate on drop-elaborated Rust, including cleanup after a moving match."""
import importlib.util
import json
import pathlib
import tempfile

spec = importlib.util.spec_from_file_location("session", pathlib.Path(__file__).with_name("check-session-drops.py"))
session = importlib.util.module_from_spec(spec)
spec.loader.exec_module(session)
fixture = session.load("check-staged-drops-control")

DROP = "fn drop(&mut self) { self.active = false; }"
BASE = """pub mod vlean { pub mod verifier {
    pub mod transport {
        pub struct Session { active: bool }
        impl Drop for Session { DROP_BODY }
        pub fn acquire() -> Result<(Session, u64), String> { Ok((Session { active: true }, 1)) }
        pub fn exchange(s: &mut Session) { assert!(s.active); }
        pub fn finish(mut s: Session, keep: bool) { s.active = false; }
    }

    fn consume<T>(_t: T) {}
    pub fn verify_claim(fail: bool) {
        let (mut session, id) = match transport::acquire() {
            Ok(pair) => pair,
            Err(message) => { drop(message); return; },
        };
        transport::exchange(&mut session);
        if fail { transport::finish(session, false); return; }
        transport::finish(session, id != 0);
    }
} }
""".replace("DROP_BODY", DROP)


def main():
    with tempfile.TemporaryDirectory() as tmp:
        work = pathlib.Path(tmp)
        (work / "src").mkdir()
        (work / "Cargo.toml").write_text(fixture.CARGO)

        def run(source):
            image = json.loads(fixture.compile_(work, source).read_bytes())["translated"]
            session.check(image, " ".join(session.sources.lexemes(DROP, session.DROP)))

        run(BASE)
        def replace_finish(statement):
            return BASE.replace("transport::finish(session, false);", statement)

        for source, reason in [
            (replace_finish(""), "Session dropped on a returning path"),
            (replace_finish("drop(session);"), "Session passed to core::mem::drop"),
            (replace_finish("consume(session);"), "Session passed to leap_kernel::vlean::verifier::consume"),
            (replace_finish("let _held = (session, id);"), "Session dropped on a returning path"),
            (replace_finish("struct Held(transport::Session); let _held = Held(session);"), "a declared field owns a Session"),
            (replace_finish("let _held = Some(session);"), "unexpected Session owner"),
            (BASE.replace(DROP, "fn drop(&mut self) {}"), "Session destructor differs"),
        ]:
            try:
                run(source)
            except SystemExit as error:
                if reason not in str(error):
                    raise
                print(f"refused: {error}")
            else:
                raise SystemExit(f"Session control accepted a mutation: {reason}")


if __name__ == "__main__":
    main()
