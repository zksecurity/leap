#!/usr/bin/env python3
"""Check the compiled Session destructor and all transfers of its ownership on drop-elaborated MIR.

The opaque acquire, exchange and finish bodies are pinned in the main image. Outside those bodies only verify_claim
may own a Session, including the pair and Result returned by acquire. A move leaves no drop in elaborated MIR.
A returning path must never drop an owner or transfer it to a callee other than finish. Cleanup edges are counted
separately: the destructor there releases HELPER, so excluding transport on a run requires excluding acquisition
even on prefixes that unwind.
"""
import importlib.util
import json
import pathlib
import sys


def load(name):
    spec = importlib.util.spec_from_file_location(name, pathlib.Path(__file__).with_name(name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


mir = load("check-guard-drops")
sources = load("check-opaque-sources")
VERIFY = "leap_kernel::vlean::verifier::verify_claim"
TRANSPORT = "leap_kernel::vlean::verifier::transport::"
SESSION = TRANSPORT + "Session"
DROP = TRANSPORT + "{impl}::drop"
OPS = {TRANSPORT + op for op in ("acquire", "exchange", "finish")}
DROP_BODY = (
    "fn drop (& mut self ) { if ! self . active { return ; } self . active = false ; if let Some ( conn ) = self . "
    "conn . take () { conn . close (); } let mut guard = HELPER . lock (). unwrap_or_else ( PoisonError :: "
    "into_inner ); guard . busy = false ; let waiters = std :: mem :: take (& mut guard . waiters ); crate :: "
    "storage :: page_cache :: unlock ( guard ); for ( _ , tx ) in waiters { let _ = tx . send (()); } }"
)


def check(image, drop_body):
    if image["options"]["mir"] != "Elaborated":
        raise SystemExit("expected drop-elaborated MIR")
    types, functions = image["type_decls"], image["fun_decls"]
    names = {i: mir.path(d["item_meta"]) for i, d in enumerate(functions) if d}
    resolve = mir.type_resolver(image)
    session, = [i for i, d in enumerate(types) if d and mir.path(d["item_meta"]) == SESSION]
    owns, owners = mir.ownership(types, resolve, {session})
    if owners != {session}:
        raise SystemExit(f"a declared field owns a Session: {sorted(owners - {session})}")

    def is_session(ty):
        ty = resolve(ty)
        return mir.type_head(ty) == "Adt" and ty["Adt"]["id"] == session

    def unique(name):
        matches = [functions[i] for i, n in names.items() if n == name]
        if len(matches) != 1 or "Structured" not in matches[0]["body"]:
            raise SystemExit(f"expected one compiled body for {name}")
        return matches[0]

    destructor = unique(DROP)
    trait = destructor["src"]["TraitImpl"]["trait_ref"]
    receiver, = trait["generics"]["types"]
    if mir.path(image["trait_decls"][trait["id"]]["item_meta"]) != "core::ops::drop::Drop" or not is_session(receiver):
        raise SystemExit("expected Drop for Session")
    expanded, text = sources.span_text({f["id"]: f for f in image["files"]}, destructor, DROP)
    if expanded or " ".join(sources.lexemes(text, DROP)) != drop_body:
        raise SystemExit("Session destructor differs from the reviewed implementation")

    for name in OPS | {VERIFY}:
        unique(name)
    result = resolve(unique(TRANSPORT + "acquire")["signature"]["output"])
    pair = resolve(result["Adt"]["generics"]["types"][0])
    if not is_session(pair["Adt"]["generics"]["types"][0]):
        raise SystemExit("acquire must return a Session in the success pair")

    cleanup = 0
    transfers = {op: 0 for op in OPS}
    for i, owner in names.items():
        body = functions[i]["body"]
        if owner in OPS or body == "Opaque" or set(body) == {"Intrinsic"}:
            continue
        if set(body) != {"Structured"}:
            raise SystemExit(f"unknown body in {owner}")
        for local in body["Structured"]["locals"]["locals"]:
            ty = local["ty"]
            if owns(ty) and (owner != VERIFY or local["index"] == 0 or
                             not (is_session(ty) or resolve(ty) in (result, pair))):
                raise SystemExit(f"{owner}: unexpected Session owner in local {local['index']}")

        def visit(kind, unwind):
            nonlocal cleanup
            if "Drop" in kind and owns(kind["Drop"]["place"]["ty"]):
                if not unwind:
                    raise SystemExit(f"{owner}: Session dropped on a returning path")
                cleanup += 1
            call = mir.called(kind)
            if not call:
                return
            target, generics, args = call
            callee = names.get(target, "an indirect callee")
            if callee in OPS:
                if owner != VERIFY or unwind:
                    raise SystemExit(f"{owner}: unexpected transport call to {callee}")
                transfers[callee] += 1
            # A generic callee can drop a type variable even when its own MIR never names Session.
            owning = [t is not None and owns(t) for t in map(mir.operand_type, args)]
            if any(owns(t) for t in generics) or any(owning):
                if not (callee == TRANSPORT + "finish" and not generics and owning == [True, False]
                        and "Move" in args[0] and is_session(args[0]["Move"]["ty"])):
                    raise SystemExit(f"{owner}: Session passed to {callee}")

        mir.walk_terms(body, visit)
    if not all(transfers.values()):
        raise SystemExit(f"missing transport calls: {transfers}")
    print(f"check-session-drops: compiled Drop for Session matches, {transfers[TRANSPORT + 'finish']} finish moves, "
          f"{cleanup} cleanup drops and no returning drops outside transport")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: check-session-drops.py ELABORATED.llbc")
    check(json.loads(pathlib.Path(sys.argv[1]).read_bytes())["translated"], DROP_BODY)
