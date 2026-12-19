"""Summarize the compiler capture without discarding sites outside the known query alphabet."""
import argparse
from collections import Counter, defaultdict
from functools import cache
import json
from pathlib import Path
import re
import sys

from replay import TARGETS, checksum


def rows(path):
    with path.open() as stream:
        for line in stream:
            yield line.rstrip("\n").split("\t")


def in_kernel(symbol):
    return symbol.startswith("leap_kernel[")


def position(span):
    match = re.fullmatch(r"(.+):(\d+):(\d+): (\d+):(\d+)", span)
    if not match:
        raise ValueError(f"unrecognised compiler span {span}")
    return match[1], (int(match[2]), int(match[3])), (int(match[4]), int(match[5]))


class Source:
    def __init__(self, directory):
        self.directory = directory

    @cache
    def lines(self, file):
        return (self.directory / file).read_text().splitlines(keepends=True)

    def snippet(self, span):
        file, (first, col), (last, end) = position(span)
        lines = self.lines(file)
        if first == last:
            return lines[first - 1][col - 1:end - 1]
        return "".join([lines[first - 1][col - 1:], *lines[first:last - 1], lines[last - 1][:end - 1]])


def write_json(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True) + "\n")


def details(path, source):
    dispatch = []
    process = []
    arguments = defaultdict(list)
    for kind, owner, *row in rows(path):
        if kind == "arm":
            scrutinee, pattern, body = row
            # matches! expands to a match with arms in libcore. Only the actual
            # dispatcher match has its scrutinee, pattern and body in the local file.
            file = position(scrutinee)[0]
            if (file in {"src/main.rs", "src/cli.rs"} and position(pattern)[0] == file
                    and position(body)[0] == file and source.snippet(scrutinee) in {"command", "cmd"}):
                dispatch.append({"owner": owner, "pattern": source.snippet(pattern), "body": body})
        elif kind == "arg":
            callee, call, i, span, ty = row
            if in_kernel(callee):
                arguments[owner, callee, call].append(
                    {"index": int(i), "span": span, "type": ty})
            elif callee.endswith("::arg") and i == "1":
                text = source.snippet(span)
                # Retain every process argument in the raw capture. String literals expose re-exec modes.
                if re.fullmatch(r'"[\w-]+"', text):
                    process.append({"owner": owner, "mode": text[1:-1], "site": call})
        else:
            raise ValueError(f"unknown call detail {kind}")
    return dispatch, process, arguments


def closure(graph, roots):
    reached = set(roots)
    work = list(roots)
    while work:
        for child in graph.get(work.pop(), ()):
            if child not in reached:
                reached.add(child)
                work.append(child)
    return reached


def address_index(capture, targets):
    """Match addresses across rustc sessions by the compiler's crate-independent type fingerprint."""
    index = defaultdict(set)
    for target in targets:
        names = {}
        addressed = defaultdict(set)
        for row in rows(capture / target / "mono.tsv"):
            kind = row[0]
            if kind == "node":
                names[int(row[1])] = sys.intern(row[2])
            elif kind in {"entry", "address", "const-address", "static-address"} and len(row) == 5 and row[4]:
                addressed["indirect", row[4].split("|", 1)[0]].add(int(row[2]))
            elif kind == "vtable":
                addressed["virtual", row[4], row[6].split("|", 1)[0]].add(int(row[2]))
        for key, ids in addressed.items():
            index[key].update((target, n, names[n]) for n in ids)
    return index


def graph(target_name, path, library_addresses):
    nodes = {}
    paths = {}
    for row in rows(path):
        if row[0] == "node":
            _, index, symbol, name, span, instance = row
            nodes[int(index)] = sys.intern(symbol)
            paths[symbol] = name
    edges = defaultdict(set)
    calls = defaultdict(set)
    boundary = defaultdict(set)
    boundary_owners = defaultdict(set)
    addresses = defaultdict(set)
    tables = defaultdict(set)
    owner_addresses = defaultdict(set)
    owner_tables = defaultdict(set)
    indirect = set()
    unknown = set()
    edge_counts = Counter()
    for kind, number, target, span, *extra in rows(path):
        if kind == "node":
            continue
        owner = int(number)
        symbol = nodes[owner]
        edge_counts[kind] += 1
        if kind == "indirect":
            signature, = extra
            indirect.add((kind, owner, span, signature))
            continue
        if kind == "global-asm":
            unknown.add((symbol, span))
            continue
        target = int(target)
        callee = nodes[target]
        edges[owner].add(target)
        if kind == "virtual":
            slot, object_type = extra
            indirect.add((kind, owner, span, (slot, object_type)))
        elif kind in {"entry", "address"} or (kind in {"const-address", "static-address"} and any(extra)):
            signature, = extra
            fingerprint = signature.split("|", 1)[0]
            addresses[fingerprint].add(target)
            owner_addresses[owner].add(fingerprint)
        elif kind == "vtable":
            slot, _, object_type = extra
            fingerprint = object_type.split("|", 1)[0]
            tables[slot, fingerprint].add(target)
            owner_tables[owner].add((slot, fingerprint))
        elif kind not in {"call", "const-call", "inline", "use", "drop", "static-address", "const-address"}:
            raise ValueError(f"unrecognised mono edge {kind}")
        if in_kernel(symbol) != in_kernel(callee):
            boundary[symbol, callee, span].add(kind)
            boundary_owners[symbol, callee, span].add(owner)
        if paths[symbol] == "command":
            calls[span].add(target)
    potential = []
    owner_indirect = defaultdict(list)
    for kind, owner, span, key in indirect:
        if kind == "indirect":
            fingerprint = key.split("|", 1)[0]
            targets = addresses[fingerprint]
            lookup = (kind, fingerprint)
        else:
            slot, object_type = key
            fingerprint = object_type.split("|", 1)[0]
            targets = tables[slot, fingerprint]
            lookup = (kind, slot, fingerprint)
        owner_indirect[owner].append(lookup)
        candidates = {(target_name, t, nodes[t]) for t in targets}
        candidates.update(library_addresses.get(lookup, ()))
        potential.append((kind, nodes[owner], span, key, sorted(candidates)))
    return (nodes, paths, edges, calls, boundary, boundary_owners, potential, sorted(unknown), edge_counts,
            owner_addresses, owner_tables, owner_indirect)


def mode_seeds(dispatch, calls):
    arms = []
    for arm in dispatch:
        if arm["owner"].split("::", 1)[1] != "command":
            continue
        file, begin, end = position(arm["body"])
        arms.append((file, begin, end, arm["pattern"]))
    seeds = defaultdict(set)
    for span, targets in calls.items():
        # Compiler-generated summaries inlined from dependencies can have non-source spans.
        if not span.startswith("src/main.rs:"):
            continue
        file, begin, end = position(span)
        for arm_file, lower, upper, pattern in arms:
            if file == arm_file and lower <= begin and end <= upper:
                seeds[pattern].update(targets)
    return seeds


def summarize(target, local, source, output, library_addresses, other_crate_addresses):
    dispatch, process, arguments = details(local / "details.tsv", source)
    (nodes, paths, edges, calls, boundary, boundary_owners, indirect, unknown, counts,
     owner_addresses, owner_tables, owner_indirect) = graph(target, local / "mono.tsv", library_addresses)
    roots = defaultdict(set)
    typed = []
    process_calls = []
    host_callbacks = []
    typed_counts = Counter()
    by_name = defaultdict(set)
    for node, symbol in nodes.items():
        by_name[paths[symbol]].add(node)
    for kind, owner, callee, span in rows(local / "typed.tsv"):
        typed_counts[kind] += 1
        if kind == "call" and callee.startswith("libc[") and callee.rsplit("::", 1)[-1] in {"fork", "sigaction", "kill"}:
            process_calls.append({"caller": owner, "callee": callee, "site": span})
        if kind == "call" and "::elab::lean_meta::externs::" in owner and "::env::" in callee:
            host_callbacks.append({"caller": owner, "callee": callee, "site": span})
        if kind != "body" and in_kernel(callee):
            typed.append({"kind": kind, "caller": owner, "callee": callee,
                          "site": span, "path": paths.get(callee), "args": arguments.pop((owner, callee, span), [])})
    if arguments:
        raise ValueError(f"{target}: kernel call arguments lack a corresponding typed call")
    if target == "leap-elab":
        # argv[0] wrappers and non-wrapper dispatch live in the same image.
        for mode, name in (("leap", "cli::main"), ("lake", "cli::lake_main"), ("lean", "cli::lean_main")):
            if not by_name[name]:
                raise ValueError(f"missing compiler root {name}")
            roots[mode].update(by_name[name])
        if not dispatch:
            raise ValueError("the compiler emitted no dispatcher arms")
        seeds = mode_seeds(dispatch, calls)
        missing = {arm["pattern"] for arm in dispatch if arm["owner"].endswith("::command")} - seeds.keys()
        if missing:
            raise ValueError(f"dispatcher arms without MIR references: {missing}")
        for pattern, targets in seeds.items():
            roots[pattern] = targets
    elif target == "leap-launch":
        roots["launcher"] = by_name["main"]
    handoff_by_owner = defaultdict(set)
    for proc in process:
        next_mode = f'Some("{proc["mode"]}")'
        if target != "leap-elab" or next_mode in roots:
            handoff_by_owner[proc["owner"]].add(next_mode)
    marks_symbol = defaultdict(set)
    marks_node = defaultdict(set)
    mode_summary = {}
    for mode, seeds in sorted(roots.items()):
        # Same-address-space walk: follow local MIR references without whole-binary CHA
        # or cross-process re-exec edges.
        reached = closure(edges, seeds)
        reached_symbols = set()
        mode_addrs = set()
        mode_tables = set()
        for node in reached:
            sym = nodes[node]
            marks_node[node].add(mode)
            marks_symbol[sym].add(mode)
            reached_symbols.add(sym)
            mode_addrs.update(owner_addresses.get(node, ()))
            mode_tables.update(owner_tables.get(node, ()))
        mode_indirect = 0
        mode_without = 0
        for node in reached:
            for lookup in owner_indirect.get(node, ()):
                mode_indirect += 1
                has_local = (lookup[1] in mode_addrs) if lookup[0] == "indirect" else ((lookup[1], lookup[2]) in mode_tables)
                if not has_local and not other_crate_addresses.get(lookup):
                    mode_without += 1
        handoffs = sorted({h for sym in reached_symbols for h in handoff_by_owner.get(sym, ())})
        mode_summary[mode] = {
            "reachedNodes": len(reached),
            "indirectSites": mode_indirect,
            "withoutCandidates": mode_without,
            "processHandoffs": handoffs,
        }
    for item in typed:
        item["referencedFrom"] = sorted(marks_symbol[item["caller"]])
    boundary_rows = [
        {"caller": owner, "callee": callee, "path": paths[callee], "site": span, "kinds": sorted(kinds),
         "referencedFrom": sorted({m for nid in boundary_owners[owner, callee, span] for m in marks_node[nid]})}
        for (owner, callee, span), kinds in sorted(boundary.items())
    ]
    # Candidates from vtables and addressed functions are global sets, independent of flow.
    # Preserve the unjoined sites as well, including std and native calls.
    with (output / "indirect.jsonl").open("w") as stream:
        for kind, owner, span, key, candidates in sorted(indirect):
            stream.write(json.dumps([kind, owner, span, key, candidates], ensure_ascii=False) + "\n")
    data = {"target": target, "typedCounts": typed_counts, "monoCounts": counts,
            "typedKernelSites": sorted(typed, key=lambda x: (x["caller"], x["site"], x["callee"])),
            "monoBoundary": boundary_rows, "dispatch": dispatch, "processArguments": process,
            "processCalls": sorted(process_calls, key=lambda x: (x["caller"], x["site"])),
            "hostRegistrations": sorted(host_callbacks, key=lambda x: (x["caller"], x["site"])),
            "indirectSites": len(indirect), "withoutCandidates": sum(not r[4] for r in indirect),
            "globalAsmSites": unknown, "rootModes": sorted(roots), "modeSummary": mode_summary,
            "captureSha256": {file: checksum(local / file) for file in ("mono.tsv", "typed.tsv", "details.tsv", "argv.json")}}
    write_json(output / "sites.json", data)
    return data


def consumer_records(build, results, output):
    main = results["leap-elab"]
    launcher = results["leap-launch"]
    internal_modes = set(main["rootModes"]) - {"leap", "lake", "lean"}
    if not any(row["mode"] == "run-program" for row in launcher["processArguments"]):
        raise ValueError("the launcher does not identify its run-program handoff")
    mode_summary = main["modeSummary"]
    for mode, roots in [("elaborator-worker", internal_modes), ("cli", {"leap", "lake", "lean"})]:
        # Include the packaged program runtime reached through the launcher. Each mode
        # walks same-address-space MIR references; cross-process re-execs stay separate.
        selected = roots | {'Some("run-program")'}
        inventory = defaultdict(lambda: {"typedSites": [], "compiledSites": []})
        for i, site in enumerate(main["typedKernelSites"]):
            if selected.intersection(site["referencedFrom"]):
                inventory[site["callee"]]["typedSites"].append(i)
        for i, site in enumerate(main["monoBoundary"]):
            if in_kernel(site["callee"]) and selected.intersection(site["referencedFrom"]):
                inventory[site["callee"]]["compiledSites"].append(i)
        all_operations = {s["callee"] for s in main["typedKernelSites"]}
        all_operations.update(s["callee"] for s in main["monoBoundary"] if in_kernel(s["callee"]))
        handoffs = sorted({h for m in selected for h in mode_summary[m]["processHandoffs"]})
        unresolved_by_mode = {m: mode_summary[m]["withoutCandidates"] for m in sorted(selected)}
        # An operation with no path in this same-address-space reference walk remains available for review.
        record = {"consumer": mode, "binary": build["binaries"]["leap-elab"],
                  "launcher": build["binaries"]["leap-launch"], "sourceCommit": build["sourceCommit"],
                  "roots": sorted(selected), "processHandoffModes": handoffs,
                  "operationsWithReferences": dict(inventory),
                  "otherCompiledOperations": sorted(all_operations - inventory.keys()),
                  "siteIndex": {"path": "summary/leap-elab/sites.json",
                                "sha256": checksum(output / "leap-elab/sites.json")},
                  "build": {"path": "capture/build.json", "kernelTree": build["kernelTree"],
                            "cargoLogSha256": build["cargoLogSha256"]},
                  "unresolved": {name: result["withoutCandidates"] for name, result in results.items()},
                  "unresolvedByMode": unresolved_by_mode,
                  "coverage": "unestablished"}
        write_json(output / f"{mode}.json", record)


def merge_address_indices(indices):
    merged = defaultdict(set)
    for idx in indices:
        for key, vals in idx.items():
            merged[key].update(vals)
    return merged


def main(capture, output):
    if not (capture / "complete").is_file():
        raise ValueError("incomplete compiler capture")
    build = json.loads((capture / "build.json").read_text())
    source = Source(Path(build["directory"]))
    output.mkdir()
    all_crates = ["leap-elab", "leap-elab-lib", "lean-rt", "leap-kernel"]
    per_crate = {crate: address_index(capture, [crate]) for crate in all_crates}
    library_addresses = merge_address_indices(per_crate.values())
    results = {}
    for target in TARGETS:
        directory = output / target
        directory.mkdir()
        if target == "leap-launch":
            target_lib, other_lib = {}, {}
        else:
            target_lib = library_addresses
            other_lib = merge_address_indices(idx for c, idx in per_crate.items() if c != target)
        data = summarize(target, capture / target, source, directory, target_lib, other_lib)
        results[target] = data
        print(target, len(data["typedKernelSites"]), "typed kernel sites,",
              len(data["monoBoundary"]), "MIR boundary sites,", data["withoutCandidates"],
              "indirect sites without a target candidate", flush=True)
    consumer_records(build, results, output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("capture", type=Path)
    parser.add_argument("output", type=Path)
    main(**vars(parser.parse_args()))
