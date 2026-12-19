"""Check an unpacked inventory against the published executables and the checked-in release records."""
import argparse
import json
from pathlib import Path

from replay import TARGETS, checksum


def read(path):
    return json.loads(path.read_text())


def require(condition, failure):
    if not condition:
        raise ValueError(failure)


def check(record, data, binaries):
    release = read(record / "release.json")
    capture = data / "capture"
    summary = data / "summary"
    native = data / "native"
    build = read(capture / "build.json")
    require((capture / "complete").is_file(), "compiler replay incomplete")
    require(release["build"] == build, "compiler build record changed")
    require(checksum(data / "cargo-build.log") == build["cargoLogSha256"], "Cargo log differs")
    for name, info in build["binaries"].items():
        require(checksum(binaries / name) == info["sha256"], f"deployed executable differs: {name}")
    files = read(data / "files.json")
    require(checksum(data / "files.json") == release["filesSha256"], "file index changed")
    for path, digest in files.items():
        require(checksum(data / path) == digest, f"capture file differs: {path}")
    for target in [*TARGETS, "leap-kernel", "lean-rt"]:
        for name in ("typed.tsv", "mono.tsv", "details.tsv", "argv.json", "build-env.json", "target.cfg"):
            require(f"capture/{target}/{name}" in files, f"missing {target} {name} in index")

    sites = read(summary / "leap-elab/sites.json")
    native_data = read(native / "native.json")
    require(native_data["executables"].keys() == build["binaries"].keys(), "native binary list differs")
    for name, info in native_data["executables"].items():
        require(info["sha256"] == build["binaries"][name]["sha256"], f"native executable differs: {name}")
    libs = {lib["elf"]: lib for lib in native_data["libraries"]}
    require(libs.keys() == {f.name for f in (binaries / "native").glob("*.so")}, "native library set differs")
    for name, lib in libs.items():
        require(checksum(binaries / "native" / name) == lib["sha256"], f"native library differs: {name}")
        require(checksum(native / f"{name}.jsonl") == lib["recordsSha256"], f"native descriptors differ: {name}")
    operations = {s["callee"] for s in sites["typedKernelSites"]}
    operations.update(s["callee"] for s in sites["monoBoundary"] if s["callee"].startswith("leap_kernel["))
    dispatch = sites.get("dispatch")
    require(isinstance(dispatch, list) and len(dispatch) > 0, "dispatch must be a non-empty list")
    command_patterns = {
        arm["pattern"]
        for arm in dispatch
        if isinstance(arm, dict)
        and isinstance(arm.get("owner"), str)
        and isinstance(arm.get("pattern"), str)
        and arm["owner"].split("::", 1)[1:] == ["command"]
    }
    cli_dispatchers = {"leap", "lake", "lean"}
    run_program = 'Some("run-program")'
    kernel_worker = 'Some("kernel-worker")'
    require(run_program in command_patterns and kernel_worker in command_patterns,
            "dispatch command arms missing required run-program or kernel-worker mode")
    expected_root_modes = sorted(cli_dispatchers | command_patterns)
    root_modes_list = sites.get("rootModes")
    require(isinstance(root_modes_list, list) and root_modes_list == expected_root_modes,
            "rootModes differs from CLI dispatchers union dispatch::command arms")
    root_modes = set(root_modes_list)
    internal_modes = root_modes - cli_dispatchers
    expected_roots_by_consumer = {
        "cli": sorted(cli_dispatchers | {run_program}),
        "elaborator-worker": sorted(internal_modes | {run_program}),
    }
    mode_summary = sites.get("modeSummary")
    require(isinstance(mode_summary, dict) and set(mode_summary) == root_modes,
            "modeSummary keys differ from rootModes")
    for mode_name, info in mode_summary.items():
        require(
            isinstance(info, dict)
            and type(info.get("reachedNodes")) is int and info["reachedNodes"] >= 0
            and type(info.get("indirectSites")) is int and info["indirectSites"] >= 0
            and type(info.get("withoutCandidates")) is int
            and 0 <= info["withoutCandidates"] <= info["indirectSites"]
            and isinstance(info.get("processHandoffs"), list)
            and all(isinstance(h, str) for h in info["processHandoffs"])
            and info["processHandoffs"] == sorted(set(info["processHandoffs"]))
            and set(info["processHandoffs"]).issubset(root_modes),
            f"invalid modeSummary entry for {mode_name}",
        )
    for name in ("cli", "elaborator-worker"):
        manifest = read(record / f"{name}.json")
        require(manifest == read(summary / f"{name}.json"), f"{name}: published manifest differs")
        require(manifest["consumer"] == name and manifest["binary"] == build["binaries"]["leap-elab"]
                and manifest["launcher"] == build["binaries"]["leap-launch"]
                and manifest["sourceCommit"] == build["sourceCommit"], f"{name}: build identity differs")
        require(checksum(data / manifest["siteIndex"]["path"]) == manifest["siteIndex"]["sha256"],
                f"{name}: site dictionary differs")
        expected_roots = expected_roots_by_consumer[name]
        require(isinstance(manifest.get("roots"), list) and manifest["roots"] == expected_roots,
                f"{name}: roots differ from exact required mode set")
        roots = set(expected_roots)
        expected_handoffs = sorted({h for m in roots for h in mode_summary[m]["processHandoffs"]})
        require(isinstance(manifest.get("processHandoffModes"), list)
                and manifest["processHandoffModes"] == expected_handoffs,
                f"{name}: processHandoffModes differs")
        expected_unresolved = {m: mode_summary[m]["withoutCandidates"] for m in expected_roots}
        actual_unresolved = manifest.get("unresolvedByMode")
        require(isinstance(actual_unresolved, dict)
                and all(type(v) is int for v in actual_unresolved.values())
                and actual_unresolved == expected_unresolved,
                f"{name}: unresolvedByMode differs")
        listed = manifest["operationsWithReferences"]
        require(set(listed).isdisjoint(manifest["otherCompiledOperations"])
                and operations == set(listed).union(manifest["otherCompiledOperations"]),
                f"{name}: compiled operation missing or misclassified")
        for field, pool in (("typedSites", "typedKernelSites"), ("compiledSites", "monoBoundary")):
            expected = {(site["callee"], i) for i, site in enumerate(sites[pool])
                        if site["callee"].startswith("leap_kernel[") and roots.intersection(site["referencedFrom"])}
            actual = {(op, i) for op, refs in listed.items() for i in refs[field]}
            require(actual == expected, f"{name}: {field} references differ")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("record", "data", "binaries"):
        parser.add_argument(key, type=Path)
    check(**vars(parser.parse_args()))
    print("Release binaries, compiler captures, native descriptors and both consumer inventories match.")
