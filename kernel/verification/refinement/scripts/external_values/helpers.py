"""The helper class: linked model definitions related to directly compared declarations through their callers.

A helper is an inventory definition that is neither a template name (a declaration the generated kernel links to)
nor a generated field projection. A helper is covered when every caller in the linked inventory is compared
directly, is itself a covered helper or is a comparison fixture, and at least one caller is direct or covered. A
template-named definition covers others only by being compared directly: the generated kernel calls it with
arguments that are not in the inventory's caller lists. Every caller edge of every covered helper is witnessed in
Lean, by the callee's occurrence in the caller's unfolding equation (or in that of an auxiliary declared under the
caller's name). These are static relations between definitions; which of a helper's branches the direct cases
evaluate is not established here.

Helpers that are not covered are classed: an exception below by its reason, a comparison fixture, or unreferenced
(no template-named or directly compared definition reaches it through the caller graph, so nothing the kernel or a
comparison runs can call it). A comparison fixture is a constructor of comparison inputs (`coverage.FIXTURES`), or a
helper only fixtures call; a fixture caller neither blocks nor covers a helper, and neither does a caller classed
unused (`classes.UNUSED`), which no generated declaration uses. Any other uncovered helper fails the
gate. Projections are reported on their own line.
"""
from collections import defaultdict
import csv
import subprocess

from check_external_templates import ROOT
from external_values.coverage import FIXTURES
from external_values.classes import PROOF_DEVICES, UNUSED

# Helpers outside the class, by reason.
EXCEPTIONS = {
    "KernelModel.FiniteMap.lookup": ("by specification", "HelperRelations.lookup_by_get: hashMap_get_spec under EqSpec and identity borrow"),
    "KernelModel.mapCapacity": ("contract row", "CapacitySites: every capacity value"),
    "KernelModel.mapCapacityVal": ("contract row", "CapacitySites: every capacity value"),
    "KernelModel.mapOrder": ("contract row", "OrderSites: every permutation"),
    "KernelModel.mapOrderVal": ("contract row", "OrderSites: every permutation"),
    "KernelModel.setOrder": ("contract row", "OrderSites: every permutation"),
    "KernelModel.setOrderVal": ("contract row", "OrderSites: every permutation"),
    "std.collections.hash.map.HashMap.capacity.sealed": ("contract row", "CapacitySites: sealed carrier of HashMap.capacity"),
    "std.collections.hash.map.HashMap.capacity.source": ("contract row", "CapacitySites: source value of HashMap.capacity"),
    "limits.DECLARING.limitsCopy": ("boundary delegation", "BoundaryDelegations.declaring_limits_copy: Copy dictionary for limits.Limits.declaring"),
    "core.sync.atomic.AtomicBoolAlign1U8.load": ("proof device", "Refused.refusedClosure: sealed non-template proof device"),
    **{f"{n}.{s}": ("proof device", "Refused.refusedClosure: sealed helper of proof device") for n in PROOF_DEVICES for s in ("sealed", "source")},
}
# Removing this direct case must leave this helper uncovered: the recursion through an intermediate is load-bearing.
DROP_CONTROL = ("core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.sum", "StdModel.takeWhileNext")

CHECK = '''import Kernel.FunsExternal
import LeapRefinement.Models.Host
open Lean Meta Elab Command

/-- `h` occurs in the unfolding equation of `c` or of a declaration named under `c` that it reaches. -/
partial def mentionsHelper (c h : Name) (fuel : Nat := 4) : MetaM Bool := do
  let some eq ← getUnfoldEqnFor? c (nonRec := true) | return false
  let ty ← inferType (mkConst eq ((← getConstInfo c).levelParams.map mkLevelParam))
  if ty.containsConst (· == h) then return true
  if fuel == 0 then return false
  for aux in ty.getUsedConstants do
    if c.isPrefixOf aux && aux != c && (← mentionsHelper aux h (fuel - 1)) then return true
  return false

run_cmd liftTermElabM do
  let pairs : List (Name × Name) := [
    {pairs}]
  let missing ← pairs.filterM fun (c, h) => return !(← mentionsHelper c h)
  unless missing.isEmpty do throwError m!"caller edges without a witness: {missing}"
  -- Rejecting control: a definition a caller does not use is not found in its equation.
  if ← mentionsHelper `std.collections.hash.map.HashMap.clear `StdModel.all then
    throwError "the edge check accepted an unused helper"
  logInfo m!"{pairs.length} caller edges witnessed"
'''


def covered_set(candidates, direct, callers, passive=frozenset()):
    """The candidates whose every caller is direct, covered or passive, with at least one direct or covered caller."""
    covered = set()
    while True:
        new = {n for n in candidates - covered
               if any(c in direct or c in covered for c in callers[n])
               and all(c in direct or c in covered or c in passive for c in callers[n])}
        if not new:
            return covered
        covered |= new


def check(output, inventory, verified, templates, image):
    """Classify the helpers into helper-coverage.tsv, witness the covered edges in Lean, and return the errors, each
    helper's class and the projections with every caller direct or covered.

    `verified` holds the declarations whose Rust comparisons elaborated; `templates` the template names of the image
    stamped `image`. The class is the image's: a definition another image's template links is not a helper there."""
    callers = defaultdict(set)
    for name, row in inventory.items():
        for dep in row["deps"]:
            if dep != name and dep in inventory:
                callers[dep].add(name)
    projections = {n for n, row in inventory.items() if row["projection"]}
    helpers = set(inventory) - set(templates) - projections
    direct = verified & set(inventory)
    # Comparison fixtures build the inputs of direct comparisons: as callers they neither block nor cover a helper.
    fixtures = {dep for deps in FIXTURES.values() for dep in deps} & helpers
    # A caller classed unused is passive only when no linked definition calls it: the generated-reference walk
    # covers the generated kernel, and a linked caller would reach it from outside that walk.
    unused = UNUSED & set(inventory)
    errors = [f"{u}: classed unused but called by {sorted(callers[u])}" for u in sorted(unused) if callers[u]]
    passive = fixtures | unused
    covered = covered_set(helpers - direct - fixtures, direct, callers, passive)
    # Helpers only fixtures call belong to them.
    fixtures |= covered_set(helpers - direct - covered, fixtures, callers)
    reached, queue = set(), [n for n in inventory if n in templates or n in direct]
    while queue:
        n = queue.pop()
        if n not in reached:
            reached.add(n)
            queue.extend(d for d in inventory[n]["deps"] if d in inventory)
    uncovered = []
    counts = defaultdict(int)
    with (output / "helper-coverage.tsv").open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("helper", "class", "callers", "blocking_callers", "reason"))
        kinds = {}
        for h in sorted(helpers):
            blocking = sorted(c for c in callers[h] if c not in direct and c not in covered and c not in passive)
            reason = ""
            if h in direct:
                kind = "direct"
            elif h in covered:
                kind = "covered through callers"
            elif h in EXCEPTIONS:
                kind, reason = EXCEPTIONS[h]
            elif h in fixtures:
                kind = "comparison fixture"
            elif h not in reached:
                kind = "unreferenced"
            else:
                kind = "uncovered"
                uncovered.append(h)
            counts[kind] += 1
            kinds[h] = kind
            writer.writerow((h, kind, ",".join(sorted(callers[h])), ",".join(blocking), reason))
    if stale := sorted(set(EXCEPTIONS) - helpers | (set(EXCEPTIONS) & (covered | direct))):
        errors.append(f"helper exceptions that are not uncovered helpers: {stale}")
    caller, helper = DROP_CONTROL
    if helper not in covered or helper in covered_set(helpers - (direct - {caller}) - fixtures, direct - {caller}, callers, passive):
        errors.append(f"the drop control did not reject: {helper} without the direct case {caller}")
    projected = covered_set(projections - direct, direct | covered, callers, passive)
    edges = sorted((c, n) for n in covered for c in callers[n])
    with (output / "helper-edges.tsv").open("w") as stream:
        stream.writelines(f"{c}\t{n}\n" for c, n in edges)
    lean = output / "HelperEdges.lean"
    lean.write_text(CHECK.replace("{pairs}", ",\n    ".join(f"(`{c}, `{n})" for c, n in edges)))
    proc = subprocess.run(["lake", "env", "lean", "-DmaxHeartbeats=20000", str(lean)], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (output / "helper-edges.log").write_text(proc.stdout)
    if proc.returncode:
        errors.append(f"helper edge check failed: {output / 'helper-edges.log'}")
    print(f"{len(helpers)} helpers on the template of {image[:10]}: " + ", ".join(f"{n} {k}" for k, n in sorted(counts.items()))
          + f"; {len(edges)} caller edges witnessed in Lean (exit {proc.returncode}); drop control: {caller} → {helper}")
    print(f"{len(projections)} generated field projections: {len(projections & direct)} direct, "
          f"{len(projected)} with every caller direct or covered (not counted as helpers)")
    if uncovered:
        errors.append(f"helpers without a covering caller relation: {', '.join(uncovered)}")
    return errors, kinds, projected
