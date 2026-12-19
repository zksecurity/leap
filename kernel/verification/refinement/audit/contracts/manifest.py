"""Summarize the elaborated type and definition graph, retaining individual certificate fields."""

import hashlib
import json
import re
import sys
from collections import defaultdict
from pathlib import Path

# Cross-check patterns for compiler-generated auxiliary declarations marked by ReleaseAudit.Semantics.
# A marked declaration must match its kind's expected internal spelling; unmarked declarations keep
# their exact names even if a user chooses the same spelling.
AUX_THEOREM_RE = re.compile(r"(?:_proof|_simp)_\d+(?:_\d+)*")
AUX_DEF_RE = re.compile(r"(?:match|_sparseCasesOn)_\d+(?:_\d+)*")


def digest(value):
    data = json.dumps(value, ensure_ascii=False, separators=(",", ":")).encode()
    return hashlib.sha256(data).hexdigest()


def arguments(pair, count):
    values = []
    for _ in range(count - 1):
        first, pair = pair
        values.append(first)
    return [*values, pair]


def category_of(shape):
    return shape if isinstance(shape, str) else shape[0]


def summarize(source, aux_source, destination):
    lines = []
    modules = defaultdict(list)
    decls = {}
    with source.open() as stream:
        registry = json.loads(next(stream))
        roots = {name for name, _ in registry}
        if not roots or len(roots) != len(registry):
            raise ValueError("the export registry is empty or contains duplicates")
        for root, conditional in registry:
            lines.append(f"{'conditional' if conditional else 'claim'}\t{root}")
        for line in stream:
            decl = arguments(json.loads(line), 6)
            name = decl[1]
            if name in decls:
                raise ValueError(f"duplicate declaration in contract export: {name}")
            decls[name] = decl

    aux_list = json.loads(aux_source.read_text())
    if not isinstance(aux_list, list) or any(not isinstance(n, str) for n in aux_list):
        raise ValueError("generated auxiliary list must be a JSON list of strings")
    if len(set(aux_list)) != len(aux_list):
        raise ValueError("duplicate declaration in generated auxiliary list")

    aux_category = {}
    for name in aux_list:
        if name in roots:
            raise ValueError(f"root declaration cannot be canonicalized as generated auxiliary: {name}")
        if name not in decls:
            raise ValueError(f"generated auxiliary absent from contract export: {name}")
        cat = category_of(decls[name][3])
        leaf = name.rsplit(".", 1)[-1]
        if cat == "theorem":
            if not AUX_THEOREM_RE.fullmatch(leaf):
                raise ValueError(f"marked auxiliary theorem has unexpected spelling: {name}")
        elif cat == "definition":
            if not AUX_DEF_RE.fullmatch(leaf):
                raise ValueError(f"marked auxiliary definition has unexpected spelling: {name}")
        else:
            raise ValueError(f"generated auxiliary must be theorem or definition, got {cat}: {name}")
        aux_category[name] = cat

    primary_names = [name for name in decls if name not in aux_category]
    aux_fp = {}
    aux_state = {}

    def hash_terms(decl_name, nodes, term_roots):
        # Hash postorder expression DAG iteratively and reject any node not reachable from
        # term_roots. Because every child index strictly precedes its parent (0 <= child < i),
        # marking every referenced child and term root covers all nodes iff every node is
        # reachable from term_roots.
        n = len(nodes)
        hashes = []
        marked = set()

        def ref(child, limit):
            if type(child) is not int or child < 0 or child >= limit:
                raise ValueError(
                    f"{decl_name}: out-of-order or invalid expression node index {child} (limit {limit})"
                )
            marked.add(child)
            return hashes[child]

        for i, (op, payload) in enumerate(nodes):
            if op == "app":
                expr = [op, *(ref(c, i) for c in payload)]
            elif op in ("pi", "lam"):
                binder, convention, dom, body = arguments(payload, 4)
                expr = [op, binder, convention, ref(dom, i), ref(body, i)]
            elif op == "let":
                binder, ty, val, body = arguments(payload, 4)
                expr = [op, binder, ref(ty, i), ref(val, i), ref(body, i)]
            elif op == "proj":
                struct, field, body = arguments(payload, 3)
                expr = [op, struct, field, ref(body, i)]
            elif op == "const":
                const_name, const_levels = arguments(payload, 2)
                if const_name in aux_category:
                    expr = ["aux", aux_category[const_name], compute_aux(const_name), const_levels]
                else:
                    expr = [op, payload]
            elif op in ("var", "sort", "literal"):
                expr = [op, payload]
            else:
                raise ValueError(f"{decl_name}: unknown expression {op}")
            hashes.append(digest(expr))

        root_hashes = []
        for r in term_roots:
            if type(r) is not int or r < 0 or r >= n:
                raise ValueError(f"{decl_name}: invalid term root index {r} (len {n})")
            marked.add(r)
            root_hashes.append(hashes[r])
        if len(marked) != n:
            raise ValueError(f"{decl_name}: {n - len(marked)} unreachable expression node(s)")
        return root_hashes, hashes

    def compute_aux(name):
        st = aux_state.get(name, 0)
        if st == 2:
            return aux_fp[name]
        if st == 1:
            raise ValueError(f"cyclic generated auxiliary declaration: {name}")
        aux_state[name] = 1
        _, _, levels, shape, roots_of_terms, nodes = decls[name]
        root_hashes, _ = hash_terms(name, nodes, roots_of_terms)
        fp = digest([levels, shape, root_hashes])
        aux_fp[name] = fp
        aux_state[name] = 2
        return fp

    for name in primary_names:
        module, _, levels, shape, roots_of_terms, nodes = decls[name]
        root_hashes, hashes = hash_terms(name, nodes, roots_of_terms)
        category = category_of(shape)
        fingerprint = digest([levels, shape, root_hashes])
        # Keep mathematical predicates, traces and their constructor fields individually
        # reviewable. The exact reached implementation in other modules is grouped by module.
        package = module.split(".", 1)[0]
        local = package in ("LeapRefinement", "Layered", "Metalean", "SessionTheory", "AuditFixture")
        individual = local and not name.startswith("_private.")
        if individual:
            lines.append(f"{category}\t{name}\t{fingerprint}")
            if name in roots or category == "constructor":
                i = roots_of_terms[0]
                pos = 0
                while nodes[i][0] == "pi":
                    binder, mode, dom, i = arguments(nodes[i][1], 4)
                    lines.append(f"binder\t{name}\t{pos:03d}\t{binder}\t{mode.rsplit('.', 1)[-1]}\t{hashes[dom]}")
                    pos += 1
        if package == "SessionTheory" or not individual:
            modules[module].append((name, fingerprint))

    unreferenced = sorted(set(aux_category) - set(aux_fp))
    if unreferenced:
        raise ValueError(f"unreferenced generated auxiliary declarations: {unreferenced[:5]}")

    lines.extend(f"module\t{mod}\t{len(rows)}\t{digest(sorted(rows))}" for mod, rows in modules.items())
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text("".join(f"{line}\n" for line in sorted(lines)))


if __name__ == "__main__":
    summarize(Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]))
