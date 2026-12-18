"""Build a self-contained Graphviz explorer from the checked Lean environment."""
import argparse
import base64
from collections import Counter, defaultdict, deque
import gzip
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
from urllib.parse import quote
import xml.etree.ElementTree as ET

from verify_export import verify

HERE = Path(__file__).resolve().parent
# Adapted from the TTT and HANSON-PROOF dependency graph generators.
BASE = {"Classical.choice", "propext", "Quot.sound"}
FIELDS = ("typeDeps", "valueDeps", "extraDeps")


def require(ok, why):
    if not ok:
        raise ValueError(why)


def read_rows(path):
    nodes = {}
    with path.open(encoding="utf8") as src:
        for i, line in enumerate(src, 1):
            try:
                row = json.loads(line)
            except ValueError as exc:
                raise ValueError(f"Invalid extractor output on line {i}: {line[:160]}") from exc
            name = row["name"]
            require(name not in nodes, f"Duplicate declaration {name}")
            nodes[name] = row
    return nodes


def deps(row):
    return set().union(*(row[f] for f in FIELDS))


def traverse(nodes, root):
    """A breadth-first predecessor tree. Keep the original graph, including cycles."""
    parent = {root: None}
    todo = deque([root])
    while todo:
        x = todo.popleft()
        for y in sorted(deps(nodes[x])):
            if y not in parent:
                parent[y] = x
                todo.append(y)
    return parent


def status(kind, axioms):
    if "sorryAx" in axioms:
        return "sorry"
    if set(axioms) - BASE:
        return "extra" if kind == "axiom" else "conditional"
    if kind == "axiom":
        return "standard"
    return "verified" if kind == "theorem" else "definition"


def classify(nodes):
    """Propagate axioms backwards along all references, including structural cycles."""
    rev = defaultdict(list)
    for name, row in nodes.items():
        for dep in deps(row):
            require(dep in nodes, f"Unresolved edge {name} -> {dep}")
            rev[dep].append(name)
    used = defaultdict(set)
    for n, row in nodes.items():
        if row["kind"] != "axiom":
            continue
        todo = [n]
        while todo:
            x = todo.pop()
            if n not in used[x]:
                used[x].add(n)
                todo.extend(rev[x])
    for name, row in nodes.items():
        if row["project"]:
            require(set(row["axioms"]) == used[name],
                    f"Axiom mismatch for {name}: Lean {row['axioms']}, graph {used[name]}")
        row["axioms"] = sorted(used[name])
        row["status"] = status(row["kind"], used[name])


def trace(parents, targets):
    """Union of shortest paths, without inventing edges between milestones."""
    edges = []
    included = set()
    for name in targets:
        while name not in included:
            included.add(name)
            parent = parents[name]
            if parent is None:
                break
            edges.append((parent, name))
            name = parent
    return sorted(edges)


def dot_quote(text):
    return json.dumps(text, ensure_ascii=False)


PROJECTS = {
    "main": ("main", "ZF_F · direct proof"),
    "reduction": ("reduction", "Reduction · finite basis"),
    "zc": ("zc-sandbox-audit", "ZC · internal proof and audit"),
}
AUDIT_MODULES = {"Endpoint", "FiniteWitness", "LogicalTests", "NamedTranslation", "Numbered", "Ranked"}


def set_source(row, key, revision):
    mod = row["module"]
    path = quote(mod.replace(".", "/")) + ".lean"
    name = mod.split(".")[0]
    if row["project"]:
        prefix = "https://github.com/zaljohar/ZF_F/blob/" + revision
        if key == "zc":
            prefix += "/ZC-NF-Encoding-Audit" if mod in AUDIT_MODULES else "/ZC-Sandbox"
    elif name in ("Init", "Std", "Lean"):
        prefix = "https://github.com/leanprover/lean4/blob/v4.36.0/src"
    elif name == "Lake":
        prefix = "https://github.com/leanprover/lean4/blob/v4.36.0/src/lake"
    else:
        return ""
    return f"{prefix}/{path}" + (f"#L{row['line']}" if row["line"] else "")


def overview(nodes, route):
    """Transitive reduction on selected declarations. Keep the actual distance."""
    root = route["root"]
    parent = traverse(nodes, root)
    route["reachable"] = len(parent)
    route["reachableTheorems"] = sum(nodes[k]["kind"] == "theorem" for k in parent)
    route["reachableProject"] = sum(nodes[k]["project"] for k in parent)
    route["axioms"] = nodes[root]["axioms"]
    route["foundations"] = trace(parent, route["axioms"])
    require(nodes[root]["project"] and nodes[root]["kind"] == "theorem", root)
    require(set(route["axioms"]) == BASE, f"Unexpected axioms for {root}")
    route["milestones"] = route.pop("steps")
    names = [root] + route["milestones"]
    require(len(set(names)) == len(names), f"Repeated milestone in {root}")
    missing = set(names) - parent.keys()
    require(not missing, f"{root} does not use {sorted(missing)}")
    prev = {n: traverse(nodes, n) for n in names}
    edges, lengths = [], defaultdict(dict)
    for a in names:
        for b in names:
            if b == a or b not in prev[a]:
                continue
            require(a not in prev[b], f"Cycle among milestones {a} and {b}")
            if any(x not in (a, b) and x in prev[a] and b in prev[x] for x in names):
                continue
            edges.append((a, b))
            lengths[a][b] = len(trace(prev[a], [b]))
    require({b for _, b in edges} == set(names[1:]), f"Disconnected overview for {root}")
    route["overview"] = edges
    route["lengths"] = dict(lengths)


def diagram(nodes, audit, key, out, foundations=False):
    route = audit["routes"][key]
    title = route["statement"] if not foundations else "Lean foundations · " + route["title"]
    edges = route["foundations" if foundations else "overview"]
    root = route["root"]
    ids = {n: f"n{i}" for i, n in enumerate(dict.fromkeys([root] + [n for pair in edges for n in pair]))}
    q = dot_quote
    dot = ["digraph proof {",
           'graph [bgcolor="#f7faf9", margin=0, pad=.32, ranksep=.32, nodesep=.24, labelloc=t,'
           ' fontname="DejaVu Sans", fontsize=16, fontcolor="#163c39", label=' + q(title+"\n ") + ']',
           'node [shape=box, style="rounded,filled", penwidth=1.15, color="#9abaaf", '
           'fillcolor="#ffffff", fontname="DejaVu Sans", fontsize=12, fontcolor="#144d42", margin=".17,.11"]',
           'edge [arrowsize=.64, color="#5f8584", fontcolor="#496d6e", fontsize=9, fontname="DejaVu Sans"]']
    for name, ident in ids.items():
        row = nodes[name]
        label = audit["proofLabels"].get(name, row["display"])
        style = ""
        if name == root:
            style = ' fillcolor="#123f39" color="#123f39" fontcolor="#ffffff" fontsize=14'
        elif row["kind"] == "axiom":
            style = ' fillcolor="#efeafb" color="#ab9acb" fontcolor="#533585"'
        elif row["kind"] != "theorem":
            style = ' fillcolor="#edf5ff" color="#9eb4d2" fontcolor="#2b5788"'
        url = f' URL={q(row["source"])} target="_blank"' if row["source"] else ""
        dot.append(f'{ident} [label={q(label)} tooltip={q(name)}{style}{url}]')
    for a,b in edges:
        d = 1 if foundations else route["lengths"][a][b]
        desc = "" if d == 1 else f' [label=" {d} steps" style=dashed]'
        dot.append(f'{ids[a]} -> {ids[b]}{desc}')
    for i, arg in enumerate(nodes[root]["hypotheses"]):
        label = "Explicit premise\n" + arg["name"] + " : " + arg["type"]
        dot.append(f'h{i} [label={q(label)} fillcolor="#fff5dd" color="#dab273" fontcolor="#95580e"]')
        dot.append(f'{ids[root]} -> h{i} [label=" assumes" style=dashed]')
    dot.append("}")
    stem = key + "-foundations" if foundations else key
    source = out / (stem + ".dot")
    source.write_text("\n".join(dot) + "\n")
    dest = out / (stem + ".svg")
    subprocess.run(["dot", "-Tsvg", str(source), "-o", str(dest)], check=True)
    svg = ET.parse(dest)
    require(len(svg.findall(".//{*}g[@class='node']")) == len(ids)+len(nodes[root]["hypotheses"]), f"Lost node in {stem}")
    require(len(svg.findall(".//{*}g[@class='edge']")) == len(edges)+len(nodes[root]["hypotheses"]), f"Lost edge in {stem}")


def component(data, out, key):
    branch, label = PROJECTS[key]
    rev = (data / "revision").read_text().strip()
    require(re.fullmatch("[0-9a-f]{40}", rev), "Bad revision")
    nodes = read_rows(data / "rows.ndjson")
    report = verify(data / "safe.ndjson", nodes)
    require(report["environment"] == key, "Wrong Lean environment")
    classify(nodes)
    for row in nodes.values():
        row["source"] = set_source(row, key, rev)
    project = [r for r in nodes.values() if r["project"]]
    plans = json.loads((HERE / (key + ".json")).read_text())
    notes, routes = plans["notes"], plans["routes"]
    require(notes.keys() <= nodes.keys(), f"Unknown labels {notes.keys() - nodes.keys()}")
    for r in routes.values():
        overview(nodes, r)
    audit = dict(repo="zaljohar/ZF_F", sha=rev, branch=branch, key=key, label=label,
                 modules=len((data / "modules.txt").read_text().splitlines()), total=len(nodes), project=len(project),
                 theorems=sum(r["kind"] == "theorem" for r in project),
                 edges=sum(len(deps(r)) for r in nodes.values()), export=report,
                 statuses=dict(Counter(row["status"] for row in nodes.values())),
                 components=dict(Counter(r["module"].split(".")[0] for r in project)),
                 targets=list(dict.fromkeys([r["root"] for r in routes.values()] + list(notes))),
                 proofLabels={n: x["title"] for n, x in notes.items()},
                 notes={n: x["description"] for n, x in notes.items()}, routes=routes)
    for route in routes:
        diagram(nodes, audit, route, out)
        diagram(nodes, audit, route, out, True)
    def compact(value):
        return json.dumps(value, ensure_ascii=False, separators=(",", ":"))
    payload = ("\n".join(compact(nodes[n]) for n in sorted(nodes)) + "\n").encode()
    packed = gzip.compress(payload, compresslevel=9, mtime=0)
    (out / (key + ".ndjson.gz")).write_bytes(packed)
    audit["sha256"] = hashlib.sha256(payload).hexdigest()
    js = f"const {key.upper()}_GRAPH=" + compact(audit) + ";\n"
    js += f"const {key.upper()}_DATA='" + base64.b64encode(packed).decode() + "';\n"
    (out / (key + ".js")).write_text(js)
    print(f"{branch}: {len(routes)} routes, {len(project)} project declarations, "
          f"{audit['total']} total, {audit['edges']} distinct pairs, {len(packed)} compressed bytes.")
    return audit


def build(data, out):
    out.mkdir(exist_ok=True, parents=True)
    audits = {key: component(data / key, out, key) for key in PROJECTS}
    routes = [r for a in audits.values() for r in a["routes"]]
    require(len(routes) == len(set(routes)), "Duplicate route name")
    (out / "audit.json").write_text(json.dumps(audits, ensure_ascii=False, indent=2) + "\n")
    shutil.copyfile(data / "viz.js", out / "viz.js")
    for path in (HERE / "web").iterdir():
        if path.is_file():
            shutil.copy(path, out)
    page = (out / "index.html").read_text()
    page = page.replace('<link rel="stylesheet" href="style.css">', "<style>"+(out/"style.css").read_text()+"</style>")
    page = page.replace('="mark.svg"', '="data:image/svg+xml;base64,' +
                        base64.b64encode((out/"mark.svg").read_bytes()).decode() + '"')
    for name in ("viz.js", "main.js", "reduction.js", "zc.js", "explorer.js"):
        text = re.sub("</script", lambda _: r"<\/script", (out / name).read_text(), flags=re.I)
        page = page.replace(f'<script src="{name}"></script>', "<script>\n"+text+"\n</script>")
    page = page.replace('<a href="direct-foundations.svg">Open the Graphviz foundation graph</a>',
                        "Enable JavaScript to load the graph.")
    (out / "ZF_F-Proof-Explorer.html").write_text(page)
    (out / ".nojekyll").touch()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    build(args.data, args.out)

