#!/usr/bin/env python3
"""Checks that need no Lean: archive hash, semantics lock, source hygiene, constants.

Usage: python3 scripts/verify.py [--write-lock]
"""
import hashlib, json, pathlib, re, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
ARCHIVE = ROOT / "archive" / "2026-05-16-edits.md"
ARCHIVE_SHA = "6e4cb62dac1762276b1a40107383d372ff2e5e751c9f7ebcbeb6604ac6d32082"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def lean_files():
    return [p for p in sorted(ROOT.rglob("*.lean")) if ".lake" not in p.parts]


def strip_comments(src: str) -> str:
    out, depth, i = [], 0, 0
    while i < len(src):
        if src.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif src.startswith("--", i):
            i = src.find("\n", i) if "\n" in src[i:] else len(src)
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def theorem_names():
    names = []
    for path in lean_files():
        prefix = "TetherStress." if path.parent.name == "TetherStress" else ""
        names += [prefix + n for n in re.findall(r"^theorem\s+([\w']+)", path.read_text(), re.M)]
    return names


def definition_block(src: str, name: str) -> str:
    match = re.search(r"^def %s : Prop :=\n(.*?)(?=\n\n)" % name, src, re.M | re.S)
    if not match:
        raise SystemExit("missing def " + name)
    return match.group(1)


def lock_values():
    sem = (ROOT / "Semantics.lean").read_text()
    return {
        "formal_claim_sha256": sha(definition_block(sem, "formal_claim").encode()),
        "paper_claim_sha256": sha(definition_block(sem, "paper_claim").encode()),
        "paper_path": "paper/main.tex",
        "paper_sha256": sha((ROOT / "paper" / "main.tex").read_bytes()),
        "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "theorem_count": len(theorem_names()),
    }


def check_axiom_log(log: str) -> None:
    reports = re.findall(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", log)
    seen = {name for name, _, _ in reports}
    missing = set(theorem_names()) - seen
    if missing:
        raise SystemExit("axiom audit missing: %s" % sorted(missing))
    for name, _, axioms in reports:
        extra = {a.strip() for a in axioms.split(",") if a.strip()} - ALLOWED_AXIOMS
        if extra:
            raise SystemExit("%s uses %s" % (name, sorted(extra)))
    print("axiom audit: %d theorems, only %s" % (len(seen), ", ".join(sorted(ALLOWED_AXIOMS))))


def check() -> None:
    errors = []
    if sha(ARCHIVE.read_bytes()) != ARCHIVE_SHA:
        errors.append("archive hash mismatch")
    if ARCHIVE_SHA not in (ARCHIVE.parent / (ARCHIVE.name + ".sha256")).read_text():
        errors.append(".sha256 file mismatch")
    for path in lean_files():
        src = path.read_text()
        if "Authors: Benjamin Stanley Frohman\n" not in src.split("-/")[0] + "\n":
            errors.append("%s: authorship header" % path.name)
        if re.search(r"\b(sorry|admit|native_decide)\b|^\s*axiom\b", strip_comments(src), re.M):
            errors.append("%s: forbidden token" % path.name)
    sem = (ROOT / "Semantics.lean").read_text()
    if "formal_claim" in strip_comments(definition_block(sem, "paper_claim")):
        errors.append("paper_claim references formal_claim")
    if re.search(r"intended_correspondence[^\n]*:=\s*(Iff\.rfl|rfl)\b", sem):
        errors.append("vacuous correspondence")
    values = lock_values()
    if "Quote:" not in sem or values["paper_sha256"] not in sem:
        errors.append("Semantics.lean lacks the quote or the current paper sha256")
    lock = json.loads((ROOT / "truth-gate.lock.json").read_text())
    for key, value in values.items():
        if lock.get(key) != value:
            errors.append("lock mismatch: " + key)
    if errors:
        raise SystemExit("\n".join(errors))
    print("verify: ok (%d theorems, %d Lean files)" % (values["theorem_count"], len(lean_files())))


if __name__ == "__main__":
    if "--write-lock" in sys.argv:
        lock = lock_values()
        lock["commit"] = None
        lock["approver"] = None
        lock["approval_status"] = "pending author review of paper_claim"
        (ROOT / "truth-gate.lock.json").write_text(json.dumps(lock, indent=2) + "\n")
    elif "--axiom-log" in sys.argv:
        check_axiom_log(pathlib.Path(sys.argv[sys.argv.index("--axiom-log") + 1]).read_text())
    else:
        check()
