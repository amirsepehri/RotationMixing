#!/usr/bin/env python3
"""Offline checks for the standalone source tree and Lean's axiom report."""
import argparse
import json
from pathlib import Path
import re
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--axioms-log", type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent.parent
    errors = []
    for name in ("README.md", "LICENSE", "CITATION.cff", "FORMALIZATION_MAP.md",
                 "ARXIV_V2_AUDIT.md", "audit/arxiv-v2-statements.json"):
        if not (root / name).is_file():
            errors.append(f"Missing publication file: {name}")
    config = (root / "lakefile.toml").read_text()
    manifest = json.loads((root / "lake-manifest.json").read_text())
    if not re.search(r'^name = "RotationMixing"$', config, re.M) or manifest["name"] != "RotationMixing":
        errors.append("Package name mismatch")
    deps = re.findall(r"\[\[require\]\]([^\[]*)", config)
    if len(deps) != 1 or not re.search(r'^name = "mathlib"$', deps[0], re.M) or re.search(r"^path\s*=", deps[0], re.M):
        errors.append("Expected mathlib as the only direct dependency, without a local path")
    if any(package["type"] != "git" for package in manifest["packages"]):
        errors.append("The manifest contains a non-Git dependency")
    sources = [root / "RotationMixing.lean", *sorted((root / "RotationMixing").glob("*.lean"))]
    for path in sources:
        text = path.read_text()
        if "JorMixingAAP" in text:
            errors.append(f"Old namespace in {path.name}")
        # Remove comments before looking for explicit proof escapes.
        code = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
        if re.search(r"\b(sorry|admit|axiom|sorryAx)\b|\bimplemented_by\b", code):
            errors.append(f"Proof placeholder or custom axiom in {path.name}")
        for line in code.splitlines():
            if not line.startswith("import "):
                continue
            for module in line.split()[1:]:
                if module == "Mathlib" or module.startswith("Mathlib."):
                    continue
                if module.startswith("RotationMixing.") and (root / (module.replace(".", "/") + ".lean")).is_file():
                    continue
                errors.append(f"Unexpected or missing import {module} in {path.name}")
    if args.axioms_log:
        log = args.axioms_log.read_text()
        expected = re.findall(r"^#print axioms (\S+)", (root / "scripts/CheckAxioms.lean").read_text(), re.M)
        reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log, re.S)
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        if {name for name, _ in reports} != set(expected) or len(reports) != len(expected):
            errors.append("Axiom report does not cover exactly the requested declarations")
        for name, axioms in reports:
            unknown = {a.strip() for a in axioms.split(",") if a.strip()} - allowed
            if unknown:
                errors.append(f"Unexpected axioms for {name}: {sorted(unknown)}")
        if re.search(r"\berror:", log):
            errors.append("Lean reported an error")
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    print(f"Publication checks passed ({len(sources)} Lean source files).")
    if args.axioms_log:
        print(f"Axiom audit passed ({len(reports)} declarations; only standard Lean axioms).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
