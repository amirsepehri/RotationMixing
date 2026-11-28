#!/usr/bin/env python3
"""Extract labelled statements from the exact arXiv v2 source archive.

Example:
  curl -L https://arxiv.org/src/2609.13424v2 -o /tmp/rotation-v2.tar
  python3 scripts/compare_manuscript.py /tmp/rotation-v2.tar --output /tmp/v2.json

Optional --baseline compares an older local TeX manuscript. Whitespace is
ignored; titles, hypotheses, formulas, and conclusions are retained. This is
a textual comparison, not an automated proof of semantic correspondence.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import tarfile


def statements(text):
    pattern = r"\\begin\{(theorem|lemma|corollary|proposition)\}(.*?)\\end\{\1\}"
    result = {}
    for kind, body in re.findall(pattern, text, re.S):
        label = re.search(r"\\label\{([^}]+)\}", body)
        if label:
            result[label[1]] = {"kind": kind, "tex": body.strip()}
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    member = "jor_mixing_alea_accessible.tex"
    with tarfile.open(args.archive) as archive:
        source = archive.extractfile(member).read()
    current = statements(source.decode())
    report = {
        "arxiv": "2609.13424v2",
        "url": "https://arxiv.org/src/2609.13424v2",
        "source_member": member,
        "source_sha256": hashlib.sha256(source).hexdigest(),
        "statement_count": len(current),
        "statements": current,
    }
    if args.baseline:
        old = statements(args.baseline.read_text())
        normalize = lambda s: re.sub(r"\s+", "", s)
        common = old.keys() & current.keys()
        same = sorted(k for k in common if normalize(old[k]["tex"]) == normalize(current[k]["tex"]))
        report["baseline_comparison"] = {
            "description": "Local September 7 manuscript previously used for the formalization",
            "source_sha256": hashlib.sha256(args.baseline.read_bytes()).hexdigest(),
            "unchanged_ignoring_whitespace": same,
            "changed": sorted(common - set(same)),
            "added": sorted(current.keys() - old.keys()),
            "removed": sorted(old.keys() - current.keys()),
        }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    print(f"Recorded {len(current)} labelled statements; source SHA-256 {report['source_sha256']}")


if __name__ == "__main__":
    main()
