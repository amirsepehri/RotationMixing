# Publication verification record

Date: November 27, 2026 (America/Los_Angeles).

Verified source commit: `1590c6023bc58ff325037d5bf6ca2063a6df7230`.

- Original working-tree `lake build`: passed, 8,840 jobs.
- Fresh local Git clone, without the parent manuscript or sibling projects:
  `lake build` passed, 8,840 jobs. All project modules were compiled in the
  fresh checkout. Only the pinned dependency cache was copied from the
  original environment; this was not a clean network installation of Lean
  and mathlib. Builds ran on macOS using the pinned toolchain.
- `lake env lean scripts/CheckAxioms.lean`: passed in both checkouts.
- `python3 scripts/check_publication.py --axioms-log PATH`: passed in both
  checkouts, covering 77 library source files and 15 principal declarations.
  The reported transitive axioms were exclusively `propext`,
  `Classical.choice`, and `Quot.sound`.
- The arXiv v2 statement snapshot was regenerated from the downloaded source
  archive in the fresh checkout and matched the committed snapshot exactly
  (excluding the optional older-manuscript comparison field).
- `git diff --cached --check`: passed for the initial publication commit.
- The citation file and CI workflow parsed successfully as YAML.
- Both checkouts had clean Git status following verification. Dependency
  caches and macOS metadata were excluded from the committed source.

Style and deprecation warnings remain; neither build had proof errors.
GitHub-hosted Linux CI has been configured but was not executed as part of
this local verification. See `ARXIV_V2_AUDIT.md` for the scope and limits of
the mathematical correspondence assessment.
