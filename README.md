# RotationMixing

Lean 4 companion to Amir Sepehri's
[*Wasserstein mixing of a systematic-scan random rotation sampler*,
arXiv:2609.13424v2](https://arxiv.org/abs/2609.13424v2).
The public entry point is
[`RotationMixing.lean`](RotationMixing.lean), via the umbrella module
[`RotationMixing/Manuscript.lean`](RotationMixing/Manuscript.lean).  A compact
label-by-label crosswalk is in
[`FORMALIZATION_MAP.md`](FORMALIZATION_MAP.md).
The version-specific comparison, scope, and proof translations are documented
in [`ARXIV_V2_AUDIT.md`](ARXIV_V2_AUDIT.md). This repository contains only this
paper's formalization; it does not depend on another paper's project.
The local build and fresh-checkout verification record is in
[`audit/VERIFICATION.md`](audit/VERIFICATION.md).

The project depends only on mathlib. Its notation uses `d` for the number of
angles in a sweep, so the manuscript's matrix dimension `n` is `d + 1`.

## Main theorem index

The four main results for the path sampler are exposed by:

- `manuscript_wasserstein_upper_unconditional` and the individual sharp,
  exponential, normalized, and Frobenius bounds in
  `MainUpperUnconditional`;
- `explicitLowerBound_realExponent_succ_unconditional`, with a genuine real
  exponent `p ≥ 1`, in `RealExponentWasserstein`;
- `sublinearDepth_obstruction` and its exact `W₁`/`W₂` limits in
  `StrongLower`;
- `processLaw_totalVariation_eq_one_of_two_mul_lt_unconditional` in
  `MainLower`.

The manuscript's generic finite-net separation lemma for every real exponent
`p > 0` is `finiteNetSeparationReal` in `SupportSeparationReal`.

The two mixing-time corollaries, including exact normalized/Frobenius scaling,
are in `MixingTimes`; the exact two-dimensional Haar endpoint is in
`DimensionTwo`.  `MixingMonotonicity` proves the manuscript's claim that, for
a fixed deterministic insertion schedule, path and changing-tree Wasserstein
distances are nonincreasing with the number of sweeps and that the associated
accuracy predicates are upward closed.

`AbsoluteAsymptoticCoefficients` verifies the three displayed coefficients in
the fixed-Frobenius-accuracy proof with explicit finite bounds: `5/2` for
support entropy, `3/16` for Haar small-ball decay, and `13/80` for their
separation.  It supplies both logarithmic and exponential formulations and
eventual leading-coefficient statements uniform over `100m ≤ n`.

`FourierFactor` constructs the manuscript's normalized complex DFT, proves
its unitarity, realifies it as `F_{2d}=Z⁻¹TZ`, proves the even and odd factors
are orthogonal with determinant one, and defines the exact single-location
schedule `A_{M₂}=F_n`.  Its concrete even/odd process laws specialize the
arbitrary-insertion upper theorem to the original Jones–Osipov–Rokhlin
(JOR) sampler. The `JOR` names in this module identify that original
construction; the project's package and namespace are `RotationMixing`.

`LocalCubicRemainder` exposes the explicit coupling's uniform upper-`o(h²)`
estimate, the exact form supported by the compact-uniform first-order Taylor
API, and also proves the manuscript's displayed cubic envelope as a corollary
of the stronger global contraction theorem.  The packaged declaration is
`correctedComponentSweepPointLaw_wassersteinTwo_sq_cubicEnvelope`.

`TriangularTopology` packages the path and ordered-tree triangular angle
changes as homeomorphisms of the angle torus, with continuous exact recursive
inverses.  Together with `Triangular`, this gives the bijection and exact
product-Haar preservation used by the coupling proof.  Mathlib currently has
no smooth-manifold instance for `Real.Angle`, so the intrinsic statement is
topological and measure-theoretic rather than a `ContMDiff` assertion.

The manuscript's literal determinant correction
`C(U) = J_(det U) U`, with `J_- = diag(-1,1,...,1)`, is implemented in
`DiagonalDeterminantCorrection`.  The entrywise matrix identity, determinant-one
image, Haar pushforward, exact `SO(2)` endpoint, all six upper-bound forms,
real-`p` lower bound, both strong lower limits, and total-variation singularity
are exposed there for both path and time-varying-tree samplers.  The packaged
path theorem is
`manuscriptDeterminantCorrected_wasserstein_upper_unconditional`; its tree
counterpart is
`manuscriptDeterminantCorrectedOrderedTree_wasserstein_upper_unconditional`.
Exact metric scaling and all four corrected path/tree mixing-time gaps are in
`ManuscriptDeterminantCorrectedMixingTimes`.

`DeterminantCorrection` and its associated mixing modules retain an auxiliary
transposition-based representative used by the internal component machinery.
It obeys the same componentwise estimates but is deliberately documented as
distinct from the paper's literal diagonal map.

For ordered rooted-tree sweeps, including a deterministic tree that changes
at every step:

- `OrderedTreeSweep` constructs the process and proves the sharp differential
  and support-cover bounds;
- `OrderedTreeCovariance` proves diagonal covariance and fixed-parity
  `2/(d+1)` isotropy;
- `OrderedTreeLocal` proves the exact triangular Haar-preserving coupling and
  the unconditional sharp component contraction
  `correctedOrderedTreeComponentParityCouplingKernel_contracts_tree`;
- `OrderedTreeManuscript` exposes the unconditional normalized and Frobenius
  upper bounds, including the packaged theorem
  `orderedTree_manuscript_wasserstein_upper_unconditional`;
- `OrderedTreeResults` exposes the real-exponent explicit lower bound, both
  strong lower limits, and total-variation singularity;
- `OrderedTreeExtensions` combines determinant correction with ordered trees,
  proves all four results again, and records the exact dimension-two endpoint;
- `OrderedTreeMixingTimes` contains the ordered-tree mixing-time corollaries;
- `OrderedTreeCorrectedMixingTimes` contains both mixing-time corollaries for
  the combined determinant-corrected, time-varying-tree sampler.

Supporting modules formalize the manuscript's Hilbert--Schmidt geometry,
intrinsic determinant-component metric, spectral logarithm and exact ambient
diameter, Haar moments and spherical caps, the finite Haar small-ball estimate
and its displayed quadratic coefficient with an explicit linear remainder,
metric entropy, Hausdorff-null support, compact optimal couplings, and
local-to-global kernel contraction.  The precise ball asymptotic is in
`HaarBallAsymptotic`.  The displayed interpretation of normalized distance as
both a mean column discrepancy and a uniform-sphere action average is the
packaged theorem `normalizedDistance_sq_normalizationMeaning` in
`NormalizationMeaning`.  The exact comparison
`d_F ≤ D_HS ≤ (π/2)d_F` is
`hilbertSchmidtIntrinsicDistance_chord_comparison_of_det_eq` in
`IntrinsicChordComparison`.

## Formalization choices

The main theorems, mixing-time corollaries, and extensions have unconditional
Lean theorems. The formalization is not a line-by-line transcription of every
auxiliary statement or written proof. Three
proof-engineering choices are worth making explicit:

- the triangular angle change is a proved homeomorphism and exactly
  product-Haar preserving; intrinsic `ContMDiff` is unavailable because
  mathlib does not yet give `Real.Angle` a smooth-manifold instance;
- the displayed local cubic envelope follows from the stronger global
  contraction theorem, while the explicit Taylor coupling is recorded at its
  directly proved uniform upper-`o(h²)` strength;
- the smooth-null-image step is proved directly for every sampler branch by a
  Lipschitz Hausdorff-dimension bound and Haar absolute continuity.

External literature comparisons and implementation-cost commentary are not
reproved; they are not inputs to the formalized mixing results.

## Build

Install [elan](https://github.com/leanprover/elan#installation), which provides
`lean` and `lake`. From a checkout of this repository, run:

```bash
lake exe cache get
lake build
lake env lean scripts/CheckAxioms.lean
python3 scripts/check_publication.py
```

The first command obtains mathlib's compiled cache; the first invocation may
also download the pinned Lean toolchain and dependencies. Python 3 is needed
only for the publication checks, not for the Lean library. No parent directory,
local manuscript file, or sibling project is required. Import the complete
formalization with `import RotationMixing`.

Lean is pinned to `v4.34.0-rc2`; mathlib is pinned by `lake-manifest.json` to
`85e3a25e006c35636f0e53b0e9296caca2685bc0`. Mathlib is the sole direct
dependency; its own transitive dependencies appear in the manifest.

## Attribution and provenance

Paper and formalization: Amir Sepehri. The original structured sampler is due
to Jones, Osipov, and Rokhlin; the local-to-global coupling framework builds
on Oliveira's work. See the paper's bibliography for the precise references.
The formalization was developed with assistance from OpenAI Codex. Lean's
kernel checks the formal proofs; correspondence to the paper's intended
mathematics still requires review of the definitions and theorem statements.

The project is distributed under the MIT license; dependencies retain their
respective licenses. See [`LICENSE`](LICENSE). Citation metadata is in
[`CITATION.cff`](CITATION.cff).
