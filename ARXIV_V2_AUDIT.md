# Correspondence audit: arXiv:2609.13424v2

Audit date: November 27, 2026. Target: Amir Sepehri,
[*Wasserstein mixing of a systematic-scan random rotation sampler*](https://arxiv.org/abs/2609.13424v2).

## Source comparison

The exact v2 source archive was downloaded from
<https://arxiv.org/src/2609.13424v2>. The TeX member is
`jor_mixing_alea_accessible.tex`. Its SHA-256 and all 20 labelled theorem,
lemma, corollary, and proposition statements are recorded in
[`audit/arxiv-v2-statements.json`](audit/arxiv-v2-statements.json).
The record is reproducible with `scripts/compare_manuscript.py`.

Compared with the local September 7 manuscript used for the original
formalization, 18 of the 20 labelled statements are identical after removing
whitespace. No labelled results were added or removed. The two differences are:

- `lem:haarball`: the descriptive title changes; the mathematical statement
  is identical.
- `lem:global`: the generic compact-space local-to-global statement is
  replaced with contraction of arbitrary input laws under the fixed-parity
  sampler kernel on determinant components. The relevant Lean theorem is
  `correctedComponentSweep_markovKernelAction_wassersteinTwo_le` in
  `LocalSweepContraction`, with the output-law decoding identity
  `markovKernelAction_correctedComponentSweepKernel_map_decode` in
  `ComponentSweepKernel`. The theorem map has been updated accordingly.

The title, abstract, motivation, literature comparisons, and written proofs
also changed. Equality of 18 statements is not a claim that the full papers
are identical or that the rewritten proofs were mechanically transcribed.

## Mathematical checks

The audit compared the definitions and public theorem statements for:

- **Theorem 2.1:** matrix order `n = d + 1`, `n ≥ 3`, positive sweep count,
  arbitrary deterministic insertions and start; both normalized minima,
  the sharp factor `sqrt(1 - 2/n)`, the diameter constant
  `pi * sqrt(2 * floor(n/2) / n)`, and both Frobenius bounds.
- **Theorem 2.2:** a real exponent `p ≥ 1` (not only integer exponents),
  the exact floor exponent in `B_n`, the factorial/permutation term,
  `(40m)^(m(n-1))`, and the truncated separation error.
- **Theorem 2.3:** the positive-depth condition and little-o scale,
  arbitrary dimension-dependent deterministic insertions and starts, and
  both limits to `sqrt 2`. Lean uses `ENNReal` limits, rather than real-valued
  distance notation; all relevant distances are finite.
- **Theorem 2.5:** `2m < n`, including zero sweeps, and total variation in
  the convention with maximum one. The compact, full-mass, Haar-null sampler
  support is proved in the supporting modules, not merely postulated.
- **Corollaries 2.6 and 2.7:** worst-case starting states, the fixed infinite
  insertion schedule, exact metric rescaling, ceiling upper counts, and the
  explicit absolute-accuracy lower constant `1/100`.
- **Remark 2.4:** the universal normalized `W₂ ≤ sqrt 2` bound and equality
  for a deterministic starting matrix, via `HaarMoments` and `MixingTimes`.
- **Propositions 9.1 and 9.2:** the literal diagonal determinant correction,
  rather than only the internal transposition representative, and ordered
  rooted-tree sweeps, including deterministically changing trees.
- The sampler's rotation order, independent uniform angle/permutation laws,
  initial insertion, Frobenius normalization, Haar target, Fourier factor,
  two-dimensional endpoint, and monotonicity were checked against the
  corresponding definitions and supporting declarations.

The complete label crosswalk is in `FORMALIZATION_MAP.md`. In particular,
v2's shared theorem counter includes Remark 2.4, so the singularity theorem
and two mixing corollaries are numbered 2.5, 2.6, and 2.7 respectively.

## Representation and proof qualifications

This is a formalization companion, not a literal formalization of every
sentence in the paper. Three qualifications matter for review:

1. **Triangular shifts:** Lean proves homeomorphism, exact recursive inverse,
   and product-Haar preservation on `Real.Angle`. The paper's intrinsic
   smoothness assertion is not exposed as a `ContMDiff` theorem. The
   formalized coupling uses the proved topological and measure properties.
2. **Local cubic remainder:** the explicit Taylor coupling is proved with a
   uniform upper-`o(h²)` remainder, which suffices to obtain the global
   contraction. A cubic envelope for optimal squared Wasserstein distance
   is then a consequence of that global contraction, with constant zero.
   This does not verify a cubic error bound for that particular explicit
   coupling, and the formal proof's order differs from the written proof.
3. **Dimension obstruction:** the generic smooth-null-image lemma is
   replaced by a sampler-specific Lipschitz/Hausdorff-dimension argument and
   a proof of Haar absolute continuity. The generic statement for every
   smooth map of manifolds is not claimed as a separate Lean result.

For component contraction, both determinant components are encoded by a
determinant-one component with a parity label. Output laws are decoded using
an auxiliary transposition isometry. This implements the same parity kernel
contraction in different coordinates; it is not a verbatim theorem about
the paper's diagonal `J_-`. The literal diagonal correction used in
Proposition 9.1 is separately implemented in `DiagonalDeterminantCorrection`.

Literature theorems quoted for comparison, computational operation counts,
claims about applications, and the historical conjecture are not formalized.

## Verification and limits

`lake build` checks the complete public import tree against pinned mathlib.
`scripts/CheckAxioms.lean` prints transitive axioms for the principal results
and extensions; `scripts/check_publication.py --axioms-log PATH` rejects
anything outside Lean's standard `propext`, `Classical.choice`, and
`Quot.sound`. The source check also rejects explicit proof placeholders,
custom axiom declarations, local-path dependencies, and imports of sibling
paper projects.

This audit is a statement and definition comparison supported by compilation
and axiom checks. It is not an independent referee report or a machine proof
that informal prose and Lean expressions have identical meanings. The main
results match v2 under the documented representations; the qualifications
above should accompany any claim of formal coverage.
