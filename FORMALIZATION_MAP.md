# Manuscript-to-Lean map

This index maps the theorem-level labels in
[arXiv:2609.13424v2](https://arxiv.org/abs/2609.13424v2) to the public
Lean API exported by `import RotationMixing`.  Supporting declarations live in
the named modules under `RotationMixing/`.

| TeX label | Representative Lean declaration | Module |
| --- | --- | --- |
| `thm:upper` | `manuscript_wasserstein_upper_unconditional` | `MainUpperUnconditional` |
| `thm:lower` | `explicitLowerBound_realExponent_succ_unconditional` | `RealExponentWasserstein` |
| `thm:stronglower` | `sublinearDepth_obstruction` | `StrongLower` |
| `thm:TV` | `processLaw_totalVariation_eq_one_of_two_mul_lt_unconditional` | `MainLower` |
| `cor:mixing` | `normalizedSweepMixingTime_gap` | `MixingTimes` |
| `cor:absolutemixing` | `frobeniusSweepMixingTime_gap_oneHundred` | `MixingTimes` |
| `lem:frame` | `realSweepTangentPrefix_full_eq_sum`, `hsInner_sweepFrame` | `SharpSweepLipschitz` |
| `lem:cov` | `anglePrefix_hasDiagonalCovariance` | `ContinuousIsotropy` |
| `lem:isotropy` | `fixedParity_adjacentSweepFrame_isotropy` | `ContinuousIsotropy` |
| `lem:triangular` | `measurePreserving_manuscriptCoupledAngles`, `isHomeomorph_coupledAngles` | `LocalSweepContraction`, `TriangularTopology` |
| `lem:local` | `correctedComponentSweepPointLaw_wassersteinTwo_sq_cubicEnvelope` | `LocalCubicRemainder` |
| `lem:global` | `correctedComponentSweep_markovKernelAction_wassersteinTwo_le` (corrected-component representation) | `LocalSweepContraction` |
| `lem:components` | `correctedComponentParityCouplingKernel_contracts` | `KernelContraction` |
| `lem:cover` | `exists_processSupport_cover_one_div_four_sharp` | `SharpSweepLipschitz` |
| `lem:cap` | `gaussianDirectionProbability_unitSphereInnerCap_le` | `HaarColumnCap` |
| `lem:haarball` | `haarProbability_normalizedBallEvent_le_haarSmallBallBound` | `HaarSmallBall` |
| `lem:separation` | `finiteNetSeparationReal`, `normalizedFiniteNetSeparationReal` | `SupportSeparationReal`, `RealExponentWasserstein` |
| `lem:nullimage` | `dimH_samplerRange_le`, `haarProbability_samplerRange_eq_zero_of_ac_hausdorff` | `SupportDimension` |
| `prop:SO` | `manuscriptDeterminantCorrected_wasserstein_upper_unconditional` | `DiagonalDeterminantCorrection` |
| `prop:tree` | `orderedTree_manuscript_wasserstein_upper_unconditional` | `OrderedTreeManuscript` |

The literal determinant-corrected and changing-tree versions of the lower,
strong-lower, total-variation, dimension-two, and mixing-time results are also
exported by `DiagonalDeterminantCorrection` and
`ManuscriptDeterminantCorrectedMixingTimes`.

## Key displayed identities and constants

| TeX label | Lean declaration or module |
| --- | --- |
| `eq:sweep`, `eq:process`, `eq:rho` | `adjacentSweep`, `processOutput`, `processLaw`, `normalizedDistance` |
| `eq:Wscaling`, `eq:mixingtimescaling` | `frobeniusWasserstein_eq_sqrt_mul_normalized` and `MixingTimes` scaling theorems |
| `eq:normalizationmeaning` | `normalizedDistance_sq_normalizationMeaning` |
| `eq:HSchordcomparison` | `hilbertSchmidtIntrinsicDistance_chord_comparison_of_det_eq` |
| `eq:constants` | `contractionRate`, `diameterConstant`, `diameter_mul_contraction_pow_le` |
| `eq:ballasymptotic`, `eq:kappa` | `eventually_log_haarSmallBallBoundReal_le_explicit`, `haarBallAsymptoticConstant_oneHalf_threeFourths` |
| `eq:absolutelogentropy` | `log_absoluteCoverCard_le_five_halves` |
| `eq:absoluteballrate` | `log_absoluteHaarBallEnvelopeReal_le_three_sixteenths` |
| `eq:absoluteseparationrate` | `log_absoluteSeparationEnvelope_le_thirteen_eightieths` |

## Proof-engineering translations

- The angle torus is represented by `Real.Angle`.  Mathlib does not currently
  provide it with a smooth-manifold instance, so the triangular change is
  proved to be a homeomorphism with continuous exact inverse and to preserve
  product Haar measure.  These are the properties used by the coupling.
- The explicit local Taylor construction is formalized as a uniform
  upper-`o(h²)` squared transport estimate.  The manuscript's stated cubic
  envelope follows from the stronger proved global contraction, with cubic
  constant zero.
- The null-image step is specialized to the sampler and proved through a
  Lipschitz branch parametrization, Hausdorff dimension, and Haar absolute
  continuity.  This directly yields the required Haar-null support and total
  variation conclusion.
- Literature comparisons and operation-count commentary are expository and
  are not assumptions of any formalized theorem.

The v2 component-contraction lemma uses arbitrary laws on a determinant
component. Lean encodes both components using a determinant-one space and a
parity label; `markovKernelAction_correctedComponentSweepKernel_map_decode`
in `ComponentSweepKernel` identifies the decoded output laws. The general
local-to-global machinery remains available in `LocalToGlobal` and
`CompactKernelContraction`, but it is not the statement labelled
`lem:global` in v2. See `ARXIV_V2_AUDIT.md` for scope qualifications.
