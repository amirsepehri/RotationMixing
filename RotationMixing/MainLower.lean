import RotationMixing.HaarColumnCap
import RotationMixing.ExplicitLower
import RotationMixing.HaarHausdorff
import RotationMixing.SharpSweepLipschitz

/-!
# Unconditional manuscript-facing lower bounds

This file packages the proved sharp sweep Lipschitz estimate and the proved Haar
column-cap estimate into the finite-dimensional lower-bound and singularity
statements.  Thus the public theorems below have only the parameters and dimension
hypotheses appearing in the manuscript, rather than hypotheses naming intermediate
geometric inputs.
-/

open MeasureTheory
open scoped ENNReal

namespace RotationMixing

noncomputable section

/-- **Explicit finite-dimensional Wasserstein lower bound (Theorem 2.2).**

Here the matrix order is `d + 1`; the assumption `2 ≤ d` is exactly
`3 ≤ d + 1`.  This is uniform over all deterministic insertions and initial
orthogonal matrices. -/
theorem explicitLowerBound_succ_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    {p : ℕ} (hp : 0 < p) :
    ENNReal.ofReal (1 / 4 : ℝ) *
        ENNReal.ofReal (1 - separationError (d + 1) m) ^ ((p : ℝ)⁻¹) ≤
      normalizedWasserstein p (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) := by
  exact explicitLowerBound_succ d m hm
    (adjacentSweepSupLipschitz_sharp d (by omega)) A x
    (orthogonalHaar_hasOneStepHaarColumnCapBound
      (a := (3 / 4 : ℝ)) (by norm_num) (by norm_num)) hp

/-- Normalized Haar probability on `O(d+1)` is absolutely continuous with
respect to Hausdorff measure in the orthogonal-group dimension
`(d+1)d/2`. -/
theorem haarProbability_absolutelyContinuous_orthogonalHausdorffMeasure_unconditional
    (d : ℕ) (hd : 0 < d) :
    (haarProbability (OrthogonalMatrix (d + 1)) :
        Measure (OrthogonalMatrix (d + 1))) ≪
      orthogonalHausdorffMeasure (d + 1)
        (orthogonalGroupDimension (d + 1)) := by
  exact haarProbability_absolutelyContinuous_orthogonalHausdorffMeasure d hd
    (fun a ha0 ha1 ↦
      orthogonalHaar_hasOneStepHaarColumnCapBound ha0 ha1)

/-- **Dimension obstruction in total variation (Theorem 2.5 in arXiv v2).**

The integer inequality `2 * m < d + 1` is the manuscript condition
`m < (d+1)/2` without division ambiguity.  No positive-depth hypothesis is
present, so this theorem includes `m = 0`. -/
theorem processLaw_totalVariation_eq_one_of_two_mul_lt_unconditional
    (d m : ℕ) (hd : 0 < d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hm : 2 * m < d + 1) :
    totalVariationDistance (processLaw d m A x)
      (haarProbability (OrthogonalMatrix (d + 1))) = 1 := by
  exact processLaw_totalVariation_eq_one_of_two_mul_lt d m hd A x
    (fun a ha0 ha1 ↦
      orthogonalHaar_hasOneStepHaarColumnCapBound ha0 ha1) hm

/-- The zero-sweep specialization: a deterministic initial state has maximal
total-variation distance from Haar in every matrix order at least two. -/
theorem processLaw_zero_totalVariation_eq_one
    (d : ℕ) (hd : 0 < d)
    (A : Fin 1 → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    totalVariationDistance (processLaw d 0 A x)
      (haarProbability (OrthogonalMatrix (d + 1))) = 1 := by
  exact processLaw_totalVariation_eq_one_of_two_mul_lt_unconditional
    d 0 hd A x (by omega)

end

end RotationMixing
