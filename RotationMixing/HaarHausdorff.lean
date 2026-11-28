import RotationMixing.HaarAtomless
import RotationMixing.HaarBallPower
import RotationMixing.HausdorffNull
import RotationMixing.SupportDimension
import Mathlib.Algebra.Group.Nat.Even

/-!
# Hausdorff absolute continuity and singularity of shallow samplers

The adaptive Haar small-ball estimate has exponent `N(N-1)/2`.  This file converts its
normalized Frobenius radius to the ambient Frobenius metric, invokes the Hausdorff comparison
theorem, and combines it with the exact dimension bound for the sampler range.
-/

open MeasureTheory Set
open scoped ENNReal

namespace RotationMixing

noncomputable section

/-- The real exponent in the local Haar ball estimate for matrices of order `d+1`. -/
def orthogonalGroupDimensionReal (d : ℕ) : ℝ :=
  ((d + 1 : ℕ) : ℝ) * d / 2

/-- A finite positive constant in the local Haar ball estimate.  Its precise value is
irrelevant to absolute continuity, but retaining it makes the reduction fully quantitative. -/
def haarLocalPowerConstant (d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (2 * (2 * ((d + 1 : ℕ) : ℝ)) ^
      ((((d + 1 : ℕ) : ℝ) - 1) * (d + 1) / 4))

theorem haarLocalPowerConstant_ne_zero (d : ℕ) : haarLocalPowerConstant d ≠ 0 := by
  rw [haarLocalPowerConstant, ENNReal.ofReal_ne_zero_iff]
  positivity

theorem haarLocalPowerConstant_ne_top (d : ℕ) : haarLocalPowerConstant d ≠ ∞ :=
  ENNReal.ofReal_ne_top

/-- A normalized Frobenius small-ball estimate implies the corresponding ambient-metric
closed-ball estimate. -/
theorem haarProbability_closedEBall_le_power (d : ℕ) (hd : 0 < d)
    (hcolumn : ∀ (a : ℝ), 0 < a → a < 1 →
      HasOneStepHaarColumnCapBound
        (haarProbability (OrthogonalMatrix (d + 1)) :
          Measure (OrthogonalMatrix (d + 1))) a)
    (V : OrthogonalMatrix (d + 1)) (r : ℝ≥0∞) (hr0 : 0 < r)
    (hrhalf : r ≤ (1 / 2 : ℝ≥0∞)) :
    (haarProbability (OrthogonalMatrix (d + 1)) : Measure (OrthogonalMatrix (d + 1)))
        (Metric.closedEBall V r) ≤
      haarLocalPowerConstant d * r ^ orthogonalGroupDimensionReal d := by
  let n : ℕ := d + 1
  let R : ℝ := r.toReal / Real.sqrt n
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn0
  have hsqrt0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hnreal
  have hrfin : r ≠ ∞ := ne_top_of_le_ne_top (by norm_num) hrhalf
  have hrto0 : 0 < r.toReal := ENNReal.toReal_pos hr0.ne' hrfin
  have hrtohalf : r.toReal ≤ 1 / 2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
    rw [ENNReal.ofReal_toReal hrfin]
    simpa using hrhalf
  have hR0 : 0 < R := div_pos hrto0 hsqrt0
  have hsqrtsq : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hnreal.le
  have hsmall : (n : ℝ) * R ^ 2 < 1 := by
    have heq : (n : ℝ) * R ^ 2 = r.toReal ^ 2 := by
      dsimp [R]
      rw [div_pow, hsqrtsq]
      field_simp
    rw [heq]
    nlinarith [(ENNReal.toReal_nonneg : 0 ≤ r.toReal)]
  have ha0 : 0 < 1 - (n : ℝ) * R ^ 2 := by linarith
  have ha1 : 1 - (n : ℝ) * R ^ 2 < 1 := by
    have : 0 < R ^ 2 := sq_pos_of_pos hR0
    nlinarith
  have hmain := haarProbability_normalizedBallEvent_le_power n hn2 hR0 hsmall
    (hcolumn (1 - (n : ℝ) * R ^ 2) ha0 ha1) V
  have hsub : Metric.closedEBall V r ⊆ normalizedBallEvent V R := by
    intro U hU
    rw [Metric.mem_closedEBall] at hU
    have hdist : dist U V ≤ r.toReal := by
      rw [edist_dist, ← ENNReal.ofReal_toReal hrfin,
        ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hU
      exact hU
    change normalizedDistance U V ≤ R
    have hmetric : normalizedDistance U V = dist U V / Real.sqrt n := by
      simp only [normalizedDistance, frobeniusDistance, Subtype.dist_eq, dist_eq_norm, n]
    rw [hmetric]
    exact div_le_div_of_nonneg_right hdist hsqrt0.le
  refine (measure_mono hsub).trans (hmain.trans ?_)
  let K : ℝ :=
    2 * (2 * (n : ℝ)) ^ (((n : ℝ) - 1) * n / 4)
  let D : ℝ := (n : ℝ) * ((n : ℝ) - 1) / 2
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hD0 : 0 ≤ D := by
    dsimp [D]
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    positivity
  have hnreal2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hsqrt1 : 1 ≤ Real.sqrt n := by
    nlinarith [hsqrtsq, Real.sqrt_nonneg (n : ℝ)]
  have hRle : R ≤ r.toReal := by
    dsimp [R]
    exact div_le_self hrto0.le hsqrt1
  have hpow : R ^ D ≤ r.toReal ^ D :=
    Real.rpow_le_rpow hR0.le hRle hD0
  change ENNReal.ofReal (K * R ^ D) ≤
    haarLocalPowerConstant d * r ^ orthogonalGroupDimensionReal d
  have hCeq : haarLocalPowerConstant d = ENNReal.ofReal K := by
    simp only [haarLocalPowerConstant, K, n, Nat.cast_add, Nat.cast_one]
  have hDeq : orthogonalGroupDimensionReal d = D := by
    simp only [orthogonalGroupDimensionReal, D, n, Nat.cast_add, Nat.cast_one]
    ring
  rw [hCeq, hDeq]
  calc
    ENNReal.ofReal (K * R ^ D) ≤ ENNReal.ofReal (K * r.toReal ^ D) := by
      apply ENNReal.ofReal_le_ofReal
      gcongr
    _ = ENNReal.ofReal K * r ^ D := by
      rw [ENNReal.ofReal_mul hK0]
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hD0]
      rw [ENNReal.ofReal_toReal hrfin]

/-- Haar probability on `O(d+1)` is absolutely continuous with respect to Hausdorff measure in
the orthogonal-group dimension. -/
theorem haarProbability_absolutelyContinuous_orthogonalHausdorffMeasure
    (d : ℕ) (hd : 0 < d)
    (hcolumn : ∀ (a : ℝ), 0 < a → a < 1 →
      HasOneStepHaarColumnCapBound
        (haarProbability (OrthogonalMatrix (d + 1)) :
          Measure (OrthogonalMatrix (d + 1))) a) :
    (haarProbability (OrthogonalMatrix (d + 1)) : Measure (OrthogonalMatrix (d + 1))) ≪
      orthogonalHausdorffMeasure (d + 1) (orthogonalGroupDimension (d + 1)) := by
  let μ : Measure (OrthogonalMatrix (d + 1)) :=
    haarProbability (OrthogonalMatrix (d + 1))
  have hdim : (orthogonalGroupDimension (d + 1) : ℝ) ≤
      orthogonalGroupDimensionReal d := by
    unfold orthogonalGroupDimension orthogonalGroupDimensionReal
    calc
      (↑((d + 1) * (d + 1 - 1) / 2) : ℝ) ≤
          (↑((d + 1) * (d + 1 - 1)) : ℝ) / (2 : ℝ) := Nat.cast_div_le
      _ = (↑(d + 1) : ℝ) * d / 2 := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d + 1)]
        norm_num [Nat.cast_add]
  exact @absolutelyContinuous_hausdorffMeasure_of_local_closedEBall_rpow
    (OrthogonalMatrix (d + 1)) inferInstance
    (orthogonalGroupMeasurableSpace (d + 1)) (orthogonalGroupBorelSpace (d + 1))
    μ (orthogonalGroupDimensionReal d) (orthogonalGroupDimension (d + 1)) hdim
    (haarLocalPowerConstant d) (1 / 2) (haarLocalPowerConstant_ne_zero d)
    (haarLocalPowerConstant_ne_top d) (by norm_num) (by norm_num)
    (haarProbability_singleton_eq_zero d hd)
    (haarProbability_closedEBall_le_power d hd hcolumn)

/-- The manuscript's threshold `m < (d+1)/2`, written without integer-division ambiguity as
`2m < d+1`, forces maximal total-variation distance. -/
theorem processLaw_totalVariation_eq_one_of_two_mul_lt (d m : ℕ) (hd : 0 < d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hcolumn : ∀ (a : ℝ), 0 < a → a < 1 →
      HasOneStepHaarColumnCapBound
        (haarProbability (OrthogonalMatrix (d + 1)) :
          Measure (OrthogonalMatrix (d + 1))) a)
    (hm : 2 * m < d + 1) :
    totalVariationDistance (processLaw d m A x)
      (haarProbability (OrthogonalMatrix (d + 1))) = 1 := by
  apply processLaw_totalVariation_eq_one_of_dimension d m A x
    (haarProbability_absolutelyContinuous_orthogonalHausdorffMeasure d hd hcolumn)
  rw [orthogonalGroupDimension_succ]
  have heven : 2 ∣ (d + 1) * d := by
    simpa [mul_comm] using (even_iff_two_dvd.mp (Nat.even_mul_succ_self d))
  have hcastdim : (↑((d + 1) * d / 2) : ℝ) = (d + 1 : ℝ) * d / 2 := by
    rw [Nat.cast_div heven (by norm_num : (2 : ℝ) ≠ 0), Nat.cast_mul]
    norm_num [Nat.cast_add]
  have hmR : (2 : ℝ) * m < d + 1 := by exact_mod_cast hm
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hreal : (↑(m * d) : ℝ) < (↑((d + 1) * d / 2) : ℝ) := by
    rw [hcastdim, Nat.cast_mul]
    nlinarith
  exact_mod_cast hreal

end

end RotationMixing
