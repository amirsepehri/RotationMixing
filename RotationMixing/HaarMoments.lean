import RotationMixing.Haar
import RotationMixing.MatrixGeometry
import RotationMixing.Transport
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Elementary moments of orthogonal Haar measure

The independent-coupling bound in the paper only needs the first moment of a Haar
orthogonal matrix.  This file proves that moment directly from left invariance: multiplication
by `-I` preserves Haar measure and negates every matrix entry.  No density or manifold-volume
description of Haar measure is used.
-/

open MeasureTheory
open scoped Matrix.Norms.Frobenius

namespace RotationMixing

noncomputable section

/-- The central orthogonal matrix `-I`. -/
def negIdentityOrthogonal (n : ℕ) : OrthogonalMatrix n := by
  refine ⟨-(1 : SquareMatrix n), ?_⟩
  rw [Matrix.mem_orthogonalGroup_iff]
  simp

@[simp]
theorem coe_negIdentityOrthogonal (n : ℕ) :
    (negIdentityOrthogonal n : SquareMatrix n) = -(1 : SquareMatrix n) :=
  rfl

@[simp]
theorem negIdentityOrthogonal_mul (n : ℕ) (U : OrthogonalMatrix n) :
    ((negIdentityOrthogonal n * U : OrthogonalMatrix n) : SquareMatrix n) = -U.1 := by
  change -(1 : SquareMatrix n) * U.1 = -U.1
  rw [Matrix.neg_mul, Matrix.one_mul]

/-- Left multiplication by `-I` preserves normalized orthogonal Haar measure. -/
theorem measurePreserving_negIdentityOrthogonal (n : ℕ) :
    MeasurePreserving
      (fun U : OrthogonalMatrix n ↦ negIdentityOrthogonal n * U)
      (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n))
      (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n)) := by
  refine ⟨measurable_const_mul _, ?_⟩
  have h := congrArg ProbabilityMeasure.toMeasure
    (haarProbability_map_mul_left (OrthogonalMatrix n) (negIdentityOrthogonal n))
  simpa only [ProbabilityMeasure.toMeasure_map] using h

/-- Every entry of a normalized Haar orthogonal matrix has mean zero. -/
theorem integral_orthogonalHaar_entry_eq_zero (n : ℕ) (i j : Fin n) :
    (∫ U : OrthogonalMatrix n, U.1 i j
      ∂(haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n))) = 0 := by
  let μ : Measure (OrthogonalMatrix n) := haarProbability (OrthogonalMatrix n)
  have h := (measurePreserving_negIdentityOrthogonal n).integral_comp
    (MeasurableEquiv.mulLeft (negIdentityOrthogonal n)).measurableEmbedding
    (fun U : OrthogonalMatrix n ↦ U.1 i j)
  simp_rw [negIdentityOrthogonal_mul] at h
  change (∫ U : OrthogonalMatrix n, -U.1 i j ∂μ) =
      ∫ U : OrthogonalMatrix n, U.1 i j ∂μ at h
  rw [integral_neg] at h
  exact neg_eq_self.mp h

/-- Entry functions are integrable under Haar probability. -/
theorem integrable_orthogonalHaar_entry (n : ℕ) (i j : Fin n) :
    Integrable (fun U : OrthogonalMatrix n ↦ U.1 i j)
      (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n)) := by
  have hcont : Continuous (fun U : OrthogonalMatrix n ↦ U.1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  apply Integrable.of_bound
    hcont.aestronglyMeasurable
    1
  filter_upwards with U
  simpa using entry_norm_bound_of_unitary U.2 i j

/-- The squared Frobenius distance expands into two fixed norms and a cross term. -/
theorem frobeniusSq_sub_orthogonal {n : ℕ} (U V : OrthogonalMatrix n) :
    frobeniusSq (U.1 - V.1) =
      2 * (n : ℝ) - 2 * ∑ i, ∑ j, U.1 i j * V.1 i j := by
  rw [frobeniusSq_eq_sum]
  have hU : (∑ i, ∑ j, U.1 i j ^ 2) = (n : ℝ) := by
    rw [← frobeniusSq_eq_sum, frobeniusSq_orthogonal]
  have hV : (∑ i, ∑ j, V.1 i j ^ 2) = (n : ℝ) := by
    rw [← frobeniusSq_eq_sum, frobeniusSq_orthogonal]
  simp_rw [Matrix.sub_apply, sub_sq, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [hU, hV]
  have hmul :
      (∑ i, ∑ j, 2 * U.1 i j * V.1 i j) =
        2 * (∑ i, ∑ j, U.1 i j * V.1 i j) := by
    symm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hmul]
  ring

/-- The Frobenius cross term against a fixed orthogonal matrix is Haar-integrable. -/
theorem integrable_orthogonalHaar_cross {n : ℕ} (V : OrthogonalMatrix n) :
    Integrable (fun U : OrthogonalMatrix n ↦ ∑ i, ∑ j, U.1 i j * V.1 i j)
      (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n)) := by
  apply integrable_finsetSum Finset.univ
  intro i _
  apply integrable_finsetSum Finset.univ
  intro j _
  exact (integrable_orthogonalHaar_entry n i j).mul_const (V.1 i j)

/-- Squared Frobenius distance from a fixed point is Haar-integrable. -/
theorem integrable_frobeniusSq_sub_orthogonalHaar {n : ℕ} (V : OrthogonalMatrix n) :
    Integrable (fun U : OrthogonalMatrix n ↦ frobeniusSq (U.1 - V.1))
      (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n)) := by
  have hmodel : Integrable
      (fun U : OrthogonalMatrix n ↦
        2 * (n : ℝ) - 2 * ∑ i, ∑ j, U.1 i j * V.1 i j)
      (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n)) :=
    (integrable_const _).sub ((integrable_orthogonalHaar_cross V).const_mul 2)
  exact hmodel.congr (Filter.Eventually.of_forall fun U ↦ (frobeniusSq_sub_orthogonal U V).symm)

/-- The Haar mean squared Frobenius distance from any fixed orthogonal matrix is `2n`. -/
theorem integral_frobeniusSq_sub_orthogonalHaar {n : ℕ} (V : OrthogonalMatrix n) :
    (∫ U : OrthogonalMatrix n, frobeniusSq (U.1 - V.1)
      ∂(haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n))) =
      2 * (n : ℝ) := by
  let μ : Measure (OrthogonalMatrix n) := haarProbability (OrthogonalMatrix n)
  have hterm (i j : Fin n) :
      Integrable (fun U : OrthogonalMatrix n ↦ U.1 i j * V.1 i j) μ :=
    (integrable_orthogonalHaar_entry n i j).mul_const (V.1 i j)
  have hrow (i : Fin n) :
      Integrable (fun U : OrthogonalMatrix n ↦ ∑ j, U.1 i j * V.1 i j) μ := by
    simpa only using integrable_finsetSum Finset.univ (fun j _ ↦ hterm i j)
  have hsum :
      Integrable (fun U : OrthogonalMatrix n ↦ ∑ i, ∑ j, U.1 i j * V.1 i j) μ :=
    integrable_orthogonalHaar_cross V
  have hcross :
      (∫ U : OrthogonalMatrix n, (∑ i, ∑ j, U.1 i j * V.1 i j) ∂μ) = 0 := by
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hrow i)]
    apply Finset.sum_eq_zero
    intro i _
    rw [integral_finsetSum Finset.univ (fun j _ ↦ hterm i j)]
    apply Finset.sum_eq_zero
    intro j _
    rw [integral_mul_const, integral_orthogonalHaar_entry_eq_zero, zero_mul]
  calc
    (∫ U : OrthogonalMatrix n, frobeniusSq (U.1 - V.1) ∂μ) =
        ∫ U : OrthogonalMatrix n,
          (2 * (n : ℝ) - 2 * ∑ i, ∑ j, U.1 i j * V.1 i j) ∂μ := by
            apply integral_congr_ae
            filter_upwards with U
            exact frobeniusSq_sub_orthogonal U V
    _ = 2 * (n : ℝ) := by
      rw [integral_sub (integrable_const _) (hsum.const_mul 2), integral_const,
        integral_const_mul, hcross, mul_zero, sub_zero]
      have hμ : μ Set.univ = 1 := by
        change (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n))
          Set.univ = 1
        exact measure_univ
      rw [Measure.real_def, hμ]
      norm_num

/-- The extended nonnegative second moment of Frobenius distance from a fixed point is `2n`. -/
theorem lintegral_edist_sq_orthogonalHaar {n : ℕ} (V : OrthogonalMatrix n) :
    (∫⁻ U : OrthogonalMatrix n, edist V U ^ 2
      ∂(haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n))) =
      ENNReal.ofReal (2 * (n : ℝ)) := by
  have hpoint (U : OrthogonalMatrix n) :
      edist V U ^ 2 = ENNReal.ofReal (frobeniusSq (U.1 - V.1)) := by
    rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
    congr 1
    rw [dist_comm, Subtype.dist_eq, dist_eq_norm, frobenius_norm_sq]
  simp_rw [hpoint]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_frobeniusSq_sub_orthogonalHaar V)
    (Filter.Eventually.of_forall fun U ↦ frobeniusSq_nonneg (U.1 - V.1))]
  rw [integral_frobeniusSq_sub_orthogonalHaar]

/-- Measurability of squared Frobenius distance, proved coordinatewise to avoid any
dependence on a product-Borel instance for the induced group metric. -/
theorem measurable_edist_sq_orthogonal (n : ℕ) :
    Measurable (fun z : OrthogonalMatrix n × OrthogonalMatrix n ↦ edist z.1 z.2 ^ 2) := by
  have hcoe : Continuous
      (fun U : OrthogonalMatrix n ↦ (U.1 : SquareMatrix n)) := continuous_subtype_val
  have hrow (i : Fin n) : Continuous
      (fun U : OrthogonalMatrix n ↦ U.1 i) := (continuous_apply i).comp hcoe
  have hentry (i j : Fin n) : Measurable (fun U : OrthogonalMatrix n ↦ U.1 i j) := by
    exact ((continuous_apply j).comp (hrow i)).measurable
  have hcoord (i j : Fin n) : Measurable
      (fun z : OrthogonalMatrix n × OrthogonalMatrix n ↦
        (z.1.1 i j - z.2.1 i j) ^ 2) :=
    ((hentry i j).comp measurable_fst |>.sub
      ((hentry i j).comp measurable_snd)).pow_const 2
  have hsum : Measurable
      (fun z : OrthogonalMatrix n × OrthogonalMatrix n ↦
        ∑ i, ∑ j, (z.1.1 i j - z.2.1 i j) ^ 2) := by
    apply Finset.measurable_fun_sum Finset.univ
    intro i _
    apply Finset.measurable_fun_sum Finset.univ
    intro j _
    exact hcoord i j
  have hfrob : Measurable
      (fun z : OrthogonalMatrix n × OrthogonalMatrix n ↦
        frobeniusSq (z.1.1 - z.2.1)) := by
    convert hsum using 1
    funext z
    rw [frobeniusSq_eq_sum]
    simp only [Matrix.sub_apply]
  have hofReal : Measurable
      (fun z : OrthogonalMatrix n × OrthogonalMatrix n ↦
        ENNReal.ofReal (frobeniusSq (z.1.1 - z.2.1))) :=
    ENNReal.measurable_ofReal.comp hfrob
  convert hofReal using 1
  funext z
  rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
  congr 1
  rw [Subtype.dist_eq, dist_eq_norm, frobenius_norm_sq]

/-- The independent coupling of an arbitrary law with Haar has exact second cost `2n`. -/
theorem pCost_product_orthogonalHaar_two {n : ℕ}
    (μ : ProbabilityMeasure (OrthogonalMatrix n)) :
    (Coupling.product μ (haarProbability (OrthogonalMatrix n))).pCost 2 =
      ENNReal.ofReal (2 * (n : ℝ)) := by
  rw [Coupling.pCost]
  change (∫⁻ z, edist z.1 z.2 ^ 2 ∂
      (μ : Measure (OrthogonalMatrix n)).prod
        (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n))) = _
  rw [lintegral_prod _ (measurable_edist_sq_orthogonal n).aemeasurable]
  simp_rw [lintegral_edist_sq_orthogonalHaar]
  have hμ : (μ : Measure (OrthogonalMatrix n)) Set.univ = 1 := measure_univ
  rw [lintegral_const, hμ, mul_one]

/-- The paper's universal independent-coupling upper bound in unnormalized Frobenius units. -/
theorem wasserstein_two_orthogonalHaar_le_independent {n : ℕ}
    (μ : ProbabilityMeasure (OrthogonalMatrix n)) :
    wasserstein 2 μ (haarProbability (OrthogonalMatrix n)) ≤
      (ENNReal.ofReal (2 * (n : ℝ))) ^ ((2 : ℝ)⁻¹) := by
  simpa [pCost_product_orthogonalHaar_two] using
    wasserstein_le_of_coupling 2 (by norm_num) <|
      Coupling.product μ (haarProbability (OrthogonalMatrix n))

end

end RotationMixing
