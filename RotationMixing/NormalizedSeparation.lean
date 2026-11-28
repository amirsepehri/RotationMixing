import RotationMixing.HaarSmallBall
import RotationMixing.PaperMetrics
import RotationMixing.SupportSeparation

/-!
# Finite-net separation in normalized Frobenius distance

This is Lemma 6.1 specialized to the paper's normalized matrix distance.  The underlying
mathlib metric on `OrthogonalMatrix n` is unnormalized Frobenius distance, so the conclusion
keeps the exact `sqrt n` conversion visible and then supplies the normalized-Wasserstein form.
-/

open MeasureTheory Set
open scoped ENNReal Matrix.Norms.Frobenius

namespace RotationMixing

noncomputable section

/-- Union of closed normalized Frobenius balls around a finite family of centers. -/
def normalizedFiniteBallUnion {n : ℕ} (Z : Finset (OrthogonalMatrix n)) (R : ℝ) :
    Set (OrthogonalMatrix n) :=
  ⋃ z ∈ Z, normalizedBallEvent z R

theorem measurableSet_normalizedFiniteBallUnion {n : ℕ}
    (Z : Finset (OrthogonalMatrix n)) (R : ℝ) :
    MeasurableSet (normalizedFiniteBallUnion Z R) := by
  exact Finset.measurableSet_biUnion Z fun z _ ↦ measurableSet_normalizedBallEvent z R

theorem measure_normalizedFiniteBallUnion_le {n : ℕ}
    {target : ProbabilityMeasure (OrthogonalMatrix n)}
    (Z : Finset (OrthogonalMatrix n)) (R : ℝ) {B : ℝ≥0∞}
    (hball : ∀ z ∈ Z,
      (target : Measure (OrthogonalMatrix n)) (normalizedBallEvent z R) ≤ B) :
    (target : Measure (OrthogonalMatrix n)) (normalizedFiniteBallUnion Z R) ≤
      (Z.card : ℝ≥0∞) * B := by
  calc
    (target : Measure (OrthogonalMatrix n)) (normalizedFiniteBallUnion Z R) ≤
        ∑ z ∈ Z,
          (target : Measure (OrthogonalMatrix n)) (normalizedBallEvent z R) :=
      measure_biUnion_finset_le Z (fun z ↦ normalizedBallEvent z R)
    _ ≤ ∑ _z ∈ Z, B := Finset.sum_le_sum fun z hz ↦ hball z hz
    _ = (Z.card : ℝ≥0∞) * B := by simp

/-- Rooted support-separation bound in normalized coordinates.  The Wasserstein distance on the
right uses mathlib's unnormalized Frobenius metric, hence the factor `sqrt n` on the left. -/
theorem normalizedFiniteNetSeparationWasserstein {n : ℕ} (hn : 0 < n)
    {source target : ProbabilityMeasure (OrthogonalMatrix n)}
    (Z : Finset (OrthogonalMatrix n)) {S : Set (OrthogonalMatrix n)}
    (hS : MeasurableSet S) (hsource : (source : Measure (OrthogonalMatrix n)) S = 1)
    {delta R : ℝ} (_hdelta : 0 ≤ delta) (_hR : delta < R)
    (hnet : ∀ x ∈ S, ∃ z ∈ Z, normalizedDistance x z ≤ delta)
    {B : ℝ≥0∞}
    (hball : ∀ z ∈ Z,
      (target : Measure (OrthogonalMatrix n)) (normalizedBallEvent z R) ≤ B)
    {p : ℕ} (hp : 0 < p) :
    ENNReal.ofReal ((R - delta) * Real.sqrt n) *
        (1 - min 1 ((Z.card : ℝ≥0∞) * B)) ^ ((p : ℝ)⁻¹) ≤
      wasserstein p source target := by
  let U := normalizedFiniteBallUnion Z R
  have hU : MeasurableSet U := measurableSet_normalizedFiniteBallUnion Z R
  have hUcard : (target : Measure (OrthogonalMatrix n)) U ≤ (Z.card : ℝ≥0∞) * B :=
    measure_normalizedFiniteBallUnion_le Z R hball
  have hUone : (target : Measure (OrthogonalMatrix n)) U ≤ 1 := by
    simpa using (measure_mono (subset_univ U) :
      (target : Measure (OrthogonalMatrix n)) U ≤
        (target : Measure (OrthogonalMatrix n)) Set.univ)
  have hUmin : (target : Measure (OrthogonalMatrix n)) U ≤
      min 1 ((Z.card : ℝ≥0∞) * B) := le_min hUone hUcard
  have hfar : 1 - min 1 ((Z.card : ℝ≥0∞) * B) ≤
      (target : Measure (OrthogonalMatrix n)) Uᶜ := by
    rw [measure_compl hU (by finiteness), measure_univ]
    exact tsub_le_tsub_left hUmin 1
  let q : ℝ≥0∞ := 1 - min 1 ((Z.card : ℝ≥0∞) * B)
  have hmoment : ENNReal.ofReal ((R - delta) * Real.sqrt n) ^ p * q ≤
      optimalCost p source target := by
    change _ ≤ optimalCostOf (fun w : OrthogonalMatrix n × OrthogonalMatrix n ↦
      edist w.1 w.2 ^ p) source target
    apply supportSeparationCost
      (fun w : OrthogonalMatrix n × OrthogonalMatrix n ↦ edist w.1 w.2 ^ p)
      hS hU.compl hsource hfar
    intro x hx y hy
    obtain ⟨z, hzZ, hxz⟩ := hnet x hx
    have hyz : R < normalizedDistance y z := by
      by_contra hnot
      have hyball : y ∈ normalizedBallEvent z R := le_of_not_gt hnot
      exact hy (by
        apply Set.mem_iUnion_of_mem z
        apply Set.mem_iUnion_of_mem hzZ
        exact hyball)
    have hnorm : R - delta ≤ normalizedDistance x y := by
      have htri := normalizedDistance_triangle y x z
      rw [normalizedDistance_comm y x] at htri
      linarith
    have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hmetric : normalizedDistance x y = dist x y / Real.sqrt n := by
      simp only [normalizedDistance, frobeniusDistance, Subtype.dist_eq, dist_eq_norm]
    rw [hmetric] at hnorm
    have hdist : (R - delta) * Real.sqrt n ≤ dist x y :=
      (le_div_iff₀ hsqrt).mp hnorm
    rw [edist_dist]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hdist) p
  have hroot := ENNReal.rpow_le_rpow hmoment
    (show 0 ≤ ((p : ℝ)⁻¹) by positivity)
  rw [wasserstein]
  calc
    ENNReal.ofReal ((R - delta) * Real.sqrt n) * q ^ ((p : ℝ)⁻¹) =
        (ENNReal.ofReal ((R - delta) * Real.sqrt n) ^ p * q) ^
          ((p : ℝ)⁻¹) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul, mul_inv_cancel₀ (by positivity : (p : ℝ) ≠ 0),
        ENNReal.rpow_one]
    _ ≤ (optimalCost p source target) ^ ((p : ℝ)⁻¹) := hroot

/-- The preceding theorem expressed in the normalized Wasserstein notation. -/
theorem normalizedFiniteNetSeparation {n : ℕ} (hn : 0 < n)
    {source target : ProbabilityMeasure (OrthogonalMatrix n)}
    (Z : Finset (OrthogonalMatrix n)) {S : Set (OrthogonalMatrix n)}
    (hS : MeasurableSet S) (hsource : (source : Measure (OrthogonalMatrix n)) S = 1)
    {delta R : ℝ} (hdelta : 0 ≤ delta) (hR : delta < R)
    (hnet : ∀ x ∈ S, ∃ z ∈ Z, normalizedDistance x z ≤ delta)
    {B : ℝ≥0∞}
    (hball : ∀ z ∈ Z,
      (target : Measure (OrthogonalMatrix n)) (normalizedBallEvent z R) ≤ B)
    {p : ℕ} (hp : 0 < p) :
    (ENNReal.ofReal ((R - delta) * Real.sqrt n) *
        (1 - min 1 ((Z.card : ℝ≥0∞) * B)) ^ ((p : ℝ)⁻¹)) /
        ENNReal.ofReal (Real.sqrt n) ≤
      normalizedWasserstein p n source target := by
  exact ENNReal.div_le_div_right
    (normalizedFiniteNetSeparationWasserstein hn Z hS hsource hdelta hR hnet hball hp) _

end

end RotationMixing
