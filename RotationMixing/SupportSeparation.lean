import RotationMixing.Transport

/-!
# Separation from a supported law

This file formalizes the coupling argument in Lemma 6.1 of the manuscript.  It is
stated first for an arbitrary measurable cost and measurable witness sets; this
form is useful both for the normalized Frobenius cost and for its unnormalized
rescaling.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace RotationMixing

universe u v

namespace Coupling

variable {alpha : Type u} {beta : Type v}
  [MeasurableSpace alpha] [MeasurableSpace beta]
  {mu : ProbabilityMeasure alpha} {nu : ProbabilityMeasure beta}

/-- Integrating a nonnegative cost over an event on which it is bounded below. -/
theorem event_mass_mul_le_cost (pi : Coupling mu nu)
    (c : alpha × beta → ℝ≥0∞) {E : Set (alpha × beta)}
    (hE : MeasurableSet E) {a q : ℝ≥0∞}
    (hq : q ≤ (pi.joint : Measure (alpha × beta)) E)
    (hc : ∀ z ∈ E, a ≤ c z) :
    a * q ≤ pi.cost c := by
  calc
    a * q ≤ a * (pi.joint : Measure (alpha × beta)) E :=
      mul_le_mul_right hq a
    _ = ∫⁻ z, E.indicator (fun _ ↦ a) z ∂(pi.joint : Measure (alpha × beta)) := by
      rw [lintegral_indicator_const hE]
    _ ≤ ∫⁻ z, c z ∂(pi.joint : Measure (alpha × beta)) := by
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ E
      · simpa [hz] using hc z hz
      · simp [hz]
    _ = pi.cost c := rfl

/-- If the first marginal is carried by `S`, intersecting a second-coordinate
event with `S` does not change its mass under any coupling. -/
theorem measure_prod_event_of_first_full (pi : Coupling mu nu)
    {S : Set alpha} {T : Set beta} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hmu : (mu : Measure alpha) S = 1) :
    (pi.joint : Measure (alpha × beta)) (S ×ˢ T) = (nu : Measure beta) T := by
  have hmu_univ : (mu : Measure alpha) Set.univ = 1 := measure_univ
  have hmu_ae : ∀ᵐ x ∂(mu : Measure alpha), x ∈ S :=
    (ae_mem_iff_measure_eq hS.nullMeasurableSet).2 (hmu.trans hmu_univ.symm)
  have hfst_ae : ∀ᵐ z ∂(pi.joint : Measure (alpha × beta)), z.1 ∈ S := by
    have hmapped : ∀ᵐ x ∂((pi.joint : Measure (alpha × beta)).map Prod.fst), x ∈ S := by
      have hmap : (pi.joint : Measure (alpha × beta)).map Prod.fst =
          (mu : Measure alpha) := by
        simpa only [ProbabilityMeasure.toMeasure_map] using
          congrArg ProbabilityMeasure.toMeasure pi.map_fst
      simpa [hmap] using hmu_ae
    exact (ae_map_iff measurable_fst.aemeasurable hS).1 hmapped
  calc
    (pi.joint : Measure (alpha × beta)) (S ×ˢ T) =
        (pi.joint : Measure (alpha × beta))
          ((Prod.fst ⁻¹' S) ∩ (Prod.snd ⁻¹' T)) := by
            rfl
    _ = (pi.joint : Measure (alpha × beta)) (Prod.snd ⁻¹' T) :=
      Measure.measure_inter_eq_of_ae hfst_ae
    _ = ((pi.joint : Measure (alpha × beta)).map Prod.snd) T := by
      rw [Measure.map_apply measurable_snd hT]
    _ = (nu : Measure beta) T := by
      have hmap : (pi.joint : Measure (alpha × beta)).map Prod.snd =
          (nu : Measure beta) := by
        simpa only [ProbabilityMeasure.toMeasure_map] using
          congrArg ProbabilityMeasure.toMeasure pi.map_snd
      rw [hmap]

end Coupling

section Separation

variable {alpha : Type u} {beta : Type v}
  [MeasurableSpace alpha] [MeasurableSpace beta]
  {mu : ProbabilityMeasure alpha} {nu : ProbabilityMeasure beta}

/-- Abstract support--neighborhood separation.  `mu` is carried by `S`; the
second law puts mass at least `q` on `T`; and every pair in `S × T` pays at
least `a`.  Therefore every coupling, and hence the optimal cost, pays at least
`a * q`. -/
theorem supportSeparationCost (c : alpha × beta → ℝ≥0∞)
    {S : Set alpha} {T : Set beta} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hmu : (mu : Measure alpha) S = 1) {a q : ℝ≥0∞}
    (hnu : q ≤ (nu : Measure beta) T)
    (hcost : ∀ x ∈ S, ∀ y ∈ T, a ≤ c (x, y)) :
    a * q ≤ optimalCostOf c mu nu := by
  apply le_optimalCostOf c
  intro pi
  apply pi.event_mass_mul_le_cost c (hS.prod hT)
  · rw [pi.measure_prod_event_of_first_full hS hT hmu]
    exact hnu
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact hcost x hx y hy

end Separation

section FiniteNet

variable {alpha : Type u} [PseudoMetricSpace alpha] [MeasurableSpace alpha]
  [BorelSpace alpha]
  {source target : ProbabilityMeasure alpha}

/-- The union of the radius-`R` balls about a finite family of net points. -/
def finiteBallUnion {iota : Type*} (I : Finset iota) (z : iota → alpha) (R : ℝ) :
    Set alpha :=
  ⋃ i ∈ I, Metric.ball (z i) R

theorem measurableSet_finiteBallUnion {iota : Type*} (I : Finset iota)
    (z : iota → alpha) (R : ℝ) :
    MeasurableSet (finiteBallUnion I z R) := by
  exact (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).measurableSet

omit [BorelSpace alpha] in
/-- A union bound for the balls about a finite net. -/
theorem measure_finiteBallUnion_le {iota : Type*} (I : Finset iota)
    (z : iota → alpha) (R : ℝ) {B : ℝ≥0∞}
    (hball : ∀ i ∈ I, (target : Measure alpha) (Metric.ball (z i) R) ≤ B) :
    (target : Measure alpha) (finiteBallUnion I z R) ≤ (I.card : ℝ≥0∞) * B := by
  calc
    (target : Measure alpha) (finiteBallUnion I z R) ≤
        ∑ i ∈ I, (target : Measure alpha) (Metric.ball (z i) R) := by
      exact measure_biUnion_finset_le I (fun i ↦ Metric.ball (z i) R)
    _ ≤ ∑ i ∈ I, B := by
      exact Finset.sum_le_sum fun i hi ↦ hball i hi
    _ = (I.card : ℝ≥0∞) * B := by simp

/-- The finite-net form of support--neighborhood separation (TeX Lemma
`lem:separation`), before taking a `p`-th root.  This is exactly the lower bound
on the optimal `p`-th transport moment.

The use of open balls makes the boundary inequality weak, which is all the
transport estimate needs. -/
theorem finiteNetSeparationCost {iota : Type*} (I : Finset iota)
    (z : iota → alpha) {S : Set alpha} (hS : MeasurableSet S)
    (hsource : (source : Measure alpha) S = 1)
    {delta R : ℝ} (_hdelta : 0 ≤ delta) (_hR : delta < R)
    (hnet : ∀ x ∈ S, ∃ i ∈ I, dist x (z i) ≤ delta)
    {B : ℝ≥0∞}
    (hball : ∀ i ∈ I, (target : Measure alpha) (Metric.ball (z i) R) ≤ B)
    (p : ℕ) :
    ENNReal.ofReal (R - delta) ^ p *
        (1 - min 1 ((I.card : ℝ≥0∞) * B)) ≤
      optimalCost p source target := by
  let U : Set alpha := finiteBallUnion I z R
  have hU : MeasurableSet U := measurableSet_finiteBallUnion I z R
  have hU_card : (target : Measure alpha) U ≤ (I.card : ℝ≥0∞) * B :=
    measure_finiteBallUnion_le I z R hball
  have hU_one : (target : Measure alpha) U ≤ 1 := by
    simpa using (measure_mono (subset_univ U) :
      (target : Measure alpha) U ≤ (target : Measure alpha) Set.univ)
  have hU_min : (target : Measure alpha) U ≤
      min 1 ((I.card : ℝ≥0∞) * B) := le_min hU_one hU_card
  have hfar_mass : 1 - min 1 ((I.card : ℝ≥0∞) * B) ≤
      (target : Measure alpha) Uᶜ := by
    rw [measure_compl hU (by finiteness), measure_univ]
    exact tsub_le_tsub_left hU_min 1
  change _ ≤ optimalCostOf (fun w : alpha × alpha ↦ edist w.1 w.2 ^ p)
      source target
  apply supportSeparationCost (fun w : alpha × alpha ↦ edist w.1 w.2 ^ p)
      hS hU.compl hsource hfar_mass
  intro x hx y hy
  obtain ⟨i, hi, hxi⟩ := hnet x hx
  have hy_not_ball : y ∉ Metric.ball (z i) R := by
    intro hyi
    exact hy (by
      simp only [U, finiteBallUnion, mem_iUnion]
      exact ⟨i, ⟨hi, hyi⟩⟩)
  have hRzy : R ≤ dist (z i) y := by
    simpa only [Metric.mem_ball, not_lt, dist_comm] using hy_not_ball
  have hdist : R - delta ≤ dist x y := by
    have htri := dist_triangle (z i) x y
    rw [dist_comm (z i) x] at htri
    linarith
  rw [edist_dist]
  exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hdist) p

/-- The rooted form of `finiteNetSeparationCost`, matching the displayed
Wasserstein lower bound in TeX Lemma `lem:separation`. -/
theorem finiteNetSeparationWasserstein {iota : Type*} (I : Finset iota)
    (z : iota → alpha) {S : Set alpha} (hS : MeasurableSet S)
    (hsource : (source : Measure alpha) S = 1)
    {delta R : ℝ} (hdelta : 0 ≤ delta) (hR : delta < R)
    (hnet : ∀ x ∈ S, ∃ i ∈ I, dist x (z i) ≤ delta)
    {B : ℝ≥0∞}
    (hball : ∀ i ∈ I, (target : Measure alpha) (Metric.ball (z i) R) ≤ B)
    {p : ℕ} (hp : 0 < p) :
    ENNReal.ofReal (R - delta) *
        (1 - min 1 ((I.card : ℝ≥0∞) * B)) ^ ((p : ℝ)⁻¹) ≤
      wasserstein p source target := by
  let q : ℝ≥0∞ := 1 - min 1 ((I.card : ℝ≥0∞) * B)
  have hmoment : ENNReal.ofReal (R - delta) ^ p * q ≤
      optimalCost p source target :=
    finiteNetSeparationCost I z hS hsource hdelta hR hnet hball p
  have hroot := ENNReal.rpow_le_rpow hmoment
    (show 0 ≤ ((p : ℝ)⁻¹) by positivity)
  rw [wasserstein]
  calc
    ENNReal.ofReal (R - delta) * q ^ ((p : ℝ)⁻¹) =
        (ENNReal.ofReal (R - delta) ^ p * q) ^ ((p : ℝ)⁻¹) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul, mul_inv_cancel₀ (by positivity : (p : ℝ) ≠ 0),
        ENNReal.rpow_one]
    _ ≤ (optimalCost p source target) ^ ((p : ℝ)⁻¹) := hroot

end FiniteNet

end RotationMixing
