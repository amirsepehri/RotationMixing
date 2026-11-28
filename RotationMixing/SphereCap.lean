import Mathlib

/-!
# Gaussian and spherical-cap estimates

This file formalizes the analytic estimate used in the proof of the spherical-cap
lemma.  The final theorem is stated for a vector of independent standard Gaussians:
after normalization, its last coordinate exceeds `a` with probability at most
`(1 / 2) * (1 - a ^ 2) ^ (k / 2)`, where `k` is the number of the other coordinates.
This is the standard Gaussian realization of the uniform distribution on the sphere.

Mathlib currently has the canonical surface measure `Measure.toSphere`, but does not
yet provide the theorem identifying its normalization with the direction of a standard
Gaussian vector.  Consequently, the result below isolates the complete probabilistic
and analytic content of the cap bound without postulating that missing bridge.
-/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace RotationMixing

section ScalarGaussian

/-- The density of the standard real Gaussian, in a form convenient for calculation. -/
noncomputable def standardGaussianDensity (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)

@[simp]
theorem standardGaussianDensity_eq_gaussianPDFReal (x : ℝ) :
    standardGaussianDensity x = gaussianPDFReal 0 1 x := by
  simp [gaussianPDFReal, standardGaussianDensity]

theorem integrable_standardGaussianDensity : Integrable standardGaussianDensity := by
  rw [show standardGaussianDensity = gaussianPDFReal 0 1 from
    funext standardGaussianDensity_eq_gaussianPDFReal]
  exact integrable_gaussianPDFReal 0 1

/-- A standard Gaussian is nonnegative with probability exactly one half. -/
theorem integral_standardGaussianDensity_Ici_zero :
    ∫ x in Ici (0 : ℝ), standardGaussianDensity x = 1 / 2 := by
  rw [integral_Ici_eq_integral_Ioi]
  have hsym :
      ∫ x in Iic (0 : ℝ), standardGaussianDensity x =
        ∫ x in Ioi (0 : ℝ), standardGaussianDensity x := by
    calc
      ∫ x in Iic (0 : ℝ), standardGaussianDensity x =
          ∫ x in Iic (0 : ℝ), standardGaussianDensity (-x) := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro x hx
        simp [standardGaussianDensity]
      _ = ∫ x in Ioi (0 : ℝ), standardGaussianDensity x := by
        simpa only [neg_zero] using integral_comp_neg_Iic 0 standardGaussianDensity
  have hsum := intervalIntegral.integral_Iic_add_Ioi
    (b := (0 : ℝ)) integrable_standardGaussianDensity.integrableOn
      integrable_standardGaussianDensity.integrableOn
  have htotal : ∫ x : ℝ, standardGaussianDensity x = 1 := by
    rw [show standardGaussianDensity = gaussianPDFReal 0 1 from
      funext standardGaussianDensity_eq_gaussianPDFReal]
    exact integral_gaussianPDFReal_eq_one 0 (v := 1) one_ne_zero
  rw [hsym, htotal] at hsum
  linarith

theorem integral_standardGaussianDensity_Ici_shift (t : ℝ) :
    ∫ x in Ici t, standardGaussianDensity x =
      ∫ x in Ici 0, standardGaussianDensity (x + t) := by
  have h := (Homeomorph.addRight t).measurableEmbedding.setIntegral_map
    (μ := volume) standardGaussianDensity (Ici t)
  simpa [Homeomorph.addRight, map_add_right_eq_self] using h

theorem standardGaussianDensity_add_le (x t : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    standardGaussianDensity (x + t) ≤
      Real.exp (-t ^ 2 / 2) * standardGaussianDensity x := by
  have hsq : -(x + t) ^ 2 / 2 ≤ -x ^ 2 / 2 + (-t ^ 2 / 2) := by
    nlinarith [mul_nonneg hx ht]
  have hexp : Real.exp (-(x + t) ^ 2 / 2) ≤
      Real.exp (-x ^ 2 / 2) * Real.exp (-t ^ 2 / 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hsq
  dsimp [standardGaussianDensity]
  calc
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x + t) ^ 2 / 2) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp (-x ^ 2 / 2) * Real.exp (-t ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = Real.exp (-t ^ 2 / 2) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) := by ring

/-- The sharp elementary upper bound on a standard Gaussian upper tail. -/
theorem integral_standardGaussianDensity_Ici_le (t : ℝ) (ht : 0 ≤ t) :
    ∫ x in Ici t, standardGaussianDensity x ≤
      (1 / 2) * Real.exp (-t ^ 2 / 2) := by
  have hshift : Integrable (fun x ↦ standardGaussianDensity (x + t)) := by
    simpa only [sub_neg_eq_add] using
      integrable_standardGaussianDensity.comp_sub_right (-t)
  rw [integral_standardGaussianDensity_Ici_shift]
  calc
    ∫ x in Ici (0 : ℝ), standardGaussianDensity (x + t) ≤
        ∫ x in Ici (0 : ℝ),
          Real.exp (-t ^ 2 / 2) * standardGaussianDensity x := by
      apply setIntegral_mono_on hshift.integrableOn
        (integrable_standardGaussianDensity.const_mul _).integrableOn measurableSet_Ici
      intro x hx
      exact standardGaussianDensity_add_le x t hx ht
    _ = Real.exp (-t ^ 2 / 2) *
        (∫ x in Ici (0 : ℝ), standardGaussianDensity x) := by
      rw [integral_const_mul]
    _ = (1 / 2) * Real.exp (-t ^ 2 / 2) := by
      rw [integral_standardGaussianDensity_Ici_zero]
      ring

/-- Measure-valued form of the standard Gaussian upper-tail estimate. -/
theorem gaussianReal_Ici_le (t : ℝ) (ht : 0 ≤ t) :
    gaussianReal 0 1 (Ici t) ≤
      ENNReal.ofReal ((1 / 2) * Real.exp (-t ^ 2 / 2)) := by
  rw [gaussianReal_apply_eq_integral 0 (v := 1) one_ne_zero]
  apply ENNReal.ofReal_le_ofReal
  simpa only [standardGaussianDensity_eq_gaussianPDFReal] using
    integral_standardGaussianDensity_Ici_le t ht

end ScalarGaussian

section GaussianSquares

/-- The elementary one-dimensional Gaussian quadratic Laplace transform. -/
theorem integral_exp_neg_mul_sq_standardGaussian (c : ℝ) (hc : 0 ≤ c) :
    ∫ (x : ℝ), Real.exp (-c * x ^ 2 / 2) ∂gaussianReal 0 1 =
      (Real.sqrt (1 + c))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul (v := (1 : NNReal)) one_ne_zero]
  simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, sub_zero]
  have hb : 0 < (1 + c) / 2 := by positivity
  have heq :
      (fun x : ℝ ↦
        (Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-x ^ 2 / (2 * 1)) *
          Real.exp (-c * x ^ 2 / 2)) =
        fun x : ℝ ↦
          (Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-((1 + c) / 2) * x ^ 2) := by
    funext x
    simp only [mul_one]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq, integral_const_mul, integral_gaussian]
  have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  rw [show Real.pi / ((1 + c) / 2) =
      (2 * Real.pi) / (1 + c) by field_simp]
  rw [Real.sqrt_div (le_of_lt h2pi)]
  field_simp [Real.sqrt_ne_zero'.2 h2pi,
    Real.sqrt_ne_zero'.2 (by positivity : 0 < 1 + c)]

/-- The quadratic Laplace transform of the sum of squares of independent standard Gaussians. -/
theorem integral_exp_neg_mul_sum_sq_standardGaussian (k : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ∫ (x : Fin k → ℝ), Real.exp (-c * (∑ i, x i ^ 2) / 2)
        ∂Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1) =
      (Real.sqrt (1 + c))⁻¹ ^ k := by
  have hfun :
      (fun x : Fin k → ℝ ↦ Real.exp (-c * (∑ i, x i ^ 2) / 2)) =
        fun x ↦ ∏ i, Real.exp (-c * x i ^ 2 / 2) := by
    funext x
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, Finset.sum_div]
  rw [hfun]
  calc
    (∫ (x : Fin k → ℝ), ∏ i, Real.exp (-c * x i ^ 2 / 2)
        ∂Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)) =
        ∏ i : Fin k, ∫ x : ℝ, Real.exp (-c * x ^ 2 / 2)
          ∂gaussianReal 0 1 :=
      integral_fintype_prod_eq_prod
        (fun _ : Fin k ↦ fun x : ℝ ↦ Real.exp (-c * x ^ 2 / 2))
    _ = (Real.sqrt (1 + c))⁻¹ ^ k := by
      have hone : ∫ x : ℝ, Real.exp (-c * x ^ 2 / 2) ∂gaussianReal 0 1 =
          (Real.sqrt (1 + c))⁻¹ :=
        integral_exp_neg_mul_sq_standardGaussian c hc
      simp only [hone, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end GaussianSquares

section NormalizedGaussian

/-- The cap event for the last coordinate of a normalized `(k + 1)`-dimensional
standard Gaussian vector. -/
def gaussianDirectionCapEvent (k : ℕ) (a : ℝ) : Set ((Fin k → ℝ) × ℝ) :=
  {p | a ≤ p.2 / Real.sqrt (p.2 ^ 2 + ∑ i, p.1 i ^ 2)}

theorem measurableSet_gaussianDirectionCapEvent (k : ℕ) (a : ℝ) :
    MeasurableSet (gaussianDirectionCapEvent k a) := by
  unfold gaussianDirectionCapEvent
  measurability

/-- Algebraic reduction of a normalized-coordinate cap event to a Gaussian tail event. -/
theorem normalized_coordinate_ge_implies_gaussian_threshold
    {x S a : ℝ} (hS : 0 ≤ S) (ha0 : 0 < a) (ha1 : a < 1)
    (h : a ≤ x / Real.sqrt (x ^ 2 + S)) :
    a / Real.sqrt (1 - a ^ 2) * Real.sqrt S ≤ x := by
  have hcomp : 0 < 1 - a ^ 2 := by
    nlinarith [sq_nonneg (a - 1), sq_nonneg a]
  have hq : 0 < Real.sqrt (1 - a ^ 2) := Real.sqrt_pos.2 hcomp
  have hu : 0 ≤ Real.sqrt S := Real.sqrt_nonneg _
  have husq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS
  have hqsq : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 :=
    Real.sq_sqrt hcomp.le
  by_cases hzero : x ^ 2 + S = 0
  · have hxzero : x = 0 := by nlinarith [sq_nonneg x]
    have hSzero : S = 0 := by nlinarith [sq_nonneg x]
    subst x
    subst S
    norm_num at h
    exact (not_le_of_gt ha0 h).elim
  · have hsum : 0 < x ^ 2 + S :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg x) hS) (Ne.symm hzero)
    have hr : 0 < Real.sqrt (x ^ 2 + S) := Real.sqrt_pos.2 hsum
    have hrsq : Real.sqrt (x ^ 2 + S) ^ 2 = x ^ 2 + S :=
      Real.sq_sqrt hsum.le
    have har : a * Real.sqrt (x ^ 2 + S) ≤ x :=
      (le_div_iff₀ hr).mp h
    have hx : 0 < x := (mul_pos ha0 hr).trans_le har
    have harsq : (a * Real.sqrt (x ^ 2 + S)) ^ 2 ≤ x ^ 2 :=
      (sq_le_sq₀ (mul_nonneg ha0.le hr.le) hx.le).2 har
    have hscaled : a * Real.sqrt S ≤ Real.sqrt (1 - a ^ 2) * x := by
      apply (sq_le_sq₀ (mul_nonneg ha0.le hu) (mul_nonneg hq.le hx.le)).1
      nlinarith
    rw [show a / Real.sqrt (1 - a ^ 2) * Real.sqrt S =
        (a * Real.sqrt S) / Real.sqrt (1 - a ^ 2) by ring]
    exact (div_le_iff₀ hq).2 (by simpa [mul_comm] using hscaled)

/-- **Spherical-cap estimate in the normalized Gaussian model.**

The product measure in this statement is the law of `k + 1` independent standard
Gaussians, with the distinguished coordinate placed last.  Thus the event is that
the distinguished coordinate of the normalized vector is at least `a`.  Taking
`k = d - 1` gives exactly the numerical bound in the spherical-cap lemma.
-/
theorem gaussianDirectionCapEvent_measure_le (k : ℕ) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) :
    ((Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)).prod (gaussianReal 0 1))
        (gaussianDirectionCapEvent k a) ≤
      ENNReal.ofReal
        ((1 / 2) * (1 - a ^ 2) ^ (((k : ℝ)) / 2)) := by
  have hq : 0 < 1 - a ^ 2 := by
    nlinarith [sq_nonneg (a - 1), sq_nonneg a]
  have hsqrtq : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 :=
    Real.sq_sqrt hq.le
  have hc : 0 ≤ a / Real.sqrt (1 - a ^ 2) :=
    div_nonneg ha0.le (Real.sqrt_nonneg _)
  have hc_sq :
      (a / Real.sqrt (1 - a ^ 2)) ^ 2 = a ^ 2 / (1 - a ^ 2) := by
    field_simp [Real.sqrt_ne_zero'.2 hq]
    exact hsqrtq.symm
  have hparameter : 0 ≤ a ^ 2 / (1 - a ^ 2) :=
    div_nonneg (sq_nonneg a) hq.le
  have hbase :
      (Real.sqrt (1 + a ^ 2 / (1 - a ^ 2)))⁻¹ =
        Real.sqrt (1 - a ^ 2) := by
    have hne : 1 - a ^ 2 ≠ 0 := ne_of_gt hq
    have heq : 1 + a ^ 2 / (1 - a ^ 2) = (1 - a ^ 2)⁻¹ := by
      field_simp
      ring
    rw [heq, Real.sqrt_inv, inv_inv]
  have hpow : Real.sqrt (1 - a ^ 2) ^ k =
      (1 - a ^ 2) ^ (((k : ℝ)) / 2) := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_div_two_eq_sqrt (k : ℝ) hq.le).symm
  have hfun_integrable :
      Integrable
        (fun y : Fin k → ℝ ↦
          (1 / 2) * Real.exp (-(a ^ 2 / (1 - a ^ 2)) * (∑ i, y i ^ 2) / 2))
        (Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
      (1 / 2) (ae_of_all _ fun y ↦ ?_)
    have hsum : 0 ≤ ∑ i, y i ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp :
        Real.exp (-(a ^ 2 / (1 - a ^ 2)) * (∑ i, y i ^ 2) / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have := mul_nonneg hparameter hsum
        linarith)
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) (Real.exp_pos _))]
    have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hhalf
  have hfun_nonneg :
      0 ≤ᵐ[Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)]
        (fun y : Fin k → ℝ ↦
          (1 / 2) * Real.exp (-(a ^ 2 / (1 - a ^ 2)) * (∑ i, y i ^ 2) / 2)) :=
    ae_of_all _ fun _ ↦ mul_nonneg (by norm_num) (Real.exp_pos _).le
  rw [Measure.prod_apply (measurableSet_gaussianDirectionCapEvent k a)]
  calc
    (∫⁻ y : Fin k → ℝ,
        gaussianReal 0 1 (Prod.mk y ⁻¹' gaussianDirectionCapEvent k a)
        ∂Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)) ≤
        ∫⁻ y : Fin k → ℝ,
          ENNReal.ofReal
            ((1 / 2) *
              Real.exp (-(a ^ 2 / (1 - a ^ 2)) * (∑ i, y i ^ 2) / 2))
          ∂Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1) := by
      apply lintegral_mono
      intro y
      have hsum : 0 ≤ ∑ i, y i ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsubset :
          Prod.mk y ⁻¹' gaussianDirectionCapEvent k a ⊆
            Ici (a / Real.sqrt (1 - a ^ 2) * Real.sqrt (∑ i, y i ^ 2)) := by
        intro x hx
        change a ≤ x / Real.sqrt (x ^ 2 + ∑ i, y i ^ 2) at hx
        exact normalized_coordinate_ge_implies_gaussian_threshold hsum ha0 ha1 hx
      calc
        gaussianReal 0 1 (Prod.mk y ⁻¹' gaussianDirectionCapEvent k a) ≤
            gaussianReal 0 1
              (Ici (a / Real.sqrt (1 - a ^ 2) * Real.sqrt (∑ i, y i ^ 2))) :=
          measure_mono hsubset
        _ ≤ ENNReal.ofReal
              ((1 / 2) * Real.exp
                (-(a / Real.sqrt (1 - a ^ 2) * Real.sqrt (∑ i, y i ^ 2)) ^ 2 / 2)) :=
          gaussianReal_Ici_le _ (mul_nonneg hc (Real.sqrt_nonneg _))
        _ = ENNReal.ofReal
              ((1 / 2) *
                Real.exp (-(a ^ 2 / (1 - a ^ 2)) * (∑ i, y i ^ 2) / 2)) := by
          congr 3
          rw [mul_pow, Real.sq_sqrt hsum, hc_sq]
          ring
    _ = ENNReal.ofReal
          (∫ y : Fin k → ℝ,
            (1 / 2) *
              Real.exp (-(a ^ 2 / (1 - a ^ 2)) * (∑ i, y i ^ 2) / 2)
            ∂Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)) :=
      (ofReal_integral_eq_lintegral_ofReal hfun_integrable hfun_nonneg).symm
    _ = ENNReal.ofReal
          ((1 / 2) * (1 - a ^ 2) ^ (((k : ℝ)) / 2)) := by
      congr 1
      calc
        (∫ y : Fin k → ℝ,
            (1 / 2) *
              Real.exp (-(a ^ 2 / (1 - a ^ 2)) * (∑ i, y i ^ 2) / 2)
            ∂Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)) =
            (1 / 2) *
              ∫ y : Fin k → ℝ,
                Real.exp (-(a ^ 2 / (1 - a ^ 2)) * (∑ i, y i ^ 2) / 2)
                ∂Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1) := by
          rw [integral_const_mul]
        _ = (1 / 2) * (Real.sqrt (1 + a ^ 2 / (1 - a ^ 2)))⁻¹ ^ k := by
          rw [integral_exp_neg_mul_sum_sq_standardGaussian k _ hparameter]
        _ = (1 / 2) * Real.sqrt (1 - a ^ 2) ^ k := by rw [hbase]
        _ = (1 / 2) * (1 - a ^ 2) ^ (((k : ℝ)) / 2) := by rw [hpow]

end NormalizedGaussian

end RotationMixing
