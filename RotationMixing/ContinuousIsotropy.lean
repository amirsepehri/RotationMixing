import RotationMixing.Sampler
import RotationMixing.PermutationIsotropy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi

open MeasureTheory Matrix
open scoped BigOperators

namespace RotationMixing

noncomputable section

theorem uniformAngle_integral_sin_sq :
    ∫ theta : Real.Angle, (Real.Angle.sin theta) ^ 2
        ∂(uniformAngle : Measure Real.Angle) = 1 / 2 := by
  change ∫ theta : AddCircle (2 * Real.pi), (Real.Angle.sin theta) ^ 2
      ∂AddCircle.haarAddCircle = 1 / 2
  rw [AddCircle.integral_haarAddCircle]
  rw [← AddCircle.intervalIntegral_preimage (T := 2 * Real.pi) 0]
  have hsin (a : ℝ) : Real.Angle.sin (↑a : AddCircle (2 * Real.pi)) = Real.sin a := by
    exact Real.Angle.sin_coe a
  simp_rw [hsin]
  simp only [zero_add, smul_eq_mul]
  change (2 * Real.pi)⁻¹ *
      (∫ a : ℝ in 0..2 * Real.pi, Real.sin a ^ 2) = 1 / 2
  rw [integral_sin_sq]
  simp [Real.sin_two_pi, Real.cos_two_pi]
  field_simp

theorem uniformAngle_integral_cos_sq :
    ∫ theta : Real.Angle, (Real.Angle.cos theta) ^ 2
        ∂(uniformAngle : Measure Real.Angle) = 1 / 2 := by
  change ∫ theta : AddCircle (2 * Real.pi), (Real.Angle.cos theta) ^ 2
      ∂AddCircle.haarAddCircle = 1 / 2
  rw [AddCircle.integral_haarAddCircle]
  rw [← AddCircle.intervalIntegral_preimage (T := 2 * Real.pi) 0]
  have hcos (a : ℝ) : Real.Angle.cos (↑a : AddCircle (2 * Real.pi)) = Real.cos a := by
    exact Real.Angle.cos_coe a
  simp_rw [hcos]
  simp only [zero_add, smul_eq_mul]
  change (2 * Real.pi)⁻¹ *
      (∫ a : ℝ in 0..2 * Real.pi, Real.cos a ^ 2) = 1 / 2
  rw [integral_cos_sq]
  simp [Real.sin_two_pi, Real.cos_two_pi]
  field_simp

theorem uniformAngle_integral_sin_cos :
    ∫ theta : Real.Angle, Real.Angle.sin theta * Real.Angle.cos theta
        ∂(uniformAngle : Measure Real.Angle) = 0 := by
  change ∫ theta : AddCircle (2 * Real.pi),
      Real.Angle.sin theta * Real.Angle.cos theta
      ∂AddCircle.haarAddCircle = 0
  rw [AddCircle.integral_haarAddCircle]
  rw [← AddCircle.intervalIntegral_preimage (T := 2 * Real.pi) 0]
  have hsin (a : ℝ) : Real.Angle.sin (↑a : AddCircle (2 * Real.pi)) = Real.sin a := by
    exact Real.Angle.sin_coe a
  have hcos (a : ℝ) : Real.Angle.cos (↑a : AddCircle (2 * Real.pi)) = Real.cos a := by
    exact Real.Angle.cos_coe a
  simp_rw [hsin, hcos]
  simp only [zero_add, smul_eq_mul]
  change (2 * Real.pi)⁻¹ *
      (∫ a : ℝ in 0..2 * Real.pi, Real.sin a * Real.cos a) = 0
  rw [integral_sin_mul_cos₁]
  simp [Real.sin_two_pi]

/-- The manuscript prefix vector, using exactly the first `k` adjacent angles,
in a fixed ambient space of order `n+1`. -/
def manuscriptPrefixVector (n : ℕ) :
    (k : ℕ) → k ≤ n → (Fin k → Real.Angle) → Fin (n + 1) → ℝ
  | 0, _, _ => stdBasis 0
  | k + 1, hk, theta =>
      let z := finSnocEquiv Real.Angle k theta
      let p : Fin (n + 1) := ⟨k + 1, by omega⟩
      (-Real.Angle.sin z.2) •
          manuscriptPrefixVector n k (by omega) z.1 +
        Real.Angle.cos z.2 • stdBasis p

@[simp] theorem manuscriptPrefixVector_zero (n : ℕ) (h : 0 ≤ n)
    (theta : Fin 0 → Real.Angle) :
    manuscriptPrefixVector n 0 h theta = stdBasis 0 := rfl

@[simp] theorem manuscriptPrefixVector_succ (n k : ℕ) (hk : k + 1 ≤ n)
    (theta : Fin (k + 1) → Real.Angle) :
    manuscriptPrefixVector n (k + 1) hk theta =
      let z := finSnocEquiv Real.Angle k theta
      let p : Fin (n + 1) := ⟨k + 1, by omega⟩
      (-Real.Angle.sin z.2) •
          manuscriptPrefixVector n k (by omega) z.1 +
        Real.Angle.cos z.2 • stdBasis p := rfl

theorem continuous_finSnocEquiv_angle (k : ℕ) :
    Continuous (finSnocEquiv Real.Angle k) := by
  have hfun : (finSnocEquiv Real.Angle k :
      (Fin (k + 1) → Real.Angle) → (Fin k → Real.Angle) × Real.Angle) =
      fun theta => (fun i => theta i.castSucc, theta (Fin.last k)) := by
    funext theta
    apply Prod.ext
    · funext i
      simp [finSnocEquiv, MeasurableEquiv.prodComm,
        MeasurableEquiv.piFinSuccAbove, Fin.init]
    · rfl
  rw [hfun]
  fun_prop

theorem continuous_manuscriptPrefixVector (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n), Continuous (manuscriptPrefixVector n k hk) := by
  intro k
  induction k with
  | zero =>
      intro hk
      exact continuous_const
  | succ k ih =>
      intro hk
      rw [show manuscriptPrefixVector n (k + 1) hk = fun theta =>
          let z := finSnocEquiv Real.Angle k theta
          let p : Fin (n + 1) := ⟨k + 1, by omega⟩
          (-Real.Angle.sin z.2) • manuscriptPrefixVector n k (by omega) z.1 +
            Real.Angle.cos z.2 • stdBasis p by rfl]
      have hsplit : Continuous (finSnocEquiv Real.Angle k) :=
        continuous_finSnocEquiv_angle k
      exact (((Real.Angle.continuous_sin.comp
          (continuous_snd.comp hsplit)).neg.smul
            (ih (by omega) |>.comp (continuous_fst.comp hsplit))).add
        ((Real.Angle.continuous_cos.comp
          (continuous_snd.comp hsplit)).smul continuous_const))

def anglePrefixCovariance (n k : ℕ) (hk : k ≤ n) (a b : Fin (n + 1)) : ℝ :=
  ∫ theta : Fin k → Real.Angle,
    manuscriptPrefixVector n k hk theta a * manuscriptPrefixVector n k hk theta b
      ∂(Measure.pi fun _ : Fin k ↦ (uniformAngle : Measure Real.Angle))

theorem anglePrefixCovariance_zero (n : ℕ) (h : 0 ≤ n) (a b : Fin (n + 1)) :
    anglePrefixCovariance n 0 h a b = stdBasis 0 a * stdBasis 0 b := by
  simp [anglePrefixCovariance, manuscriptPrefixVector]

theorem integral_uniformAngle_update_product (x y ea eb : ℝ) :
    ∫ theta : Real.Angle,
      (-Real.Angle.sin theta * x + Real.Angle.cos theta * ea) *
        (-Real.Angle.sin theta * y + Real.Angle.cos theta * eb)
      ∂(uniformAngle : Measure Real.Angle) =
      (1 / 2) * (x * y) - 0 * (x * eb + y * ea) +
        (1 / 2) * (ea * eb) := by
  have hs2 : Integrable (fun theta : Real.Angle =>
      Real.Angle.sin theta ^ 2) (uniformAngle : Measure Real.Angle) := by
    exact integrableOn_univ.mp
      (ContinuousOn.integrableOn_compact
        (μ := (uniformAngle : Measure Real.Angle))
        (f := fun theta : Real.Angle => Real.Angle.sin theta ^ 2) isCompact_univ
        (Real.Angle.continuous_sin.pow 2).continuousOn)
  have hc2 : Integrable (fun theta : Real.Angle =>
      Real.Angle.cos theta ^ 2) (uniformAngle : Measure Real.Angle) := by
    exact integrableOn_univ.mp
      (ContinuousOn.integrableOn_compact
        (μ := (uniformAngle : Measure Real.Angle))
        (f := fun theta : Real.Angle => Real.Angle.cos theta ^ 2) isCompact_univ
        (Real.Angle.continuous_cos.pow 2).continuousOn)
  have hsc : Integrable (fun theta : Real.Angle =>
      Real.Angle.sin theta * Real.Angle.cos theta)
      (uniformAngle : Measure Real.Angle) := by
    exact integrableOn_univ.mp
      (ContinuousOn.integrableOn_compact
        (μ := (uniformAngle : Measure Real.Angle))
        (f := fun theta : Real.Angle =>
          Real.Angle.sin theta * Real.Angle.cos theta) isCompact_univ
        (Real.Angle.continuous_sin.mul Real.Angle.continuous_cos).continuousOn)
  have hpoint (theta : Real.Angle) :
      (-Real.Angle.sin theta * x + Real.Angle.cos theta * ea) *
          (-Real.Angle.sin theta * y + Real.Angle.cos theta * eb) =
        (Real.Angle.sin theta ^ 2) * (x * y) -
          (Real.Angle.sin theta * Real.Angle.cos theta) * (x * eb + y * ea) +
          (Real.Angle.cos theta ^ 2) * (ea * eb) := by ring
  simp_rw [hpoint]
  calc
    (∫ theta : Real.Angle,
        Real.Angle.sin theta ^ 2 * (x * y) -
          (Real.Angle.sin theta * Real.Angle.cos theta) * (x * eb + y * ea) +
          Real.Angle.cos theta ^ 2 * (ea * eb)
        ∂(uniformAngle : Measure Real.Angle)) =
      (∫ theta : Real.Angle,
        Real.Angle.sin theta ^ 2 * (x * y) -
          (Real.Angle.sin theta * Real.Angle.cos theta) * (x * eb + y * ea)
        ∂(uniformAngle : Measure Real.Angle)) +
        ∫ theta : Real.Angle, Real.Angle.cos theta ^ 2 * (ea * eb)
        ∂(uniformAngle : Measure Real.Angle) := by
          convert integral_add
            ((hs2.mul_const (x * y)).sub (hsc.mul_const (x * eb + y * ea)))
            (hc2.mul_const (ea * eb)) using 1 <;> rfl
    _ = ((∫ theta : Real.Angle, Real.Angle.sin theta ^ 2 * (x * y)
          ∂(uniformAngle : Measure Real.Angle)) -
        ∫ theta : Real.Angle,
          (Real.Angle.sin theta * Real.Angle.cos theta) * (x * eb + y * ea)
          ∂(uniformAngle : Measure Real.Angle)) +
        ∫ theta : Real.Angle, Real.Angle.cos theta ^ 2 * (ea * eb)
          ∂(uniformAngle : Measure Real.Angle) := by
            rw [integral_sub (hs2.mul_const (x * y))
              (hsc.mul_const (x * eb + y * ea))]
    _ = _ := by
      rw [integral_mul_const, integral_mul_const, integral_mul_const,
        uniformAngle_integral_sin_sq, uniformAngle_integral_sin_cos, uniformAngle_integral_cos_sq]

theorem anglePrefixCovariance_succ (n k : ℕ) (hk : k + 1 ≤ n)
    (a b : Fin (n + 1)) :
    anglePrefixCovariance n (k + 1) hk a b =
      (1 / 2) * anglePrefixCovariance n k (by omega) a b -
        0 * ((∫ theta : Fin k → Real.Angle,
            manuscriptPrefixVector n k (by omega) theta a
              ∂(Measure.pi fun _ : Fin k ↦ (uniformAngle : Measure Real.Angle))) *
              stdBasis ⟨k + 1, by omega⟩ b +
          (∫ theta : Fin k → Real.Angle,
            manuscriptPrefixVector n k (by omega) theta b
              ∂(Measure.pi fun _ : Fin k ↦ (uniformAngle : Measure Real.Angle))) *
              stdBasis ⟨k + 1, by omega⟩ a) +
        (1 / 2) * (stdBasis ⟨k + 1, by omega⟩ a *
          stdBasis ⟨k + 1, by omega⟩ b) := by
  unfold anglePrefixCovariance
  let μk : Measure (Fin k → Real.Angle) :=
    Measure.pi fun _ : Fin k ↦ (uniformAngle : Measure Real.Angle)
  let ν : Measure Real.Angle := uniformAngle
  let split := finSnocEquiv Real.Angle k
  have hsplit := measurePreserving_finSnocEquiv ν k
  have hint := hsplit.integral_comp'
    (fun z =>
      manuscriptPrefixVector n (k + 1) hk (split.symm z) a *
        manuscriptPrefixVector n (k + 1) hk (split.symm z) b)
  have hint' :
      (∫ theta : Fin (k + 1) → Real.Angle,
        manuscriptPrefixVector n (k + 1) hk theta a *
          manuscriptPrefixVector n (k + 1) hk theta b
            ∂(Measure.pi fun _ : Fin (k + 1) ↦ ν)) =
      ∫ z : (Fin k → Real.Angle) × Real.Angle,
        manuscriptPrefixVector n (k + 1) hk (split.symm z) a *
          manuscriptPrefixVector n (k + 1) hk (split.symm z) b
            ∂(μk.prod ν) := by
    simpa only [split, μk, MeasurableEquiv.symm_apply_apply] using hint
  rw [hint']
  simp_rw [manuscriptPrefixVector_succ]
  simp only [split, MeasurableEquiv.apply_symm_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  let u : (Fin k → Real.Angle) → Fin (n + 1) → ℝ :=
    manuscriptPrefixVector n k (by omega)
  let p : Fin (n + 1) := ⟨k + 1, by omega⟩
  have hcont : Continuous (fun z : (Fin k → Real.Angle) × Real.Angle =>
      (-Real.Angle.sin z.2 * u z.1 a + Real.Angle.cos z.2 * stdBasis p a) *
        (-Real.Angle.sin z.2 * u z.1 b + Real.Angle.cos z.2 * stdBasis p b)) := by
    have hs : Continuous (fun z : (Fin k → Real.Angle) × Real.Angle =>
        Real.Angle.sin z.2) := Real.Angle.continuous_sin.comp continuous_snd
    have hc : Continuous (fun z : (Fin k → Real.Angle) × Real.Angle =>
        Real.Angle.cos z.2) := Real.Angle.continuous_cos.comp continuous_snd
    have hu := continuous_manuscriptPrefixVector n k (by omega)
    have hua : Continuous (fun z : (Fin k → Real.Angle) × Real.Angle => u z.1 a) :=
      (continuous_apply a).comp (hu.comp continuous_fst)
    have hub : Continuous (fun z : (Fin k → Real.Angle) × Real.Angle => u z.1 b) :=
      (continuous_apply b).comp (hu.comp continuous_fst)
    exact ((hs.neg.mul hua).add (hc.mul continuous_const)).mul
      ((hs.neg.mul hub).add (hc.mul continuous_const))
  have hintg : Integrable (fun z : (Fin k → Real.Angle) × Real.Angle =>
      (-Real.Angle.sin z.2 * u z.1 a + Real.Angle.cos z.2 * stdBasis p a) *
        (-Real.Angle.sin z.2 * u z.1 b + Real.Angle.cos z.2 * stdBasis p b))
      (μk.prod ν) := by
    exact integrableOn_univ.mp
      (ContinuousOn.integrableOn_compact
        (μ := μk.prod ν)
        (f := fun z : (Fin k → Real.Angle) × Real.Angle =>
          (-Real.Angle.sin z.2 * u z.1 a + Real.Angle.cos z.2 * stdBasis p a) *
            (-Real.Angle.sin z.2 * u z.1 b + Real.Angle.cos z.2 * stdBasis p b))
        isCompact_univ hcont.continuousOn)
  rw [integral_prod _ hintg]
  simp only [Prod.fst, Prod.snd, ν]
  simp_rw [integral_uniformAngle_update_product]
  simp only [zero_mul, sub_zero]
  have huab : Integrable (fun theta : Fin k → Real.Angle =>
      u theta a * u theta b) μk := by
    have hu := continuous_manuscriptPrefixVector n k (by omega)
    have hc : Continuous (fun theta : Fin k → Real.Angle =>
        u theta a * u theta b) :=
      ((continuous_apply a).comp hu).mul ((continuous_apply b).comp hu)
    exact integrableOn_univ.mp
      (ContinuousOn.integrableOn_compact
        (μ := μk) (f := fun theta : Fin k → Real.Angle =>
          u theta a * u theta b) isCompact_univ hc.continuousOn)
  have hconst : Integrable (fun _theta : Fin k → Real.Angle =>
      (1 / 2 : ℝ) * (stdBasis p a * stdBasis p b)) μk :=
    integrable_const _
  rw [integral_add (huab.const_mul (1 / 2)) hconst,
    integral_const_mul, integral_const]
  simp [μk, u, p]

def AnglePrefixHasDiagonalCovariance (n k : ℕ) (hk : k ≤ n) : Prop :=
  ∀ a b : Fin (n + 1), a ≠ b → anglePrefixCovariance n k hk a b = 0

theorem anglePrefix_hasDiagonalCovariance (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n), AnglePrefixHasDiagonalCovariance n k hk := by
  intro k
  induction k with
  | zero =>
      intro hk a b hab
      rw [anglePrefixCovariance_zero]
      by_cases ha : (0 : Fin (n + 1)) = a
      · subst a
        simp [stdBasis_apply, hab]
      · simp [stdBasis_apply, ha]
  | succ k ih =>
      intro hk a b hab
      rw [anglePrefixCovariance_succ, ih (by omega) a b hab]
      simp only [mul_zero, zero_mul, sub_zero, zero_add]
      let p : Fin (n + 1) := ⟨k + 1, by omega⟩
      by_cases hpa : p = a
      · subst a
        simp [p, stdBasis_apply, hab]
      · simp [p, stdBasis_apply, hpa]

def anglePrefixCovarianceTrace (n k : ℕ) (hk : k ≤ n) : ℝ :=
  ∑ a : Fin (n + 1), anglePrefixCovariance n k hk a a

theorem anglePrefixCovarianceTrace_zero (n : ℕ) (hk : 0 ≤ n) :
    anglePrefixCovarianceTrace n 0 hk = 1 := by
  unfold anglePrefixCovarianceTrace
  simp_rw [anglePrefixCovariance_zero]
  change stdBasis (0 : Fin (n + 1)) ⬝ᵥ stdBasis 0 = 1
  simp

theorem anglePrefixCovarianceTrace_succ (n k : ℕ) (hk : k + 1 ≤ n) :
    anglePrefixCovarianceTrace n (k + 1) hk =
      (1 / 2) * anglePrefixCovarianceTrace n k (by omega) + 1 / 2 := by
  unfold anglePrefixCovarianceTrace
  simp_rw [anglePrefixCovariance_succ]
  simp only [zero_mul, sub_zero]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hbasis :
      ∑ a : Fin (n + 1),
        stdBasis ⟨k + 1, by omega⟩ a * stdBasis ⟨k + 1, by omega⟩ a = 1 := by
    change stdBasis ⟨k + 1, by omega⟩ ⬝ᵥ stdBasis ⟨k + 1, by omega⟩ = 1
    simp
  rw [hbasis, mul_one]

theorem anglePrefixCovarianceTrace_eq_one (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n), anglePrefixCovarianceTrace n k hk = 1 := by
  intro k
  induction k with
  | zero => exact anglePrefixCovarianceTrace_zero n
  | succ k ih =>
      intro hk
      rw [anglePrefixCovarianceTrace_succ, ih (by omega)]
      norm_num

theorem manuscriptPrefixVector_apply_eq_zero (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (theta : Fin k → Real.Angle)
      (j : Fin (n + 1)), k < j.val → manuscriptPrefixVector n k hk theta j = 0 := by
  intro k
  induction k with
  | zero =>
      intro hk theta j hj
      have h0j : (0 : Fin (n + 1)) ≠ j := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
        omega
      simp [manuscriptPrefixVector, stdBasis_apply, h0j]
  | succ k ih =>
      intro hk theta j hj
      rw [manuscriptPrefixVector_succ]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [ih (by omega) (finSnocEquiv Real.Angle k theta).1 j (by omega)]
      have hpj : (⟨k + 1, by omega⟩ : Fin (n + 1)) ≠ j := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      simp [stdBasis_apply, hpj]

theorem anglePrefixCovariance_pivot_eq_zero (n k : ℕ) (hk : k < n) :
    anglePrefixCovariance n k hk.le ⟨k + 1, by omega⟩ ⟨k + 1, by omega⟩ = 0 := by
  unfold anglePrefixCovariance
  apply integral_eq_zero_of_ae
  filter_upwards with theta
  rw [manuscriptPrefixVector_apply_eq_zero n k hk.le theta ⟨k + 1, by omega⟩ (by simp)]
  simp

theorem integral_prefixVector_linearForm_sq (n k : ℕ) (hk : k ≤ n)
    (x : Fin (n + 1) → ℝ) :
    (∫ theta : Fin k → Real.Angle,
      (∑ a, manuscriptPrefixVector n k hk theta a * x a) ^ 2
        ∂(Measure.pi fun _ : Fin k ↦ (uniformAngle : Measure Real.Angle))) =
      ∑ a, anglePrefixCovariance n k hk a a * (x a) ^ 2 := by
  let μ : Measure (Fin k → Real.Angle) :=
    Measure.pi fun _ : Fin k ↦ (uniformAngle : Measure Real.Angle)
  let u := manuscriptPrefixVector n k hk
  have hu := continuous_manuscriptPrefixVector n k hk
  have hterm (a b : Fin (n + 1)) :
      Integrable (fun theta : Fin k → Real.Angle =>
        (u theta a * u theta b) * (x a * x b)) μ := by
    have hc : Continuous (fun theta : Fin k → Real.Angle =>
        (u theta a * u theta b) * (x a * x b)) :=
      (((continuous_apply a).comp hu).mul
        ((continuous_apply b).comp hu)).mul continuous_const
    exact integrableOn_univ.mp
      (ContinuousOn.integrableOn_compact
        (μ := μ) (f := fun theta : Fin k → Real.Angle =>
          (u theta a * u theta b) * (x a * x b))
        isCompact_univ hc.continuousOn)
  have hrow (a : Fin (n + 1)) :
      Integrable (fun theta : Fin k → Real.Angle =>
        ∑ b, (u theta a * u theta b) * (x a * x b)) μ := by
    simpa only using integrable_finsetSum Finset.univ (fun b _ => hterm a b)
  have hmul (theta : Fin k → Real.Angle) (a b : Fin (n + 1)) :
      (u theta a * x a) * (u theta b * x b) =
        (u theta a * u theta b) * (x a * x b) := by ring
  change (∫ theta : Fin k → Real.Angle,
      (∑ a, u theta a * x a) ^ 2 ∂μ) = _
  simp only [pow_two]
  simp_rw [Finset.sum_mul_sum]
  simp_rw [hmul]
  rw [integral_finsetSum Finset.univ (fun a _ => hrow a)]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum Finset.univ (fun b _ => hterm a b)]
  rw [Finset.sum_eq_single a]
  · rw [integral_mul_const]
    change anglePrefixCovariance n k hk a a * (x a * x a) = _
    ring
  · intro b _ hba
    rw [integral_mul_const]
    change anglePrefixCovariance n k hk a b * (x a * x b) = 0
    rw [anglePrefix_hasDiagonalCovariance n k hk a b (Ne.symm hba)]
    simp
  · simp

theorem integral_hsInner_prefixWedge_sq (n k : ℕ) (hk : k ≤ n)
    (A : Mat (n + 1)) (hA : Aᵀ = -A) (p : Fin (n + 1)) :
    (∫ theta : Fin k → Real.Angle,
      (hsInner A (wedge (manuscriptPrefixVector n k hk theta) (stdBasis p))) ^ 2
        ∂(Measure.pi fun _ : Fin k ↦ (uniformAngle : Measure Real.Angle))) =
      ∑ a, anglePrefixCovariance n k hk a a * (A a p) ^ 2 := by
  simp_rw [hsInner_skew_wedge_stdBasis A hA]
  exact integral_prefixVector_linearForm_sq n k hk (fun a => A a p)

def finPrefixEquiv {n k : ℕ} (hk : k ≤ n) :
    Fin k ≃ {i : Fin n // i.val < k} :=
  Equiv.ofBijective
    (fun i : Fin k => (⟨Fin.castLE hk i, i.isLt⟩ : {j : Fin n // j.val < k})) ⟨by
      intro i j hij
      exact Fin.ext (congrArg (fun q => q.1.val) hij), by
      intro j
      refine ⟨⟨j.1.val, j.2⟩, ?_⟩
      apply Subtype.ext
      rfl⟩

def prefixAngles {n k : ℕ} (hk : k ≤ n)
    (theta : Fin n → Real.Angle) : Fin k → Real.Angle :=
  fun i => theta (Fin.castLE hk i)

theorem continuous_prefixAngles {n k : ℕ} (hk : k ≤ n) :
    Continuous (prefixAngles hk :
      (Fin n → Real.Angle) → (Fin k → Real.Angle)) := by
  unfold prefixAngles
  fun_prop

theorem measurePreserving_prefixAngles {n k : ℕ} (hk : k ≤ n) :
    MeasurePreserving (prefixAngles hk)
      (Measure.pi fun _ : Fin n ↦ (uniformAngle : Measure Real.Angle))
      (Measure.pi fun _ : Fin k ↦ (uniformAngle : Measure Real.Angle)) := by
  let p : Fin n → Prop := fun i => i.val < k
  let e : Fin k ≃ Subtype p := finPrefixEquiv hk
  let ν : Measure Real.Angle := uniformAngle
  have hsplit := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin n => ν) p
  have hfst : MeasurePreserving
      (Prod.fst : ((Subtype p → Real.Angle) ×
        ({i : Fin n // ¬p i} → Real.Angle)) → (Subtype p → Real.Angle))
      ((Measure.pi fun _ : Subtype p => ν).prod
        (Measure.pi fun _ : {i : Fin n // ¬p i} => ν))
      (Measure.pi fun _ : Subtype p => ν) := measurePreserving_fst
  have hreindex := measurePreserving_piCongrLeft
    (fun _ : Fin k => ν) e.symm
  have hcomp := hreindex.comp (hfst.comp hsplit)
  have hfun :
      (MeasurableEquiv.piCongrLeft (fun _ : Fin k => Real.Angle) e.symm) ∘
          Prod.fst ∘ (MeasurableEquiv.piEquivPiSubtypeProd
            (fun _ : Fin n => Real.Angle) p) =
        prefixAngles hk := by
    funext theta i
    simp only [Function.comp_apply]
    rw [show i = e.symm (e i) by simp]
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    simp [MeasurableEquiv.piEquivPiSubtypeProd, prefixAngles,
      e, finPrefixEquiv]
    apply congrArg theta
    rfl
  rw [← hfun]
  simpa [ν] using hcomp

theorem integral_comp_prefixAngles {n k : ℕ} (hk : k ≤ n)
    (f : (Fin k → Real.Angle) → ℝ)
    (hf : AEStronglyMeasurable f
      (Measure.pi fun _ : Fin k ↦ (uniformAngle : Measure Real.Angle))) :
    (∫ theta : Fin n → Real.Angle, f (prefixAngles hk theta)
      ∂(Measure.pi fun _ : Fin n ↦ (uniformAngle : Measure Real.Angle))) =
      ∫ eta : Fin k → Real.Angle, f eta
        ∂(Measure.pi fun _ : Fin k ↦ (uniformAngle : Measure Real.Angle)) := by
  have hp := measurePreserving_prefixAngles hk
  have hf' : AEStronglyMeasurable f
      (Measure.map (prefixAngles hk)
        (Measure.pi fun _ : Fin n ↦ (uniformAngle : Measure Real.Angle))) := by
    rw [hp.map_eq]
    exact hf
  calc
    _ = ∫ eta : Fin k → Real.Angle, f eta
        ∂Measure.map (prefixAngles hk)
          (Measure.pi fun _ : Fin n ↦ (uniformAngle : Measure Real.Angle)) :=
      (integral_map hp.measurable.aemeasurable hf').symm
    _ = _ := by rw [hp.map_eq]

/-- The vector `u_k` in the manuscript, now as a function of the sampler's
full vector of `n` circle-valued angles. -/
def sweepPrefixVector (n : ℕ) (theta : Fin n → Real.Angle) (k : Fin n) :
    Fin (n + 1) → ℝ :=
  manuscriptPrefixVector n k.val k.isLt.le (prefixAngles k.isLt.le theta)

/-- The concrete manuscript frame `B_k = u_k ∧ e_{k+1}`. -/
def continuousSweepFrame (n : ℕ) (theta : Fin n → Real.Angle) (k : Fin n) :
    Mat (n + 1) :=
  wedge (sweepPrefixVector n theta k) (stdBasis k.succ)

theorem continuous_sweepPrefixVector (n : ℕ) (k : Fin n) :
    Continuous (fun theta : Fin n → Real.Angle => sweepPrefixVector n theta k) := by
  exact (continuous_manuscriptPrefixVector n k.val k.isLt.le).comp
    (continuous_prefixAngles k.isLt.le)

theorem continuous_continuousSweepFrame (n : ℕ) (k : Fin n) :
    Continuous (fun theta : Fin n → Real.Angle => continuousSweepFrame n theta k) := by
  unfold continuousSweepFrame wedge
  exact ((continuous_sweepPrefixVector n k).matrix_vecMulVec continuous_const).sub
    (continuous_const.matrix_vecMulVec (continuous_sweepPrefixVector n k))

theorem integral_continuousSweepFrame_sq (n : ℕ) (k : Fin n)
    (A : Mat (n + 1)) (hA : Aᵀ = -A) :
    (∫ theta : Fin n → Real.Angle,
      (hsInner A (continuousSweepFrame n theta k)) ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ (uniformAngle : Measure Real.Angle))) =
      ∑ a, anglePrefixCovariance n k.val k.isLt.le a a * (A a k.succ) ^ 2 := by
  let f : (Fin k.val → Real.Angle) → ℝ := fun eta =>
    (hsInner A
      (wedge (manuscriptPrefixVector n k.val k.isLt.le eta) (stdBasis k.succ))) ^ 2
  have hf : AEStronglyMeasurable f
      (Measure.pi fun _ : Fin k.val ↦ (uniformAngle : Measure Real.Angle)) := by
    apply Continuous.aestronglyMeasurable
    have hu := continuous_manuscriptPrefixVector n k.val k.isLt.le
    unfold f hsInner wedge
    fun_prop
  have hp := integral_comp_prefixAngles k.isLt.le f hf
  change (∫ theta : Fin n → Real.Angle,
      f (prefixAngles k.isLt.le theta)
        ∂(Measure.pi fun _ : Fin n ↦ (uniformAngle : Measure Real.Angle))) = _
  rw [hp]
  simpa [f] using
    integral_hsInner_prefixWedge_sq n k.val k.isLt.le A hA k.succ

theorem integral_sum_continuousSweepFrame_sq (n : ℕ)
    (A : Mat (n + 1)) (hA : Aᵀ = -A) :
    (∫ theta : Fin n → Real.Angle,
      ∑ k : Fin n, (hsInner A (continuousSweepFrame n theta k)) ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ (uniformAngle : Measure Real.Angle))) =
      ∑ k : Fin n, ∑ a,
        anglePrefixCovariance n k.val k.isLt.le a a * (A a k.succ) ^ 2 := by
  let μ : Measure (Fin n → Real.Angle) :=
    Measure.pi fun _ : Fin n ↦ (uniformAngle : Measure Real.Angle)
  have hterm (k : Fin n) : Integrable (fun theta : Fin n → Real.Angle =>
      (hsInner A (continuousSweepFrame n theta k)) ^ 2) μ := by
    have hc : Continuous (fun theta : Fin n → Real.Angle =>
        (hsInner A (continuousSweepFrame n theta k)) ^ 2) := by
      have hframe := continuous_continuousSweepFrame n k
      convert
        (continuous_const.mul
          ((continuous_const.matrix_mul hframe).matrix_trace)).pow 2 using 1 <;>
        rfl
    exact integrableOn_univ.mp
      (ContinuousOn.integrableOn_compact
        (μ := μ) (f := fun theta : Fin n → Real.Angle =>
          (hsInner A (continuousSweepFrame n theta k)) ^ 2)
        isCompact_univ hc.continuousOn)
  change (∫ theta : Fin n → Real.Angle,
      ∑ k : Fin n, (hsInner A (continuousSweepFrame n theta k)) ^ 2 ∂μ) = _
  rw [integral_finsetSum Finset.univ (fun k _ => hterm k)]
  apply Finset.sum_congr rfl
  intro k _
  exact integral_continuousSweepFrame_sq n k A hA

theorem E_mulVec_stdBasis_right {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    E i j *ᵥ stdBasis j = stdBasis i := by
  rw [E_eq_wedge]
  simp [wedge, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, hij, hij.symm]

theorem E_mulVec_stdBasis_left {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    E i j *ᵥ stdBasis i = -stdBasis j := by
  rw [E_eq_wedge]
  simp [wedge, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, hij, hij.symm]

theorem E_mulVec_stdBasis_of_ne {m : ℕ} {i j q : Fin m}
    (hqi : q ≠ i) (hqj : q ≠ j) :
    E i j *ᵥ stdBasis q = 0 := by
  rw [E_eq_wedge]
  simp [wedge, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec,
    hqi, hqi.symm, hqj, hqj.symm]

theorem angleCoordRot_transpose_mulVec_stdBasis_right {m : ℕ}
    {i j : Fin m} (hij : i ≠ j) (theta : Real.Angle) :
    (angleCoordRot i j theta)ᵀ *ᵥ stdBasis j =
      -Real.Angle.sin theta • stdBasis i +
        Real.Angle.cos theta • stdBasis j := by
  rw [angleCoordRot_transpose]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, E_mulVec_stdBasis_right hij]
  rw [← Matrix.mulVec_mulVec, E_mulVec_stdBasis_right hij,
    E_mulVec_stdBasis_left hij]
  ext q
  simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  by_cases hi : i = q <;> by_cases hj : j = q <;> simp [hi, hj] <;> ring

theorem angleCoordRot_transpose_mulVec_stdBasis_of_ne {m : ℕ}
    {i j q : Fin m} (hqi : q ≠ i) (hqj : q ≠ j) (theta : Real.Angle) :
    (angleCoordRot i j theta)ᵀ *ᵥ stdBasis q = stdBasis q := by
  rw [angleCoordRot_transpose]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, E_mulVec_stdBasis_of_ne hqi hqj]
  rw [← Matrix.mulVec_mulVec, E_mulVec_stdBasis_of_ne hqi hqj]
  simp

theorem finRange_succ_last (k : ℕ) :
    List.finRange (k + 1) =
      (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    by_cases hi : i < k
    · simp [List.getElem_append, hi]
    · have hik : i = k := by
        simp only [List.length_finRange] at hi₁
        omega
      subst i
      simp [List.getElem_append]
      apply Fin.ext
      rfl

theorem take_finRange_eq_map_finRange {n k : ℕ} (hk : k ≤ n) :
    (List.finRange n).take k =
      (List.finRange k).map (Fin.castLE hk) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hk]
  · intro i hi₁ hi₂
    simp only [List.getElem_take, List.getElem_finRange, List.getElem_map]
    apply Fin.ext
    rfl

/-- The product of the first `k` adjacent rotations, embedded in an ambient
space with `n+1` coordinates. -/
def adjacentSweepPrefix (n k : ℕ) (hk : k ≤ n)
    (theta : Fin k → Real.Angle) :
    Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
  (List.finRange k).foldl
    (fun Q i => adjacentRotation (Fin.castLE hk i) (theta i) * Q) 1

theorem adjacentSweepPrefix_succ (n k : ℕ) (hk : k + 1 ≤ n)
    (theta : Fin (k + 1) → Real.Angle) :
    adjacentSweepPrefix n (k + 1) hk theta =
      adjacentRotation (Fin.castLE hk (Fin.last k)) (theta (Fin.last k)) *
        adjacentSweepPrefix n k (by omega) (fun i => theta i.castSucc) := by
  unfold adjacentSweepPrefix
  rw [finRange_succ_last, List.foldl_append]
  simp only [List.foldl_map, List.foldl_cons, List.foldl_nil]
  congr 1

theorem adjacentSweepPrefix_full_eq_adjacentSweep (n : ℕ)
    (theta : Fin n → Real.Angle) :
    adjacentSweepPrefix n n le_rfl theta = adjacentSweep n theta := by
  unfold adjacentSweepPrefix adjacentSweep
  congr 1

/-- A prefix may equivalently be obtained by taking the first `k` factors in
the concrete full sweep's `finRange` list. -/
theorem adjacentSweepPrefix_eq_take_finRange (n k : ℕ) (hk : k ≤ n)
    (theta : Fin n → Real.Angle) :
    adjacentSweepPrefix n k hk (prefixAngles hk theta) =
      ((List.finRange n).take k).foldl
        (fun Q i => adjacentRotation i (theta i) * Q) 1 := by
  unfold adjacentSweepPrefix prefixAngles
  rw [take_finRange_eq_map_finRange hk]
  simp only [List.foldl_map]

theorem finSnocEquiv_angle_apply (k : ℕ)
    (theta : Fin (k + 1) → Real.Angle) :
    finSnocEquiv Real.Angle k theta =
      (fun i => theta i.castSucc, theta (Fin.last k)) := by
  apply Prod.ext
  · funext i
    simp [finSnocEquiv, MeasurableEquiv.prodComm,
      MeasurableEquiv.piFinSuccAbove, Fin.init]
  · rfl

/-- A prefix of `k` adjacent rotations fixes every coordinate strictly after
the first `k+1` coordinates. -/
theorem adjacentSweepPrefix_transpose_mulVec_stdBasis_of_lt (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (theta : Fin k → Real.Angle)
      (q : Fin (n + 1)), k < q.val →
      ((adjacentSweepPrefix n k hk theta : Mat (n + 1))ᵀ *ᵥ stdBasis q) =
        stdBasis q := by
  intro k
  induction k with
  | zero =>
      intro hk theta q hq
      simp [adjacentSweepPrefix]
  | succ k ih =>
      intro hk theta q hq
      rw [adjacentSweepPrefix_succ]
      change
        ((((adjacentRotation (Fin.castLE hk (Fin.last k))
                (theta (Fin.last k)) : Mat (n + 1)) *
            (adjacentSweepPrefix n k (by omega)
              (fun i => theta i.castSucc) : Mat (n + 1)))ᵀ) *ᵥ stdBasis q) = _
      rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
      have hleft : q ≠ (Fin.castLE hk (Fin.last k)).castSucc := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
        omega
      have hright : q ≠ (Fin.castLE hk (Fin.last k)).succ := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
        omega
      rw [show
          (adjacentRotation (Fin.castLE hk (Fin.last k))
              (theta (Fin.last k)) : Mat (n + 1)) =
            angleCoordRot (Fin.castLE hk (Fin.last k)).castSucc
              (Fin.castLE hk (Fin.last k)).succ (theta (Fin.last k)) by rfl,
        angleCoordRot_transpose_mulVec_stdBasis_of_ne hleft hright]
      exact ih (by omega) (fun i => theta i.castSucc) q (by omega)

/-- The recursive manuscript vector `u_k` is the pullback of the `k`th
coordinate vector by the actual prefix of the adjacent sweep. -/
theorem manuscriptPrefixVector_eq_adjacentSweepPrefix (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (theta : Fin k → Real.Angle),
      manuscriptPrefixVector n k hk theta =
        ((adjacentSweepPrefix n k hk theta : Mat (n + 1))ᵀ *ᵥ
          stdBasis ⟨k, by omega⟩) := by
  intro k
  induction k with
  | zero =>
      intro hk theta
      simp [manuscriptPrefixVector, adjacentSweepPrefix]
  | succ k ih =>
      intro hk theta
      rw [manuscriptPrefixVector_succ, finSnocEquiv_angle_apply]
      simp only [Prod.fst, Prod.snd]
      rw [adjacentSweepPrefix_succ]
      change
        (-Real.Angle.sin (theta (Fin.last k))) •
              manuscriptPrefixVector n k (by omega)
                (fun i => theta i.castSucc) +
            Real.Angle.cos (theta (Fin.last k)) •
              stdBasis ⟨k + 1, by omega⟩ =
          ((((adjacentRotation (Fin.castLE hk (Fin.last k))
                  (theta (Fin.last k)) : Mat (n + 1)) *
              (adjacentSweepPrefix n k (by omega)
                (fun i => theta i.castSucc) : Mat (n + 1)))ᵀ) *ᵥ
            stdBasis ⟨k + 1, by omega⟩)
      rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
      rw [show
          (adjacentRotation (Fin.castLE hk (Fin.last k))
              (theta (Fin.last k)) : Mat (n + 1)) =
            angleCoordRot (Fin.castLE hk (Fin.last k)).castSucc
              (Fin.castLE hk (Fin.last k)).succ (theta (Fin.last k)) by rfl]
      have hplane :
          (Fin.castLE hk (Fin.last k)).castSucc ≠
            (Fin.castLE hk (Fin.last k)).succ :=
        ne_of_lt Fin.castSucc_lt_succ
      have hpivot : (⟨k + 1, by omega⟩ : Fin (n + 1)) =
          (Fin.castLE hk (Fin.last k)).succ := by
        apply Fin.ext
        rfl
      rw [hpivot]
      rw [angleCoordRot_transpose_mulVec_stdBasis_right hplane]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      have hsource : (⟨k, by omega⟩ : Fin (n + 1)) =
          (Fin.castLE hk (Fin.last k)).castSucc := by
        apply Fin.ext
        rfl
      rw [← hsource, ← hpivot]
      rw [← ih (by omega) (fun i => theta i.castSucc)]
      have hfix := adjacentSweepPrefix_transpose_mulVec_stdBasis_of_lt n k
        (by omega) (fun i => theta i.castSucc) ⟨k + 1, by omega⟩ (by simp)
      rw [hfix]

/-- The tangent-frame generator obtained by conjugating the `k`th coordinate
plane with the actual product of the preceding adjacent rotations. -/
def adjacentSweepFrame (n : ℕ) (theta : Fin n → Real.Angle) (k : Fin n) :
    Mat (n + 1) :=
  conjugatedGenerator
    (adjacentSweepPrefix n k.val k.isLt.le (prefixAngles k.isLt.le theta))
    k.castSucc k.succ

/-- Identification of the manuscript frame `B_k = u_k ∧ e_(k+1)` with the
conjugated coordinate generator arising from the concrete adjacent sweep. -/
theorem continuousSweepFrame_eq_adjacentSweepFrame (n : ℕ)
    (theta : Fin n → Real.Angle) (k : Fin n) :
    continuousSweepFrame n theta k = adjacentSweepFrame n theta k := by
  let Q := adjacentSweepPrefix n k.val k.isLt.le
    (prefixAngles k.isLt.le theta)
  have hfix : (Q : Mat (n + 1))ᵀ *ᵥ stdBasis k.succ = stdBasis k.succ := by
    exact adjacentSweepPrefix_transpose_mulVec_stdBasis_of_lt n k.val k.isLt.le
      (prefixAngles k.isLt.le theta) k.succ (by simp)
  rw [adjacentSweepFrame, conjugatedGenerator_eq_nestedWedge _ _ _ hfix]
  unfold continuousSweepFrame sweepPrefixVector
  rw [manuscriptPrefixVector_eq_adjacentSweepPrefix]
  rfl

def continuousFrameEnergy (n : ℕ) (A : Mat (n + 1)) : ℝ :=
  ∫ theta : Fin n → Real.Angle,
    ∑ k : Fin n, (hsInner A (continuousSweepFrame n theta k)) ^ 2
      ∂(Measure.pi fun _ : Fin n ↦ (uniformAngle : Measure Real.Angle))

/-- The same energy, written directly with the frame conjugated by prefixes of
the concrete `adjacentSweep`. -/
def adjacentSweepFrameEnergy (n : ℕ) (A : Mat (n + 1)) : ℝ :=
  ∫ theta : Fin n → Real.Angle,
    ∑ k : Fin n, (hsInner A (adjacentSweepFrame n theta k)) ^ 2
      ∂(Measure.pi fun _ : Fin n ↦ (uniformAngle : Measure Real.Angle))

theorem adjacentSweepFrameEnergy_eq_continuousFrameEnergy (n : ℕ)
    (A : Mat (n + 1)) :
    adjacentSweepFrameEnergy n A = continuousFrameEnergy n A := by
  unfold adjacentSweepFrameEnergy continuousFrameEnergy
  apply integral_congr_ae
  filter_upwards with theta
  apply Finset.sum_congr rfl
  intro k _
  rw [continuousSweepFrame_eq_adjacentSweepFrame]

abbrev ContinuousParityGroup (n : ℕ) := alternatingGroup (Fin (n + 1))

theorem fixedParity_continuous_isotropy (n : ℕ) (hn : 1 ≤ n)
    (odd : Bool) (A : Mat (n + 1)) (hA : Aᵀ = -A)
    {r s : Fin (n + 1)} (hrs : r ≠ s) :
    (𝔼 sigma : ContinuousParityGroup n,
      continuousFrameEnergy n
        (permuteConjugate (parityPermutation odd r s sigma) A)) =
      (2 / ((n + 1 : ℕ) : ℝ)) * hsNormSq A := by
  let pivot : Fin n → Fin (n + 1) := fun k => k.succ
  let w : Fin n → Fin (n + 1) → ℝ := fun k a =>
    anglePrefixCovariance n k.val k.isLt.le a a
  have hwSum (k : Fin n) : ∑ a, w k a = 1 := by
    exact anglePrefixCovarianceTrace_eq_one n k.val k.isLt.le
  have hwPivot (k : Fin n) : w k (pivot k) = 0 := by
    exact anglePrefixCovariance_pivot_eq_zero n k.val k.isLt
  calc
    (𝔼 sigma : ContinuousParityGroup n,
      continuousFrameEnergy n
        (permuteConjugate (parityPermutation odd r s sigma) A)) =
      𝔼 sigma : ContinuousParityGroup n,
        ∑ k : Fin n, ∑ a, w k a *
          (permuteConjugate (parityPermutation odd r s sigma) A a (pivot k)) ^ 2 := by
            apply Finset.expect_congr rfl
            intro sigma _
            simpa [w, pivot, continuousFrameEnergy] using
              integral_sum_continuousSweepFrame_sq n
                (permuteConjugate (parityPermutation odd r s sigma) A)
                (permuteConjugate_transpose
                  (parityPermutation odd r s sigma) A hA)
    _ = (2 / ((n + 1 : ℕ) : ℝ)) * hsNormSq A := by
      simpa [w, pivot] using
        (expect_weighted_fixedParity_projection_isotropy
          (n := n + 1) (by omega) odd A hA hrs pivot w hwSum hwPivot)

/-- Fixed-parity isotropy stated directly for the tangent frame furnished by
prefixes of the concrete adjacent-rotation sampler. -/
theorem fixedParity_adjacentSweepFrame_isotropy (n : ℕ) (hn : 1 ≤ n)
    (odd : Bool) (A : Mat (n + 1)) (hA : Aᵀ = -A)
    {r s : Fin (n + 1)} (hrs : r ≠ s) :
    (𝔼 sigma : ContinuousParityGroup n,
      adjacentSweepFrameEnergy n
        (permuteConjugate (parityPermutation odd r s sigma) A)) =
      (2 / ((n + 1 : ℕ) : ℝ)) * hsNormSq A := by
  simpa only [adjacentSweepFrameEnergy_eq_continuousFrameEnergy] using
    fixedParity_continuous_isotropy n hn odd A hA hrs

end
end RotationMixing
