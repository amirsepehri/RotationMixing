import RotationMixing.LocalSweepContraction

/-!
# The local contraction remainder supported by the current Taylor API

The manuscript writes the local squared transport estimate with a uniform
`O_n(|h|^3)` remainder.  The existing formal Taylor development proves the
slightly more general asymptotic fact needed by the local-to-global argument:
the excess is uniformly `o(h^2)`.  This file exposes that fact directly at the
level of squared `W₂` for the corrected fixed-parity point laws.

The proof below uses the explicit measure-preserving triangular coupling and
the compact-uniform first-order Taylor theorem from `LocalSweepContraction`.
It does not assert a cubic modulus.  Such a modulus would require a uniform
linear modulus of continuity for the first derivative (equivalently, a
bounded second derivative on the relevant compact parameter set), which the
current API does not provide.
-/

open Matrix MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace RotationMixing

noncomputable section

/-- Uniform `o(h²)` form of the manuscript's local squared contraction.

The matrix order is `d+1`.  The radius `δ` is independent of the base point
`U`, the Hilbert--Schmidt unit skew direction `A`, and the displacement `h`.
The two input points lie in the same determinant component and are
`U` and `exp(hA)U`.  Written as a remainder estimate, the conclusion is

`W₂² ≤ r_(d+1)² h² + η |h|²`.

This epsilon formulation is exactly the uniform upper-`o(h²)` statement
available from the existing compact-uniform `C¹` Taylor machinery. -/
theorem correctedComponentSweepPointLaw_wassersteinTwo_sq_uniform_le_add
    (d : ℕ) (hd : 2 ≤ d) (odd : Bool) :
    ∀ η > 0, ∃ δ > 0,
      ∀ (U : OrthogonalDetComponent (d + 1) 1)
        (A : SkewMatrix (d + 1)), hsNormSq A.1 = 1 →
        ∀ h : ℝ, |h| < δ →
          wasserstein 2
              (correctedComponentSweepPointLaw d (by omega) odd U)
              (correctedComponentSweepPointLaw d (by omega) odd
                (skewExpLeftComponent A h U)) ^ 2 ≤
            ENNReal.ofReal
              (contractionRate (d + 1) ^ 2 * h ^ 2 + η * |h| ^ 2) := by
  intro η hη
  obtain ⟨δ, hδ, hmean⟩ :=
    expect_correctedDirection_meanLocalIntrinsicSq_uniform_le_add
      d hd odd η hη
  refine ⟨δ, hδ, ?_⟩
  intro U A hA h hh
  let M : ℝ := 𝔼 sigma : ComponentEvenPermutation (d + 1),
    meanLocalIntrinsicSq d
      (correctedCouplingDirection d (by omega) odd A sigma) h
  have hM : M ≤
      contractionRate (d + 1) ^ 2 * h ^ 2 + η * |h| ^ 2 := by
    calc
      M ≤ (contractionRate (d + 1) ^ 2 + η) * h ^ 2 := by
        simpa only [M] using hmean A hA h hh
      _ = contractionRate (d + 1) ^ 2 * h ^ 2 + η * |h| ^ 2 := by
        rw [sq_abs]
        ring
  rw [wasserstein_two_pow_two]
  calc
    optimalCost 2
        (correctedComponentSweepPointLaw d (by omega) odd U)
        (correctedComponentSweepPointLaw d (by omega) odd
          (skewExpLeftComponent A h U)) ≤
      (correctedLocalSweepCoupling d (by omega) odd U A h).pCost 2 :=
        optimalCost_le_pCost 2 _
    _ = ENNReal.ofReal M := by
      rw [correctedLocalSweepCoupling_pCost_two]
    _ ≤ ENNReal.ofReal
        (contractionRate (d + 1) ^ 2 * h ^ 2 + η * |h| ^ 2) :=
      ENNReal.ofReal_le_ofReal hM

/-- The same uniform upper-`o(h²)` estimate in coefficient form.  This is
often the most convenient direct replacement for a displayed cubic remainder:
for every positive coefficient excess, one uniform neighborhood works for all
base points and all unit directions. -/
theorem correctedComponentSweepPointLaw_wassersteinTwo_sq_uniform_rate
    (d : ℕ) (hd : 2 ≤ d) (odd : Bool) :
    ∀ η > 0, ∃ δ > 0,
      ∀ (U : OrthogonalDetComponent (d + 1) 1)
        (A : SkewMatrix (d + 1)), hsNormSq A.1 = 1 →
        ∀ h : ℝ, |h| < δ →
          wasserstein 2
              (correctedComponentSweepPointLaw d (by omega) odd U)
              (correctedComponentSweepPointLaw d (by omega) odd
                (skewExpLeftComponent A h U)) ^ 2 ≤
            ENNReal.ofReal
              ((contractionRate (d + 1) ^ 2 + η) * h ^ 2) := by
  intro η hη
  obtain ⟨δ, hδ, hbound⟩ :=
    correctedComponentSweepPointLaw_wassersteinTwo_sq_uniform_le_add
      d hd odd η hη
  refine ⟨δ, hδ, ?_⟩
  intro U A hA h hh
  simpa only [sq_abs, add_mul] using hbound U A hA h hh

/-- Uniform squared local contraction for an arbitrary sufficiently small
skew-exponential edge.  This removes the unit-direction parametrization: the
second input is `exp(B)U`, and the asymptotic scale is `‖B‖_ᴴˢ`.

The current intrinsic-distance API proves that this exponential length bounds
the component distance.  It does not yet identify the two exactly throughout
a normal neighborhood, so this theorem deliberately states the supported
exponential-edge form rather than silently replacing `‖B‖_ᴴˢ` by the
endpoint distance. -/
theorem correctedComponentSweepPointLaw_wassersteinTwo_skewExp_sq_uniform_rate
    (d : ℕ) (hd : 2 ≤ d) (odd : Bool) :
    ∀ η > 0, ∃ δ > 0,
      ∀ (U : OrthogonalDetComponent (d + 1) 1)
        (B : SkewMatrix (d + 1)), hsNorm B.1 < δ →
          wasserstein 2
              (correctedComponentSweepPointLaw d (by omega) odd U)
              (correctedComponentSweepPointLaw d (by omega) odd
                (skewExpDetComponent B * U)) ^ 2 ≤
            ENNReal.ofReal
              ((contractionRate (d + 1) ^ 2 + η) * hsNorm B.1 ^ 2) := by
  intro η hη
  obtain ⟨δ, hδ, hunit⟩ :=
    correctedComponentSweepPointLaw_wassersteinTwo_sq_uniform_rate
      d hd odd η hη
  refine ⟨δ, hδ, ?_⟩
  intro U B hBsmall
  by_cases hBzero : hsNorm B.1 = 0
  · have hBsq : hsNormSq B.1 = 0 := by
      rw [← hsNorm_sq, hBzero]
      norm_num
    have hBval : B.1 = 0 := (hsNormSq_eq_zero_iff B.1).mp hBsq
    have hExp : skewExp B = 1 := by
      apply Subtype.ext
      simp [skewExp, hBval]
    have hinput : skewExpDetComponent B * U = U := by
      apply Subtype.ext
      change skewExp B * U.1 = U.1
      rw [hExp, one_mul]
    rw [hinput, wasserstein_self (by norm_num)]
    simp [hBzero]
  · have hBpos : 0 < hsNorm B.1 :=
      lt_of_le_of_ne (hsNorm_nonneg _) (Ne.symm hBzero)
    have hraw := hunit U (hsNormalizeSkew B)
      (hsNormSq_hsNormalizeSkew B hBzero) (hsNorm B.1)
      (by simpa [abs_of_pos hBpos] using hBsmall)
    have hinput : skewExpLeftComponent (hsNormalizeSkew B) (hsNorm B.1) U =
        skewExpDetComponent B * U := by
      unfold skewExpLeftComponent
      rw [smul_hsNormalizeSkew B hBzero]
    simpa only [hinput] using hraw

/-- Squared form of the already-established sharp global point-law
contraction, for arbitrary points of the same determinant component. -/
theorem correctedComponentSweepPointLaw_wassersteinTwo_sq_global
    (d : ℕ) (hd : 2 ≤ d) (odd : Bool)
    (U V : OrthogonalDetComponent (d + 1) 1) :
    wasserstein 2
        (correctedComponentSweepPointLaw d (by omega) odd U)
        (correctedComponentSweepPointLaw d (by omega) odd V) ^ 2 ≤
      (contractionRateNNReal (d + 1) : ENNReal) ^ 2 * edist U V ^ 2 := by
  have h := correctedComponentSweepPointLaw_wassersteinTwo_global
    d hd odd U V
  calc
    wasserstein 2
        (correctedComponentSweepPointLaw d (by omega) odd U)
        (correctedComponentSweepPointLaw d (by omega) odd V) ^ 2 ≤
      ((contractionRateNNReal (d + 1) : ENNReal) * edist U V) ^ 2 :=
        pow_le_pow_left' h 2
    _ = (contractionRateNNReal (d + 1) : ENNReal) ^ 2 * edist U V ^ 2 := by
      rw [mul_pow]

/-- The manuscript-shaped cubic envelope is a formal corollary of the
stronger global contraction theorem: for every finite nonnegative `C`, it
holds for all equal-component endpoints (hence in every sufficiently small
neighborhood).  Here `h = edist U V`, so no absolute value is needed.

This declaration should not be confused with a direct `O(|h|³)` estimate
for the explicit Taylor coupling.  The latter still needs the second-order
regularity described in the module docstring. -/
theorem correctedComponentSweepPointLaw_wassersteinTwo_sq_cubicEnvelope
    (d : ℕ) (hd : 2 ≤ d) (odd : Bool) (C : ℝ≥0)
    (U V : OrthogonalDetComponent (d + 1) 1) :
    wasserstein 2
        (correctedComponentSweepPointLaw d (by omega) odd U)
        (correctedComponentSweepPointLaw d (by omega) odd V) ^ 2 ≤
      (contractionRateNNReal (d + 1) : ENNReal) ^ 2 * edist U V ^ 2 +
        (C : ENNReal) * edist U V ^ 3 := by
  exact (correctedComponentSweepPointLaw_wassersteinTwo_sq_global
    d hd odd U V).trans (le_add_of_nonneg_right bot_le)

end

end RotationMixing
