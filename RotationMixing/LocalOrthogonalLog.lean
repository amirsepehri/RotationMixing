import RotationMixing.IntrinsicGeometry
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# A real local logarithm on the orthogonal group

The inverse function theorem gives a local inverse to the exponential in the
finite-dimensional Banach algebra of Euclidean endomorphisms.  Uniqueness and
adjoint equivariance force this inverse to be skew-adjoint on nearby orthogonal
operators.  Transport through the matrix--operator equivalence yields a real
skew-symmetric logarithm whose Hilbert--Schmidt norm tends to zero.
-/

open scoped Matrix.Norms.L2Operator


open Set Filter
open RotationMixing

noncomputable section

namespace RotationMixing

abbrev LocalLogHilbert (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev LocalLogEnd (n : ℕ) := LocalLogHilbert n →L[ℝ] LocalLogHilbert n

noncomputable local instance localLogEndContinuousStar (n : ℕ) :
    ContinuousStar (LocalLogEnd n) :=
  ⟨by
    change Continuous (fun A : LocalLogEnd n ↦ ContinuousLinearMap.adjoint A)
    exact ContinuousLinearMap.adjoint.continuous⟩

section Generic

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem localExpStrict :
    HasStrictFDerivAt (NormedSpace.exp : A → A)
      ((ContinuousLinearEquiv.refl ℝ A) : A →L[ℝ] A) 0 := by
  convert (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)) using 1 <;>
    ext x <;> simp

def localExpInverse : A → A :=
  localExpStrict.localInverse NormedSpace.exp (ContinuousLinearEquiv.refl ℝ A) 0

theorem localExpInverse_continuousAt :
    ContinuousAt (localExpInverse : A → A) 1 := by
  simpa [localExpInverse] using (localExpStrict (A := A)).localInverse_continuousAt

theorem localExpInverse_zero : (localExpInverse : A → A) 1 = 0 := by
  simpa [localExpInverse] using (localExpStrict (A := A)).localInverse_apply_image

theorem eventually_localExpInverse_exp :
    ∀ᶠ x in nhds (0 : A), localExpInverse (NormedSpace.exp x) = x := by
  simpa [localExpInverse] using (localExpStrict (A := A)).eventually_left_inverse

theorem eventually_exp_localExpInverse :
    ∀ᶠ y in nhds (1 : A), NormedSpace.exp (localExpInverse y) = y := by
  simpa [localExpInverse] using (localExpStrict (A := A)).eventually_right_inverse

theorem localExpInverse_tendsto :
    Tendsto (localExpInverse : A → A) (nhds 1) (nhds 0) := by
  simpa [localExpInverse] using (localExpStrict (A := A)).localInverse_tendsto

theorem localExp_add_of_commute {x y : A} (hxy : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y := by
  apply NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hxy
  · rw [NormedSpace.expSeries_radius_eq_top]
    exact Metric.mem_eball.mpr (edist_lt_top x 0)
  · rw [NormedSpace.expSeries_radius_eq_top]
    exact Metric.mem_eball.mpr (edist_lt_top y 0)

variable {B F : Type*} [NormedRing B] [Algebra ℝ B]
  [FunLike F A B] [RingHomClass F A B]

theorem localMap_exp (f : F) (hf : Continuous f) (x : A) :
    f (NormedSpace.exp x) = NormedSpace.exp (f x) := by
  apply NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) f hf x
  rw [NormedSpace.expSeries_radius_eq_top]
  exact Metric.mem_eball.mpr (edist_lt_top x 0)

end Generic


noncomputable def matrixToLocalEndCLE (n : ℕ) :
    Mat n ≃L[ℝ] LocalLogEnd n :=
  LinearEquiv.toContinuousLinearEquiv
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv

theorem matrixToLocalEndCLE_apply (n : ℕ) (A : Mat n) :
    matrixToLocalEndCLE n A = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A := rfl

theorem matrixToLocalEnd_exp (n : ℕ) (A : Mat n) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (NormedSpace.exp A) =
      NormedSpace.exp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A) := by
  have h := localMap_exp
      (A := Mat n) (B := LocalLogEnd n)
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toRingEquiv.toRingHom
      (matrixToLocalEndCLE n).continuous A
  convert h using 1 <;> rfl

def orthogonalToLocalEnd {n : ℕ} (V : OrthogonalMatrix n) : LocalLogEnd n :=
  matrixToLocalEndCLE n V.1

@[simp] theorem orthogonalToLocalEnd_one (n : ℕ) :
    orthogonalToLocalEnd (1 : OrthogonalMatrix n) = 1 := by
  simp [orthogonalToLocalEnd, matrixToLocalEndCLE_apply]

theorem orthogonalToLocalEnd_continuous (n : ℕ) :
    Continuous (orthogonalToLocalEnd : OrthogonalMatrix n → LocalLogEnd n) :=
  (matrixToLocalEndCLE n).continuous.comp continuous_subtype_val

theorem orthogonalToLocalEnd_star_mul_self {n : ℕ} (V : OrthogonalMatrix n) :
    star (orthogonalToLocalEnd V) * orthogonalToLocalEnd V = 1 := by
  have hV : V.1.transpose * V.1 = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp V.2
  change star (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) V.1) *
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) V.1 = 1
  rw [← map_star]
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    congrArg (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) hV

def orthogonalLocalLogEnd {n : ℕ} (V : OrthogonalMatrix n) : LocalLogEnd n :=
  localExpInverse (orthogonalToLocalEnd V)

theorem orthogonalLocalLogEnd_tendsto (n : ℕ) :
    Tendsto (orthogonalLocalLogEnd : OrthogonalMatrix n → LocalLogEnd n)
      (nhds 1) (nhds 0) := by
  have ht : Tendsto (orthogonalToLocalEnd : OrthogonalMatrix n → LocalLogEnd n)
      (nhds 1) (nhds 1) := by
    simpa only [orthogonalToLocalEnd_one] using
      (orthogonalToLocalEnd_continuous n).tendsto 1
  exact (localExpInverse_tendsto (A := LocalLogEnd n)).comp ht

theorem eventually_exp_orthogonalLocalLogEnd (n : ℕ) :
    ∀ᶠ V in nhds (1 : OrthogonalMatrix n),
      NormedSpace.exp (orthogonalLocalLogEnd V) = orthogonalToLocalEnd V := by
  have ht : Tendsto (orthogonalToLocalEnd : OrthogonalMatrix n → LocalLogEnd n)
      (nhds 1) (nhds 1) := by
    simpa only [orthogonalToLocalEnd_one] using
      (orthogonalToLocalEnd_continuous n).tendsto 1
  exact ht.eventually (eventually_exp_localExpInverse (A := LocalLogEnd n))

theorem orthogonalLocalLogEnd_skew_of_leftInverse {n : ℕ}
    (V : OrthogonalMatrix n)
    (hexp : NormedSpace.exp (orthogonalLocalLogEnd V) = orthogonalToLocalEnd V)
    (hleft : localExpInverse
      (NormedSpace.exp (-star (orthogonalLocalLogEnd V))) =
        -star (orthogonalLocalLogEnd V)) :
    star (orthogonalLocalLogEnd V) = -orthogonalLocalLogEnd V := by
  let L := orthogonalLocalLogEnd V
  let T := orthogonalToLocalEnd V
  have hunit : star T * T = 1 := orthogonalToLocalEnd_star_mul_self V
  have hexpstar : NormedSpace.exp (-star L) = T := by
    calc
      NormedSpace.exp (-star L) = NormedSpace.exp (-star L) * 1 := by simp
      _ = NormedSpace.exp (-star L) * (star T * T) := by rw [hunit]
      _ = (NormedSpace.exp (-star L) * star T) * T := by rw [mul_assoc]
      _ = (NormedSpace.exp (-star L) * star (NormedSpace.exp L)) * T := by
        rw [hexp]
      _ = (NormedSpace.exp (-star L) * NormedSpace.exp (star L)) * T := by
        rw [NormedSpace.star_exp]
      _ = NormedSpace.exp ((-star L) + star L) * T := by
        rw [localExp_add_of_commute ((Commute.refl (star L)).neg_left)]
      _ = T := by simp
  have hlog : L = -star L := by
    calc
      L = localExpInverse T := rfl
      _ = localExpInverse (NormedSpace.exp (-star L)) := by rw [hexpstar]
      _ = -star L := hleft
  calc
    star L = -(-star L) := by simp
    _ = -L := by rw [← hlog]

theorem eventually_orthogonalLocalLogEnd_skew (n : ℕ) :
    ∀ᶠ V in nhds (1 : OrthogonalMatrix n),
      star (orthogonalLocalLogEnd V) = -orthogonalLocalLogEnd V := by
  have hnegStarAtZero :
      Tendsto (fun L : LocalLogEnd n ↦ -star L) (nhds 0) (nhds 0) := by
    have hcAdj : Continuous
        (fun L : LocalLogEnd n ↦ -ContinuousLinearMap.adjoint L) :=
      ContinuousLinearMap.adjoint.continuous.neg
    have hc : Continuous (fun L : LocalLogEnd n ↦ -star L) := by
      simpa [ContinuousLinearMap.star_eq_adjoint] using hcAdj
    have ht : Tendsto (fun L : LocalLogEnd n ↦ -star L) (nhds 0)
        (nhds (-star (0 : LocalLogEnd n))) := hc.tendsto 0
    have hz : -star (0 : LocalLogEnd n) = 0 := by
      change -ContinuousLinearMap.adjoint (0 : LocalLogEnd n) = 0
      simp
    rw [hz] at ht
    exact ht
  have hnegStar : Tendsto
      (fun V : OrthogonalMatrix n ↦ -star (orthogonalLocalLogEnd V))
      (nhds 1) (nhds 0) :=
    hnegStarAtZero.comp (orthogonalLocalLogEnd_tendsto n)
  have hleft : ∀ᶠ V in nhds (1 : OrthogonalMatrix n),
      localExpInverse
        (NormedSpace.exp (-star (orthogonalLocalLogEnd V))) =
          -star (orthogonalLocalLogEnd V) :=
    hnegStar.eventually (eventually_localExpInverse_exp (A := LocalLogEnd n))
  filter_upwards [eventually_exp_orthogonalLocalLogEnd n, hleft] with V hVexp hVleft
  exact orthogonalLocalLogEnd_skew_of_leftInverse V hVexp hVleft

def orthogonalLocalLogMatrix {n : ℕ} (V : OrthogonalMatrix n) : Mat n :=
  (matrixToLocalEndCLE n).symm (orthogonalLocalLogEnd V)

theorem orthogonalLocalLogMatrix_tendsto (n : ℕ) :
    Tendsto (orthogonalLocalLogMatrix : OrthogonalMatrix n → Mat n)
      (nhds 1) (nhds 0) := by
  have hsymm : Tendsto
      (matrixToLocalEndCLE n).symm
      (nhds (0 : LocalLogEnd n)) (nhds (0 : Mat n)) := by
    simpa using (matrixToLocalEndCLE n).symm.continuous.tendsto (0 : LocalLogEnd n)
  exact hsymm.comp (orthogonalLocalLogEnd_tendsto n)

theorem eventually_exp_orthogonalLocalLogMatrix (n : ℕ) :
    ∀ᶠ V in nhds (1 : OrthogonalMatrix n),
      NormedSpace.exp (orthogonalLocalLogMatrix V) = V.1 := by
  filter_upwards [eventually_exp_orthogonalLocalLogEnd n] with V hV
  apply (matrixToLocalEndCLE n).injective
  calc
    matrixToLocalEndCLE n (NormedSpace.exp (orthogonalLocalLogMatrix V)) =
        NormedSpace.exp
          (matrixToLocalEndCLE n (orthogonalLocalLogMatrix V)) :=
      matrixToLocalEnd_exp n (orthogonalLocalLogMatrix V)
    _ = NormedSpace.exp (orthogonalLocalLogEnd V) := by
      simp [orthogonalLocalLogMatrix]
    _ = orthogonalToLocalEnd V := hV
    _ = matrixToLocalEndCLE n V.1 := rfl

theorem eventually_orthogonalLocalLogMatrix_skew (n : ℕ) :
    ∀ᶠ V in nhds (1 : OrthogonalMatrix n),
      (orthogonalLocalLogMatrix V).transpose =
        -orthogonalLocalLogMatrix V := by
  filter_upwards [eventually_orthogonalLocalLogEnd_skew n] with V hV
  let e := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  let L := orthogonalLocalLogEnd V
  change ((matrixToLocalEndCLE n).symm L).transpose =
    -(matrixToLocalEndCLE n).symm L
  calc
    ((matrixToLocalEndCLE n).symm L).transpose =
        star ((matrixToLocalEndCLE n).symm L) := by
      simp [Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    _ = e.symm (star L) := by
      exact (map_star e.symm L).symm
    _ = e.symm (-L) := by rw [hV]
    _ = -e.symm L := map_neg e.symm L
    _ = -(matrixToLocalEndCLE n).symm L := rfl

theorem continuous_hsNorm (n : ℕ) :
    Continuous (hsNorm : Mat n → ℝ) := by
  unfold hsNorm
  apply Real.continuous_sqrt.comp
  rw [show (hsNormSq : Mat n → ℝ) = fun A ↦
      (1 / 2 : ℝ) * ∑ i, ∑ j, (A i j) ^ 2 by
    funext A
    exact hsNormSq_eq_sum A]
  fun_prop

theorem orthogonalLocalLog_hsNorm_tendsto (n : ℕ) :
    Tendsto (fun V : OrthogonalMatrix n ↦ hsNorm (orthogonalLocalLogMatrix V))
      (nhds 1) (nhds 0) := by
  have h := (continuous_hsNorm n).tendsto (0 : Mat n)
  have hc := h.comp (orthogonalLocalLogMatrix_tendsto n)
  have hz : hsNorm (0 : Mat n) = 0 := by
    simp [hsNorm, hsNormSq, hsInner]
  rw [hz] at hc
  change Tendsto
    (fun V : OrthogonalMatrix n ↦ hsNorm (orthogonalLocalLogMatrix V))
    (nhds 1) (nhds 0) at hc
  exact hc

theorem eventually_exists_small_skew_log (n : ℕ) :
    ∀ᶠ V in nhds (1 : OrthogonalMatrix n),
      ∃ A : SkewMatrix n,
        skewExp A = V ∧ hsNorm A.1 = hsNorm (orthogonalLocalLogMatrix V) := by
  filter_upwards [eventually_exp_orthogonalLocalLogMatrix n,
    eventually_orthogonalLocalLogMatrix_skew n] with V hVexp hVskew
  let A : SkewMatrix n := ⟨orthogonalLocalLogMatrix V, hVskew⟩
  refine ⟨A, ?_, rfl⟩
  apply Subtype.ext
  exact hVexp

/-- Near the identity, the intrinsic exponential-chain distance is bounded by
the norm of the local logarithm. -/
theorem eventually_skewIntrinsicNNDist_one_le_localLog (n : ℕ) :
    ∀ᶠ V in nhds (1 : OrthogonalMatrix n),
      (skewIntrinsicNNDist 1 V : ℝ) ≤ hsNorm (orthogonalLocalLogMatrix V) := by
  filter_upwards [eventually_exists_small_skew_log n] with V hV
  obtain ⟨A, hAexp, hAnorm⟩ := hV
  have h := skewIntrinsicNNDist_skewExp_mul_le A (1 : OrthogonalMatrix n)
  have h' : skewIntrinsicNNDist 1 V ≤
      ⟨hsNorm (orthogonalLocalLogMatrix V), hsNorm_nonneg _⟩ := by
    simpa [hAexp, hAnorm] using h
  exact_mod_cast h'

/-- The intrinsic exponential-chain distance induces no finer topology than
the ambient matrix topology at the identity. -/
theorem skewIntrinsicNNDist_one_tendsto (n : ℕ) :
    Tendsto (fun V : OrthogonalMatrix n ↦ (skewIntrinsicNNDist 1 V : ℝ))
      (nhds 1) (nhds 0) := by
  apply squeeze_zero'
  · exact Eventually.of_forall fun V ↦
      NNReal.coe_nonneg (skewIntrinsicNNDist 1 V)
  · exact eventually_skewIntrinsicNNDist_one_le_localLog n
  · exact orthogonalLocalLog_hsNorm_tendsto n

end RotationMixing
