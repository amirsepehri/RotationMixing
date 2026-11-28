import RotationMixing.SharpSweepLipschitz
import RotationMixing.IntrinsicGeometry
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.NormDet

open Matrix
open scoped Matrix.Norms.L2Operator

namespace RotationMixing

noncomputable section




theorem wedge_sq_of_orthonormal {n : ℕ} {u v : Fin n → ℝ}
    (huu : u ⬝ᵥ u = 1) (hvv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) :
    wedge u v * wedge u v =
      -(Matrix.vecMulVec u u + Matrix.vecMulVec v v) := by
  simp [wedge, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.vecMulVec_mul_vecMulVec, huu, hvv, huv, dotProduct_comm]
  module

theorem wedge_cube_of_orthonormal {n : ℕ} {u v : Fin n → ℝ}
    (huu : u ⬝ᵥ u = 1) (hvv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) :
    wedge u v * wedge u v * wedge u v = -(wedge u v) := by
  rw [wedge_sq_of_orthonormal huu hvv huv]
  rw [neg_mul]
  congr 1
  simp [wedge, Matrix.add_mul, Matrix.mul_sub,
    Matrix.vecMulVec_mul_vecMulVec, huu, hvv, huv, dotProduct_comm]

def planeRotationFormula {n : ℕ} (W : Mat n) (t : ℝ) : Mat n :=
  1 + Real.sin t • W + (1 - Real.cos t) • (W * W)

theorem matrixHasDerivAt_planeRotationFormula {n : ℕ} (W : Mat n)
    (hW3 : W * W * W = -W) (t : ℝ) :
    MatrixHasDerivAt (planeRotationFormula W) (planeRotationFormula W t * W) t := by
  have hvel : planeRotationFormula W t * W =
      Real.cos t • W + Real.sin t • (W * W) := by
    simp only [planeRotationFormula, Matrix.add_mul, one_mul, smul_mul_assoc]
    rw [hW3]
    module
  rw [hvel]
  intro i j
  simp only [planeRotationFormula, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply]
  have hraw : HasDerivAt
      (fun s : ℝ => (if i = j then 1 else 0) + Real.sin s * W i j +
        (1 - Real.cos s) * (W * W) i j)
      ((0 + Real.cos t * W i j) + (0 - -Real.sin t) * (W * W) i j) t := by
    exact ((hasDerivAt_const t (if i = j then (1 : ℝ) else 0)).add
      ((Real.hasDerivAt_sin t).mul_const (W i j))).add
      (((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).mul_const
        ((W * W) i j))
  have h : HasDerivAt
      (fun s : ℝ => (if i = j then 1 else 0) + Real.sin s * W i j +
        (1 - Real.cos s) * (W * W) i j)
      (Real.cos t * W i j + Real.sin t * (W * W) i j) t :=
    hraw.congr_deriv (by ring)
  simpa only [smul_eq_mul] using And.intro h.differentiableAt h.deriv

theorem exp_smul_eq_planeRotationFormula {n : ℕ} (W : Mat n)
    (hW3 : W * W * W = -W) (t : ℝ) :
    NormedSpace.exp (t • W) = planeRotationFormula W t := by
  let f : ℝ → Mat n := fun s => NormedSpace.exp ((-s) • W) * planeRotationFormula W s
  have hf : ∀ s, MatrixHasDerivAt f 0 s := by
    intro s
    have hexp : MatrixHasDerivAt (fun r : ℝ => NormedSpace.exp ((-r) • W))
        (-(NormedSpace.exp ((-s) • W) * W)) s := by
      intro i j
      have hbase : HasDerivAt (fun q : ℝ => NormedSpace.exp (q • W))
          (NormedSpace.exp ((-s) • W) * W) (-s) :=
        hasDerivAt_exp_smul_const W (-s)
      have hneg : HasDerivAt (fun r : ℝ => -r) (-1) s := hasDerivAt_neg s
      have h := hbase.scomp s hneg
      let ev : Mat n →L[ℝ] ℝ :=
        (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
      have h' : HasDerivAt (fun r : ℝ => NormedSpace.exp ((-r) • W) i j)
          (-(NormedSpace.exp ((-s) • W) * W) i j) s := by
        simpa only [Function.comp_def, ev, LinearMap.coe_toContinuousLinearMap',
          Matrix.entryLinearMap_apply, one_smul, neg_smul, Matrix.smul_apply,
          Matrix.neg_apply] using ev.hasFDerivAt.comp_hasDerivAt s h
      exact ⟨h'.differentiableAt, h'.deriv⟩
    have hform := matrixHasDerivAt_planeRotationFormula W hW3 s
    have hmul := hexp.mul hform
    convert hmul using 1
    simp only [Matrix.neg_mul, Matrix.add_apply, Matrix.zero_apply]
    have hcomm : W * planeRotationFormula W s = planeRotationFormula W s * W := by
      simp [planeRotationFormula, Matrix.mul_add, Matrix.add_mul, smul_mul_assoc,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    have heq : NormedSpace.exp ((-s) • W) * W * planeRotationFormula W s =
        NormedSpace.exp ((-s) • W) * (planeRotationFormula W s * W) := by
      rw [Matrix.mul_assoc, hcomm]
    rw [heq]
    abel
  have hconstM : f t = f 0 := by
    ext i j
    have hdiff : Differentiable ℝ (fun s => f s i j) := fun s => (hf s i j).1
    have hderiv : ∀ s, deriv (fun r => f r i j) s = 0 := fun s => (hf s i j).2
    exact is_const_of_deriv_eq_zero hdiff hderiv t 0
  have hf0 : f 0 = 1 := by simp [f, planeRotationFormula]
  have hft : NormedSpace.exp ((-t) • W) * planeRotationFormula W t = 1 := by
    exact hconstM.trans hf0
  calc
    NormedSpace.exp (t • W) =
        NormedSpace.exp (t • W) *
          (NormedSpace.exp ((-t) • W) * planeRotationFormula W t) := by rw [hft, mul_one]
    _ = (NormedSpace.exp (t • W) * NormedSpace.exp ((-t) • W)) *
          planeRotationFormula W t := by rw [Matrix.mul_assoc]
    _ = planeRotationFormula W t := by
      rw [← Matrix.exp_add_of_commute]
      · simp
      · exact ((Commute.refl W).smul_left t).smul_right (-t)

/-- Reflection through the hyperplane normal to a unit vector. -/
def unitHyperplaneReflection {n : ℕ} (u : Fin n → ℝ) : Mat n :=
  1 - 2 • Matrix.vecMulVec u u

theorem unitHyperplaneReflection_neg {n : ℕ} (u : Fin n → ℝ) :
    unitHyperplaneReflection (-u) = unitHyperplaneReflection u := by
  simp [unitHyperplaneReflection, Matrix.vecMulVec]

theorem unitHyperplaneReflection_mul_decomposition {n : ℕ}
    {a e b : Fin n → ℝ} {alpha c s : ℝ}
    (haa : a ⬝ᵥ a = 1) (hee : e ⬝ᵥ e = 1) (hae : a ⬝ᵥ e = 0)
    (hb : b = c • a + s • e) (hc : c = Real.cos alpha)
    (hs : s = Real.sin alpha) :
    unitHyperplaneReflection a * unitHyperplaneReflection b =
      planeRotationFormula (wedge a e) (2 * alpha) := by
  subst b
  subst c
  subst s
  have hbb : Matrix.vecMulVec
        (Real.cos alpha • a + Real.sin alpha • e)
        (Real.cos alpha • a + Real.sin alpha • e) =
      (Real.cos alpha) ^ 2 • Matrix.vecMulVec a a +
      (Real.cos alpha * Real.sin alpha) • Matrix.vecMulVec a e +
      (Real.cos alpha * Real.sin alpha) • Matrix.vecMulVec e a +
      (Real.sin alpha) ^ 2 • Matrix.vecMulVec e e := by
    ext i j
    simp [Matrix.vecMulVec]
    ring
  rw [planeRotationFormula, wedge_sq_of_orthonormal haa hee hae]
  unfold unitHyperplaneReflection
  rw [hbb]
  simp only [Matrix.mul_sub, Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.vecMulVec_mul_vecMulVec, haa, hee, hae]
  simp only [one_smul, zero_smul, smul_zero, add_zero, mul_zero, mul_one]
  rw [Real.sin_two_mul, Real.cos_two_mul]
  have hsq : Real.sin alpha ^ 2 = 1 - Real.cos alpha ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq alpha]
  rw [hsq]
  ext i j
  simp [wedge, Matrix.vecMulVec]
  ring

theorem pair_unitHyperplaneReflection_is_exp {n : ℕ}
    {a e b : Fin n → ℝ} {alpha c s : ℝ}
    (haa : a ⬝ᵥ a = 1) (hee : e ⬝ᵥ e = 1) (hae : a ⬝ᵥ e = 0)
    (hb : b = c • a + s • e) (hc : c = Real.cos alpha)
    (hs : s = Real.sin alpha) :
    NormedSpace.exp ((2 * alpha) • wedge a e) =
      unitHyperplaneReflection a * unitHyperplaneReflection b := by
  rw [exp_smul_eq_planeRotationFormula (wedge a e)
      (wedge_cube_of_orthonormal haa hee hae)]
  exact (unitHyperplaneReflection_mul_decomposition haa hee hae hb hc hs).symm

theorem orthogonalLog_hsNormSq_smul {n : ℕ} (r : ℝ) (A : Mat n) :
    hsNormSq (r • A) = r ^ 2 * hsNormSq A := by
  simp only [hsNormSq, hsInner_smul_left, hsInner_smul_right]
  ring

theorem hsNormSq_wedge_of_orthonormal {n : ℕ} {u v : Fin n → ℝ}
    (huu : u ⬝ᵥ u = 1) (hvv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) :
    hsNormSq (wedge u v) = 1 := by
  rw [hsNormSq, hsInner_wedge_wedge, huu, hvv, huv]
  rw [dotProduct_comm v u, huv]
  norm_num

theorem unitHyperplaneReflection_sq {n : ℕ} {u : Fin n → ℝ}
    (huu : u ⬝ᵥ u = 1) :
    unitHyperplaneReflection u * unitHyperplaneReflection u = 1 := by
  let P : Mat n := Matrix.vecMulVec u u
  have hP : P * P = P := by
    simp [P, Matrix.vecMulVec_mul_vecMulVec, huu]
  change (1 - 2 • P) * (1 - 2 • P) = 1
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
    smul_mul_assoc, Matrix.mul_smul, hP]
  module

theorem pair_unitHyperplaneReflection_exists_exp_of_nonneg {n : ℕ}
    {a b : Fin n → ℝ} (haa : a ⬝ᵥ a = 1) (hbb : b ⬝ᵥ b = 1)
    (hab_nonneg : 0 ≤ a ⬝ᵥ b) :
    ∃ A : Mat n, Aᵀ = -A ∧
      NormedSpace.exp A = unitHyperplaneReflection a * unitHyperplaneReflection b ∧
      hsNormSq A ≤ Real.pi ^ 2 := by
  let c : ℝ := a ⬝ᵥ b
  have hc_nonneg : 0 ≤ c := by simpa [c] using hab_nonneg
  have hdifference : (b - a) ⬝ᵥ (b - a) = 2 - 2 * c := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hbb, haa]
    rw [dotProduct_comm b a]
    simp only [c]
    ring
  have hdifference_nonneg : 0 ≤ (b - a) ⬝ᵥ (b - a) := by
    simp only [dotProduct]
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg ((b - a) i))
  have hc_le_one : c ≤ 1 := by linarith
  by_cases hc_one : c = 1
  · have hdifference_zero : (b - a) ⬝ᵥ (b - a) = 0 := by
      rw [hdifference, hc_one]
      norm_num
    have hba : b = a := by
      have : b - a = 0 := dotProduct_self_eq_zero.mp hdifference_zero
      exact sub_eq_zero.mp this
    subst b
    refine ⟨0, by simp, ?_, ?_⟩
    · simp [unitHyperplaneReflection_sq haa]
    · rw [show hsNormSq (0 : Mat n) = 0 by simp [hsNormSq, hsInner]]
      exact sq_nonneg Real.pi
  · have hc_lt_one : c < 1 := lt_of_le_of_ne hc_le_one hc_one
    let alpha : ℝ := Real.arccos c
    have hc_ge_neg_one : -1 ≤ c := by linarith
    have hcos : Real.cos alpha = c := by
      exact Real.cos_arccos hc_ge_neg_one hc_le_one
    have hinside : 0 < 1 - c ^ 2 := by nlinarith
    have hsin_pos : 0 < Real.sin alpha := by
      simpa only [alpha, Real.sin_arccos] using Real.sqrt_pos.2 hinside
    have hsin_ne : Real.sin alpha ≠ 0 := ne_of_gt hsin_pos
    have hsin_sq : (Real.sin alpha) ^ 2 = 1 - c ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq alpha]
    let q : Fin n → ℝ := b - c • a
    have haq : a ⬝ᵥ q = 0 := by
      change a ⬝ᵥ (b - c • a) = 0
      rw [dotProduct_sub, dotProduct_smul, haa]
      change a ⬝ᵥ b - c * 1 = 0
      rw [show a ⬝ᵥ b = c from rfl]
      ring
    have hqq : q ⬝ᵥ q = 1 - c ^ 2 := by
      change (b - c • a) ⬝ᵥ (b - c • a) = 1 - c ^ 2
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, hbb, haa, smul_eq_mul]
      rw [show a ⬝ᵥ b = c from rfl, dotProduct_comm b a]
      ring
    let e : Fin n → ℝ := (Real.sin alpha)⁻¹ • q
    have hae : a ⬝ᵥ e = 0 := by
      change a ⬝ᵥ ((Real.sin alpha)⁻¹ • q) = 0
      rw [dotProduct_smul, haq]
      simp
    have hee : e ⬝ᵥ e = 1 := by
      change ((Real.sin alpha)⁻¹ • q) ⬝ᵥ ((Real.sin alpha)⁻¹ • q) = 1
      rw [smul_dotProduct, dotProduct_smul, hqq, ← hsin_sq]
      change (Real.sin alpha)⁻¹ * ((Real.sin alpha)⁻¹ * Real.sin alpha ^ 2) = 1
      field_simp
    have hb_decomp : b = c • a + Real.sin alpha • e := by
      change b = c • a + Real.sin alpha • ((Real.sin alpha)⁻¹ • q)
      rw [smul_smul, mul_inv_cancel₀ hsin_ne, one_smul]
      change b = c • a + (b - c • a)
      exact (add_sub_cancel (c • a) b).symm
    let A : Mat n := (2 * alpha) • wedge a e
    refine ⟨A, ?_, ?_, ?_⟩
    · change (((2 * alpha) • wedge a e)ᵀ) = -((2 * alpha) • wedge a e)
      simp [Matrix.transpose_smul, wedge_transpose]
    · exact pair_unitHyperplaneReflection_is_exp haa hee hae hb_decomp
        hcos.symm rfl
    · change hsNormSq ((2 * alpha) • wedge a e) ≤ Real.pi ^ 2
      rw [orthogonalLog_hsNormSq_smul,
        hsNormSq_wedge_of_orthonormal haa hee hae, mul_one]
      have halpha_nonneg : 0 ≤ alpha := Real.arccos_nonneg c
      have halpha_le : alpha ≤ Real.pi / 2 :=
        Real.arccos_le_pi_div_two.2 hc_nonneg
      nlinarith [Real.pi_pos]

theorem pair_unitHyperplaneReflection_exists_exp {n : ℕ}
    {a b : Fin n → ℝ} (haa : a ⬝ᵥ a = 1) (hbb : b ⬝ᵥ b = 1) :
    ∃ A : Mat n, Aᵀ = -A ∧
      NormedSpace.exp A = unitHyperplaneReflection a * unitHyperplaneReflection b ∧
      hsNormSq A ≤ Real.pi ^ 2 := by
  by_cases hab : 0 ≤ a ⬝ᵥ b
  · exact pair_unitHyperplaneReflection_exists_exp_of_nonneg haa hbb hab
  · have hneg : 0 ≤ a ⬝ᵥ (-b) := by
      simp only [dotProduct_neg]
      linarith
    obtain ⟨A, hskew, hexp, hnorm⟩ :=
      pair_unitHyperplaneReflection_exists_exp_of_nonneg haa (by simpa using hbb) hneg
    refine ⟨A, hskew, ?_, hnorm⟩
    simpa only [unitHyperplaneReflection_neg] using hexp

/-- The linear isometry of Euclidean space represented by an orthogonal matrix. -/
def orthogonalMatrixToLinearIsometryEquiv {n : ℕ} (U : OrthogonalMatrix n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := by
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanLin U.1
  have hf_inner : ∀ x y, inner ℝ (f x) (f y) = inner ℝ x y := by
    intro x y
    have horth : U.1ᵀ * U.1 = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.2
    have hadj : LinearMap.adjoint f = Matrix.toEuclideanLin U.1ᵀ := by
      simpa [f] using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint U.1).symm
    calc
      inner ℝ (f x) (f y) = inner ℝ x (LinearMap.adjoint f (f y)) :=
        (LinearMap.adjoint_inner_right f x (f y)).symm
      _ = inner ℝ x ((Matrix.toEuclideanLin (U.1ᵀ * U.1)) y) := by
        rw [hadj]
        congr 1
        change (Matrix.toEuclideanLin U.1ᵀ) ((Matrix.toEuclideanLin U.1) y) =
          (Matrix.toEuclideanLin (U.1ᵀ * U.1)) y
        rw [Matrix.toLpLin_mul]
        rfl
      _ = inner ℝ x y := by rw [horth]; simp
  exact (f.isometryOfInner hf_inner).toLinearIsometryEquiv rfl

theorem toMatrix_orthogonalMatrixToLinearIsometryEquiv {n : ℕ}
    (U : OrthogonalMatrix n) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (orthogonalMatrixToLinearIsometryEquiv U).toLinearMap = U.1 := by
  change LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (Matrix.toEuclideanLin U.1) = U.1
  exact LinearMap.toMatrix_toLin _ _ _

theorem euclidean_unit_coordinates_dot_self {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    (fun i => u i) ⬝ᵥ (fun i => u i) = 1 := by
  have hnorm := EuclideanSpace.real_norm_sq_eq u
  simp only [dotProduct, pow_two] at hnorm ⊢
  nlinarith

theorem toMatrix_hyperplaneReflection_of_unit {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        ((ℝ ∙ u)ᗮ.reflection.toLinearEquiv.toLinearMap) =
      unitHyperplaneReflection (n := n) (fun i : Fin n => u i) := by
  apply Matrix.ext
  intro i j
  rw [LinearMap.toMatrix_apply]
  have hcoe :
      (↑((ℝ ∙ u)ᗮ.reflection.toLinearEquiv) :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
        (↑((ℝ ∙ u)ᗮ.reflection) :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    LinearIsometryEquiv.coe_toLinearEquiv _
  simp only [unitHyperplaneReflection, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply]
  have happ := congrFun hcoe
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis j)
  calc
    _ = ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.repr
        ((ℝ ∙ u)ᗮ.reflection
          ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis j))) i :=
      congrArg (fun z =>
        ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.repr z) i) happ
    _ = (if i = j then 1 else 0) - 2 * (u i * u j) := by
      rw [Submodule.reflection_orthogonal_apply,
        Submodule.reflection_singleton_apply]
      simp [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_right, hu]
      ring
    _ = (if i = j then 1 else 0) - 2 • (u i * u j) := by
      simp

/-- The unit normal associated with a nonzero Euclidean vector. -/
def normalizedReflectionEuclidean {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v

/-- Coordinates of the unit normal associated with a nonzero Euclidean vector. -/
def normalizedReflectionCoordinates {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Fin n → ℝ := fun i => normalizedReflectionEuclidean v i

theorem norm_normalizedReflectionEuclidean {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    ‖normalizedReflectionEuclidean v‖ = 1 := by
  have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  simp [normalizedReflectionEuclidean, norm_smul, hvnorm]

theorem dot_self_normalizedReflectionCoordinates {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    normalizedReflectionCoordinates v ⬝ᵥ normalizedReflectionCoordinates v = 1 := by
  exact euclidean_unit_coordinates_dot_self
    (norm_normalizedReflectionEuclidean hv)

theorem toMatrix_hyperplaneReflection_of_ne_zero {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        ((ℝ ∙ v)ᗮ.reflection.toLinearEquiv.toLinearMap) =
      unitHyperplaneReflection (normalizedReflectionCoordinates v) := by
  have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hinv : IsUnit (‖v‖⁻¹ : ℝ) := isUnit_iff_ne_zero.2 (inv_ne_zero hvnorm)
  have hspan : ℝ ∙ normalizedReflectionEuclidean v = ℝ ∙ v := by
    exact Submodule.span_singleton_smul_eq hinv v
  unfold normalizedReflectionCoordinates
  simpa only [← hspan] using
    toMatrix_hyperplaneReflection_of_unit (normalizedReflectionEuclidean v)
      (norm_normalizedReflectionEuclidean hv)

@[simp]
theorem reflection_top {n : ℕ} :
    (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))).reflection = 1 := by
  ext x
  rw [Submodule.reflection_apply, Submodule.starProjection_top]
  simp
  ring

@[simp]
theorem hyperplaneReflection_zero {n : ℕ} :
    (ℝ ∙ (0 : EuclideanSpace ℝ (Fin n)))ᗮ.reflection = 1 := by
  simpa only [Submodule.span_zero_singleton,
    Submodule.bot_orthogonal_eq_top] using (reflection_top (n := n))

/-- Matrix of a Euclidean linear isometry in the standard orthonormal basis. -/
def matrixOfEuclideanIsometry {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) : Mat n :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis f.toLinearEquiv.toLinearMap

@[simp]
theorem matrixOfEuclideanIsometry_one {n : ℕ} :
    matrixOfEuclideanIsometry
      (1 : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) = 1 := by
  exact LinearMap.toMatrix_one _

theorem matrixOfEuclideanIsometry_mul {n : ℕ}
    (f g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    matrixOfEuclideanIsometry (f * g) =
      matrixOfEuclideanIsometry f * matrixOfEuclideanIsometry g := by
  unfold matrixOfEuclideanIsometry
  rw [← LinearMap.toMatrix_mul]
  congr 1

theorem matrixOfEuclideanIsometry_list_prod {n : ℕ}
    (l : List (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n))) :
    matrixOfEuclideanIsometry l.prod =
      (l.map matrixOfEuclideanIsometry).prod := by
  induction l with
  | nil => simp
  | cons f l ih => simp [matrixOfEuclideanIsometry_mul, ih]

theorem matrixOfEuclideanIsometry_orthogonalMatrix {n : ℕ}
    (U : OrthogonalMatrix n) :
    matrixOfEuclideanIsometry (orthogonalMatrixToLinearIsometryEquiv U) = U.1 :=
  toMatrix_orthogonalMatrixToLinearIsometryEquiv U

theorem matrixOfEuclideanIsometry_hyperplaneReflection {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    matrixOfEuclideanIsometry ((ℝ ∙ v)ᗮ.reflection) =
      unitHyperplaneReflection (normalizedReflectionCoordinates v) :=
  toMatrix_hyperplaneReflection_of_ne_zero hv

/-- Discard the zero vectors from a list of reflection normals. -/
def discardZeroReflectionNormals {n : ℕ} :
    List (EuclideanSpace ℝ (Fin n)) → List (EuclideanSpace ℝ (Fin n))
  | [] => []
  | v :: l => if v = 0 then discardZeroReflectionNormals l
      else v :: discardZeroReflectionNormals l

theorem prod_reflections_discardZero {n : ℕ}
    (l : List (EuclideanSpace ℝ (Fin n))) :
    (discardZeroReflectionNormals l |>.map (fun v => (ℝ ∙ v)ᗮ.reflection)).prod =
      (l.map (fun v => (ℝ ∙ v)ᗮ.reflection)).prod := by
  induction l with
  | nil => simp [discardZeroReflectionNormals]
  | cons v l ih =>
      by_cases hv : v = 0
      · subst v
        simp [discardZeroReflectionNormals, hyperplaneReflection_zero, ih]
      · simp [discardZeroReflectionNormals, hv, ih]

theorem length_discardZeroReflectionNormals_le {n : ℕ}
    (l : List (EuclideanSpace ℝ (Fin n))) :
    (discardZeroReflectionNormals l).length ≤ l.length := by
  induction l with
  | nil => simp [discardZeroReflectionNormals]
  | cons v l ih =>
      by_cases hv : v = 0
      · simp [discardZeroReflectionNormals, hv]
        exact Nat.le.step ih
      · simp [discardZeroReflectionNormals, hv, ih]

theorem ne_zero_of_mem_discardZeroReflectionNormals {n : ℕ}
    {l : List (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ discardZeroReflectionNormals l) : v ≠ 0 := by
  induction l with
  | nil => simp [discardZeroReflectionNormals] at hv
  | cons w l ih =>
      by_cases hw : w = 0
      · have hv' : v ∈ discardZeroReflectionNormals l := by
          simpa [discardZeroReflectionNormals, hw] using hv
        exact ih hv'
      · simp only [discardZeroReflectionNormals, if_neg hw, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact hw
        · exact ih hv

theorem det_unitHyperplaneReflection_normalized {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    (unitHyperplaneReflection (normalizedReflectionCoordinates v)).det = -1 := by
  rw [← matrixOfEuclideanIsometry_hyperplaneReflection hv]
  unfold matrixOfEuclideanIsometry
  rw [LinearMap.det_toMatrix]
  change LinearMap.det ((ℝ ∙ v)ᗮ.reflection.toLinearEquiv.toLinearMap) = -1
  rw [Submodule.det_reflection]
  rw [Submodule.orthogonal_orthogonal]
  rw [finrank_span_singleton hv]
  norm_num

theorem exists_unit_reflection_list_of_orthogonal {n : ℕ}
    (U : OrthogonalMatrix n) :
    ∃ l : List (EuclideanSpace ℝ (Fin n)),
      l.length ≤ n ∧
      (∀ v ∈ l, v ≠ 0) ∧
      (l.map (fun v => unitHyperplaneReflection
        (normalizedReflectionCoordinates v))).prod = U.1 := by
  let phi := orthogonalMatrixToLinearIsometryEquiv U
  obtain ⟨raw, hraw_length, hphi⟩ :=
    LinearIsometryEquiv.reflections_generate_dim phi
  let l := discardZeroReflectionNormals raw
  have hl_length : l.length ≤ n := by
    calc
      l.length ≤ raw.length := length_discardZeroReflectionNormals_le raw
      _ ≤ n := by simpa [phi] using hraw_length
  have hl_ne : ∀ v ∈ l, v ≠ 0 := by
    intro v hv
    exact ne_zero_of_mem_discardZeroReflectionNormals hv
  have hreflections :
      (l.map (fun v => (ℝ ∙ v)ᗮ.reflection)).prod = phi := by
    exact (prod_reflections_discardZero raw).trans hphi.symm
  have hmatrix := congrArg matrixOfEuclideanIsometry hreflections
  rw [matrixOfEuclideanIsometry_list_prod,
    matrixOfEuclideanIsometry_orthogonalMatrix] at hmatrix
  have hmap :
      (l.map (fun v => (ℝ ∙ v)ᗮ.reflection) |>.map
          matrixOfEuclideanIsometry) =
        l.map (fun v => unitHyperplaneReflection
          (normalizedReflectionCoordinates v)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    exact matrixOfEuclideanIsometry_hyperplaneReflection (hl_ne v hv)
  refine ⟨l, hl_length, hl_ne, ?_⟩
  rwa [hmap] at hmatrix

theorem det_prod_unitHyperplaneReflection_normalized {n : ℕ}
    (l : List (EuclideanSpace ℝ (Fin n)))
    (hl : ∀ v ∈ l, v ≠ 0) :
    ((l.map (fun v => unitHyperplaneReflection
      (normalizedReflectionCoordinates v))).prod).det = (-1 : ℝ) ^ l.length := by
  induction l with
  | nil => simp
  | cons v l ih =>
      have hv : v ≠ 0 := hl v (by simp)
      have htail : ∀ w ∈ l, w ≠ 0 := by
        intro w hw
        exact hl w (by simp [hw])
      simp only [List.map_cons, List.prod_cons, Matrix.det_mul,
        det_unitHyperplaneReflection_normalized hv, ih htail,
        List.length_cons, pow_succ]
      ring

theorem even_length_of_unit_reflection_product_det_one {n : ℕ}
    (l : List (EuclideanSpace ℝ (Fin n)))
    (hl : ∀ v ∈ l, v ≠ 0) {U : Mat n}
    (hprod : (l.map (fun v => unitHyperplaneReflection
      (normalizedReflectionCoordinates v))).prod = U)
    (hdet : U.det = 1) : Even l.length := by
  apply (neg_one_pow_eq_one_iff_even (R := ℝ) (by norm_num)).mp
  rw [← det_prod_unitHyperplaneReflection_normalized l hl, hprod, hdet]

theorem exists_skew_exp_chain_for_even_reflections {n : ℕ}
    (l : List (EuclideanSpace ℝ (Fin n)))
    (hl : ∀ v ∈ l, v ≠ 0) (heven : Even l.length) :
    ∃ As : List (Mat n),
      As.length = l.length / 2 ∧
      (∀ A ∈ As, Aᵀ = -A ∧ hsNormSq A ≤ Real.pi ^ 2) ∧
      (As.map NormedSpace.exp).prod =
        (l.map (fun v => unitHyperplaneReflection
          (normalizedReflectionCoordinates v))).prod := by
  induction l using List.twoStepInduction with
  | nil =>
      exact ⟨[], by simp, by simp, by simp⟩
  | singleton a =>
      exfalso
      rcases heven with ⟨k, hk⟩
      simp only [List.length_cons, List.length_nil] at hk
      omega
  | cons_cons a b rest ih _ =>
      have ha : a ≠ 0 := hl a (by simp)
      have hb : b ≠ 0 := hl b (by simp)
      have hrest : ∀ v ∈ rest, v ≠ 0 := by
        intro v hv
        exact hl v (by simp [hv])
      have hrest_even : Even rest.length := by
        rcases heven with ⟨k, hk⟩
        refine ⟨k - 1, ?_⟩
        simp only [List.length_cons] at hk
        omega
      obtain ⟨As, hAs_length, hAs, hAs_prod⟩ := ih hrest hrest_even
      obtain ⟨A, hA_skew, hA_exp, hA_norm⟩ :=
        pair_unitHyperplaneReflection_exists_exp
          (dot_self_normalizedReflectionCoordinates ha)
          (dot_self_normalizedReflectionCoordinates hb)
      refine ⟨A :: As, ?_, ?_, ?_⟩
      · simp only [List.length_cons]
        rw [hAs_length]
        omega
      · intro X hX
        simp only [List.mem_cons] at hX
        rcases hX with rfl | hX
        · exact ⟨hA_skew, hA_norm⟩
        · exact hAs X hX
      · simp only [List.map_cons, List.prod_cons]
        rw [hA_exp, hAs_prod]
        rw [Matrix.mul_assoc]

theorem sum_hsNormSq_le_pi_sq_mul_length {n : ℕ} (As : List (Mat n))
    (hAs : ∀ A ∈ As, hsNormSq A ≤ Real.pi ^ 2) :
    (As.map hsNormSq).sum ≤ Real.pi ^ 2 * (As.length : ℝ) := by
  induction As with
  | nil => simp
  | cons A As ih =>
      have hA := hAs A (by simp)
      have htail : ∀ B ∈ As, hsNormSq B ≤ Real.pi ^ 2 := by
        intro B hB
        exact hAs B (by simp [hB])
      have hi := ih htail
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one]
      nlinarith [sq_nonneg Real.pi]

/-- Sharp Cartan--Dieudonne exponential-chain form of the real spectral bound.

The list has at most `floor (n / 2)` skew generators, each of squared
Hilbert--Schmidt size at most `pi^2`; their exponentials multiply to `U`, and
the total squared angle budget is at most `pi^2 floor (n / 2)`.
-/
theorem exists_skew_exp_chain_of_det_one {n : ℕ} (U : OrthogonalMatrix n)
    (hdet : U.1.det = 1) :
    ∃ As : List (Mat n),
      As.length ≤ n / 2 ∧
      (∀ A ∈ As, Aᵀ = -A ∧ hsNormSq A ≤ Real.pi ^ 2) ∧
      (As.map NormedSpace.exp).prod = U.1 ∧
      (As.map hsNormSq).sum ≤ Real.pi ^ 2 * (↑(n / 2) : ℝ) := by
  obtain ⟨l, hl_length, hl_ne, hl_prod⟩ :=
    exists_unit_reflection_list_of_orthogonal U
  have hl_even : Even l.length :=
    even_length_of_unit_reflection_product_det_one l hl_ne hl_prod hdet
  obtain ⟨As, hAs_length, hAs, hAs_prod⟩ :=
    exists_skew_exp_chain_for_even_reflections l hl_ne hl_even
  have hAs_length_le : As.length ≤ n / 2 := by
    rw [hAs_length]
    exact Nat.div_le_div_right hl_length
  have hsum_length :
      (As.map hsNormSq).sum ≤ Real.pi ^ 2 * (As.length : ℝ) :=
    sum_hsNormSq_le_pi_sq_mul_length As (fun A hA => (hAs A hA).2)
  have hlength_real : (As.length : ℝ) ≤ (↑(n / 2) : ℝ) := by
    exact_mod_cast hAs_length_le
  have hsum :
      (As.map hsNormSq).sum ≤ Real.pi ^ 2 * (↑(n / 2) : ℝ) :=
    hsum_length.trans (mul_le_mul_of_nonneg_left hlength_real (sq_nonneg Real.pi))
  exact ⟨As, hAs_length_le, hAs, hAs_prod.trans hl_prod, hsum⟩

/-- Equal-determinant orthogonal matrices are connected by a finite chain of
skew exponentials. -/
theorem exists_expChain_of_det_eq {n : ℕ} (U V : OrthogonalMatrix n)
    (hdet : U.1.det = V.1.det) : Nonempty (ExpChain U V) := by
  let R : OrthogonalMatrix n := V * U⁻¹
  have hUorth : U.1.transpose * U.1 = 1 := by
    exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.2
  have hUdet_sq : U.1.det * U.1.det = 1 := by
    have h := congrArg Matrix.det hUorth
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using h
  have hRdet : R.1.det = 1 := by
    change (V.1 * U.1.transpose).det = 1
    rw [Matrix.det_mul, Matrix.det_transpose, ← hdet]
    exact hUdet_sq
  obtain ⟨As, _, hAs, hprod, _⟩ := exists_skew_exp_chain_of_det_one R hRdet
  let steps : List (SkewMatrix n) := As.attach.map fun A =>
    ⟨A.1, (hAs A.1 A.2).1⟩
  refine ⟨⟨steps, ?_⟩⟩
  apply Subtype.ext
  change (skewExpProduct steps).1 * U.1 = V.1
  have hcoe : (skewExpProduct steps).1 =
      (steps.map (fun A => NormedSpace.exp A.1)).prod := by
    unfold skewExpProduct
    rw [SubmonoidClass.coe_list_prod, List.map_map]
    rfl
  rw [hcoe]
  have hsteps : steps.map (fun A => NormedSpace.exp A.1) =
      As.map NormedSpace.exp := by
    simp [steps]
  rw [hsteps, hprod]
  change (V.1 * U.1.transpose) * U.1 = V.1
  rw [Matrix.mul_assoc, hUorth, Matrix.mul_one]

/-! ### Spectral groundwork for a single sharp logarithm -/

section SymmetricSkewDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The self-adjoint real part `(e + e⁻¹) / 2` of an isometry. -/
def isometrySymmetricPart (e : E ≃ₗᵢ[ℝ] E) : E →ₗ[ℝ] E :=
  (2 : ℝ)⁻¹ • (e.toLinearEquiv.toLinearMap + e.symm.toLinearEquiv.toLinearMap)

/-- The skew-adjoint real part `(e - e⁻¹) / 2` of an isometry. -/
def isometrySkewPart (e : E ≃ₗᵢ[ℝ] E) : E →ₗ[ℝ] E :=
  (2 : ℝ)⁻¹ • (e.toLinearEquiv.toLinearMap - e.symm.toLinearEquiv.toLinearMap)

theorem isometrySymmetricPart_add_skewPart (e : E ≃ₗᵢ[ℝ] E) (x : E) :
    isometrySymmetricPart e x + isometrySkewPart e x = e x := by
  simp [isometrySymmetricPart, isometrySkewPart]
  module

theorem isometrySymmetricPart_sub_skewPart (e : E ≃ₗᵢ[ℝ] E) (x : E) :
    isometrySymmetricPart e x - isometrySkewPart e x = e.symm x := by
  simp [isometrySymmetricPart, isometrySkewPart]
  module

theorem inner_isometry_apply (e : E ≃ₗᵢ[ℝ] E) (x y : E) :
    inner ℝ (e x) y = inner ℝ x (e.symm y) := by
  rw [← e.inner_map_map x (e.symm y)]
  simp

theorem inner_isometry_symm_apply (e : E ≃ₗᵢ[ℝ] E) (x y : E) :
    inner ℝ (e.symm x) y = inner ℝ x (e y) := by
  rw [← e.symm.inner_map_map x (e y)]
  simp

theorem isometrySymmetricPart_isSymmetric (e : E ≃ₗᵢ[ℝ] E) :
    (isometrySymmetricPart e).IsSymmetric := by
  intro x y
  change inner ℝ ((2 : ℝ)⁻¹ • (e x + e.symm x)) y =
    inner ℝ x ((2 : ℝ)⁻¹ • (e y + e.symm y))
  simp only [inner_smul_left, inner_add_left, inner_smul_right, inner_add_right,
    conj_trivial]
  rw [inner_isometry_apply e x y, inner_isometry_symm_apply e x y]
  ring

theorem inner_isometrySkewPart_apply (e : E ≃ₗᵢ[ℝ] E) (x y : E) :
    inner ℝ (isometrySkewPart e x) y =
      -inner ℝ x (isometrySkewPart e y) := by
  change inner ℝ ((2 : ℝ)⁻¹ • (e x - e.symm x)) y =
    -inner ℝ x ((2 : ℝ)⁻¹ • (e y - e.symm y))
  simp only [inner_smul_left, inner_sub_left, inner_smul_right, inner_sub_right,
    conj_trivial]
  rw [inner_isometry_apply e x y, inner_isometry_symm_apply e x y]
  ring

theorem isometrySymmetricPart_skewPart_commute_apply
    (e : E ≃ₗᵢ[ℝ] E) (x : E) :
    isometrySymmetricPart e (isometrySkewPart e x) =
      isometrySkewPart e (isometrySymmetricPart e x) := by
  simp [isometrySymmetricPart, isometrySkewPart]
  module

theorem isometrySkewPart_sq_apply (e : E ≃ₗᵢ[ℝ] E) (x : E) :
    isometrySkewPart e (isometrySkewPart e x) =
      isometrySymmetricPart e (isometrySymmetricPart e x) - x := by
  simp [isometrySymmetricPart, isometrySkewPart]
  module

theorem isometrySkewPart_preserves_symmetric_eigenvector
    (e : E ≃ₗᵢ[ℝ] E) (c : ℝ) (x : E)
    (hx : isometrySymmetricPart e x = c • x) :
    isometrySymmetricPart e (isometrySkewPart e x) =
      c • isometrySkewPart e x := by
  rw [isometrySymmetricPart_skewPart_commute_apply, hx, map_smul]

/-- On the `c`-eigenspace of `(e + e⁻¹) / 2`, the squared norm of
`(e - e⁻¹) / 2` is exactly `(1-c²)` times the squared norm. -/
theorem isometrySkewPart_norm_sq_on_symmetric_eigenvector
    (e : E ≃ₗᵢ[ℝ] E) (c : ℝ) (x : E)
    (hx : isometrySymmetricPart e x = c • x) :
    inner ℝ (isometrySkewPart e x) (isometrySkewPart e x) =
      (1 - c ^ 2) * inner ℝ x x := by
  rw [inner_isometrySkewPart_apply, isometrySkewPart_sq_apply, hx, map_smul, hx]
  simp only [inner_sub_right, inner_smul_right]
  ring

theorem symmetricPart_eigenvalue_mem_Icc (e : E ≃ₗᵢ[ℝ] E) (c : ℝ) (x : E)
    (hx : isometrySymmetricPart e x = c • x) (hx0 : x ≠ 0) :
    c ∈ Set.Icc (-1 : ℝ) 1 := by
  have hnorm := isometrySkewPart_norm_sq_on_symmetric_eigenvector e c x hx
  have hK : 0 ≤ inner ℝ (isometrySkewPart e x) (isometrySkewPart e x) :=
    real_inner_self_nonneg
  have hxpos : 0 < inner ℝ x x := real_inner_self_pos.mpr hx0
  have hc2 : 0 ≤ 1 - c ^ 2 :=
    nonneg_of_mul_nonneg_left (hnorm ▸ hK) hxpos
  constructor <;> nlinarith

theorem isometrySkewPart_eq_zero_of_symmetric_eigenvalue_sq_eq_one
    (e : E ≃ₗᵢ[ℝ] E) (c : ℝ) (x : E)
    (hx : isometrySymmetricPart e x = c • x) (hc : c ^ 2 = 1) :
    isometrySkewPart e x = 0 := by
  rw [← @inner_self_eq_zero ℝ E]
  rw [isometrySkewPart_norm_sq_on_symmetric_eigenvector e c x hx, hc]
  ring

theorem isometry_apply_of_symmetricPart_eigenvector
    (e : E ≃ₗᵢ[ℝ] E) (c : ℝ) (x : E)
    (hx : isometrySymmetricPart e x = c • x) :
    e x = c • x + isometrySkewPart e x := by
  rw [← hx, ← isometrySymmetricPart_add_skewPart]

theorem isometry_apply_of_symmetricPart_eigenvalue_one
    (e : E ≃ₗᵢ[ℝ] E) (x : E)
    (hx : isometrySymmetricPart e x = x) : e x = x := by
  have hK := isometrySkewPart_eq_zero_of_symmetric_eigenvalue_sq_eq_one
    e 1 x (by simpa using hx) (by norm_num)
  rw [isometry_apply_of_symmetricPart_eigenvector e 1 x (by simpa using hx), hK]
  simp

theorem isometry_apply_of_symmetricPart_eigenvalue_neg_one
    (e : E ≃ₗᵢ[ℝ] E) (x : E)
    (hx : isometrySymmetricPart e x = -x) : e x = -x := by
  have hK := isometrySkewPart_eq_zero_of_symmetric_eigenvalue_sq_eq_one
    e (-1) x (by simpa using hx) (by norm_num)
  rw [isometry_apply_of_symmetricPart_eigenvector e (-1) x (by simpa using hx), hK]
  simp

theorem isometrySymmetricPart_eigenvalues_mem_Icc
    [FiniteDimensional ℝ E] {n : ℕ} (e : E ≃ₗᵢ[ℝ] E)
    (hn : Module.finrank ℝ E = n) (i : Fin n) :
    (isometrySymmetricPart_isSymmetric e).eigenvalues hn i ∈
      Set.Icc (-1 : ℝ) 1 := by
  apply symmetricPart_eigenvalue_mem_Icc e _
    ((isometrySymmetricPart_isSymmetric e).eigenvectorBasis hn i)
  · exact (isometrySymmetricPart_isSymmetric e).apply_eigenvectorBasis hn i
  · exact ((isometrySymmetricPart_isSymmetric e).eigenvectorBasis hn).orthonormal.ne_zero i

/-- The skew part restricted to a symmetric-part eigenspace.  Commutation of
the two parts makes this restriction well-defined. -/
def isometrySkewPartOnEigenspace (e : E ≃ₗᵢ[ℝ] E) (c : ℝ) :
    Module.End.eigenspace (isometrySymmetricPart e) c →ₗ[ℝ]
      Module.End.eigenspace (isometrySymmetricPart e) c where
  toFun x := ⟨isometrySkewPart e x, by
    rw [Module.End.mem_eigenspace_iff]
    exact isometrySkewPart_preserves_symmetric_eigenvector e c x
      (Module.End.mem_eigenspace_iff.mp x.2)⟩
  map_add' x y := by ext; exact map_add _ _ _
  map_smul' r x := by ext; exact map_smul _ _ _

@[simp]
theorem isometrySkewPartOnEigenspace_apply_coe
    (e : E ≃ₗᵢ[ℝ] E) (c : ℝ)
    (x : Module.End.eigenspace (isometrySymmetricPart e) c) :
    (isometrySkewPartOnEigenspace e c x : E) = isometrySkewPart e x := rfl

theorem isometrySkewPartOnEigenspace_sq_apply
    (e : E ≃ₗᵢ[ℝ] E) (c : ℝ)
    (x : Module.End.eigenspace (isometrySymmetricPart e) c) :
    isometrySkewPartOnEigenspace e c (isometrySkewPartOnEigenspace e c x) =
      -(1 - c ^ 2) • x := by
  ext
  rw [isometrySkewPartOnEigenspace_apply_coe,
    isometrySkewPartOnEigenspace_apply_coe, isometrySkewPart_sq_apply]
  have hx : isometrySymmetricPart e (x : E) = c • x :=
    Module.End.mem_eigenspace_iff.mp x.2
  rw [hx, map_smul, hx]
  simp only [smul_smul, Submodule.coe_smul]
  module

/-- On an interior eigenspace (`-1 < c < 1`), normalizing the skew part gives
the canonical orthogonal complex structure. -/
def isometryComplexStructureOnEigenspace (e : E ≃ₗᵢ[ℝ] E) (c : ℝ) :
    Module.End.eigenspace (isometrySymmetricPart e) c →ₗ[ℝ]
      Module.End.eigenspace (isometrySymmetricPart e) c :=
  (Real.sqrt (1 - c ^ 2))⁻¹ • isometrySkewPartOnEigenspace e c

@[simp]
theorem isometryComplexStructureOnEigenspace_apply
    (e : E ≃ₗᵢ[ℝ] E) (c : ℝ)
    (x : Module.End.eigenspace (isometrySymmetricPart e) c) :
    isometryComplexStructureOnEigenspace e c x =
      (Real.sqrt (1 - c ^ 2))⁻¹ • isometrySkewPartOnEigenspace e c x := rfl

theorem isometryComplexStructureOnEigenspace_sq_apply
    (e : E ≃ₗᵢ[ℝ] E) (c : ℝ) (hc : c ∈ Set.Ioo (-1 : ℝ) 1)
    (x : Module.End.eigenspace (isometrySymmetricPart e) c) :
    isometryComplexStructureOnEigenspace e c
        (isometryComplexStructureOnEigenspace e c x) = -x := by
  have hq : 0 < 1 - c ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hc.2) (by linarith [hc.1] : 0 < 1 + c)]
  have hs : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.2 hq
  rw [isometryComplexStructureOnEigenspace_apply,
    isometryComplexStructureOnEigenspace_apply, map_smul,
    isometrySkewPartOnEigenspace_sq_apply]
  rw [smul_smul, smul_smul]
  have hs2 : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt hq.le
  have hs0 : Real.sqrt (1 - c ^ 2) ≠ 0 := ne_of_gt hs
  have hscalar : (Real.sqrt (1 - c ^ 2))⁻¹ *
      (Real.sqrt (1 - c ^ 2))⁻¹ * -(1 - c ^ 2) = -1 := by
    field_simp [hs0]
    nlinarith [hs2]
  rw [hscalar]
  simp

theorem isometryComplexStructureOnEigenspace_skew_inner
    (e : E ≃ₗᵢ[ℝ] E) (c : ℝ)
    (x y : Module.End.eigenspace (isometrySymmetricPart e) c) :
    inner ℝ (isometryComplexStructureOnEigenspace e c x) y =
      -inner ℝ x (isometryComplexStructureOnEigenspace e c y) := by
  change inner ℝ ((Real.sqrt (1 - c ^ 2))⁻¹ • isometrySkewPart e (x : E)) (y : E) =
    -inner ℝ (x : E) ((Real.sqrt (1 - c ^ 2))⁻¹ • isometrySkewPart e (y : E))
  simp only [inner_smul_left, inner_smul_right, conj_trivial]
  rw [inner_isometrySkewPart_apply]
  ring

theorem even_finrank_of_endomorphism_sq_eq_neg_one
    {F : Type*} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (J : F →ₗ[ℝ] F) (hJ : J * J = -(1 : F →ₗ[ℝ] F)) :
    Even (Module.finrank ℝ F) := by
  by_contra hodd
  have hodd' : Odd (Module.finrank ℝ F) := Nat.not_even_iff_odd.mp hodd
  have hd := congrArg LinearMap.det hJ
  have hneg : -(1 : F →ₗ[ℝ] F) = (-1 : ℝ) • (1 : F →ₗ[ℝ] F) := by
    simp
  rw [hneg, LinearMap.det_smul] at hd
  simp only [map_mul, map_one, mul_one] at hd
  rw [hodd'.neg_one_pow] at hd
  have hsquare : 0 ≤ LinearMap.det J * LinearMap.det J := mul_self_nonneg _
  nlinarith

theorem isometryComplexStructureOnEigenspace_inner_map_map
    (e : E ≃ₗᵢ[ℝ] E) (c : ℝ) (hc : c ∈ Set.Ioo (-1 : ℝ) 1)
    (x y : Module.End.eigenspace (isometrySymmetricPart e) c) :
    inner ℝ (isometryComplexStructureOnEigenspace e c x)
        (isometryComplexStructureOnEigenspace e c y) = inner ℝ x y := by
  rw [isometryComplexStructureOnEigenspace_skew_inner,
    isometryComplexStructureOnEigenspace_sq_apply e c hc]
  simp

/-- Every interior eigenspace is even-dimensional: its normalized skew part
squares to `-1`. -/
theorem isometrySymmetricPart_interior_eigenspace_finrank_even
    [FiniteDimensional ℝ E] (e : E ≃ₗᵢ[ℝ] E) (c : ℝ)
    (hc : c ∈ Set.Ioo (-1 : ℝ) 1) :
    Even (Module.finrank ℝ
      (Module.End.eigenspace (isometrySymmetricPart e) c)) := by
  apply even_finrank_of_endomorphism_sq_eq_neg_one
    (isometryComplexStructureOnEigenspace e c)
  apply LinearMap.ext
  intro x
  change isometryComplexStructureOnEigenspace e c
    (isometryComplexStructureOnEigenspace e c x) = -x
  exact isometryComplexStructureOnEigenspace_sq_apply e c hc x

end SymmetricSkewDecomposition

section BanachCircleExponential

variable {𝔄 : Type*} [NormedRing 𝔄] [NormedAlgebra ℝ 𝔄] [CompleteSpace 𝔄]

/-- The cosine--sine formula associated to an element squaring to `-1`. -/
def circleExpFormula (J : 𝔄) (t : ℝ) : 𝔄 :=
  Real.cos t • 1 + Real.sin t • J

omit [CompleteSpace 𝔄] in
theorem hasDerivAt_circleExpFormula (J : 𝔄) (hJ : J * J = -1) (t : ℝ) :
    HasDerivAt (circleExpFormula J) (circleExpFormula J t * J) t := by
  have h := ((Real.hasDerivAt_cos t).smul_const (1 : 𝔄)).add
    ((Real.hasDerivAt_sin t).smul_const J)
  have hvel : (-Real.sin t) • (1 : 𝔄) + Real.cos t • J =
      circleExpFormula J t * J := by
    simp only [circleExpFormula, add_mul, smul_mul_assoc, one_mul, hJ,
      smul_neg]
    module
  exact h.congr_deriv hvel

/-- The Banach-algebra exponential of an element squaring to `-1` is given by
the usual cosine--sine formula. -/
theorem exp_smul_of_sq_eq_neg_one (J : 𝔄) (hJ : J * J = -1) (t : ℝ) :
    NormedSpace.exp (t • J) = circleExpFormula J t := by
  let f : ℝ → 𝔄 :=
    (fun s => NormedSpace.exp ((-s) • J)) * circleExpFormula J
  have hf : ∀ s, HasDerivAt f 0 s := by
    intro s
    have hbase : HasDerivAt (fun q : ℝ => NormedSpace.exp (q • J))
        (NormedSpace.exp ((-s) • J) * J) (-s) :=
      hasDerivAt_exp_smul_const J (-s)
    have hexp : HasDerivAt (fun r : ℝ => NormedSpace.exp ((-r) • J))
        (-(NormedSpace.exp ((-s) • J) * J)) s := by
      have hc := hbase.scomp s (hasDerivAt_neg s)
      refine (hc.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards with r
        rfl
      · simp
    have hform := hasDerivAt_circleExpFormula J hJ s
    have hmul : HasDerivAt f
        (-(NormedSpace.exp ((-s) • J) * J) * circleExpFormula J s +
          NormedSpace.exp ((-s) • J) * (circleExpFormula J s * J)) s :=
      hexp.mul hform
    convert hmul using 1
    have hcomm : J * circleExpFormula J s = circleExpFormula J s * J := by
      simp only [circleExpFormula, mul_add, add_mul, mul_smul_comm,
        smul_mul_assoc, mul_one, one_mul]
    rw [neg_mul, mul_assoc, hcomm, ← mul_assoc]
    simp
  have hconst : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
      (fun s => (hf s).deriv) t 0
  have hf0 : f 0 = 1 := by simp [f, circleExpFormula]
  have hft : NormedSpace.exp ((-t) • J) * circleExpFormula J t = 1 :=
    hconst.trans hf0
  calc
    NormedSpace.exp (t • J) = NormedSpace.exp (t • J) *
        (NormedSpace.exp ((-t) • J) * circleExpFormula J t) := by
      rw [hft, mul_one]
    _ = (NormedSpace.exp (t • J) * NormedSpace.exp ((-t) • J)) *
        circleExpFormula J t := by rw [mul_assoc]
    _ = circleExpFormula J t := by
      letI : NormedAlgebra ℚ 𝔄 := NormedAlgebra.restrictScalars ℚ ℝ 𝔄
      rw [← NormedSpace.exp_add_of_commute]
      · simp
      · exact ((Commute.refl J).smul_left t).smul_right (-t)

end BanachCircleExponential

section InteriorEigenspaceLog

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def isometryComplexStructureOnEigenspaceCLM [FiniteDimensional ℝ E]
    (e : E ≃ₗᵢ[ℝ] E) (c : ℝ) :
    Module.End.eigenspace (isometrySymmetricPart e) c →L[ℝ]
      Module.End.eigenspace (isometrySymmetricPart e) c :=
  (isometryComplexStructureOnEigenspace e c).toContinuousLinearMap

local instance eigenspaceCLMTopologicalRing [FiniteDimensional ℝ E]
    (e : E ≃ₗᵢ[ℝ] E) (c : ℝ) :
    IsTopologicalRing (Module.End.eigenspace (isometrySymmetricPart e) c →L[ℝ]
      Module.End.eigenspace (isometrySymmetricPart e) c) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing _
    (inferInstance : NonUnitalSeminormedRing
      (Module.End.eigenspace (isometrySymmetricPart e) c →L[ℝ]
        Module.End.eigenspace (isometrySymmetricPart e) c))

theorem isometryComplexStructureOnEigenspaceCLM_sq
    [FiniteDimensional ℝ E] (e : E ≃ₗᵢ[ℝ] E) (c : ℝ)
    (hc : c ∈ Set.Ioo (-1 : ℝ) 1) :
    isometryComplexStructureOnEigenspaceCLM e c *
        isometryComplexStructureOnEigenspaceCLM e c = -1 := by
  apply ContinuousLinearMap.ext
  intro x
  change isometryComplexStructureOnEigenspace e c
    (isometryComplexStructureOnEigenspace e c x) = -x
  exact isometryComplexStructureOnEigenspace_sq_apply e c hc x

/-- The restriction of `e` to the `c`-eigenspace, expressed as `c I + K`. -/
def isometryActionOnEigenspace (e : E ≃ₗᵢ[ℝ] E) (c : ℝ) :
    Module.End.eigenspace (isometrySymmetricPart e) c →ₗ[ℝ]
      Module.End.eigenspace (isometrySymmetricPart e) c :=
  c • 1 + isometrySkewPartOnEigenspace e c

theorem isometryActionOnEigenspace_apply_coe
    (e : E ≃ₗᵢ[ℝ] E) (c : ℝ)
    (x : Module.End.eigenspace (isometrySymmetricPart e) c) :
    (isometryActionOnEigenspace e c x : E) = e x := by
  have hx : isometrySymmetricPart e (x : E) = c • x :=
    Module.End.mem_eigenspace_iff.mp x.2
  rw [isometry_apply_of_symmetricPart_eigenvector e c x hx]
  rfl

/-- The canonical logarithm on every interior symmetric-part eigenspace.
Its angle is `arccos c`, hence belongs to `(0, pi)`. -/
def isometryLogOnInteriorEigenspace [FiniteDimensional ℝ E]
    (e : E ≃ₗᵢ[ℝ] E) (c : ℝ) :
    Module.End.eigenspace (isometrySymmetricPart e) c →L[ℝ]
      Module.End.eigenspace (isometrySymmetricPart e) c :=
  Real.arccos c • isometryComplexStructureOnEigenspaceCLM e c

theorem exp_isometryLogOnInteriorEigenspace
    [FiniteDimensional ℝ E] (e : E ≃ₗᵢ[ℝ] E) (c : ℝ)
    (hc : c ∈ Set.Ioo (-1 : ℝ) 1) :
    NormedSpace.exp (isometryLogOnInteriorEigenspace e c) =
      (isometryActionOnEigenspace e c).toContinuousLinearMap := by
  have hexp := exp_smul_of_sq_eq_neg_one
    (isometryComplexStructureOnEigenspaceCLM e c)
    (isometryComplexStructureOnEigenspaceCLM_sq e c hc) (Real.arccos c)
  rw [isometryLogOnInteriorEigenspace, hexp]
  apply ContinuousLinearMap.ext
  intro x
  change Real.cos (Real.arccos c) • x +
      Real.sin (Real.arccos c) •
        ((Real.sqrt (1 - c ^ 2))⁻¹ • isometrySkewPartOnEigenspace e c x) =
    c • x + isometrySkewPartOnEigenspace e c x
  rw [Real.cos_arccos hc.1.le hc.2.le, Real.sin_arccos]
  rw [smul_smul]
  have hs : Real.sqrt (1 - c ^ 2) ≠ 0 := by
    apply ne_of_gt
    apply Real.sqrt_pos.2
    nlinarith [mul_pos (sub_pos.mpr hc.2) (by linarith [hc.1] : 0 < 1 + c)]
  rw [mul_inv_cancel₀ hs, one_smul]

end InteriorEigenspaceLog

section CircleDeterminant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def circleContinuousLinearMap (J : E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  Real.cos t • 1 + Real.sin t • J

theorem circleContinuousLinearMap_inner_map_map (J : E →L[ℝ] E)
    (hskew : ∀ x y, inner ℝ (J x) y = -inner ℝ x (J y))
    (hiso : ∀ x y, inner ℝ (J x) (J y) = inner ℝ x y)
    (t : ℝ) (x y : E) :
    inner ℝ (circleContinuousLinearMap J t x)
        (circleContinuousLinearMap J t y) = inner ℝ x y := by
  change inner ℝ (Real.cos t • x + Real.sin t • J x)
    (Real.cos t • y + Real.sin t • J y) = inner ℝ x y
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_trivial]
  rw [hskew, hiso]
  calc
    Real.cos t * (Real.cos t * inner ℝ x y +
          Real.sin t * -inner ℝ x (J y)) +
        Real.sin t * (Real.cos t * inner ℝ x (J y) +
          Real.sin t * inner ℝ x y) =
        (Real.sin t ^ 2 + Real.cos t ^ 2) * inner ℝ x y := by ring
    _ = inner ℝ x y := by rw [Real.sin_sq_add_cos_sq, one_mul]

/-- A continuous path of real isometries starting at the identity stays in
the determinant-`1` component.  This specialized form is used for each
interior spectral rotation block. -/
theorem det_circleContinuousLinearMap_eq_one [FiniteDimensional ℝ E]
    (J : E →L[ℝ] E)
    (hskew : ∀ x y, inner ℝ (J x) y = -inner ℝ x (J y))
    (hiso : ∀ x y, inner ℝ (J x) (J y) = inner ℝ x y)
    (t : ℝ) : LinearMap.det (circleContinuousLinearMap J t).toLinearMap = 1 := by
  let d : ℝ → ℝ := fun s =>
    LinearMap.det (circleContinuousLinearMap J s).toLinearMap
  have habs : ∀ s, |d s| = 1 := by
    intro s
    let L : E →ₗᵢ[ℝ] E :=
      (circleContinuousLinearMap J s).toLinearMap.isometryOfInner
        (circleContinuousLinearMap_inner_map_map J hskew hiso s)
    have hL := L.normDet_eq_one
    rw [LinearMap.normDet_eq_norm_det] at hL
    simpa only [Real.norm_eq_abs, L, LinearMap.isometryOfInner_toLinearMap] using hL
  have hdcont : Continuous d := by
    apply Continuous.comp ContinuousLinearMap.continuous_det
    unfold circleContinuousLinearMap
    exact (Real.continuous_cos.smul continuous_const).add
      (Real.continuous_sin.smul continuous_const)
  have hd0 : d 0 = 1 := by simp [d, circleContinuousLinearMap]
  by_contra hne
  have hdt_sq : d t * d t = 1 := by
    have h := (abs_eq_iff_mul_self_eq).mp
      (show |d t| = |(1 : ℝ)| by simpa using habs t)
    norm_num at h ⊢
    exact h
  have hne' : d t ≠ 1 := by simpa [d] using hne
  have hdt : d t = -1 := by
    have hfac : (d t - 1) * (d t + 1) = 0 := by nlinarith [hdt_sq]
    rcases mul_eq_zero.mp hfac with h | h
    · exact (hne' (by linarith)).elim
    · linarith
  have hzero_mem : (0 : ℝ) ∈ Set.uIcc (d 0) (d t) := by
    rw [hd0, hdt]
    simp
  obtain ⟨s, _, hs⟩ := intermediate_value_uIcc hdcont.continuousOn hzero_mem
  have h := habs s
  rw [hs] at h
  norm_num at h

end CircleDeterminant

section InteriorEigenspaceDeterminant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem det_isometryActionOnInteriorEigenspace_eq_one
    (e : E ≃ₗᵢ[ℝ] E) (c : ℝ) (hc : c ∈ Set.Ioo (-1 : ℝ) 1) :
    LinearMap.det (isometryActionOnEigenspace e c) = 1 := by
  let J := isometryComplexStructureOnEigenspaceCLM e c
  have hskew : ∀ x y, inner ℝ (J x) y = -inner ℝ x (J y) :=
    isometryComplexStructureOnEigenspace_skew_inner e c
  have hiso : ∀ x y, inner ℝ (J x) (J y) = inner ℝ x y :=
    isometryComplexStructureOnEigenspace_inner_map_map e c hc
  have hcircle : circleContinuousLinearMap J (Real.arccos c) =
      (isometryActionOnEigenspace e c).toContinuousLinearMap := by
    have hexp := exp_smul_of_sq_eq_neg_one J
      (isometryComplexStructureOnEigenspaceCLM_sq e c hc) (Real.arccos c)
    have hlocal := exp_isometryLogOnInteriorEigenspace e c hc
    rw [isometryLogOnInteriorEigenspace] at hlocal
    exact (show circleContinuousLinearMap J (Real.arccos c) =
      circleExpFormula J (Real.arccos c) from rfl) |>.trans (hexp.symm.trans hlocal)
  rw [← LinearMap.det_toContinuousLinearMap, ← hcircle]
  exact det_circleContinuousLinearMap_eq_one J hskew hiso (Real.arccos c)

end InteriorEigenspaceDeterminant

section NegOneEigenspaceParity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem linearIsometryEquiv_toLinearMap_apply (e : E ≃ₗᵢ[ℝ] E) (x : E) :
    e.toLinearEquiv.toLinearMap x = e x := by
  change e.toLinearEquiv x = e x
  exact congrFun (LinearIsometryEquiv.coe_toLinearEquiv e) x

/-- The `-1` eigenspace of a real linear isometry. -/
def negOneEigenspace (e : E ≃ₗᵢ[ℝ] E) : Submodule ℝ E :=
  Module.End.eigenspace e.toLinearEquiv.toLinearMap (-1)

def negOneRestriction (e : E ≃ₗᵢ[ℝ] E) :
    negOneEigenspace e →ₗ[ℝ] negOneEigenspace e where
  toFun x := ⟨e.toLinearEquiv x, by
    apply Module.End.mem_eigenspace_iff.mpr
    have hx := Module.End.mem_eigenspace_iff.mp x.2
    rw [linearIsometryEquiv_toLinearMap_apply] at hx
    have hx' : e (x : E) = -(x : E) := by
      simpa only [neg_smul, one_smul] using hx
    change e.toLinearEquiv (e.toLinearEquiv (x : E)) =
      (-1 : ℝ) • e.toLinearEquiv (x : E)
    simpa only [LinearIsometryEquiv.coe_toLinearEquiv, map_neg, neg_smul, one_smul]
      using congrArg e hx'⟩
  map_add' x y := by ext; exact map_add e.toLinearEquiv (x : E) (y : E)
  map_smul' r x := by ext; exact map_smul e.toLinearEquiv r (x : E)

@[simp] theorem negOneRestriction_apply_coe (e : E ≃ₗᵢ[ℝ] E)
    (x : negOneEigenspace e) : (negOneRestriction e x : E) = e x := rfl

theorem negOneRestriction_eq_neg_one (e : E ≃ₗᵢ[ℝ] E) :
    negOneRestriction e = -(1 : negOneEigenspace e →ₗ[ℝ] negOneEigenspace e) := by
  apply LinearMap.ext
  intro x
  ext
  change e.toLinearEquiv (x : E) = -(x : E)
  have hx := Module.End.mem_eigenspace_iff.mp x.2
  rw [linearIsometryEquiv_toLinearMap_apply] at hx
  change e (x : E) = -(x : E)
  simpa only [neg_smul, one_smul] using hx

theorem negOneEigenspace_orthogonal_invariant (e : E ≃ₗᵢ[ℝ] E) :
    (negOneEigenspace e)ᗮ ≤
      (negOneEigenspace e)ᗮ.comap e.toLinearEquiv.toLinearMap := by
  intro x hx
  rw [Submodule.mem_comap]
  rw [Submodule.mem_orthogonal'] at hx ⊢
  intro y hy
  have hsymmy : e.symm y = -y := by
    have hy' := Module.End.mem_eigenspace_iff.mp hy
    rw [linearIsometryEquiv_toLinearMap_apply] at hy'
    have hy'' : e y = -y := by
      simpa only [neg_smul, one_smul] using hy'
    apply e.injective
    rw [e.apply_symm_apply, map_neg, hy'']
    simp
  change inner ℝ (e x) y = 0
  rw [inner_isometry_apply e, hsymmy]
  simp only [inner_neg_right]
  rw [hx y hy, neg_zero]

def negOneOrthogonalRestriction (e : E ≃ₗᵢ[ℝ] E) :
    (negOneEigenspace e)ᗮ →ₗ[ℝ] (negOneEigenspace e)ᗮ :=
  e.toLinearEquiv.toLinearMap.restrict (negOneEigenspace_orthogonal_invariant e)

theorem negOneOrthogonalRestriction_inner_map_map (e : E ≃ₗᵢ[ℝ] E)
    (x y : (negOneEigenspace e)ᗮ) :
    inner ℝ (negOneOrthogonalRestriction e x) (negOneOrthogonalRestriction e y) =
      inner ℝ x y := by
  exact e.inner_map_map x y

theorem negOneOrthogonalRestriction_no_neg_eigenvector (e : E ≃ₗᵢ[ℝ] E)
    (x : (negOneEigenspace e)ᗮ) (hx : negOneOrthogonalRestriction e x = -x) :
    x = 0 := by
  apply Subtype.ext
  have heig : (x : E) ∈ negOneEigenspace e := by
    apply Module.End.mem_eigenspace_iff.mpr
    change e.toLinearEquiv (x : E) = (-1 : ℝ) • (x : E)
    have hx' := congrArg Subtype.val hx
    change e.toLinearEquiv (x : E) = -(x : E) at hx'
    simpa only [neg_smul, one_smul] using hx'
  have hortho := x.2
  rw [Submodule.mem_orthogonal'] at hortho
  have hinner := hortho x heig
  simpa using (inner_self_eq_zero.mp hinner)

private theorem matrix_det_eq_one_of_orthogonal_of_no_neg_eigenvector
    {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m ℝ)
    (hM : M ∈ Matrix.orthogonalGroup m ℝ)
    (hneg : ∀ x : m → ℝ, Matrix.mulVec M x = -x → x = 0) : M.det = 1 := by
  have hplus : (1 + M).det ≠ 0 := by
    intro hz
    rw [← Matrix.exists_mulVec_eq_zero_iff] at hz
    obtain ⟨x, hx0, hx⟩ := hz
    apply hx0
    apply hneg x
    funext i
    have hi := congrFun hx i
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply] at hi
    change M.mulVec x i = -x i
    linarith
  have hMMt : M * M.transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff m ℝ).mp hM
  have hprod : M * (1 + M.transpose) = 1 + M := by
    rw [Matrix.mul_add, hMMt]
    simp [add_comm]
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul] at hdet
  have htransdet : (1 + M.transpose).det = (1 + M).det := by
    rw [← Matrix.det_transpose]
    simp
  rw [htransdet] at hdet
  apply mul_right_cancel₀ hplus
  simpa using hdet

private theorem det_eq_one_of_inner_map_map_of_no_neg_eigenvector
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : F →ₗ[ℝ] F)
    (hinner : ∀ x y, inner ℝ (f x) (f y) = inner ℝ x y)
    (hneg : ∀ x, f x = -x → x = 0) : LinearMap.det f = 1 := by
  let li : F →ₗᵢ[ℝ] F := f.isometryOfInner hinner
  let e : F ≃ₗᵢ[ℝ] F := li.toLinearIsometryEquiv rfl
  let b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F :=
    stdOrthonormalBasis ℝ F
  let M := LinearMap.toMatrix b.toBasis b.toBasis f
  have hemap : e.toLinearEquiv.toLinearMap = f := by
    apply LinearMap.ext
    intro x
    change e x = f x
    calc
      e x = li x := LinearIsometry.toLinearIsometryEquiv_apply li rfl x
      _ = f x := rfl
  have hM : M ∈ Matrix.orthogonalGroup (Fin (Module.finrank ℝ F)) ℝ := by
    have he := e.toMatrix_mem_unitaryGroup b b
    change LinearMap.toMatrix b.toBasis b.toBasis f ∈
      Matrix.orthogonalGroup (Fin (Module.finrank ℝ F)) ℝ
    rw [← hemap]
    exact he
  have hMneg : ∀ x : Fin (Module.finrank ℝ F) → ℝ,
      Matrix.mulVec M x = -x → x = 0 := by
    intro x hx
    let v : F := b.repr.symm (WithLp.toLp 2 x)
    have hvcoord : (⇑(b.toBasis.repr v) : Fin (Module.finrank ℝ F) → ℝ) = x := by
      funext i
      simp [v]
    have hformula := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis f v
    rw [hvcoord] at hformula
    have hrepr : (⇑(b.toBasis.repr (f v)) : Fin (Module.finrank ℝ F) → ℝ) = -x := by
      rw [← hformula]
      exact hx
    have hf : f v = -v := by
      apply b.toBasis.repr.injective
      ext i
      have hi := congrFun hrepr i
      simp only [Finsupp.coe_neg, Pi.neg_apply] at hi ⊢
      rw [hi, ← hvcoord]
      simp
    have hv0 := hneg v hf
    have := congrArg b.repr hv0
    simpa [v] using congrArg WithLp.ofLp this
  rw [← LinearMap.det_toMatrix b.toBasis]
  exact matrix_det_eq_one_of_orthogonal_of_no_neg_eigenvector M hM hMneg

theorem det_negOneOrthogonalRestriction_eq_one (e : E ≃ₗᵢ[ℝ] E) :
    LinearMap.det (negOneOrthogonalRestriction e) = 1 := by
  apply det_eq_one_of_inner_map_map_of_no_neg_eigenvector
  · exact negOneOrthogonalRestriction_inner_map_map e
  · exact negOneOrthogonalRestriction_no_neg_eigenvector e

theorem det_negOneRestriction (e : E ≃ₗᵢ[ℝ] E) :
    LinearMap.det (negOneRestriction e) =
      (-1 : ℝ) ^ Module.finrank ℝ (negOneEigenspace e) := by
  rw [negOneRestriction_eq_neg_one]
  rw [show -(1 : negOneEigenspace e →ₗ[ℝ] negOneEigenspace e) =
    (-1 : ℝ) • (1 : negOneEigenspace e →ₗ[ℝ] negOneEigenspace e) by
      ext x
      simp]
  rw [LinearMap.det_smul]
  simp

/-- The determinant of a real isometry is the sign contributed by its
`-1` eigenspace.  All remaining real rotation blocks have determinant `1`. -/
theorem det_linearIsometryEquiv_eq_neg_one_pow_finrank_negOneEigenspace
    (e : E ≃ₗᵢ[ℝ] E) :
    LinearMap.det e.toLinearEquiv.toLinearMap =
      (-1 : ℝ) ^ Module.finrank ℝ (negOneEigenspace e) := by
  let W := negOneEigenspace e
  let d : (W × Wᗮ) ≃ₗ[ℝ] E := W.prodEquivOfIsCompl Wᗮ W.isCompl_orthogonal
  let p : (W × Wᗮ) →ₗ[ℝ] (W × Wᗮ) :=
    (negOneRestriction e).prodMap (negOneOrthogonalRestriction e)
  have hconj : (d : (W × Wᗮ) →ₗ[ℝ] E) ∘ₗ p ∘ₗ
      (d.symm : E →ₗ[ℝ] (W × Wᗮ)) = e.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro x
    let z := d.symm x
    change (negOneRestriction e z.1 : E) +
      (negOneOrthogonalRestriction e z.2 : E) = e.toLinearEquiv x
    rw [negOneRestriction_apply_coe]
    change e z.1 + e z.2 = e.toLinearEquiv x
    rw [← map_add]
    have hdx := d.apply_symm_apply x
    change (z.1 : E) + (z.2 : E) = x at hdx
    rw [hdx]
    exact congrFun (LinearIsometryEquiv.coe_toLinearEquiv e) x |>.symm
  rw [← hconj, LinearMap.det_conj p d, LinearMap.det_prodMap,
    det_negOneRestriction, det_negOneOrthogonalRestriction_eq_one, mul_one]

theorem negOneEigenspace_finrank_even_of_det_eq_one
    (e : E ≃ₗᵢ[ℝ] E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) :
    Even (Module.finrank ℝ (negOneEigenspace e)) := by
  apply (neg_one_pow_eq_one_iff_even (R := ℝ) (by norm_num)).mp
  rw [← det_linearIsometryEquiv_eq_neg_one_pow_finrank_negOneEigenspace e,
    hdet]

theorem negOneEigenspace_eq_symmetricPart_negOneEigenspace
    (e : E ≃ₗᵢ[ℝ] E) :
    negOneEigenspace e =
      Module.End.eigenspace (isometrySymmetricPart e) (-1) := by
  ext x
  rw [negOneEigenspace, Module.End.mem_eigenspace_iff,
    Module.End.mem_eigenspace_iff]
  constructor
  · intro hx
    rw [linearIsometryEquiv_toLinearMap_apply] at hx
    have hx' : e x = -x := by simpa only [neg_smul, one_smul] using hx
    have hsx : e.symm x = -x := by
      apply e.injective
      rw [e.apply_symm_apply, map_neg, hx']
      simp
    change (2 : ℝ)⁻¹ • (e x + e.symm x) = (-1 : ℝ) • x
    rw [hx', hsx]
    module
  · intro hx
    have hx' : isometrySymmetricPart e x = -x := by
      simpa only [neg_smul, one_smul] using hx
    have hex := isometry_apply_of_symmetricPart_eigenvalue_neg_one e x hx'
    rw [linearIsometryEquiv_toLinearMap_apply]
    simpa only [neg_smul, one_smul] using hex

/-- Under determinant `1`, the exceptional `-1` spectral block has even
dimension, so it admits an orthogonal complex structure. -/
theorem symmetricPart_negOneEigenspace_finrank_even_of_det_eq_one
    (e : E ≃ₗᵢ[ℝ] E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) :
    Even (Module.finrank ℝ
      (Module.End.eigenspace (isometrySymmetricPart e) (-1))) := by
  rw [← negOneEigenspace_eq_symmetricPart_negOneEigenspace e]
  exact negOneEigenspace_finrank_even_of_det_eq_one e hdet

end NegOneEigenspaceParity

section EvenDimensionalComplexStructure

/-- The standard quarter turn on an even-dimensional Euclidean space, with the
coordinates grouped into ordered pairs. -/
def euclideanPairQuarterTurn (k : ℕ) :
    EuclideanSpace ℝ (Fin k × Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin k × Fin 2) where
  toFun x := WithLp.toLp 2 fun p =>
    if p.2 = 0 then -x (p.1, 1) else x (p.1, 0)
  map_add' x y := by
    apply PiLp.ext
    intro p
    by_cases hp : p.2 = 0 <;> simp [hp, add_comm]
  map_smul' r x := by
    apply PiLp.ext
    intro p
    by_cases hp : p.2 = 0 <;> simp [hp, mul_neg]

@[simp] theorem euclideanPairQuarterTurn_apply_zero (k : ℕ)
    (x : EuclideanSpace ℝ (Fin k × Fin 2)) (i : Fin k) :
    euclideanPairQuarterTurn k x (i, 0) = -x (i, 1) := by
  rfl

@[simp] theorem euclideanPairQuarterTurn_apply_one (k : ℕ)
    (x : EuclideanSpace ℝ (Fin k × Fin 2)) (i : Fin k) :
    euclideanPairQuarterTurn k x (i, 1) = x (i, 0) := by
  rfl

theorem euclideanPairQuarterTurn_sq_apply (k : ℕ)
    (x : EuclideanSpace ℝ (Fin k × Fin 2)) :
    euclideanPairQuarterTurn k (euclideanPairQuarterTurn k x) = -x := by
  apply PiLp.ext
  intro p
  rcases p with ⟨i, j⟩
  fin_cases j <;> simp [euclideanPairQuarterTurn]

theorem euclideanPairQuarterTurn_skew_inner (k : ℕ)
    (x y : EuclideanSpace ℝ (Fin k × Fin 2)) :
    inner ℝ (euclideanPairQuarterTurn k x) y =
      -inner ℝ x (euclideanPairQuarterTurn k y) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Fin.sum_univ_two, euclideanPairQuarterTurn_apply_zero,
    euclideanPairQuarterTurn_apply_one, neg_mul]
  ring

theorem euclideanPairQuarterTurn_inner_map_map (k : ℕ)
    (x y : EuclideanSpace ℝ (Fin k × Fin 2)) :
    inner ℝ (euclideanPairQuarterTurn k x) (euclideanPairQuarterTurn k y) =
      inner ℝ x y := by
  rw [euclideanPairQuarterTurn_skew_inner,
    euclideanPairQuarterTurn_sq_apply]
  simp

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

def evenFinrankHalf (hEven : Even (Module.finrank ℝ F)) : ℕ := hEven.choose

def evenFinrankIndexEquiv (hEven : Even (Module.finrank ℝ F)) :
    Fin (Module.finrank ℝ F) ≃ Fin (evenFinrankHalf hEven) × Fin 2 := by
  let k := hEven.choose
  have hk : Module.finrank ℝ F = k + k := hEven.choose_spec
  let idx : Fin (Module.finrank ℝ F) ≃ Fin k × Fin 2 :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_fin, Fintype.card_prod]
      omega)
  simpa only [evenFinrankHalf] using idx

def evenFinrankCoordinateEquiv (hEven : Even (Module.finrank ℝ F)) :
    F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (evenFinrankHalf hEven) × Fin 2) :=
  (stdOrthonormalBasis ℝ F).equiv
    (EuclideanSpace.basisFun (Fin (evenFinrankHalf hEven) × Fin 2) ℝ)
    (evenFinrankIndexEquiv hEven)

/-- Every even-dimensional finite real inner-product space admits a
skew-adjoint orthogonal complex structure. -/
def orthogonalComplexStructureOfEvenFinrank
    (hEven : Even (Module.finrank ℝ F)) : F →ₗ[ℝ] F :=
  (evenFinrankCoordinateEquiv hEven).symm.toLinearEquiv.toLinearMap ∘ₗ
    euclideanPairQuarterTurn (evenFinrankHalf hEven) ∘ₗ
      (evenFinrankCoordinateEquiv hEven).toLinearEquiv.toLinearMap

theorem orthogonalComplexStructureOfEvenFinrank_apply
    (hEven : Even (Module.finrank ℝ F)) (x : F) :
    orthogonalComplexStructureOfEvenFinrank hEven x =
      (evenFinrankCoordinateEquiv hEven).symm
        (euclideanPairQuarterTurn (evenFinrankHalf hEven)
          (evenFinrankCoordinateEquiv hEven x)) := by
  rfl

@[simp] theorem evenFinrankCoordinateEquiv_apply_complexStructure
    (hEven : Even (Module.finrank ℝ F)) (x : F) :
    evenFinrankCoordinateEquiv hEven
        (orthogonalComplexStructureOfEvenFinrank hEven x) =
      euclideanPairQuarterTurn (evenFinrankHalf hEven)
        (evenFinrankCoordinateEquiv hEven x) := by
  rw [orthogonalComplexStructureOfEvenFinrank_apply]
  exact (evenFinrankCoordinateEquiv hEven).apply_symm_apply _

theorem orthogonalComplexStructureOfEvenFinrank_sq_apply
    (hEven : Even (Module.finrank ℝ F)) (x : F) :
    orthogonalComplexStructureOfEvenFinrank hEven
        (orthogonalComplexStructureOfEvenFinrank hEven x) = -x := by
  apply (evenFinrankCoordinateEquiv hEven).injective
  rw [evenFinrankCoordinateEquiv_apply_complexStructure,
    evenFinrankCoordinateEquiv_apply_complexStructure,
    euclideanPairQuarterTurn_sq_apply]
  simp

theorem orthogonalComplexStructureOfEvenFinrank_skew_inner
    (hEven : Even (Module.finrank ℝ F)) (x y : F) :
    inner ℝ (orthogonalComplexStructureOfEvenFinrank hEven x) y =
      -inner ℝ x (orthogonalComplexStructureOfEvenFinrank hEven y) := by
  calc
    inner ℝ (orthogonalComplexStructureOfEvenFinrank hEven x) y =
        inner ℝ
          (evenFinrankCoordinateEquiv hEven
            (orthogonalComplexStructureOfEvenFinrank hEven x))
          (evenFinrankCoordinateEquiv hEven y) :=
      ((evenFinrankCoordinateEquiv hEven).inner_map_map _ _).symm
    _ = -inner ℝ (evenFinrankCoordinateEquiv hEven x)
          (euclideanPairQuarterTurn (evenFinrankHalf hEven)
            (evenFinrankCoordinateEquiv hEven y)) := by
      rw [evenFinrankCoordinateEquiv_apply_complexStructure,
        euclideanPairQuarterTurn_skew_inner]
    _ = -inner ℝ x (orthogonalComplexStructureOfEvenFinrank hEven y) := by
      rw [← evenFinrankCoordinateEquiv_apply_complexStructure,
        (evenFinrankCoordinateEquiv hEven).inner_map_map]

theorem orthogonalComplexStructureOfEvenFinrank_inner_map_map
    (hEven : Even (Module.finrank ℝ F)) (x y : F) :
    inner ℝ (orthogonalComplexStructureOfEvenFinrank hEven x)
        (orthogonalComplexStructureOfEvenFinrank hEven y) = inner ℝ x y := by
  rw [orthogonalComplexStructureOfEvenFinrank_skew_inner,
    orthogonalComplexStructureOfEvenFinrank_sq_apply]
  simp

def orthogonalComplexStructureOfEvenFinrankCLM
    (hEven : Even (Module.finrank ℝ F)) : F →L[ℝ] F :=
  (orthogonalComplexStructureOfEvenFinrank hEven).toContinuousLinearMap

local instance evenFinrankCLMTopologicalRing :
    IsTopologicalRing (F →L[ℝ] F) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing _
    (inferInstance : NonUnitalSeminormedRing (F →L[ℝ] F))

theorem orthogonalComplexStructureOfEvenFinrankCLM_sq
    (hEven : Even (Module.finrank ℝ F)) :
    orthogonalComplexStructureOfEvenFinrankCLM hEven *
        orthogonalComplexStructureOfEvenFinrankCLM hEven = -1 := by
  apply ContinuousLinearMap.ext
  intro x
  exact orthogonalComplexStructureOfEvenFinrank_sq_apply hEven x

theorem exp_pi_smul_orthogonalComplexStructureOfEvenFinrank
    (hEven : Even (Module.finrank ℝ F)) :
    NormedSpace.exp
        (Real.pi • orthogonalComplexStructureOfEvenFinrankCLM hEven) = -1 := by
  rw [exp_smul_of_sq_eq_neg_one
    (orthogonalComplexStructureOfEvenFinrankCLM hEven)
    (orthogonalComplexStructureOfEvenFinrankCLM_sq hEven)]
  apply ContinuousLinearMap.ext
  intro x
  simp [circleExpFormula, Real.cos_pi, Real.sin_pi]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The angle-`pi` logarithm on the exceptional `-1` eigenspace. -/
def isometryLogOnNegOneEigenspace (e : E ≃ₗᵢ[ℝ] E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) :
    Module.End.eigenspace (isometrySymmetricPart e) (-1) →L[ℝ]
      Module.End.eigenspace (isometrySymmetricPart e) (-1) :=
  Real.pi • orthogonalComplexStructureOfEvenFinrankCLM
    (symmetricPart_negOneEigenspace_finrank_even_of_det_eq_one e hdet)

theorem exp_isometryLogOnNegOneEigenspace (e : E ≃ₗᵢ[ℝ] E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) :
    NormedSpace.exp (isometryLogOnNegOneEigenspace e hdet) =
      (isometryActionOnEigenspace e (-1)).toContinuousLinearMap := by
  rw [isometryLogOnNegOneEigenspace,
    exp_pi_smul_orthogonalComplexStructureOfEvenFinrank]
  apply ContinuousLinearMap.ext
  intro x
  change -x = isometryActionOnEigenspace e (-1) x
  symm
  ext
  rw [isometryActionOnEigenspace_apply_coe]
  apply isometry_apply_of_symmetricPart_eigenvalue_neg_one
  have hx := Module.End.mem_eigenspace_iff.mp x.2
  simpa only [neg_smul, one_smul] using hx

end EvenDimensionalComplexStructure

section SpectralLogAssembly

variable {I : Type*} [Fintype I]
variable {V : I → Type*}
variable [(i : I) → NormedAddCommGroup (V i)]
variable [(i : I) → InnerProductSpace ℝ (V i)]
variable [(i : I) → FiniteDimensional ℝ (V i)]

/-- Apply a family of endomorphisms coordinatewise on a finite Hilbert sum. -/
def piLpBlockDiagonalLinearMap (L : (i : I) → V i →L[ℝ] V i) :
    PiLp 2 V →ₗ[ℝ] PiLp 2 V where
  toFun x := WithLp.toLp 2 fun i => L i (x i)
  map_add' x y := by
    apply PiLp.ext
    intro i
    simp
  map_smul' r x := by
    apply PiLp.ext
    intro i
    simp

def piLpBlockDiagonal (L : (i : I) → V i →L[ℝ] V i) :
    PiLp 2 V →L[ℝ] PiLp 2 V :=
  (piLpBlockDiagonalLinearMap L).toContinuousLinearMap

@[simp] theorem piLpBlockDiagonal_apply_apply
    (L : (i : I) → V i →L[ℝ] V i) (x : PiLp 2 V) (i : I) :
    piLpBlockDiagonal L x i = L i (x i) := rfl

local instance piLpEndCLMTopologicalRing :
    IsTopologicalRing (PiLp 2 V →L[ℝ] PiLp 2 V) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing _
    (inferInstance : NonUnitalSeminormedRing (PiLp 2 V →L[ℝ] PiLp 2 V))

/-- Coordinatewise block diagonalization is an algebra homomorphism. -/
def piLpBlockDiagonalAlgHom :
    ((i : I) → V i →L[ℝ] V i) →ₐ[ℝ]
      (PiLp 2 V →L[ℝ] PiLp 2 V) where
  toFun := piLpBlockDiagonal
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    simp
  map_mul' L M := by
    apply ContinuousLinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    simp
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    simp
  map_add' L M := by
    apply ContinuousLinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    simp
  commutes' r := by
    apply ContinuousLinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    simp

theorem exp_piLpBlockDiagonal
    (L : (i : I) → V i →L[ℝ] V i) :
    NormedSpace.exp (piLpBlockDiagonal L) =
      piLpBlockDiagonal (fun i => NormedSpace.exp (L i)) := by
  letI : (i : I) → Algebra ℚ (V i →L[ℝ] V i) := fun i =>
    Algebra.restrictScalars ℚ ℝ _
  letI : (i : I) → NormedAlgebra ℚ (V i →L[ℝ] V i) := fun i =>
    NormedAlgebra.restrictScalars ℚ ℝ _
  letI : Algebra ℚ ((i : I) → V i →L[ℝ] V i) :=
    Algebra.restrictScalars ℚ ℝ _
  letI : NormedAlgebra ℚ ((i : I) → V i →L[ℝ] V i) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  letI : Algebra ℚ (PiLp 2 V →L[ℝ] PiLp 2 V) :=
    Algebra.restrictScalars ℚ ℝ _
  letI : NormedAlgebra ℚ (PiLp 2 V →L[ℝ] PiLp 2 V) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  have hcont : Continuous (piLpBlockDiagonalAlgHom (I := I) (V := V)) :=
    (piLpBlockDiagonalAlgHom (I := I) (V := V)).toLinearMap.continuous_of_finiteDimensional
  have hmap := NormedSpace.map_exp
    (𝔸 := ((i : I) → V i →L[ℝ] V i))
    (𝔹 := (PiLp 2 V →L[ℝ] PiLp 2 V))
    (piLpBlockDiagonalAlgHom (I := I) (V := V)).toRingHom hcont L
  calc
    NormedSpace.exp (piLpBlockDiagonal L) =
        NormedSpace.exp
          ((piLpBlockDiagonalAlgHom (I := I) (V := V)).toRingHom L) := rfl
    _ = (piLpBlockDiagonalAlgHom (I := I) (V := V)).toRingHom
          (NormedSpace.exp L) := hmap.symm
    _ = piLpBlockDiagonal (fun i => NormedSpace.exp (L i)) := by
      apply ContinuousLinearMap.ext
      intro x
      apply PiLp.ext
      intro i
      change (NormedSpace.exp L i) (x i) =
        (NormedSpace.exp (L i)) (x i)
      rw [Pi.coe_exp]

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- Conjugate an endomorphism by a continuous linear equivalence. -/
def continuousLinearEquivConj (q : E ≃L[ℝ] W) (L : W →L[ℝ] W) :
    E →L[ℝ] E := q.symm.toContinuousLinearMap ∘L L ∘L q.toContinuousLinearMap

@[simp] theorem continuousLinearEquivConj_apply (q : E ≃L[ℝ] W)
    (L : W →L[ℝ] W) (x : E) :
    continuousLinearEquivConj q L x = q.symm (L (q x)) := rfl

local instance endECLMTopologicalRing : IsTopologicalRing (E →L[ℝ] E) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing _
    (inferInstance : NonUnitalSeminormedRing (E →L[ℝ] E))

local instance endWCLMTopologicalRing : IsTopologicalRing (W →L[ℝ] W) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing _
    (inferInstance : NonUnitalSeminormedRing (W →L[ℝ] W))

def continuousLinearEquivConjAlgHom (q : E ≃L[ℝ] W) :
    (W →L[ℝ] W) →ₐ[ℝ] (E →L[ℝ] E) where
  toFun := continuousLinearEquivConj q
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    simp
  map_mul' L M := by
    apply ContinuousLinearMap.ext
    intro x
    simp
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro x
    simp
  map_add' L M := by
    apply ContinuousLinearMap.ext
    intro x
    simp
  commutes' r := by
    apply ContinuousLinearMap.ext
    intro x
    simp

theorem exp_continuousLinearEquivConj (q : E ≃L[ℝ] W)
    (L : W →L[ℝ] W) :
    NormedSpace.exp (continuousLinearEquivConj q L) =
      continuousLinearEquivConj q (NormedSpace.exp L) := by
  letI : Algebra ℚ (W →L[ℝ] W) := Algebra.restrictScalars ℚ ℝ _
  letI : NormedAlgebra ℚ (W →L[ℝ] W) := NormedAlgebra.restrictScalars ℚ ℝ _
  letI : Algebra ℚ (E →L[ℝ] E) := Algebra.restrictScalars ℚ ℝ _
  letI : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hcont : Continuous (continuousLinearEquivConjAlgHom q) :=
    (continuousLinearEquivConjAlgHom q).toLinearMap.continuous_of_finiteDimensional
  have hmap := NormedSpace.map_exp
    (𝔸 := (W →L[ℝ] W)) (𝔹 := (E →L[ℝ] E))
    (continuousLinearEquivConjAlgHom q).toRingHom hcont L
  exact hmap.symm

theorem symmetricPart_eigenvalueSubtype_mem_Icc (e : E ≃ₗᵢ[ℝ] E)
    (μ : Module.End.Eigenvalues (isometrySymmetricPart e)) :
    (μ : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨x, hx⟩ :=
    Module.End.HasUnifEigenvalue.exists_hasUnifEigenvector μ.property
  exact symmetricPart_eigenvalue_mem_Icc e (μ : ℝ) x
    (Module.End.mem_eigenspace_iff.mp hx.1) hx.2

local instance spectralBlockCLMTopologicalRing (e : E ≃ₗᵢ[ℝ] E)
    (μ : Module.End.Eigenvalues (isometrySymmetricPart e)) :
    IsTopologicalRing
      (Module.End.eigenspace (isometrySymmetricPart e) (μ : ℝ) →L[ℝ]
        Module.End.eigenspace (isometrySymmetricPart e) (μ : ℝ)) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing _
    (inferInstance : NonUnitalSeminormedRing
      (Module.End.eigenspace (isometrySymmetricPart e) (μ : ℝ) →L[ℝ]
        Module.End.eigenspace (isometrySymmetricPart e) (μ : ℝ)))

/-- The principal logarithm on each symmetric-part spectral block. -/
def isometrySpectralBlockLog (e : E ≃ₗᵢ[ℝ] E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) :
    (μ : Module.End.Eigenvalues (isometrySymmetricPart e)) →
      Module.End.eigenspace (isometrySymmetricPart e) (μ : ℝ) →L[ℝ]
        Module.End.eigenspace (isometrySymmetricPart e) (μ : ℝ) := fun μ =>
  if hneg : (μ : ℝ) = -1 then
    Real.pi • orthogonalComplexStructureOfEvenFinrankCLM (by
      rw [hneg]
      exact symmetricPart_negOneEigenspace_finrank_even_of_det_eq_one e hdet)
  else if hone : (μ : ℝ) = 1 then 0
  else
    isometryLogOnInteriorEigenspace e (μ : ℝ)

theorem exp_isometrySpectralBlockLog (e : E ≃ₗᵢ[ℝ] E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (μ : Module.End.Eigenvalues (isometrySymmetricPart e)) :
    NormedSpace.exp (isometrySpectralBlockLog e hdet μ) =
      (isometryActionOnEigenspace e (μ : ℝ)).toContinuousLinearMap := by
  unfold isometrySpectralBlockLog
  split_ifs with hneg hone
  · rw [exp_pi_smul_orthogonalComplexStructureOfEvenFinrank]
    apply ContinuousLinearMap.ext
    intro x
    change -x = isometryActionOnEigenspace e (μ : ℝ) x
    symm
    ext
    rw [isometryActionOnEigenspace_apply_coe]
    apply isometry_apply_of_symmetricPart_eigenvalue_neg_one
    have hx := Module.End.mem_eigenspace_iff.mp x.2
    simpa only [hneg, neg_smul, one_smul] using hx
  · rw [NormedSpace.exp_zero]
    apply ContinuousLinearMap.ext
    intro x
    change x = isometryActionOnEigenspace e (μ : ℝ) x
    symm
    ext
    rw [isometryActionOnEigenspace_apply_coe]
    apply isometry_apply_of_symmetricPart_eigenvalue_one
    have hx := Module.End.mem_eigenspace_iff.mp x.2
    simpa only [hone, one_smul] using hx
  · apply exp_isometryLogOnInteriorEigenspace
    have hc := symmetricPart_eigenvalueSubtype_mem_Icc e μ
    exact ⟨lt_of_le_of_ne hc.1 (Ne.symm hneg),
      lt_of_le_of_ne hc.2 hone⟩

theorem isometrySpectralBlockLog_skew_inner (e : E ≃ₗᵢ[ℝ] E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (μ : Module.End.Eigenvalues (isometrySymmetricPart e))
    (x y : Module.End.eigenspace (isometrySymmetricPart e) (μ : ℝ)) :
    inner ℝ (isometrySpectralBlockLog e hdet μ x) y =
      -inner ℝ x (isometrySpectralBlockLog e hdet μ y) := by
  unfold isometrySpectralBlockLog
  split_ifs with hneg hone
  · simp only [orthogonalComplexStructureOfEvenFinrankCLM, _root_.smul_apply,
      LinearMap.coe_toContinuousLinearMap', inner_smul_left, inner_smul_right,
      conj_trivial]
    rw [orthogonalComplexStructureOfEvenFinrank_skew_inner]
    ring
  · simp
  · simp only [isometryLogOnInteriorEigenspace,
      isometryComplexStructureOnEigenspaceCLM, _root_.smul_apply,
      LinearMap.coe_toContinuousLinearMap', inner_smul_left, inner_smul_right,
      conj_trivial]
    rw [isometryComplexStructureOnEigenspace_skew_inner]
    ring

theorem piLpBlockDiagonal_skew_inner
    (L : (i : I) → V i →L[ℝ] V i)
    (hL : ∀ i x y, inner ℝ (L i x) y = -inner ℝ x (L i y))
    (x y : PiLp 2 V) :
    inner ℝ (piLpBlockDiagonal L x) y =
      -inner ℝ x (piLpBlockDiagonal L y) := by
  simp only [PiLp.inner_apply, piLpBlockDiagonal_apply_apply]
  simp_rw [hL]
  rw [Finset.sum_neg_distrib]

theorem continuousLinearEquivConj_skew_inner_of_linearIsometryEquiv
    (q : E ≃ₗᵢ[ℝ] W) (L : W →L[ℝ] W)
    (hL : ∀ x y, inner ℝ (L x) y = -inner ℝ x (L y)) (x y : E) :
    inner ℝ (continuousLinearEquivConj q.toContinuousLinearEquiv L x) y =
      -inner ℝ x (continuousLinearEquivConj q.toContinuousLinearEquiv L y) := by
  change inner ℝ (q.symm (L (q x))) y = -inner ℝ x (q.symm (L (q y)))
  calc
    inner ℝ (q.symm (L (q x))) y =
        inner ℝ (L (q x)) (q y) := by
      simpa using q.symm.inner_map_map (L (q x)) (q y)
    _ = -inner ℝ (q x) (L (q y)) := hL _ _
    _ = -inner ℝ x (q.symm (L (q y))) := by
      congr 1
      simpa using q.inner_map_map x (q.symm (L (q y)))

/-- The principal real logarithm of a determinant-one real isometry, assembled
over the eigenspaces of its symmetric part. -/
def isometrySpectralLogCLM (e : E ≃ₗᵢ[ℝ] E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) : E →L[ℝ] E :=
  continuousLinearEquivConj
    (isometrySymmetricPart_isSymmetric e).diagonalization.toContinuousLinearEquiv
    (piLpBlockDiagonal (isometrySpectralBlockLog e hdet))

/-- The assembled principal logarithm exponentiates to the original isometry. -/
theorem exp_isometrySpectralLogCLM (e : E ≃ₗᵢ[ℝ] E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) :
    NormedSpace.exp (isometrySpectralLogCLM e hdet) =
      e.toLinearEquiv.toLinearMap.toContinuousLinearMap := by
  rw [isometrySpectralLogCLM, exp_continuousLinearEquivConj,
    exp_piLpBlockDiagonal]
  simp_rw [exp_isometrySpectralBlockLog e hdet]
  apply ContinuousLinearMap.ext
  intro x
  change (isometrySymmetricPart_isSymmetric e).diagonalization.symm
      (piLpBlockDiagonal
        (fun μ : Module.End.Eigenvalues (isometrySymmetricPart e) =>
          (isometryActionOnEigenspace e (μ : ℝ)).toContinuousLinearMap)
        ((isometrySymmetricPart_isSymmetric e).diagonalization x)) = e x
  rw [LinearMap.IsSymmetric.diagonalization_symm_apply]
  change ∑ μ : Module.End.Eigenvalues (isometrySymmetricPart e),
      ((isometryActionOnEigenspace e (μ : ℝ))
        ((isometrySymmetricPart_isSymmetric e).diagonalization x μ) : E) = e x
  simp_rw [isometryActionOnEigenspace_apply_coe]
  rw [← map_sum]
  congr 1
  rw [← LinearMap.IsSymmetric.diagonalization_symm_apply]
  exact (isometrySymmetricPart_isSymmetric e).diagonalization.symm_apply_apply x

theorem isometrySpectralLogCLM_skew_inner (e : E ≃ₗᵢ[ℝ] E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) (x y : E) :
    inner ℝ (isometrySpectralLogCLM e hdet x) y =
      -inner ℝ x (isometrySpectralLogCLM e hdet y) := by
  rw [isometrySpectralLogCLM]
  apply continuousLinearEquivConj_skew_inner_of_linearIsometryEquiv
  exact piLpBlockDiagonal_skew_inner _
    (isometrySpectralBlockLog_skew_inner e hdet)

end SpectralLogAssembly

/-! ### Sharp Hilbert--Schmidt budget and matrix form -/

section SpectralLogEnergy

variable {I : Type*} [Fintype I]
variable {V : I → Type*}
variable [(i : I) → NormedAddCommGroup (V i)]
variable [(i : I) → InnerProductSpace ℝ (V i)]
variable [(i : I) → FiniteDimensional ℝ (V i)]

/-- Trace of a block-diagonal operator on a finite Hilbert direct sum. -/
theorem trace_piLpBlockDiagonal
    (L : (i : I) → V i →L[ℝ] V i) :
    LinearMap.trace ℝ (PiLp 2 V) (piLpBlockDiagonal L).toLinearMap =
      ∑ i, LinearMap.trace ℝ (V i) (L i).toLinearMap := by
  classical
  let B : (i : I) → OrthonormalBasis (Fin (Module.finrank ℝ (V i))) ℝ (V i) :=
    fun i => stdOrthonormalBasis ℝ (V i)
  rw [LinearMap.trace_eq_sum_inner _ (Pi.orthonormalBasis B)]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i hi
  rw [LinearMap.trace_eq_sum_inner _ (B i)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Pi.orthonormalBasis_apply]
  rw [PiLp.inner_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k hk hki
    simp [hki]
  · simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The principal angle attached to a symmetric-part spectral block. -/
def isometrySpectralBlockAngle (e : E ≃ₗᵢ[ℝ] E)
    (mu : Module.End.Eigenvalues (isometrySymmetricPart e)) : ℝ :=
  if (mu : ℝ) = -1 then Real.pi
  else if (mu : ℝ) = 1 then 0
  else Real.arccos (mu : ℝ)

theorem isometrySpectralBlockLog_sq_apply (e : E ≃ₗᵢ[ℝ] E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (mu : Module.End.Eigenvalues (isometrySymmetricPart e))
    (x : Module.End.eigenspace (isometrySymmetricPart e) (mu : ℝ)) :
    isometrySpectralBlockLog e hdet mu
        (isometrySpectralBlockLog e hdet mu x) =
      -(isometrySpectralBlockAngle e mu) ^ 2 • x := by
  unfold isometrySpectralBlockLog isometrySpectralBlockAngle
  split_ifs with hneg hone
  · simp only [_root_.smul_apply, map_smul]
    rw [orthogonalComplexStructureOfEvenFinrankCLM,
      LinearMap.coe_toContinuousLinearMap',
      orthogonalComplexStructureOfEvenFinrank_sq_apply]
    module
  · simp
  · simp only [isometryLogOnInteriorEigenspace,
      isometryComplexStructureOnEigenspaceCLM, _root_.smul_apply, map_smul,
      LinearMap.coe_toContinuousLinearMap']
    have hc := symmetricPart_eigenvalueSubtype_mem_Icc e mu
    rw [isometryComplexStructureOnEigenspace_sq_apply e (mu : ℝ)
      ⟨lt_of_le_of_ne hc.1 (Ne.symm hneg), lt_of_le_of_ne hc.2 hone⟩]
    module

theorem trace_isometrySpectralBlockLog_sq (e : E ≃ₗᵢ[ℝ] E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (mu : Module.End.Eigenvalues (isometrySymmetricPart e)) :
    LinearMap.trace ℝ _
        ((isometrySpectralBlockLog e hdet mu *
          isometrySpectralBlockLog e hdet mu).toLinearMap) =
      -(isometrySpectralBlockAngle e mu) ^ 2 *
        (Module.finrank ℝ
          (Module.End.eigenspace (isometrySymmetricPart e) (mu : ℝ)) : ℝ) := by
  let F := Module.End.eigenspace (isometrySymmetricPart e) (mu : ℝ)
  let a := isometrySpectralBlockAngle e mu
  have hsquare :
      ((isometrySpectralBlockLog e hdet mu *
        isometrySpectralBlockLog e hdet mu).toLinearMap) =
        (-a ^ 2) • (LinearMap.id : F →ₗ[ℝ] F) := by
    apply LinearMap.ext
    intro x
    change isometrySpectralBlockLog e hdet mu
        (isometrySpectralBlockLog e hdet mu x) = (-a ^ 2) • x
    simpa only [a, neg_smul] using
      isometrySpectralBlockLog_sq_apply e hdet mu x
  rw [hsquare]
  rw [map_smul, LinearMap.trace_id]
  dsimp only [a, F]
  ring

theorem trace_isometrySpectralLog_sq (e : E ≃ₗᵢ[ℝ] E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) :
    LinearMap.trace ℝ E
        ((isometrySpectralLogCLM e hdet *
          isometrySpectralLogCLM e hdet).toLinearMap) =
      ∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
        -(isometrySpectralBlockAngle e mu) ^ 2 *
          (Module.finrank ℝ
            (Module.End.eigenspace (isometrySymmetricPart e) (mu : ℝ)) : ℝ) := by
  let q := (isometrySymmetricPart_isSymmetric e).diagonalization.toContinuousLinearEquiv
  let B := piLpBlockDiagonal (isometrySpectralBlockLog e hdet)
  have hmul : isometrySpectralLogCLM e hdet * isometrySpectralLogCLM e hdet =
      continuousLinearEquivConj q (B * B) := by
    change continuousLinearEquivConj q B * continuousLinearEquivConj q B =
      continuousLinearEquivConj q (B * B)
    exact (continuousLinearEquivConjAlgHom q).map_mul B B |>.symm
  rw [hmul]
  change LinearMap.trace ℝ E
      (q.symm.toLinearEquiv.conj (B * B).toLinearMap) = _
  rw [LinearMap.trace_conj']
  have hBsq : B * B = piLpBlockDiagonal
      (fun mu => isometrySpectralBlockLog e hdet mu *
        isometrySpectralBlockLog e hdet mu) := by
    change piLpBlockDiagonal (isometrySpectralBlockLog e hdet) *
      piLpBlockDiagonal (isometrySpectralBlockLog e hdet) = _
    exact (piLpBlockDiagonalAlgHom.map_mul _ _).symm
  rw [hBsq, trace_piLpBlockDiagonal]
  apply Finset.sum_congr rfl
  intro mu hmu
  exact trace_isometrySpectralBlockLog_sq e hdet mu

theorem isometrySpectralBlock_finrank_even_of_ne_one
    (e : E ≃ₗᵢ[ℝ] E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (mu : Module.End.Eigenvalues (isometrySymmetricPart e))
    (hone : (mu : ℝ) ≠ 1) :
    Even (Module.finrank ℝ
      (Module.End.eigenspace (isometrySymmetricPart e) (mu : ℝ))) := by
  by_cases hneg : (mu : ℝ) = -1
  · rw [hneg]
    exact symmetricPart_negOneEigenspace_finrank_even_of_det_eq_one e hdet
  · apply isometrySymmetricPart_interior_eigenspace_finrank_even e (mu : ℝ)
    have hc := symmetricPart_eigenvalueSubtype_mem_Icc e mu
    exact ⟨lt_of_le_of_ne hc.1 (Ne.symm hneg), lt_of_le_of_ne hc.2 hone⟩

theorem isometrySpectralBlockAngle_mem_Icc (e : E ≃ₗᵢ[ℝ] E)
    (mu : Module.End.Eigenvalues (isometrySymmetricPart e)) :
    isometrySpectralBlockAngle e mu ∈ Set.Icc (0 : ℝ) Real.pi := by
  unfold isometrySpectralBlockAngle
  split_ifs
  · exact ⟨Real.pi_nonneg, le_rfl⟩
  · exact ⟨le_rfl, Real.pi_nonneg⟩
  · exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- Half the dimension of a nontrivial spectral rotation block. -/
def isometrySpectralBlockHalfDim (e : E ≃ₗᵢ[ℝ] E)
    (mu : Module.End.Eigenvalues (isometrySymmetricPart e)) : ℕ :=
  if (mu : ℝ) = 1 then 0 else
    Module.finrank ℝ
      (Module.End.eigenspace (isometrySymmetricPart e) (mu : ℝ)) / 2

theorem two_mul_sum_isometrySpectralBlockHalfDim_le_finrank
    (e : E ≃ₗᵢ[ℝ] E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) :
    2 * ∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
        isometrySpectralBlockHalfDim e mu ≤ Module.finrank ℝ E := by
  let d := fun mu : Module.End.Eigenvalues (isometrySymmetricPart e) =>
    Module.finrank ℝ
      (Module.End.eigenspace (isometrySymmetricPart e) (mu : ℝ))
  let k := isometrySpectralBlockHalfDim e
  have hpoint : ∀ mu, 2 * k mu ≤ d mu := by
    intro mu
    by_cases hone : (mu : ℝ) = 1
    · simp [k, isometrySpectralBlockHalfDim, hone]
    · have heven := isometrySpectralBlock_finrank_even_of_ne_one e hdet mu hone
      rcases heven with ⟨r, hr⟩
      have hd : d mu = r + r := by simpa only [d] using hr
      simp only [k, isometrySpectralBlockHalfDim, hone, ↓reduceIte]
      omega
  have hsum : 2 * ∑ mu, k mu ≤ ∑ mu, d mu := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun mu hmu => hpoint mu
  have hfin : (∑ mu, d mu) = Module.finrank ℝ E := by
    let q := (isometrySymmetricPart_isSymmetric e).diagonalization
    calc
      (∑ mu, d mu) = Module.finrank ℝ
          ((mu : Module.End.Eigenvalues (isometrySymmetricPart e)) →
            Module.End.eigenspace (isometrySymmetricPart e) (mu : ℝ)) := by
        rw [Module.finrank_pi_fintype]
      _ = Module.finrank ℝ (PiLp 2
          (fun mu : Module.End.Eigenvalues (isometrySymmetricPart e) =>
            Module.End.eigenspace (isometrySymmetricPart e) (mu : ℝ))) :=
        (LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ
          ((mu : Module.End.Eigenvalues (isometrySymmetricPart e)) →
            Module.End.eigenspace (isometrySymmetricPart e) (mu : ℝ)))).symm
      _ = Module.finrank ℝ E := (LinearEquiv.finrank_eq q.toLinearEquiv).symm
  rw [hfin] at hsum
  simpa only [k] using hsum

theorem sum_isometrySpectralBlockHalfDim_le_finrank_div_two
    (e : E ≃ₗᵢ[ℝ] E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) :
    (∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
      isometrySpectralBlockHalfDim e mu) ≤ Module.finrank ℝ E / 2 := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 2)).2
  have h := two_mul_sum_isometrySpectralBlockHalfDim_le_finrank e hdet
  omega

theorem isometrySpectralBlock_trace_energy_eq (e : E ≃ₗᵢ[ℝ] E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (mu : Module.End.Eigenvalues (isometrySymmetricPart e)) :
    -(1 / 2 : ℝ) *
        (-(isometrySpectralBlockAngle e mu) ^ 2 *
          (Module.finrank ℝ
            (Module.End.eigenspace (isometrySymmetricPart e) (mu : ℝ)) : ℝ)) =
      (isometrySpectralBlockAngle e mu) ^ 2 *
        (isometrySpectralBlockHalfDim e mu : ℝ) := by
  by_cases hone : (mu : ℝ) = 1
  · have hneg : (mu : ℝ) ≠ -1 := by linarith
    have ha : isometrySpectralBlockAngle e mu = 0 := by
      unfold isometrySpectralBlockAngle
      rw [if_neg hneg, if_pos hone]
    have hk : isometrySpectralBlockHalfDim e mu = 0 := by
      unfold isometrySpectralBlockHalfDim
      rw [if_pos hone]
    rw [ha, hk]
    norm_num
  · have heven := isometrySpectralBlock_finrank_even_of_ne_one e hdet mu hone
    rcases heven with ⟨r, hr⟩
    have hdiv : Module.finrank ℝ
        (Module.End.eigenspace (isometrySymmetricPart e) (mu : ℝ)) / 2 = r := by
      omega
    rw [isometrySpectralBlockHalfDim, if_neg hone, hdiv]
    rw [hr]
    push_cast
    ring

/-- The global principal logarithm has squared half-Hilbert--Schmidt energy
at most `pi^2 * floor (dim E / 2)`. -/
theorem isometrySpectralLog_trace_energy_le (e : E ≃ₗᵢ[ℝ] E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) :
    -(1 / 2 : ℝ) * LinearMap.trace ℝ E
        ((isometrySpectralLogCLM e hdet *
          isometrySpectralLogCLM e hdet).toLinearMap) ≤
      Real.pi ^ 2 * (Module.finrank ℝ E / 2 : ℕ) := by
  rw [trace_isometrySpectralLog_sq e hdet, Finset.mul_sum]
  calc
    ∑ mu, -(1 / 2 : ℝ) *
          (-(isometrySpectralBlockAngle e mu) ^ 2 *
            (Module.finrank ℝ
              (Module.End.eigenspace (isometrySymmetricPart e) (mu : ℝ)) : ℝ)) =
        ∑ mu, (isometrySpectralBlockAngle e mu) ^ 2 *
          (isometrySpectralBlockHalfDim e mu : ℝ) := by
            apply Finset.sum_congr rfl
            intro mu hmu
            exact isometrySpectralBlock_trace_energy_eq e hdet mu
    _ ≤ ∑ mu, Real.pi ^ 2 *
          (isometrySpectralBlockHalfDim e mu : ℝ) := by
            apply Finset.sum_le_sum
            intro mu hmu
            apply mul_le_mul_of_nonneg_right
            · exact (sq_le_sq₀
                (isometrySpectralBlockAngle_mem_Icc e mu).1
                Real.pi_nonneg).mpr
                (isometrySpectralBlockAngle_mem_Icc e mu).2
            · positivity
    _ = Real.pi ^ 2 * (∑ mu,
          isometrySpectralBlockHalfDim e mu : ℕ) := by
            push_cast
            rw [Finset.mul_sum]
    _ ≤ Real.pi ^ 2 * (Module.finrank ℝ E / 2 : ℕ) := by
            apply mul_le_mul_of_nonneg_left
            · exact_mod_cast
                sum_isometrySpectralBlockHalfDim_le_finrank_div_two e hdet
            · positivity

end SpectralLogEnergy

section OrthogonalMatrixSpectralLog

/-- For a real skew matrix, half the negative trace of its squared Euclidean
operator is its squared half-Hilbert--Schmidt norm. -/
theorem hsNormSq_eq_neg_half_trace_toEuclideanLin_sq {n : ℕ}
    (A : Mat n) (hA : A.transpose = -A) :
    hsNormSq A = -(1 / 2 : ℝ) *
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (A.toEuclideanLin * A.toEuclideanLin) := by
  have hmul : A.toEuclideanLin * A.toEuclideanLin =
      (A * A).toEuclideanLin := by
    rw [Module.End.mul_eq_comp, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact (Matrix.toLin_mul
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A A).symm
  rw [hmul, LinearMap.trace_eq_matrix_trace ℝ
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.toMatrix_toLin]
  calc
    hsNormSq A = (1 / 2 : ℝ) * frobeniusSq A := by
      rw [frobeniusSq_eq_two_hsNormSq]
      ring
    _ = -(1 / 2 : ℝ) * (A * A).trace := by
      unfold frobeniusSq
      rw [hA, Matrix.neg_mul]
      simp only [Matrix.trace_neg]
      ring

/-- The Euclidean-space isometry represented by an orthogonal matrix. -/
def orthogonalMatrixLinearIsometryEquiv {n : ℕ}
    (U : OrthogonalMatrix n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  Unitary.linearIsometryEquiv
    ⟨(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) U.1, by
      rw [Unitary.mem_iff]
      let F := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      have hu1 : star U.1 * U.1 = 1 := by
        simpa only [Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial] using U.2.1
      have hu2 : U.1 * star U.1 = 1 := by
        simpa only [Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial] using U.2.2
      constructor
      · simpa only [map_star, map_mul, map_one] using congrArg F hu1
      · simpa only [map_star, map_mul, map_one] using congrArg F hu2⟩

@[simp] theorem orthogonalMatrixLinearIsometryEquiv_coe {n : ℕ}
    (U : OrthogonalMatrix n) :
    (orthogonalMatrixLinearIsometryEquiv U :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) U.1 := rfl

theorem det_orthogonalMatrixLinearIsometryEquiv {n : ℕ}
    (U : OrthogonalMatrix n) :
    LinearMap.det
      (orthogonalMatrixLinearIsometryEquiv U).toLinearEquiv.toLinearMap =
      U.1.det := by
  have he :
      (orthogonalMatrixLinearIsometryEquiv U).toLinearEquiv.toLinearMap =
        U.1.toEuclideanLin := rfl
  rw [he]
  exact LinearMap.det_toLpLin 2 U.1

/-- The principal skew-symmetric matrix logarithm of a determinant-one
orthogonal matrix. -/
def orthogonalMatrixSpectralLog {n : ℕ} (U : OrthogonalMatrix n)
    (hdet : U.1.det = 1) : Mat n :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm
    (isometrySpectralLogCLM (orthogonalMatrixLinearIsometryEquiv U)
      (det_orthogonalMatrixLinearIsometryEquiv U |>.trans hdet))

theorem toEuclideanCLM_orthogonalMatrixSpectralLog {n : ℕ}
    (U : OrthogonalMatrix n) (hdet : U.1.det = 1) :
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
        (orthogonalMatrixSpectralLog U hdet) =
      isometrySpectralLogCLM (orthogonalMatrixLinearIsometryEquiv U)
        (det_orthogonalMatrixLinearIsometryEquiv U |>.trans hdet) := by
  exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).apply_symm_apply _

theorem orthogonalMatrixSpectralLog_skew {n : ℕ}
    (U : OrthogonalMatrix n) (hdet : U.1.det = 1) :
    (orthogonalMatrixSpectralLog U hdet).transpose =
      -orthogonalMatrixSpectralLog U hdet := by
  let e := orthogonalMatrixLinearIsometryEquiv U
  let hd : LinearMap.det e.toLinearEquiv.toLinearMap = 1 :=
    det_orthogonalMatrixLinearIsometryEquiv U |>.trans hdet
  let L := isometrySpectralLogCLM e hd
  let A := orthogonalMatrixSpectralLog U hdet
  have hLA : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A = L :=
    toEuclideanCLM_orthogonalMatrixSpectralLog U hdet
  have hadj : LinearMap.adjoint L.toLinearMap = -L.toLinearMap := by
    apply LinearMap.ext
    intro y
    apply ext_inner_left ℝ
    intro x
    rw [LinearMap.adjoint_inner_right]
    change inner ℝ (isometrySpectralLogCLM e hd x) y =
      inner ℝ x (-isometrySpectralLogCLM e hd y)
    simpa using isometrySpectralLogCLM_skew_inner e hd x y
  have hmat := LinearMap.toMatrix_adjoint
    (EuclideanSpace.basisFun (Fin n) ℝ)
    (EuclideanSpace.basisFun (Fin n) ℝ) L.toLinearMap
  have hA_matrix : LinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L.toLinearMap = A := by
    rw [← hLA]
    change LinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A.toEuclideanLin = A
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_toLin]
  rw [hadj, map_neg, hA_matrix] at hmat
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hmat.symm

/-- Sharp squared half-Hilbert--Schmidt budget for the principal matrix log. -/
theorem orthogonalMatrixSpectralLog_hsNormSq_le {n : ℕ}
    (U : OrthogonalMatrix n) (hdet : U.1.det = 1) :
    hsNormSq (orthogonalMatrixSpectralLog U hdet) ≤
      Real.pi ^ 2 * (n / 2 : ℕ) := by
  let e := orthogonalMatrixLinearIsometryEquiv U
  let hd : LinearMap.det e.toLinearEquiv.toLinearMap = 1 :=
    det_orthogonalMatrixLinearIsometryEquiv U |>.trans hdet
  let L := isometrySpectralLogCLM e hd
  let A := orthogonalMatrixSpectralLog U hdet
  have hLA : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A = L :=
    toEuclideanCLM_orthogonalMatrixSpectralLog U hdet
  have hlin : A.toEuclideanLin = L.toLinearMap := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, hLA]
  rw [hsNormSq_eq_neg_half_trace_toEuclideanLin_sq A
    (orthogonalMatrixSpectralLog_skew U hdet), hlin]
  rw [← ContinuousLinearMap.toLinearMap_mul]
  simpa only [L, finrank_euclideanSpace_fin] using
    isometrySpectralLog_trace_energy_le e hd

/-- Sharp half-Hilbert--Schmidt norm budget for the principal matrix log. -/
theorem orthogonalMatrixSpectralLog_hsNorm_le {n : ℕ}
    (U : OrthogonalMatrix n) (hdet : U.1.det = 1) :
    hsNorm (orthogonalMatrixSpectralLog U hdet) ≤
      Real.pi * Real.sqrt (n / 2 : ℕ) := by
  apply (sq_le_sq₀ (hsNorm_nonneg _)
    (mul_nonneg Real.pi_nonneg (Real.sqrt_nonneg _))).mp
  rw [hsNorm_sq, mul_pow, Real.sq_sqrt (by positivity)]
  exact orthogonalMatrixSpectralLog_hsNormSq_le U hdet

/-- The principal matrix logarithm exponentiates exactly to the input. -/
theorem exp_orthogonalMatrixSpectralLog {n : ℕ}
    (U : OrthogonalMatrix n) (hdet : U.1.det = 1) :
    NormedSpace.exp (orthogonalMatrixSpectralLog U hdet) = U.1 := by
  let F := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  let e := orthogonalMatrixLinearIsometryEquiv U
  let hd : LinearMap.det e.toLinearEquiv.toLinearMap = 1 :=
    det_orthogonalMatrixLinearIsometryEquiv U |>.trans hdet
  let L := isometrySpectralLogCLM e hd
  let A := orthogonalMatrixSpectralLog U hdet
  have hLA : F A = L :=
    toEuclideanCLM_orthogonalMatrixSpectralLog U hdet
  have hcont : Continuous F :=
    F.toAlgEquiv.toLinearEquiv.continuous_of_finiteDimensional
  letI : Algebra ℚ (Mat n) := Algebra.restrictScalars ℚ ℝ _
  letI : NormedAlgebra ℚ (Mat n) := NormedAlgebra.restrictScalars ℚ ℝ _
  letI : Algebra ℚ (EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)) := Algebra.restrictScalars ℚ ℝ _
  letI : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)) := NormedAlgebra.restrictScalars ℚ ℝ _
  apply F.injective
  calc
    F (NormedSpace.exp A) = NormedSpace.exp (F A) :=
      NormedSpace.map_exp F hcont A
    _ = NormedSpace.exp L := by rw [hLA]
    _ = (e : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)) := exp_isometrySpectralLogCLM e hd
    _ = F U.1 := rfl

/-- Sharp single-logarithm form: every determinant-one real orthogonal
matrix is one skew exponential with the optimal universal radius. -/
theorem exists_skew_log_of_det_one {n : ℕ} (U : OrthogonalMatrix n)
    (hdet : U.1.det = 1) :
    ∃ A : SkewMatrix n,
      skewExp A = U ∧
      hsNormSq A.1 ≤ Real.pi ^ 2 * (n / 2 : ℕ) ∧
      hsNorm A.1 ≤ Real.pi * Real.sqrt (n / 2 : ℕ) := by
  let A : SkewMatrix n :=
    ⟨orthogonalMatrixSpectralLog U hdet,
      orthogonalMatrixSpectralLog_skew U hdet⟩
  refine ⟨A, ?_, ?_, ?_⟩
  · apply Subtype.ext
    exact exp_orthogonalMatrixSpectralLog U hdet
  · exact orthogonalMatrixSpectralLog_hsNormSq_le U hdet
  · exact orthogonalMatrixSpectralLog_hsNorm_le U hdet

/-- Equal-determinant endpoints are joined by one sharp skew exponential. -/
theorem exists_sharp_single_exp_of_det_eq {n : ℕ}
    (U V : OrthogonalMatrix n) (hdet : U.1.det = V.1.det) :
    ∃ A : SkewMatrix n,
      skewExp A * U = V ∧
      hsNormSq A.1 ≤ Real.pi ^ 2 * (n / 2 : ℕ) ∧
      hsNorm A.1 ≤ Real.pi * Real.sqrt (n / 2 : ℕ) := by
  let R : OrthogonalMatrix n := V * U⁻¹
  have hUorth : U.1.transpose * U.1 = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.2
  have hUdet_sq : U.1.det * U.1.det = 1 := by
    have h := congrArg Matrix.det hUorth
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using h
  have hRdet : R.1.det = 1 := by
    change (V.1 * U.1.transpose).det = 1
    rw [Matrix.det_mul, Matrix.det_transpose, ← hdet]
    exact hUdet_sq
  obtain ⟨A, hAexp, hAsq, hAnorm⟩ := exists_skew_log_of_det_one R hRdet
  refine ⟨A, ?_, hAsq, hAnorm⟩
  rw [hAexp]
  apply Subtype.ext
  change (V.1 * U.1.transpose) * U.1 = V.1
  rw [Matrix.mul_assoc, hUorth, Matrix.mul_one]

end OrthogonalMatrixSpectralLog

end

end RotationMixing
