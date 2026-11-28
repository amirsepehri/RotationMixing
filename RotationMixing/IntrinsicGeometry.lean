import RotationMixing.Frame
import RotationMixing.MatrixGeometry
import RotationMixing.LocalToGlobal

open scoped Matrix.Norms.L2Operator ENNReal NNReal
open MeasureTheory Set

namespace RotationMixing

noncomputable section

abbrev SkewMatrix (n : ℕ) := { A : Mat n // A.transpose = -A }

instance (n : ℕ) : Neg (SkewMatrix n) :=
  ⟨fun A ↦ ⟨-A.1, by simp [A.2]⟩⟩

@[simp] theorem SkewMatrix.coe_neg {n : ℕ} (A : SkewMatrix n) :
    ((-A : SkewMatrix n) : Mat n) = -(A.1) := rfl

def skewExp {n : ℕ} (A : SkewMatrix n) : OrthogonalMatrix n := by
  refine ⟨NormedSpace.exp A.1, ?_⟩
  rw [Matrix.mem_orthogonalGroup_iff, ← Matrix.exp_transpose, A.2]
  rw [← Matrix.exp_add_of_commute]
  · simp
  · simpa using (Commute.refl A.1).neg_right

@[simp] theorem skewExp_coe {n : ℕ} (A : SkewMatrix n) :
    (skewExp A : Mat n) = NormedSpace.exp A.1 := rfl

@[simp] theorem skewExp_neg {n : ℕ} (A : SkewMatrix n) :
    skewExp (-A) = (skewExp A)⁻¹ := by
  apply Subtype.ext
  rw [show ((skewExp A)⁻¹ : OrthogonalMatrix n).1 =
      (NormedSpace.exp A.1).transpose by rfl]
  simp only [skewExp_coe, SkewMatrix.coe_neg, ← Matrix.exp_transpose, A.2]

/-- Flatten a matrix into Euclidean coordinate space. -/
def matrixEuclideanLinearMap (n : ℕ) :
    Mat n →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin n) where
  toFun A := WithLp.toLp 2 fun q ↦ A q.1 q.2
  map_add' A B := by
    apply PiLp.ext
    intro q
    simp
  map_smul' c A := by
    apply PiLp.ext
    intro q
    simp

noncomputable def matrixEuclideanCLM (n : ℕ) :
    Mat n →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
  LinearMap.toContinuousLinearMap (matrixEuclideanLinearMap n)

@[simp] theorem matrixEuclideanCLM_apply {n : ℕ} (A : Mat n)
    (q : Fin n × Fin n) :
    (matrixEuclideanCLM n A).ofLp q = A q.1 q.2 := rfl

theorem norm_matrixEuclideanCLM {n : ℕ} (A : Mat n) :
    ‖matrixEuclideanCLM n A‖ = Real.sqrt (frobeniusSq A) := by
  rw [EuclideanSpace.norm_eq, frobeniusSq_eq_sum, Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  simp [Real.norm_eq_abs, sq_abs]

theorem norm_matrixEuclideanCLM_mul_left_orthogonal {n : ℕ}
    (U : OrthogonalMatrix n) (A : Mat n) :
    ‖matrixEuclideanCLM n (U.1 * A)‖ = ‖matrixEuclideanCLM n A‖ := by
  rw [norm_matrixEuclideanCLM, norm_matrixEuclideanCLM,
    frobeniusSq_mul_left_orthogonal]

theorem norm_matrixEuclideanCLM_exp_smul_mul {n : ℕ}
    (A : SkewMatrix n) (t : ℝ) :
    ‖matrixEuclideanCLM n (NormedSpace.exp (t • A.1) * A.1)‖ =
      ‖matrixEuclideanCLM n A.1‖ := by
  let tA : SkewMatrix n := ⟨t • A.1, by simp [A.2]⟩
  simpa [tA, skewExp] using
    norm_matrixEuclideanCLM_mul_left_orthogonal (skewExp tA) A.1

theorem norm_matrixEuclideanCLM_exp_sub_one_le {n : ℕ} (A : SkewMatrix n) :
    ‖matrixEuclideanCLM n (NormedSpace.exp A.1 - (1 : Mat n))‖ ≤
      ‖matrixEuclideanCLM n A.1‖ := by
  let f : ℝ → Mat n := fun t ↦ NormedSpace.exp (t • A.1)
  have hderiv (t : ℝ) : HasDerivAt f (NormedSpace.exp (t • A.1) * A.1) t :=
    hasDerivAt_exp_smul_const A.1 t
  have hderiv_eq : deriv f = fun t ↦ NormedSpace.exp (t • A.1) * A.1 := by
    funext t
    exact (hderiv t).deriv
  have hint : IntervalIntegrable (deriv f) volume 0 1 := by
    rw [hderiv_eq]
    apply Continuous.intervalIntegrable
    exact (continuous_iff_continuousAt.2 fun t ↦ (hderiv t).continuousAt).mul continuous_const
  have hftc : ∫ t in (0 : ℝ)..1, deriv f t = f 1 - f 0 := by
    apply intervalIntegral.integral_deriv_eq_sub
    · intro t ht
      exact (hderiv t).differentiableAt
    · exact hint
  have hmap :
      ∫ t in (0 : ℝ)..1, matrixEuclideanCLM n (deriv f t) =
        matrixEuclideanCLM n (∫ t in (0 : ℝ)..1, deriv f t) :=
    (matrixEuclideanCLM n).intervalIntegral_comp_comm hint
  have hnorm :
      ‖matrixEuclideanCLM n (∫ t in (0 : ℝ)..1, deriv f t)‖ ≤
        ‖matrixEuclideanCLM n A.1‖ := by
    rw [← hmap]
    calc
      ‖∫ t in (0 : ℝ)..1, matrixEuclideanCLM n (deriv f t)‖ ≤
          ‖matrixEuclideanCLM n A.1‖ * |(1 : ℝ) - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro t ht
        rw [(hderiv t).deriv, norm_matrixEuclideanCLM_exp_smul_mul A t]
      _ = ‖matrixEuclideanCLM n A.1‖ := by simp
  rw [hftc] at hnorm
  simpa [f] using hnorm

theorem frobeniusSq_eq_two_hsNormSq {n : ℕ} (A : Mat n) :
    frobeniusSq A = 2 * hsNormSq A := by
  rw [frobeniusSq_eq_sum, hsNormSq_eq_sum]
  ring

theorem norm_matrixEuclideanCLM_eq_sqrtTwo_mul_hsNorm {n : ℕ} (A : Mat n) :
    ‖matrixEuclideanCLM n A‖ = Real.sqrt 2 * hsNorm A := by
  rw [norm_matrixEuclideanCLM, frobeniusSq_eq_two_hsNormSq, hsNorm,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]

open scoped Matrix.Norms.Frobenius in
theorem frobenius_norm_eq_sqrtTwo_mul_hsNorm {n : ℕ} (A : Mat n) :
    ‖A‖ = Real.sqrt 2 * hsNorm A := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hsNorm_nonneg _))).mp
  rw [frobenius_norm_sq, mul_pow, Real.sq_sqrt (by positivity), hsNorm_sq,
    frobeniusSq_eq_two_hsNormSq]

theorem frobeniusDistance_skewExp_one_le {n : ℕ} (A : SkewMatrix n) :
    frobeniusDistance (skewExp A) 1 ≤ Real.sqrt 2 * hsNorm A.1 := by
  have h := norm_matrixEuclideanCLM_exp_sub_one_le A
  rw [norm_matrixEuclideanCLM_eq_sqrtTwo_mul_hsNorm,
    norm_matrixEuclideanCLM_eq_sqrtTwo_mul_hsNorm] at h
  rw [frobeniusDistance, frobenius_norm_eq_sqrtTwo_mul_hsNorm]
  simpa [skewExp] using h

/-- Conjugation preserves the real skew-symmetric Lie algebra. -/
def conjugateSkew {n : ℕ} (U : OrthogonalMatrix n) (A : SkewMatrix n) :
    SkewMatrix n :=
  ⟨U.1 * A.1 * U.1.transpose, by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, A.2]
    simp [mul_assoc]⟩

@[simp] theorem conjugateSkew_coe {n : ℕ} (U : OrthogonalMatrix n)
    (A : SkewMatrix n) :
    (conjugateSkew U A : Mat n) = U.1 * A.1 * U.1.transpose := rfl

@[simp] theorem hsNorm_conjugateSkew {n : ℕ} (U : OrthogonalMatrix n)
    (A : SkewMatrix n) : hsNorm (conjugateSkew U A).1 = hsNorm A.1 := by
  have hfrob : frobeniusSq (U.1 * A.1 * U.1.transpose) = frobeniusSq A.1 := by
    calc
      frobeniusSq (U.1 * A.1 * U.1.transpose) = frobeniusSq (U.1 * A.1) := by
        simpa using frobeniusSq_mul_right_orthogonal (U.1 * A.1)
          (Matrix.UnitaryGroup.transpose U)
      _ = frobeniusSq A.1 := frobeniusSq_mul_left_orthogonal U A.1
  have hsq : hsNormSq (conjugateSkew U A).1 = hsNormSq A.1 := by
    change hsNormSq (U.1 * A.1 * U.1.transpose) = hsNormSq A.1
    rw [frobeniusSq_eq_two_hsNormSq, frobeniusSq_eq_two_hsNormSq] at hfrob
    linarith
  unfold hsNorm
  rw [hsq]

/-- Scalar multiplication within the skew-symmetric Lie algebra. -/
def scaleSkew {n : ℕ} (r : ℝ) (A : SkewMatrix n) : SkewMatrix n :=
  ⟨r • A.1, by simp [A.2]⟩

@[simp] theorem scaleSkew_coe {n : ℕ} (r : ℝ) (A : SkewMatrix n) :
    (scaleSkew r A : Mat n) = r • A.1 := rfl

theorem hsNorm_scaleSkew_of_nonneg {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (A : SkewMatrix n) : hsNorm (scaleSkew r A).1 = r * hsNorm A.1 := by
  apply (sq_eq_sq₀ (hsNorm_nonneg _) (mul_nonneg hr (hsNorm_nonneg _))).mp
  rw [hsNorm_sq]
  change hsNormSq (r • A.1) = (r * hsNorm A.1) ^ 2
  have hsq : hsNormSq (r • A.1) = r ^ 2 * hsNormSq A.1 := by
    simp only [hsNormSq, hsInner_smul_left, hsInner_smul_right]
    ring
  rw [hsq, mul_pow, hsNorm_sq]

@[simp] theorem skewExp_conjugateSkew {n : ℕ} (U : OrthogonalMatrix n)
    (A : SkewMatrix n) :
    skewExp (conjugateSkew U A) = U * skewExp A * U⁻¹ := by
  apply Subtype.ext
  change NormedSpace.exp (U.1 * A.1 * U.1.transpose) =
    U.1 * NormedSpace.exp A.1 * U.1.transpose
  simpa [Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.exp_units_conj (Unitary.toUnits U) A.1

/-- Ordered product of skew exponentials. -/
def skewExpProduct {n : ℕ} (steps : List (SkewMatrix n)) : OrthogonalMatrix n :=
  (steps.map skewExp).prod

@[simp] theorem skewExpProduct_nil {n : ℕ} :
    skewExpProduct ([] : List (SkewMatrix n)) = 1 := rfl

@[simp] theorem skewExpProduct_cons {n : ℕ} (A : SkewMatrix n)
    (steps : List (SkewMatrix n)) :
    skewExpProduct (A :: steps) = skewExp A * skewExpProduct steps := rfl

@[simp] theorem skewExpProduct_append {n : ℕ}
    (left right : List (SkewMatrix n)) :
    skewExpProduct (left ++ right) = skewExpProduct left * skewExpProduct right := by
  simp [skewExpProduct]

@[simp] theorem skewExpProduct_map_conjugate {n : ℕ}
    (U : OrthogonalMatrix n) (steps : List (SkewMatrix n)) :
    skewExpProduct (steps.map (conjugateSkew U)) =
      U * skewExpProduct steps * U⁻¹ := by
  induction steps with
  | nil => simp
  | cons A steps ih =>
      simp only [List.map_cons, skewExpProduct_cons, skewExp_conjugateSkew, ih]
      group

theorem sum_ofReal_hsNorm_map_conjugate {n : ℕ}
    (U : OrthogonalMatrix n) (steps : List (SkewMatrix n)) :
    ((steps.map (conjugateSkew U)).map fun A ↦
      ENNReal.ofReal (hsNorm A.1)).sum =
      (steps.map fun A ↦ ENNReal.ofReal (hsNorm A.1)).sum := by
  induction steps with
  | nil => simp
  | cons A steps ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [hsNorm_conjugateSkew, ih]

/-- Real-valued length of a list of skew-exponential steps. -/
def skewExpStepsLength {n : ℕ} (steps : List (SkewMatrix n)) : ℝ :=
  (steps.map fun A ↦ hsNorm A.1).sum

theorem skewExpStepsLength_nonneg {n : ℕ} (steps : List (SkewMatrix n)) :
    0 ≤ skewExpStepsLength steps := by
  unfold skewExpStepsLength
  induction steps with
  | nil => simp
  | cons A steps ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (hsNorm_nonneg _) ih

/-- Replace one exponential by `k` equal exponential increments. -/
def subdivideStep {n : ℕ} (k : ℕ) (A : SkewMatrix n) : List (SkewMatrix n) :=
  List.replicate k (scaleSkew (k : ℝ)⁻¹ A)

theorem skewExpProduct_subdivideStep {n : ℕ} {k : ℕ} (hk : 0 < k)
    (A : SkewMatrix n) : skewExpProduct (subdivideStep k A) = skewExp A := by
  apply Subtype.ext
  simp only [skewExpProduct, subdivideStep, List.map_replicate,
    List.prod_replicate]
  change (NormedSpace.exp ((k : ℝ)⁻¹ • A.1)) ^ k = NormedSpace.exp A.1
  rw [← Matrix.exp_nsmul]
  congr 1
  ext i j
  simp [Nat.ne_of_gt hk]

/-- Simultaneously subdivide every generator of an exponential chain. -/
def subdivideSteps {n : ℕ} (k : ℕ) (steps : List (SkewMatrix n)) :
    List (SkewMatrix n) :=
  steps.flatMap (subdivideStep k)

theorem skewExpProduct_subdivideSteps {n : ℕ} {k : ℕ} (hk : 0 < k)
    (steps : List (SkewMatrix n)) :
    skewExpProduct (subdivideSteps k steps) = skewExpProduct steps := by
  induction steps with
  | nil => simp [subdivideSteps]
  | cons A steps ih =>
      rw [subdivideSteps, List.flatMap_cons, skewExpProduct_append,
        skewExpProduct_subdivideStep hk, skewExpProduct_cons]
      exact congrArg (skewExp A * ·) ih

theorem skewExpStepsLength_subdivideStep {n : ℕ} {k : ℕ} (hk : 0 < k)
    (A : SkewMatrix n) :
    skewExpStepsLength (subdivideStep k A) = hsNorm A.1 := by
  unfold skewExpStepsLength subdivideStep
  rw [List.map_replicate, List.sum_replicate]
  rw [hsNorm_scaleSkew_of_nonneg (by positivity)]
  rw [nsmul_eq_mul]
  field_simp

theorem skewExpStepsLength_subdivideSteps {n : ℕ} {k : ℕ} (hk : 0 < k)
    (steps : List (SkewMatrix n)) :
    skewExpStepsLength (subdivideSteps k steps) = skewExpStepsLength steps := by
  induction steps with
  | nil => simp [subdivideSteps, skewExpStepsLength]
  | cons A steps ih =>
      simp only [subdivideSteps, List.flatMap_cons, skewExpStepsLength,
        List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      rw [show (List.map (fun A ↦ hsNorm A.1) (subdivideStep k A)).sum =
        hsNorm A.1 by
          exact skewExpStepsLength_subdivideStep hk A]
      have ih' :
          (List.map (fun A ↦ hsNorm A.1) (List.flatMap (subdivideStep k) steps)).sum =
            (List.map (fun A ↦ hsNorm A.1) steps).sum := by
        simpa only [skewExpStepsLength, subdivideSteps] using ih
      rw [ih']

theorem hsNorm_le_skewExpStepsLength_of_mem {n : ℕ}
    {A : SkewMatrix n} {steps : List (SkewMatrix n)} (hA : A ∈ steps) :
    hsNorm A.1 ≤ skewExpStepsLength steps := by
  induction steps with
  | nil => simp at hA
  | cons B steps ih =>
      rw [skewExpStepsLength]
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hA with rfl | hA
      · exact le_add_of_nonneg_right (by
          simpa [skewExpStepsLength] using skewExpStepsLength_nonneg steps)
      · exact (ih hA).trans (le_add_of_nonneg_left (hsNorm_nonneg _))

theorem hsNorm_subdivideSteps_le_div {n : ℕ} {k : ℕ} (hk : 0 < k)
    (steps : List (SkewMatrix n)) {B : SkewMatrix n}
    (hB : B ∈ subdivideSteps k steps) :
    hsNorm B.1 ≤ skewExpStepsLength steps / (k : ℝ) := by
  rw [subdivideSteps, List.mem_flatMap] at hB
  obtain ⟨A, hA, hB⟩ := hB
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  have hBA : B = scaleSkew (k : ℝ)⁻¹ A := by
    simpa [subdivideStep, hk0] using hB
  subst B
  rw [hsNorm_scaleSkew_of_nonneg (by positivity), inv_mul_eq_div]
  exact (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < k)).2
    (hsNorm_le_skewExpStepsLength_of_mem hA)

theorem skewExpProduct_reverse_neg {n : ℕ} (steps : List (SkewMatrix n)) :
    skewExpProduct (steps.reverse.map (-·)) = (skewExpProduct steps)⁻¹ := by
  induction steps with
  | nil => simp
  | cons A steps ih =>
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        skewExpProduct_append, skewExpProduct_cons, skewExpProduct_nil,
        skewExp_neg, ih]
      simp

/-- A finite product of skew exponentials carrying one orthogonal matrix to another. -/
structure ExpChain {n : ℕ} (U V : OrthogonalMatrix n) where
  steps : List (SkewMatrix n)
  endpoint : skewExpProduct steps * U = V

namespace ExpChain

/-- Sum of the half-Hilbert--Schmidt lengths of the exponential steps. -/
def cost {n : ℕ} {U V : OrthogonalMatrix n} (C : ExpChain U V) : ℝ≥0∞ :=
  (C.steps.map fun A ↦ ENNReal.ofReal (hsNorm A.1)).sum

/-- The empty exponential chain. -/
def refl {n : ℕ} (U : OrthogonalMatrix n) : ExpChain U U where
  steps := []
  endpoint := by simp

@[simp] theorem cost_refl {n : ℕ} (U : OrthogonalMatrix n) :
    (refl U).cost = 0 := rfl

/-- A one-step exponential chain. -/
def single {n : ℕ} (A : SkewMatrix n) (U : OrthogonalMatrix n) :
    ExpChain U (skewExp A * U) where
  steps := [A]
  endpoint := by simp

@[simp] theorem cost_single {n : ℕ} (A : SkewMatrix n)
    (U : OrthogonalMatrix n) :
    (single A U).cost = ENNReal.ofReal (hsNorm A.1) := by
  simp [single, cost]

/-- Concatenate two exponential chains. -/
def trans {n : ℕ} {U V W : OrthogonalMatrix n}
    (C : ExpChain U V) (D : ExpChain V W) : ExpChain U W where
  steps := D.steps ++ C.steps
  endpoint := by
    rw [skewExpProduct_append, mul_assoc, C.endpoint, D.endpoint]

@[simp] theorem cost_trans {n : ℕ} {U V W : OrthogonalMatrix n}
    (C : ExpChain U V) (D : ExpChain V W) :
    (C.trans D).cost = C.cost + D.cost := by
  simp [trans, cost, add_comm]

/-- Transport an exponential chain by right multiplication. -/
def mulRight {n : ℕ} {U V : OrthogonalMatrix n}
    (C : ExpChain U V) (W : OrthogonalMatrix n) : ExpChain (U * W) (V * W) where
  steps := C.steps
  endpoint := by
    rw [← mul_assoc, C.endpoint]

@[simp] theorem cost_mulRight {n : ℕ} {U V : OrthogonalMatrix n}
    (C : ExpChain U V) (W : OrthogonalMatrix n) :
    (C.mulRight W).cost = C.cost := rfl

/-- Transport an exponential chain by left multiplication, conjugating its generators. -/
def mulLeft {n : ℕ} {U V : OrthogonalMatrix n}
    (C : ExpChain U V) (W : OrthogonalMatrix n) : ExpChain (W * U) (W * V) where
  steps := C.steps.map (conjugateSkew W)
  endpoint := by
    rw [skewExpProduct_map_conjugate]
    calc
      (W * skewExpProduct C.steps * W⁻¹) * (W * U) =
          W * (skewExpProduct C.steps * U) := by group
      _ = W * V := by rw [C.endpoint]

@[simp] theorem cost_mulLeft {n : ℕ} {U V : OrthogonalMatrix n}
    (C : ExpChain U V) (W : OrthogonalMatrix n) :
    (C.mulLeft W).cost = C.cost := by
  exact sum_ofReal_hsNorm_map_conjugate W C.steps

theorem hsNorm_neg {n : ℕ} (A : Mat n) : hsNorm (-A) = hsNorm A := by
  rw [hsNorm, hsNorm, hsNormSq_eq_sum, hsNormSq_eq_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp

/-- Reverse an exponential chain. -/
def symm {n : ℕ} {U V : OrthogonalMatrix n} (C : ExpChain U V) :
    ExpChain V U where
  steps := C.steps.reverse.map (-·)
  endpoint := by
    rw [skewExpProduct_reverse_neg]
    calc
      (skewExpProduct C.steps)⁻¹ * V =
          (skewExpProduct C.steps)⁻¹ * (skewExpProduct C.steps * U) := by
        rw [C.endpoint]
      _ = U := by simp

@[simp] theorem cost_symm {n : ℕ} {U V : OrthogonalMatrix n} (C : ExpChain U V) :
    C.symm.cost = C.cost := by
  simp [symm, cost, hsNorm_neg]

end ExpChain

/-- The intrinsic extended distance generated by skew exponentials. -/
noncomputable def skewIntrinsicEDist {n : ℕ}
    (U V : OrthogonalMatrix n) : ℝ≥0∞ :=
  ⨅ C : ExpChain U V, C.cost

theorem skewIntrinsicEDist_le_cost {n : ℕ} {U V : OrthogonalMatrix n}
    (C : ExpChain U V) : skewIntrinsicEDist U V ≤ C.cost :=
  iInf_le _ C

theorem ExpChain.cost_ne_top {n : ℕ} {U V : OrthogonalMatrix n}
    (C : ExpChain U V) : C.cost ≠ ⊤ := by
  unfold ExpChain.cost
  induction C.steps with
  | nil => simp
  | cons A steps ih => simp only [List.map_cons, List.sum_cons]; finiteness

theorem skewIntrinsicEDist_ne_top_of_chain {n : ℕ} {U V : OrthogonalMatrix n}
    (C : ExpChain U V) : skewIntrinsicEDist U V ≠ ⊤ :=
  ne_top_of_le_ne_top C.cost_ne_top (skewIntrinsicEDist_le_cost C)

/-- The finite part of the exponential-chain distance. It agrees with the
extended distance whenever an exponential chain exists. -/
noncomputable def skewIntrinsicNNDist {n : ℕ}
    (U V : OrthogonalMatrix n) : ℝ≥0 :=
  (skewIntrinsicEDist U V).toNNReal

theorem coe_skewIntrinsicNNDist_of_chain {n : ℕ} {U V : OrthogonalMatrix n}
    (C : ExpChain U V) :
    (skewIntrinsicNNDist U V : ℝ≥0∞) = skewIntrinsicEDist U V := by
  exact ENNReal.coe_toNNReal (skewIntrinsicEDist_ne_top_of_chain C)

theorem skewIntrinsicNNDist_skewExp_mul_le {n : ℕ}
    (A : SkewMatrix n) (U : OrthogonalMatrix n) :
    skewIntrinsicNNDist U (skewExp A * U) ≤
      ⟨hsNorm A.1, hsNorm_nonneg _⟩ := by
  apply ENNReal.coe_le_coe.mp
  rw [coe_skewIntrinsicNNDist_of_chain (ExpChain.single A U)]
  exact (skewIntrinsicEDist_le_cost (ExpChain.single A U)).trans_eq
    ((ExpChain.cost_single A U).trans
      (ENNReal.ofReal_eq_coe_nnreal (hsNorm_nonneg _)))

/-- Execute a list of skew generators from left to right. The target uses the
reverse list because `skewExpProduct` stores left multipliers in algebraic
product order. -/
def exponentialExecutionChain {n : ℕ} :
    (exec : List (SkewMatrix n)) → (U : OrthogonalMatrix n) →
      LocalToGlobal.Chain U (skewExpProduct exec.reverse * U)
  | [], U =>
      { steps := 0
        point := fun _ ↦ U
        start := rfl
        finish := by simp }
  | A :: rest, U =>
      let C := exponentialExecutionChain rest (skewExp A * U)
      { steps := C.steps + 1
        point := fun i ↦ match i with
          | 0 => U
          | j + 1 => C.point j
        start := rfl
        finish := by
          change C.point C.steps = skewExpProduct (List.reverse (A :: rest)) * U
          rw [C.finish]
          simp only [List.reverse_cons, skewExpProduct_append,
            skewExpProduct_cons, skewExpProduct_nil, mul_one]
          rw [mul_assoc] }

@[simp] theorem exponentialExecutionChain_steps {n : ℕ}
    (exec : List (SkewMatrix n)) (U : OrthogonalMatrix n) :
    (exponentialExecutionChain exec U).steps = exec.length := by
  induction exec generalizing U with
  | nil => rfl
  | cons A rest ih =>
      simp only [exponentialExecutionChain, List.length_cons]
      rw [ih]

theorem exponentialExecutionChain_mesh {n : ℕ}
    (exec : List (SkewMatrix n)) (U : OrthogonalMatrix n) (δ : ℝ≥0)
    (hstep : ∀ A ∈ exec, (⟨hsNorm A.1, hsNorm_nonneg _⟩ : ℝ≥0) ≤ δ) :
    (exponentialExecutionChain exec U).MeshLE skewIntrinsicNNDist δ := by
  induction exec generalizing U with
  | nil =>
      intro i hi
      simp at hi
  | cons A rest ih =>
      let C := exponentialExecutionChain rest (skewExp A * U)
      have hA : (⟨hsNorm A.1, hsNorm_nonneg _⟩ : ℝ≥0) ≤ δ :=
        hstep A (by simp)
      have hrest : ∀ B ∈ rest, (⟨hsNorm B.1, hsNorm_nonneg _⟩ : ℝ≥0) ≤ δ :=
        fun B hB ↦ hstep B (by simp [hB])
      have hmeshC : C.MeshLE skewIntrinsicNNDist δ := ih _ hrest
      intro i hi
      cases i with
      | zero =>
          change skewIntrinsicNNDist U (C.point 0) ≤ δ
          rw [C.start]
          exact (skewIntrinsicNNDist_skewExp_mul_le A U).trans hA
      | succ i =>
          change skewIntrinsicNNDist (C.point i) (C.point (i + 1)) ≤ δ
          apply hmeshC i
          change i + 1 < C.steps + 1 at hi
          omega

theorem exponentialExecutionChain_length_le {n : ℕ}
    (exec : List (SkewMatrix n)) (U : OrthogonalMatrix n) :
    (exponentialExecutionChain exec U).length skewIntrinsicNNDist ≤
      (⟨skewExpStepsLength exec, skewExpStepsLength_nonneg exec⟩ : ℝ≥0) := by
  induction exec generalizing U with
  | nil => exact bot_le
  | cons A rest ih =>
      let C := exponentialExecutionChain rest (skewExp A * U)
      have hedge := skewIntrinsicNNDist_skewExp_mul_le A U
      have htail : C.length skewIntrinsicNNDist ≤
          (⟨skewExpStepsLength rest, skewExpStepsLength_nonneg rest⟩ : ℝ≥0) := ih _
      dsimp only [exponentialExecutionChain]
      unfold LocalToGlobal.Chain.length
      rw [Finset.sum_range_succ']
      change (∑ i ∈ Finset.range C.steps,
            skewIntrinsicNNDist (C.point i) (C.point (i + 1))) +
          skewIntrinsicNNDist U (C.point 0) ≤ _
      rw [C.start]
      exact (add_le_add htail hedge).trans_eq (by
        apply NNReal.eq
        change skewExpStepsLength rest + hsNorm A.1 =
          skewExpStepsLength (A :: rest)
        simp [skewExpStepsLength, add_comm])

/-- Regard an algebraic exponential chain as a finite point chain. -/
def ExpChain.toLocalChain {n : ℕ} {U V : OrthogonalMatrix n}
    (C : ExpChain U V) : LocalToGlobal.Chain U V := by
  let P := exponentialExecutionChain C.steps.reverse U
  refine
    { steps := P.steps
      point := P.point
      start := P.start
      finish := ?_ }
  calc
    P.point P.steps = skewExpProduct C.steps.reverse.reverse * U := P.finish
    _ = V := by simpa using C.endpoint

@[simp] theorem ExpChain.toLocalChain_steps {n : ℕ}
    {U V : OrthogonalMatrix n} (C : ExpChain U V) :
    C.toLocalChain.steps = C.steps.length := by
  simp [ExpChain.toLocalChain]

theorem ExpChain.toLocalChain_mesh {n : ℕ}
    {U V : OrthogonalMatrix n} (C : ExpChain U V) (δ : ℝ≥0)
    (hstep : ∀ A ∈ C.steps, (⟨hsNorm A.1, hsNorm_nonneg _⟩ : ℝ≥0) ≤ δ) :
    C.toLocalChain.MeshLE skewIntrinsicNNDist δ := by
  have hrev : ∀ A ∈ C.steps.reverse,
      (⟨hsNorm A.1, hsNorm_nonneg _⟩ : ℝ≥0) ≤ δ := by
    intro A hA
    exact hstep A (by simpa using hA)
  change (exponentialExecutionChain C.steps.reverse U).MeshLE
    skewIntrinsicNNDist δ
  exact exponentialExecutionChain_mesh C.steps.reverse U δ hrev

theorem ExpChain.toLocalChain_length_le {n : ℕ}
    {U V : OrthogonalMatrix n} (C : ExpChain U V) :
    C.toLocalChain.length skewIntrinsicNNDist ≤
      (⟨skewExpStepsLength C.steps, skewExpStepsLength_nonneg C.steps⟩ : ℝ≥0) := by
  change (exponentialExecutionChain C.steps.reverse U).length
    skewIntrinsicNNDist ≤ _
  simpa [skewExpStepsLength] using
    exponentialExecutionChain_length_le C.steps.reverse U

@[simp] theorem skewIntrinsicEDist_self {n : ℕ} (U : OrthogonalMatrix n) :
    skewIntrinsicEDist U U = 0 := by
  apply le_antisymm
  · exact (skewIntrinsicEDist_le_cost (ExpChain.refl U)).trans_eq (ExpChain.cost_refl U)
  · exact bot_le

theorem skewIntrinsicEDist_comm {n : ℕ} (U V : OrthogonalMatrix n) :
    skewIntrinsicEDist U V = skewIntrinsicEDist V U := by
  apply le_antisymm
  · apply le_iInf
    intro C
    exact (skewIntrinsicEDist_le_cost C.symm).trans_eq C.cost_symm
  · apply le_iInf
    intro C
    exact (skewIntrinsicEDist_le_cost C.symm).trans_eq C.cost_symm

theorem skewIntrinsicEDist_triangle {n : ℕ} (U V W : OrthogonalMatrix n) :
    skewIntrinsicEDist U W ≤ skewIntrinsicEDist U V + skewIntrinsicEDist V W := by
  unfold skewIntrinsicEDist
  rw [ENNReal.iInf_add]
  apply le_iInf
  intro C
  rw [ENNReal.add_iInf]
  apply le_iInf
  intro D
  exact (skewIntrinsicEDist_le_cost (C.trans D)).trans_eq (ExpChain.cost_trans C D)

theorem skewIntrinsicEDist_mul_right_le {n : ℕ}
    (U V W : OrthogonalMatrix n) :
    skewIntrinsicEDist (U * W) (V * W) ≤ skewIntrinsicEDist U V := by
  unfold skewIntrinsicEDist
  apply le_iInf
  intro C
  exact (skewIntrinsicEDist_le_cost (C.mulRight W)).trans_eq (C.cost_mulRight W)

@[simp] theorem skewIntrinsicEDist_mul_right {n : ℕ}
    (U V W : OrthogonalMatrix n) :
    skewIntrinsicEDist (U * W) (V * W) = skewIntrinsicEDist U V := by
  apply le_antisymm
  · exact skewIntrinsicEDist_mul_right_le U V W
  · have h := skewIntrinsicEDist_mul_right_le (U * W) (V * W) W⁻¹
    simpa only [mul_inv_cancel_right] using h

theorem skewIntrinsicEDist_mul_left_le {n : ℕ}
    (W U V : OrthogonalMatrix n) :
    skewIntrinsicEDist (W * U) (W * V) ≤ skewIntrinsicEDist U V := by
  unfold skewIntrinsicEDist
  apply le_iInf
  intro C
  exact (skewIntrinsicEDist_le_cost (C.mulLeft W)).trans_eq (C.cost_mulLeft W)

@[simp] theorem skewIntrinsicEDist_mul_left {n : ℕ}
    (W U V : OrthogonalMatrix n) :
    skewIntrinsicEDist (W * U) (W * V) = skewIntrinsicEDist U V := by
  apply le_antisymm
  · exact skewIntrinsicEDist_mul_left_le W U V
  · have h := skewIntrinsicEDist_mul_left_le W⁻¹ (W * U) (W * V)
    simpa only [inv_mul_cancel_left] using h

theorem ExpChain.cost_eq_ofReal_stepsLength {n : ℕ} {U V : OrthogonalMatrix n}
    (C : ExpChain U V) :
    C.cost = ENNReal.ofReal (skewExpStepsLength C.steps) := by
  unfold ExpChain.cost skewExpStepsLength
  induction C.steps with
  | nil => simp
  | cons A steps ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, ENNReal.ofReal_add (hsNorm_nonneg _)
        (by simpa [skewExpStepsLength] using skewExpStepsLength_nonneg steps)]

/-- Subdivide every exponential step without changing the endpoints. -/
def ExpChain.subdivide {n : ℕ} {U V : OrthogonalMatrix n}
    (C : ExpChain U V) (k : ℕ) (hk : 0 < k) : ExpChain U V where
  steps := subdivideSteps k C.steps
  endpoint := by
    rw [skewExpProduct_subdivideSteps hk, C.endpoint]

@[simp] theorem ExpChain.cost_subdivide {n : ℕ} {U V : OrthogonalMatrix n}
    (C : ExpChain U V) (k : ℕ) (hk : 0 < k) :
    (C.subdivide k hk).cost = C.cost := by
  rw [ExpChain.cost_eq_ofReal_stepsLength, ExpChain.cost_eq_ofReal_stepsLength]
  exact congrArg ENNReal.ofReal (skewExpStepsLength_subdivideSteps hk C.steps)

theorem ExpChain.exists_subdivide_with_mesh {n : ℕ}
    {U V : OrthogonalMatrix n} (C : ExpChain U V) (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ D : ExpChain U V, D.cost = C.cost ∧
      D.toLocalChain.MeshLE skewIntrinsicNNDist δ := by
  have hδr : (0 : ℝ) < δ := by exact_mod_cast hδ
  obtain ⟨k, hkbig⟩ := exists_nat_gt (skewExpStepsLength C.steps / (δ : ℝ))
  have hratio_nonneg : 0 ≤ skewExpStepsLength C.steps / (δ : ℝ) :=
    div_nonneg (skewExpStepsLength_nonneg _) hδr.le
  have hk : 0 < k := by
    exact_mod_cast lt_of_le_of_lt hratio_nonneg hkbig
  have hlength_lt : skewExpStepsLength C.steps < (k : ℝ) * (δ : ℝ) :=
    (div_lt_iff₀ hδr).mp hkbig
  have hdiv : skewExpStepsLength C.steps / (k : ℝ) ≤ (δ : ℝ) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < k)).2
    exact hlength_lt.le.trans_eq (mul_comm (k : ℝ) (δ : ℝ))
  let D := C.subdivide k hk
  refine ⟨D, C.cost_subdivide k hk, D.toLocalChain_mesh δ ?_⟩
  intro B hB
  apply NNReal.coe_le_coe.mp
  change hsNorm B.1 ≤ (δ : ℝ)
  exact (hsNorm_subdivideSteps_le_div hk C.steps hB).trans hdiv

/-- Between endpoints joined by exponential steps, the finite intrinsic
distance admits arbitrarily fine chains with arbitrarily small excess length. -/
theorem exists_intrinsic_epsilon_chain {n : ℕ}
    {U V : OrthogonalMatrix n} (C₀ : ExpChain U V)
    (δ η : ℝ≥0) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ P : LocalToGlobal.Chain U V,
      P.MeshLE skewIntrinsicNNDist δ ∧
      P.length skewIntrinsicNNDist ≤ skewIntrinsicNNDist U V + η := by
  have hdtop : skewIntrinsicEDist U V ≠ ⊤ :=
    skewIntrinsicEDist_ne_top_of_chain C₀
  have hηcoe : (η : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hη.ne'
  have hlt : skewIntrinsicEDist U V <
      skewIntrinsicEDist U V + (η : ℝ≥0∞) :=
    ENNReal.lt_add_right hdtop hηcoe
  have hInf : (⨅ C : ExpChain U V, C.cost) <
      skewIntrinsicEDist U V + (η : ℝ≥0∞) := by
    simpa only [skewIntrinsicEDist] using hlt
  obtain ⟨C, hC⟩ := (iInf_lt_iff.mp hInf)
  obtain ⟨D, hcost, hmesh⟩ := C.exists_subdivide_with_mesh δ hδ
  refine ⟨D.toLocalChain, hmesh, ?_⟩
  apply ENNReal.coe_le_coe.mp
  calc
    ((D.toLocalChain.length skewIntrinsicNNDist : ℝ≥0) : ℝ≥0∞) ≤
        ENNReal.ofReal (skewExpStepsLength D.steps) := by
      rw [ENNReal.coe_nnreal_eq]
      apply ENNReal.ofReal_le_ofReal
      exact_mod_cast D.toLocalChain_length_le
    _ = D.cost := D.cost_eq_ofReal_stepsLength.symm
    _ = C.cost := hcost
    _ ≤ skewIntrinsicEDist U V + (η : ℝ≥0∞) := hC.le
    _ = ((skewIntrinsicNNDist U V + η : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_add, coe_skewIntrinsicNNDist_of_chain C₀]

theorem frobeniusDistance_skewExpProduct_mul_le {n : ℕ}
    (steps : List (SkewMatrix n)) (U : OrthogonalMatrix n) :
    frobeniusDistance (skewExpProduct steps * U) U ≤
      Real.sqrt 2 * skewExpStepsLength steps := by
  induction steps with
  | nil => simp [skewExpStepsLength]
  | cons A steps ih =>
      let V := skewExpProduct steps * U
      calc
        frobeniusDistance (skewExpProduct (A :: steps) * U) U =
            frobeniusDistance (skewExp A * V) U := by
          simp only [skewExpProduct_cons, V]
          rw [mul_assoc]
        _ ≤ frobeniusDistance (skewExp A * V) V + frobeniusDistance V U :=
          frobeniusDistance_triangle _ _ _
        _ = frobeniusDistance (skewExp A) 1 + frobeniusDistance V U := by
          rw [show skewExp A * V = skewExp A * V by rfl,
            ← frobeniusDistance_mul_right (skewExp A) 1 V]
          simp
        _ ≤ Real.sqrt 2 * hsNorm A.1 +
            Real.sqrt 2 * skewExpStepsLength steps :=
          add_le_add (frobeniusDistance_skewExp_one_le A) ih
        _ = Real.sqrt 2 * skewExpStepsLength (A :: steps) := by
          simp [skewExpStepsLength, mul_add]

theorem frobeniusDistance_le_sqrtTwo_mul_skewIntrinsicEDist {n : ℕ}
    (U V : OrthogonalMatrix n) :
    ENNReal.ofReal (frobeniusDistance U V) ≤
      ENNReal.ofReal (Real.sqrt 2) * skewIntrinsicEDist U V := by
  classical
  by_cases hchain : Nonempty (ExpChain U V)
  · letI : Nonempty (ExpChain U V) := hchain
    unfold skewIntrinsicEDist
    rw [ENNReal.mul_iInf (by simp)]
    apply le_iInf
    intro C
    rw [C.cost_eq_ofReal_stepsLength, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      frobeniusDistance U V = frobeniusDistance V U := frobeniusDistance_comm _ _
      _ = frobeniusDistance (skewExpProduct C.steps * U) U := by
        rw [C.endpoint]
      _ ≤ Real.sqrt 2 * skewExpStepsLength C.steps :=
        frobeniusDistance_skewExpProduct_mul_le C.steps U
  · have htop : skewIntrinsicEDist U V = ⊤ := by
      letI : IsEmpty (ExpChain U V) := ⟨fun C ↦ hchain ⟨C⟩⟩
      unfold skewIntrinsicEDist
      apply iInf_of_empty
    rw [htop]
    simp

@[simp] theorem skewIntrinsicNNDist_self {n : ℕ} (U : OrthogonalMatrix n) :
    skewIntrinsicNNDist U U = 0 := by
  simp [skewIntrinsicNNDist]

theorem skewIntrinsicNNDist_comm {n : ℕ} (U V : OrthogonalMatrix n) :
    skewIntrinsicNNDist U V = skewIntrinsicNNDist V U := by
  unfold skewIntrinsicNNDist
  rw [skewIntrinsicEDist_comm]

theorem skewIntrinsicNNDist_triangle_of_chains {n : ℕ}
    {U V W : OrthogonalMatrix n} (CUV : ExpChain U V) (CVW : ExpChain V W) :
    skewIntrinsicNNDist U W ≤
      skewIntrinsicNNDist U V + skewIntrinsicNNDist V W := by
  apply ENNReal.coe_le_coe.mp
  rw [coe_skewIntrinsicNNDist_of_chain (CUV.trans CVW), ENNReal.coe_add,
    coe_skewIntrinsicNNDist_of_chain CUV,
    coe_skewIntrinsicNNDist_of_chain CVW]
  exact skewIntrinsicEDist_triangle U V W

@[simp] theorem skewIntrinsicNNDist_mul_right {n : ℕ}
    (U V W : OrthogonalMatrix n) :
    skewIntrinsicNNDist (U * W) (V * W) = skewIntrinsicNNDist U V := by
  unfold skewIntrinsicNNDist
  rw [skewIntrinsicEDist_mul_right]

@[simp] theorem skewIntrinsicNNDist_mul_left {n : ℕ}
    (W U V : OrthogonalMatrix n) :
    skewIntrinsicNNDist (W * U) (W * V) = skewIntrinsicNNDist U V := by
  unfold skewIntrinsicNNDist
  rw [skewIntrinsicEDist_mul_left]

theorem frobeniusDistance_le_sqrtTwo_mul_skewIntrinsicNNDist_of_chain {n : ℕ}
    {U V : OrthogonalMatrix n} (C : ExpChain U V) :
    frobeniusDistance U V ≤ Real.sqrt 2 * (skewIntrinsicNNDist U V : ℝ) := by
  have h := frobeniusDistance_le_sqrtTwo_mul_skewIntrinsicEDist U V
  rw [← coe_skewIntrinsicNNDist_of_chain C, ENNReal.coe_nnreal_eq,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.sqrt_nonneg _) (NNReal.zero_le_coe))).mp h

theorem skewIntrinsicNNDist_eq_zero_iff_of_chain {n : ℕ}
    {U V : OrthogonalMatrix n} (C : ExpChain U V) :
    skewIntrinsicNNDist U V = 0 ↔ U = V := by
  constructor
  · intro hzero
    apply frobeniusDistance_eq_zero_iff.mp
    apply le_antisymm
    · simpa [hzero] using
        frobeniusDistance_le_sqrtTwo_mul_skewIntrinsicNNDist_of_chain C
    · exact frobeniusDistance_nonneg U V
  · rintro rfl
    exact skewIntrinsicNNDist_self U

end
end RotationMixing
