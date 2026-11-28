import RotationMixing.MetricEntropy

/-!
# The sharp sup-coordinate Lipschitz estimate for an adjacent sweep

This file connects the orthonormal infinitesimal frame in `Frame` with the
circle-parametrized sampler.  Circle differences are represented by their
canonical shortest real lifts and joined by a straight real path.
-/

namespace RotationMixing

noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Frobenius

/-- Entrywise derivative of a matrix-valued real path.  This formulation avoids choosing one of
mathlib's several non-definitional matrix norm instances during the algebraic part of the proof. -/
def MatrixHasDerivAt {N : ℕ} (f : ℝ → Mat N) (f' : Mat N) (t : ℝ) : Prop :=
  ∀ i j, DifferentiableAt ℝ (fun s ↦ f s i j) t ∧
    deriv (fun s ↦ f s i j) t = f' i j

theorem MatrixHasDerivAt.const {N : ℕ} (A : Mat N) (t : ℝ) :
    MatrixHasDerivAt (fun _ ↦ A) 0 t := by
  intro i j
  exact ⟨differentiableAt_const _, by simp⟩

theorem MatrixHasDerivAt.mul {N : ℕ} {f g : ℝ → Mat N} {f' g' : Mat N} {t : ℝ}
    (hf : MatrixHasDerivAt f f' t) (hg : MatrixHasDerivAt g g' t) :
    MatrixHasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t := by
  intro i j
  have h (k : Fin N) : HasDerivAt (fun s ↦ f s i k * g s k j)
      (f' i k * g t k j + f t i k * g' k j) t :=
    (((hf i k).1.hasDerivAt.congr_deriv (hf i k).2).mul
      ((hg k j).1.hasDerivAt.congr_deriv (hg k j).2))
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ ↦ h k)
  constructor
  · simpa only [Matrix.mul_apply] using hsum.differentiableAt
  · simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hsum.deriv

/-- The real lift of the circle formula has the expected right-invariant velocity. -/
theorem matrixHasDerivAt_angleCoordRot_coe {N : ℕ} (i j : Fin N) (hij : i ≠ j)
    (x : ℝ) :
    MatrixHasDerivAt (fun t : ℝ ↦ angleCoordRot i j (t : Real.Angle))
      (angleCoordRot i j (x : Real.Angle) * E i j) x := by
  have hvel : angleCoordRot i j (x : Real.Angle) * E i j =
      Real.cos x • E i j + Real.sin x • (E i j * E i j) := by
    simp only [angleCoordRot, Real.Angle.sin_coe, Real.Angle.cos_coe,
      Matrix.add_mul, one_mul, smul_mul_assoc]
    rw [E_cube i j hij]
    module
  rw [hvel]
  intro a b
  simp only [angleCoordRot, Real.Angle.sin_coe, Real.Angle.cos_coe,
    Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply]
  change DifferentiableAt ℝ
      (fun s : ℝ ↦ (if a = b then 1 else 0) + Real.sin s * E i j a b +
        (1 - Real.cos s) * (E i j * E i j) a b) x ∧
    deriv
      (fun s : ℝ ↦ (if a = b then 1 else 0) + Real.sin s * E i j a b +
        (1 - Real.cos s) * (E i j * E i j) a b) x =
      Real.cos x * E i j a b + Real.sin x * (E i j * E i j) a b
  have hraw : HasDerivAt
      (fun s : ℝ ↦ (if a = b then 1 else 0) + Real.sin s * E i j a b +
        (1 - Real.cos s) * (E i j * E i j) a b)
      ((0 + Real.cos x * E i j a b) +
        (0 - -Real.sin x) * (E i j * E i j) a b) x := by
    exact ((hasDerivAt_const x (if a = b then (1 : ℝ) else 0)).add
      ((Real.hasDerivAt_sin x).mul_const (E i j a b))).add
      (((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).mul_const
        ((E i j * E i j) a b))
  have h : HasDerivAt
      (fun s : ℝ ↦ (if a = b then 1 else 0) + Real.sin s * E i j a b +
        (1 - Real.cos s) * (E i j * E i j) a b)
      (Real.cos x * E i j a b + Real.sin x * (E i j * E i j) a b) x :=
    hraw.congr_deriv (by ring)
  exact ⟨h.differentiableAt, h.deriv⟩

/-! ## Prefixes and their right-trivialized velocities -/

/-- The first `k` factors in a real-parametrized adjacent sweep. -/
def realSweepPrefix (n : ℕ) (x : Fin n → ℝ) (k : ℕ) : OrthogonalMatrix (n + 1) :=
  ((List.finRange n).take k).foldl
    (fun Q i ↦ adjacentRotation i (x i : Real.Angle) * Q) 1

@[simp]
theorem realSweepPrefix_zero (n : ℕ) (x : Fin n → ℝ) :
    realSweepPrefix n x 0 = 1 := rfl

theorem realSweepPrefix_succ (n : ℕ) (x : Fin n → ℝ) (k : ℕ) (hk : k < n) :
    realSweepPrefix n x (k + 1) =
      adjacentRotation ⟨k, hk⟩ (x ⟨k, hk⟩ : Real.Angle) * realSweepPrefix n x k := by
  rw [realSweepPrefix, ← List.take_append_getElem (l := List.finRange n) (i := k) (by simpa)]
  simp [List.foldl_append, realSweepPrefix]

theorem realSweepPrefix_full (n : ℕ) (x : Fin n → ℝ) :
    realSweepPrefix n x n = adjacentSweep n (fun i ↦ (x i : Real.Angle)) := by
  have htake : (List.finRange n).take n = List.finRange n := by
    simp
  simp only [realSweepPrefix, adjacentSweep, htake]

/-- The pulled-back vector occurring in the `k`th nested wedge. -/
def sweepFrameVector (n : ℕ) (x : Fin n → ℝ) (k : Fin n) : Fin (n + 1) → ℝ :=
  (realSweepPrefix n x k.val).1ᵀ *ᵥ stdBasis k.castSucc

/-- The `k`th right-trivialized infinitesimal frame vector of a sweep. -/
def sweepFrame (n : ℕ) (x : Fin n → ℝ) (k : Fin n) : Mat (n + 1) :=
  adjacentFrame (sweepFrameVector n x) k

/-- Right-trivialized velocity after the first `k` factors.
Past the `n`th factor it is constant. -/
def realSweepTangentPrefix (n : ℕ) (x v : Fin n → ℝ) : ℕ → Mat (n + 1)
  | 0 => 0
  | k + 1 => if hk : k < n then
      realSweepTangentPrefix n x v k + v ⟨k, hk⟩ • sweepFrame n x ⟨k, hk⟩
    else realSweepTangentPrefix n x v k

@[simp]
theorem realSweepTangentPrefix_zero (n : ℕ) (x v : Fin n → ℝ) :
    realSweepTangentPrefix n x v 0 = 0 := rfl

theorem realSweepTangentPrefix_succ (n : ℕ) (x v : Fin n → ℝ) (k : ℕ) (hk : k < n) :
    realSweepTangentPrefix n x v (k + 1) =
      realSweepTangentPrefix n x v k + v ⟨k, hk⟩ • sweepFrame n x ⟨k, hk⟩ := by
  simp [realSweepTangentPrefix, hk]

/-! ## The concrete nested frame -/

theorem E_mulVec_stdBasis_eq_zero {N : ℕ} (i j k : Fin N)
    (hki : k ≠ i) (hkj : k ≠ j) :
    E i j *ᵥ stdBasis k = 0 := by
  ext a
  simp [E, stdBasis, Matrix.mulVec, Matrix.single_apply,
    Ne.symm hki, Ne.symm hkj]

theorem angleCoordRot_mulVec_stdBasis_of_ne {N : ℕ} (i j k : Fin N)
    (hki : k ≠ i) (hkj : k ≠ j) (theta : Real.Angle) :
    angleCoordRot i j theta *ᵥ stdBasis k = stdBasis k := by
  have hsq : (E i j * E i j) *ᵥ stdBasis k = 0 := by
    rw [← Matrix.mulVec_mulVec, E_mulVec_stdBasis_eq_zero i j k hki hkj]
    simp
  rw [angleCoordRot, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, E_mulVec_stdBasis_eq_zero i j k hki hkj, hsq]
  simp

theorem foldl_adjacentRotation_mulVec_stdBasis {n : ℕ} (x : Fin n → ℝ)
    (j : Fin (n + 1)) (l : List (Fin n))
    (hl : ∀ i ∈ l, j ≠ i.castSucc ∧ j ≠ i.succ)
    (Q : OrthogonalMatrix (n + 1)) (hQ : Q.1 *ᵥ stdBasis j = stdBasis j) :
    (l.foldl (fun Z i ↦ adjacentRotation i (x i : Real.Angle) * Z) Q).1 *ᵥ
        stdBasis j = stdBasis j := by
  induction l generalizing Q with
  | nil => simpa using hQ
  | cons i l ih =>
      rw [List.foldl_cons]
      apply ih
      · intro r hr
        exact hl r (List.mem_cons_of_mem i hr)
      · change (angleCoordRot i.castSucc i.succ (x i : Real.Angle) * Q.1) *ᵥ
          stdBasis j = stdBasis j
        rw [← Matrix.mulVec_mulVec, hQ]
        exact angleCoordRot_mulVec_stdBasis_of_ne i.castSucc i.succ j
          (hl i (by simp)).1 (hl i (by simp)).2 _

/-- A prefix through indices `< k` fixes every coordinate strictly above `k`. -/
theorem realSweepPrefix_mulVec_stdBasis_of_lt (n : ℕ) (x : Fin n → ℝ)
    (k : ℕ) (j : Fin (n + 1)) (hkj : k < j.val) :
    (realSweepPrefix n x k).1 *ᵥ stdBasis j = stdBasis j := by
  apply foldl_adjacentRotation_mulVec_stdBasis x j ((List.finRange n).take k)
  · intro i hi
    have hik : i.val < k := by
      rw [List.mem_take_iff_idxOf_lt (List.mem_finRange i)] at hi
      simpa using hi
    constructor <;> apply Fin.ne_of_val_ne <;> simp only [Fin.val_castSucc, Fin.val_succ]
    · omega
    · omega
  · simp

theorem realSweepPrefix_transpose_mulVec_stdBasis_of_lt (n : ℕ) (x : Fin n → ℝ)
    (k : ℕ) (j : Fin (n + 1)) (hkj : k < j.val) :
    (realSweepPrefix n x k).1ᵀ *ᵥ stdBasis j = stdBasis j := by
  let Q := realSweepPrefix n x k
  have hfix : Q.1 *ᵥ stdBasis j = stdBasis j :=
    realSweepPrefix_mulVec_stdBasis_of_lt n x k j hkj
  calc
    Q.1ᵀ *ᵥ stdBasis j = Q.1ᵀ *ᵥ (Q.1 *ᵥ stdBasis j) :=
      congrArg (fun u ↦ Q.1ᵀ *ᵥ u) hfix.symm
    _ = (Q.1ᵀ * Q.1) *ᵥ stdBasis j := Matrix.mulVec_mulVec _ _ _
    _ = stdBasis j := by
      rw [(Matrix.mem_orthogonalGroup_iff' (Fin (n + 1)) ℝ).mp Q.2]
      simp

theorem sweepFrameVector_norm (n : ℕ) (x : Fin n → ℝ) (k : Fin n) :
    sweepFrameVector n x k ⬝ᵥ sweepFrameVector n x k = 1 := by
  let Q := realSweepPrefix n x k.val
  change (Q.1ᵀ *ᵥ stdBasis k.castSucc) ⬝ᵥ (Q.1ᵀ *ᵥ stdBasis k.castSucc) = 1
  rw [Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
    (Matrix.mem_orthogonalGroup_iff (Fin (n + 1)) ℝ).mp Q.2]
  simp

theorem sweepFrameVector_support (n : ℕ) (x : Fin n → ℝ) (k : Fin n)
    (j : Fin (n + 1)) (hkj : k.val < j.val) :
    sweepFrameVector n x k j = 0 := by
  let Q := realSweepPrefix n x k.val
  have hfix : Q.1 *ᵥ stdBasis j = stdBasis j :=
    realSweepPrefix_mulVec_stdBasis_of_lt n x k.val j hkj
  have hentry := congrFun hfix k.castSucc
  have hne : k.castSucc ≠ j := ne_of_lt hkj
  simpa [sweepFrameVector, Q, Matrix.mulVec, stdBasis, hne] using hentry

theorem conjugatedGenerator_realSweepPrefix (n : ℕ) (x : Fin n → ℝ) (k : Fin n) :
    conjugatedGenerator (realSweepPrefix n x k.val).1 k.castSucc k.succ =
      sweepFrame n x k := by
  rw [conjugatedGenerator_eq_nestedWedge]
  · rfl
  · exact realSweepPrefix_transpose_mulVec_stdBasis_of_lt n x k.val k.succ (by simp)

/-! ## Entrywise differentiation of the sweep path -/

/-- The straight line through a real parameter array in direction `v`. -/
def sweepLine (x v : Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  fun i ↦ x i + t * v i

theorem matrixHasDerivAt_adjacentRotation_line {n : ℕ} (i : Fin n)
    (x v : Fin n → ℝ) (t : ℝ) :
    MatrixHasDerivAt
      (fun s ↦ (adjacentRotation i (sweepLine x v s i : Real.Angle)).1)
      (v i • ((adjacentRotation i (sweepLine x v t i : Real.Angle)).1 *
        E i.castSucc i.succ)) t := by
  intro a b
  have hrot := matrixHasDerivAt_angleCoordRot_coe i.castSucc i.succ
    (ne_of_lt Fin.castSucc_lt_succ) (sweepLine x v t i) a b
  have hline : HasDerivAt (fun s : ℝ ↦ sweepLine x v s i) (v i) t := by
    simpa [sweepLine, mul_comm] using
      ((hasDerivAt_id t).mul_const (v i)).const_add (x i)
  have hrot' := hrot.1.hasDerivAt.congr_deriv hrot.2
  change DifferentiableAt ℝ
      (fun s : ℝ ↦ angleCoordRot i.castSucc i.succ
        (sweepLine x v s i : Real.Angle) a b) t ∧
    deriv (fun s : ℝ ↦ angleCoordRot i.castSucc i.succ
        (sweepLine x v s i : Real.Angle) a b) t =
      (v i • (angleCoordRot i.castSucc i.succ
        (sweepLine x v t i : Real.Angle) * E i.castSucc i.succ)) a b
  have hraw : HasDerivAt
      (fun s : ℝ ↦ angleCoordRot i.castSucc i.succ
        (sweepLine x v s i : Real.Angle) a b)
      ((angleCoordRot i.castSucc i.succ
        (sweepLine x v t i : Real.Angle) * E i.castSucc i.succ) a b * v i) t := by
    simpa only [Function.comp_def] using hrot'.comp t hline
  have h : HasDerivAt
      (fun s : ℝ ↦ angleCoordRot i.castSucc i.succ
        (sweepLine x v s i : Real.Angle) a b)
      ((v i • (angleCoordRot i.castSucc i.succ
        (sweepLine x v t i : Real.Angle) * E i.castSucc i.succ)) a b) t :=
    hraw.congr_deriv (by simp [Matrix.smul_apply, mul_comm])
  exact ⟨h.differentiableAt, h.deriv⟩

/-- Along a line in angle space, the first `k` sweep factors have the recursively accumulated
right-trivialized velocity. -/
theorem matrixHasDerivAt_realSweepPrefix_line (n : ℕ) (x v : Fin n → ℝ)
    (t : ℝ) (k : ℕ) (hk : k ≤ n) :
    MatrixHasDerivAt
      (fun s ↦ (realSweepPrefix n (sweepLine x v s) k).1)
      ((realSweepPrefix n (sweepLine x v t) k).1 *
        realSweepTangentPrefix n (sweepLine x v t) v k) t := by
  induction k with
  | zero =>
      simpa using MatrixHasDerivAt.const (1 : Mat (n + 1)) t
  | succ k ih =>
      have hkn : k < n := by omega
      have ih' := ih (by omega : k ≤ n)
      have hrot := matrixHasDerivAt_adjacentRotation_line
        ⟨k, hkn⟩ x v t
      have hmul := hrot.mul ih'
      simp only [realSweepPrefix_succ n _ k hkn,
        realSweepTangentPrefix_succ n _ v k hkn] at hmul ⊢
      rw [← conjugatedGenerator_realSweepPrefix n (sweepLine x v t) ⟨k, hkn⟩]
      have horth := (Matrix.mem_orthogonalGroup_iff (Fin (n + 1)) ℝ).mp
        (realSweepPrefix n (sweepLine x v t) k).2
      let R : Mat (n + 1) :=
        (adjacentRotation ⟨k, hkn⟩
          (sweepLine x v t ⟨k, hkn⟩ : Real.Angle)).1
      let Q : Mat (n + 1) := (realSweepPrefix n (sweepLine x v t) k).1
      let G : Mat (n + 1) := E (Fin.castSucc ⟨k, hkn⟩) (Fin.succ ⟨k, hkn⟩)
      let S : Mat (n + 1) := realSweepTangentPrefix n (sweepLine x v t) v k
      let c : ℝ := v ⟨k, hkn⟩
      have hQQ : Q * Qᵀ = 1 := by simpa [Q] using horth
      have htransport : (R * Q) * (Qᵀ * G * Q) = (R * G) * Q := by
        calc
          (R * Q) * (Qᵀ * G * Q) = (R * (Q * Qᵀ)) * G * Q := by
            noncomm_ring
          _ = (R * G) * Q := by rw [hQQ]; simp
      have hmatrix :
          (v ⟨k, hkn⟩ •
                ((adjacentRotation ⟨k, hkn⟩
                    (sweepLine x v t ⟨k, hkn⟩ : Real.Angle)).1 *
                  E (Fin.castSucc ⟨k, hkn⟩) (Fin.succ ⟨k, hkn⟩))) *
                (realSweepPrefix n (sweepLine x v t) k).1 +
              (adjacentRotation ⟨k, hkn⟩
                    (sweepLine x v t ⟨k, hkn⟩ : Real.Angle)).1 *
                ((realSweepPrefix n (sweepLine x v t) k).1 *
                  realSweepTangentPrefix n (sweepLine x v t) v k) =
            ((adjacentRotation ⟨k, hkn⟩
                    (sweepLine x v t ⟨k, hkn⟩ : Real.Angle)).1 *
                (realSweepPrefix n (sweepLine x v t) k).1) *
              (realSweepTangentPrefix n (sweepLine x v t) v k +
                v ⟨k, hkn⟩ •
                  conjugatedGenerator
                    (realSweepPrefix n (sweepLine x v t) k).1
                    (Fin.castSucc ⟨k, hkn⟩) (Fin.succ ⟨k, hkn⟩)) := by
        change (c • (R * G)) * Q + R * (Q * S) =
          (R * Q) * (S + c • (Qᵀ * G * Q))
        calc
          (c • (R * G)) * Q + R * (Q * S) =
              c • ((R * G) * Q) + (R * Q) * S := by
                rw [smul_mul_assoc, Matrix.mul_assoc R Q S]
          _ = (R * Q) * S + c • ((R * G) * Q) := add_comm _ _
          _ = (R * Q) * (S + c • (Qᵀ * G * Q)) := by
            rw [Matrix.mul_add, mul_smul_comm, htransport]
      intro a b
      rcases hmul a b with ⟨hdiff, hderiv⟩
      change DifferentiableAt ℝ
          (fun s ↦ ((adjacentRotation ⟨k, hkn⟩
              (sweepLine x v s ⟨k, hkn⟩ : Real.Angle)).1 *
            (realSweepPrefix n (sweepLine x v s) k).1) a b) t ∧
        deriv
          (fun s ↦ ((adjacentRotation ⟨k, hkn⟩
              (sweepLine x v s ⟨k, hkn⟩ : Real.Angle)).1 *
            (realSweepPrefix n (sweepLine x v s) k).1) a b) t = _
      constructor
      · exact hdiff
      · exact hderiv.trans (congrArg (fun M : Mat (n + 1) ↦ M a b) hmatrix)

/-! ## The sharp speed bound -/

theorem hsInner_sweepFrame (n : ℕ) (x : Fin n → ℝ) (k l : Fin n) :
    hsInner (sweepFrame n x k) (sweepFrame n x l) = if k = l then 1 else 0 := by
  exact hsInner_adjacentFrame (sweepFrameVector n x)
    (sweepFrameVector_norm n x) (sweepFrameVector_support n x) k l

theorem hsInner_realSweepTangentPrefix_sweepFrame (n : ℕ) (x v : Fin n → ℝ)
    (r : ℕ) (l : Fin n) (hrl : r ≤ l.val) :
    hsInner (realSweepTangentPrefix n x v r) (sweepFrame n x l) = 0 := by
  induction r with
  | zero => simp [realSweepTangentPrefix, hsInner]
  | succ r ih =>
      have hrn : r < n := by omega
      have hrl' : r ≤ l.val := by omega
      have hval : (⟨r, hrn⟩ : Fin n).val ≠ l.val := by
        change r ≠ l.val
        omega
      have hne : (⟨r, hrn⟩ : Fin n) ≠ l := Fin.ne_of_val_ne hval
      rw [realSweepTangentPrefix_succ n x v r hrn, hsInner_add_left,
        hsInner_smul_left, ih hrl', hsInner_sweepFrame]
      simp [hne]

theorem hsNormSq_realSweepTangentPrefix_succ (n : ℕ) (x v : Fin n → ℝ)
    (k : ℕ) (hk : k < n) :
    hsNormSq (realSweepTangentPrefix n x v (k + 1)) =
      hsNormSq (realSweepTangentPrefix n x v k) + v ⟨k, hk⟩ ^ 2 := by
  let T := realSweepTangentPrefix n x v k
  let F := sweepFrame n x (⟨k, hk⟩ : Fin n)
  let c := v (⟨k, hk⟩ : Fin n)
  have hTF : hsInner T F = 0 :=
    hsInner_realSweepTangentPrefix_sweepFrame n x v k ⟨k, hk⟩ le_rfl
  have hFT : hsInner F T = 0 := by rw [hsInner_comm, hTF]
  have hFF : hsInner F F = 1 := by
    dsimp [F]
    rw [hsInner_sweepFrame]
    simp
  rw [realSweepTangentPrefix_succ n x v k hk]
  change hsNormSq (T + c • F) = hsNormSq T + c ^ 2
  simp only [hsNormSq, hsInner_add_left, hsInner_add_right,
    hsInner_smul_left, hsInner_smul_right, hTF, hFT, hFF]
  ring

/-- Parseval bound for the first `k` factors, stated directly in sup norm form. -/
theorem hsNormSq_realSweepTangentPrefix_le (n : ℕ) (x v : Fin n → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (hv : ∀ i, |v i| ≤ a)
    (k : ℕ) (hk : k ≤ n) :
    hsNormSq (realSweepTangentPrefix n x v k) ≤ (k : ℝ) * a ^ 2 := by
  induction k with
  | zero => simp [realSweepTangentPrefix, hsNormSq, hsInner]
  | succ k ih =>
      have hkn : k < n := by omega
      rw [hsNormSq_realSweepTangentPrefix_succ n x v k hkn]
      have hprev := ih (by omega : k ≤ n)
      have hsq : v (⟨k, hkn⟩ : Fin n) ^ 2 ≤ a ^ 2 := by
        nlinarith [hv (⟨k, hkn⟩ : Fin n), abs_nonneg (v (⟨k, hkn⟩ : Fin n)),
          sq_abs (v (⟨k, hkn⟩ : Fin n))]
      norm_num [Nat.cast_add, Nat.cast_one]
      nlinarith

/-- Frobenius pairing, indexed as a single finite sum for direct use of Cauchy--Schwarz. -/
def frobeniusPairing {N : ℕ} (A B : Mat N) : ℝ :=
  ∑ p : Fin N × Fin N, A p.1 p.2 * B p.1 p.2

theorem frobeniusPairing_self {N : ℕ} (A : Mat N) :
    frobeniusPairing A A = frobeniusSq A := by
  calc
    frobeniusPairing A A =
        ∑ p : Fin N × Fin N, A p.1 p.2 * A p.1 p.2 := rfl
    _ = ∑ i : Fin N, ∑ j : Fin N, A i j * A i j :=
      Fintype.sum_prod_type _
    _ = frobeniusSq A := by rw [frobeniusSq_eq_sum]; simp [pow_two]

theorem frobeniusPairing_sub_right {N : ℕ} (A B C : Mat N) :
    frobeniusPairing A (B - C) = frobeniusPairing A B - frobeniusPairing A C := by
  simp only [frobeniusPairing, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Cauchy--Schwarz for the Frobenius pairing. -/
theorem abs_frobeniusPairing_le {N : ℕ} (A B : Mat N) :
    |frobeniusPairing A B| ≤ ‖A‖ * ‖B‖ := by
  have hA : (∑ p : Fin N × Fin N, |A p.1 p.2| ^ 2) = frobeniusSq A := by
    calc
      (∑ p : Fin N × Fin N, |A p.1 p.2| ^ 2) =
          ∑ i : Fin N, ∑ j : Fin N, |A i j| ^ 2 := Fintype.sum_prod_type _
      _ = ∑ i : Fin N, ∑ j : Fin N, A i j ^ 2 := by simp
      _ = frobeniusSq A := (frobeniusSq_eq_sum A).symm
  have hB : (∑ p : Fin N × Fin N, |B p.1 p.2| ^ 2) = frobeniusSq B := by
    calc
      (∑ p : Fin N × Fin N, |B p.1 p.2| ^ 2) =
          ∑ i : Fin N, ∑ j : Fin N, |B i j| ^ 2 := Fintype.sum_prod_type _
      _ = ∑ i : Fin N, ∑ j : Fin N, B i j ^ 2 := by simp
      _ = frobeniusSq B := (frobeniusSq_eq_sum B).symm
  calc
    |frobeniusPairing A B| ≤
        ∑ p : Fin N × Fin N, |A p.1 p.2 * B p.1 p.2| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ p : Fin N × Fin N, |A p.1 p.2| * |B p.1 p.2| := by
      congr 1
      funext p
      rw [abs_mul]
    _ ≤ Real.sqrt (∑ p : Fin N × Fin N, |A p.1 p.2| ^ 2) *
        Real.sqrt (∑ p : Fin N × Fin N, |B p.1 p.2| ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    _ = ‖A‖ * ‖B‖ := by
      rw [hA, hB, ← frobenius_norm_sq, ← frobenius_norm_sq,
        Real.sqrt_sq (norm_nonneg A), Real.sqrt_sq (norm_nonneg B)]

/-- The Frobenius norm of the sweep derivative is bounded by the manuscript's dimension-uniform
constant after normalization. -/
theorem frobenius_norm_sweepDerivative_le (n : ℕ) (x v : Fin n → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (hv : ∀ i, |v i| ≤ a) :
    ‖(realSweepPrefix n x n).1 * realSweepTangentPrefix n x v n‖ ≤
      Real.sqrt (2 * (n + 1 : ℝ)) * a := by
  rw [frobenius_norm_mul_left_orthogonal]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) ha)).mp
  rw [frobenius_norm_sq, frobeniusSq_eq_two_mul_hsNormSq, mul_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (n + 1 : ℝ))]
  have hT := hsNormSq_realSweepTangentPrefix_le n x v ha hv n le_rfl
  nlinarith [sq_nonneg a]

/-- The unbundled matrix path obtained by varying all sweep angles simultaneously. -/
def sweepMatrixLine (n : ℕ) (x v : Fin n → ℝ) (t : ℝ) : Mat (n + 1) :=
  (realSweepPrefix n (sweepLine x v t) n).1

/-- Its right-trivialized derivative, expressed in the concrete frame. -/
def sweepMatrixLineDeriv (n : ℕ) (x v : Fin n → ℝ) (t : ℝ) : Mat (n + 1) :=
  (realSweepPrefix n (sweepLine x v t) n).1 *
    realSweepTangentPrefix n (sweepLine x v t) v n

theorem matrixHasDerivAt_sweepMatrixLine (n : ℕ) (x v : Fin n → ℝ) (t : ℝ) :
    MatrixHasDerivAt (sweepMatrixLine n x v) (sweepMatrixLineDeriv n x v t) t := by
  exact matrixHasDerivAt_realSweepPrefix_line n x v t n le_rfl

theorem hasDerivAt_frobeniusPairing_sweepMatrixLine (n : ℕ) (x v : Fin n → ℝ)
    (D : Mat (n + 1)) (t : ℝ) :
    HasDerivAt (fun s ↦ frobeniusPairing D (sweepMatrixLine n x v s))
      (frobeniusPairing D (sweepMatrixLineDeriv n x v t)) t := by
  have hM := matrixHasDerivAt_sweepMatrixLine n x v t
  unfold frobeniusPairing
  apply HasDerivAt.fun_sum
  intro p _
  have hp := (hM p.1 p.2).1.hasDerivAt.congr_deriv (hM p.1 p.2).2
  exact hp.const_mul (D p.1 p.2)

/-- Chord length along a simultaneous straight lift is bounded by its sharp uniform speed. -/
theorem frobenius_norm_sweepMatrixLine_sub_le (n : ℕ) (x v : Fin n → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (hv : ∀ i, |v i| ≤ a) :
    ‖sweepMatrixLine n x v 1 - sweepMatrixLine n x v 0‖ ≤
      Real.sqrt (2 * (n + 1 : ℝ)) * a := by
  let F : ℝ → Mat (n + 1) := sweepMatrixLine n x v
  let D : Mat (n + 1) := F 1 - F 0
  let C : ℝ := Real.sqrt (2 * (n + 1 : ℝ)) * a
  let g : ℝ → ℝ := fun t ↦ frobeniusPairing D (F t)
  let g' : ℝ → ℝ := fun t ↦ frobeniusPairing D (sweepMatrixLineDeriv n x v t)
  have hg (t : ℝ) : HasDerivAt g (g' t) t := by
    exact hasDerivAt_frobeniusPairing_sweepMatrixLine n x v D t
  have hg' (t : ℝ) : ‖g' t‖ ≤ ‖D‖ * C := by
    change |frobeniusPairing D (sweepMatrixLineDeriv n x v t)| ≤ ‖D‖ * C
    calc
      |frobeniusPairing D (sweepMatrixLineDeriv n x v t)| ≤
          ‖D‖ * ‖sweepMatrixLineDeriv n x v t‖ :=
        abs_frobeniusPairing_le D _
      _ ≤ ‖D‖ * C := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg D)
        exact frobenius_norm_sweepDerivative_le n (sweepLine x v t) v ha hv
  have hmv : ‖g 1 - g 0‖ ≤ (‖D‖ * C) * ‖(1 : ℝ) - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.univ) (x := (0 : ℝ)) (y := (1 : ℝ))
      (fun t _ ↦ (hg t).hasDerivWithinAt) (fun t _ ↦ hg' t)
      convex_univ (Set.mem_univ _) (Set.mem_univ _)
  have hleft : ‖g 1 - g 0‖ = ‖D‖ ^ 2 := by
    change ‖frobeniusPairing D (F 1) - frobeniusPairing D (F 0)‖ = ‖D‖ ^ 2
    rw [← frobeniusPairing_sub_right, show F 1 - F 0 = D by rfl,
      frobeniusPairing_self, ← frobenius_norm_sq]
    simp
  rw [hleft] at hmv
  simp only [norm_one, sub_zero, mul_one] at hmv
  change ‖D‖ ≤ C
  by_cases hD : ‖D‖ = 0
  · rw [hD]
    positivity
  · have hDpos : 0 < ‖D‖ := lt_of_le_of_ne (norm_nonneg D) (Ne.symm hD)
    exact (le_of_mul_le_mul_left (by simpa [pow_two] using hmv) hDpos)

/-! ## Shortest lifts and the sharp sampler estimate -/

/-- The canonical shortest real lift of the coordinatewise circle displacement. -/
def shortestAngleDisplacement {n : ℕ}
    (theta phi : Fin n → Real.Angle) (i : Fin n) : ℝ :=
  (phi i - theta i).toReal

theorem abs_shortestAngleDisplacement {n : ℕ}
    (theta phi : Fin n → Real.Angle) (i : Fin n) :
    |shortestAngleDisplacement theta phi i| = dist (theta i) (phi i) := by
  rw [shortestAngleDisplacement, ← angle_norm_eq_abs_toReal, ← dist_eq_norm]
  exact dist_comm _ _

theorem sweepLine_shortest_zero {n : ℕ} (theta phi : Fin n → Real.Angle) :
    (fun i ↦ ((sweepLine (fun j ↦ (theta j).toReal)
      (shortestAngleDisplacement theta phi) 0 i : ℝ) : Real.Angle)) = theta := by
  funext i
  simp [sweepLine, Real.Angle.coe_toReal]

theorem sweepLine_shortest_one {n : ℕ} (theta phi : Fin n → Real.Angle) :
    (fun i ↦ ((sweepLine (fun j ↦ (theta j).toReal)
      (shortestAngleDisplacement theta phi) 1 i : ℝ) : Real.Angle)) = phi := by
  funext i
  simp only [sweepLine, shortestAngleDisplacement, one_mul]
  change ((theta i).toReal : Real.Angle) +
      (((phi i - theta i).toReal : ℝ) : Real.Angle) = phi i
  rw [Real.Angle.coe_toReal, Real.Angle.coe_toReal]
  abel

theorem sweepMatrixLine_shortest_zero {n : ℕ} (theta phi : Fin n → Real.Angle) :
    sweepMatrixLine n (fun i ↦ (theta i).toReal)
      (shortestAngleDisplacement theta phi) 0 = (adjacentSweep n theta).1 := by
  rw [sweepMatrixLine, realSweepPrefix_full, sweepLine_shortest_zero]

theorem sweepMatrixLine_shortest_one {n : ℕ} (theta phi : Fin n → Real.Angle) :
    sweepMatrixLine n (fun i ↦ (theta i).toReal)
      (shortestAngleDisplacement theta phi) 1 = (adjacentSweep n phi).1 := by
  rw [sweepMatrixLine, realSweepPrefix_full, sweepLine_shortest_one]

/-- The sharp one-sweep estimate from the simultaneous orthonormal derivative frame.

The assumption `0 < n` is logically necessary for the current formulation of
`AdjacentSweepSupLipschitz`: at `n = 0` its coordinate hypothesis is vacuous and hence allows a
negative proposed radius `a`, making the conclusion with a positive constant false. -/
theorem adjacentSweepSupLipschitz_sharp (n : ℕ) (hn : 0 < n) :
    AdjacentSweepSupLipschitz n (Real.sqrt 2) := by
  intro theta phi a hcoord
  have ha : 0 ≤ a :=
    (dist_nonneg.trans (hcoord (⟨0, hn⟩ : Fin n)))
  let x : Fin n → ℝ := fun i ↦ (theta i).toReal
  let v : Fin n → ℝ := shortestAngleDisplacement theta phi
  have hv : ∀ i, |v i| ≤ a := by
    intro i
    rw [show |v i| = dist (theta i) (phi i) by
      exact abs_shortestAngleDisplacement theta phi i]
    exact hcoord i
  have hline := frobenius_norm_sweepMatrixLine_sub_le n x v ha hv
  have hzero : sweepMatrixLine n x v 0 = (adjacentSweep n theta).1 := by
    exact sweepMatrixLine_shortest_zero theta phi
  have hone : sweepMatrixLine n x v 1 = (adjacentSweep n phi).1 := by
    exact sweepMatrixLine_shortest_one theta phi
  have hsqrt : 0 < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.2 (by positivity)
  rw [normalizedDistance, frobeniusDistance]
  simp only [Nat.cast_add, Nat.cast_one]
  calc
    ‖(adjacentSweep n theta).1 - (adjacentSweep n phi).1‖ /
          Real.sqrt (n + 1 : ℝ) =
        ‖sweepMatrixLine n x v 1 - sweepMatrixLine n x v 0‖ /
          Real.sqrt (n + 1 : ℝ) := by
      rw [hzero, hone, norm_sub_rev]
    _ ≤ (Real.sqrt (2 * (n + 1 : ℝ)) * a) /
          Real.sqrt (n + 1 : ℝ) :=
      div_le_div_of_nonneg_right hline hsqrt.le
    _ = Real.sqrt 2 * a := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp

/-! ## Unconditional manuscript covers (in the nontrivial matrix range) -/

theorem exists_processSupport_cover_sharp {n : ℕ} (hn : 0 < n) {m : ℕ} (hm : 0 < m)
    {delta : ℝ} (hdelta : 0 < delta)
    (A : Fin (m + 1) → Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    ∃ Z : Finset (Matrix.orthogonalGroup (Fin (n + 1)) ℝ),
      Z.card ≤ Nat.factorial (n + 1) ^ m * coverGridSize m delta ^ (m * n) ∧
      (∀ z ∈ Z, z ∈ processSupport n m A x) ∧
      ∀ y ∈ processSupport n m A x, ∃ z ∈ Z, normalizedDistance y z ≤ delta :=
  exists_processSupport_cover n hm hdelta (adjacentSweepSupLipschitz_sharp n hn) A x

theorem exists_processSupport_cover_one_div_four_sharp {n : ℕ} (hn : 0 < n)
    {m : ℕ} (hm : 0 < m)
    (A : Fin (m + 1) → Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    ∃ Z : Finset (Matrix.orthogonalGroup (Fin (n + 1)) ℝ),
      Z.card ≤ Nat.factorial (n + 1) ^ m * (40 * m) ^ (m * n) ∧
      (∀ z ∈ Z, z ∈ processSupport n m A x) ∧
      ∀ y ∈ processSupport n m A x, ∃ z ∈ Z,
        normalizedDistance y z ≤ (1 / 4 : ℝ) :=
  exists_processSupport_cover_one_div_four n hm
    (adjacentSweepSupLipschitz_sharp n hn) A x

end

end RotationMixing
