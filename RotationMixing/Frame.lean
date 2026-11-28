import Mathlib

/-!
# The infinitesimal frame of an adjacent-rotation sweep

This file contains the finite-dimensional matrix algebra behind Lemma 3.1 of the
systematic-scan rotation mixing argument.  The scalar product is one half of the Hilbert--Schmidt
scalar product, so that the elementary skew matrices have norm one.
-/

namespace RotationMixing

open Matrix
open NormedSpace
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section

/-- Real square matrices of order `n`. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The elementary skew matrix `e_i e_jᵀ - e_j e_iᵀ`. -/
def E {n : ℕ} (i j : Fin n) : Mat n :=
  Matrix.single i j 1 - Matrix.single j i 1

@[simp]
theorem E_apply {n : ℕ} (i j k l : Fin n) :
    E i j k l = (if i = k ∧ j = l then 1 else 0) - (if j = k ∧ i = l then 1 else 0) := by
  simp [E, Matrix.single_apply]

@[simp]
theorem E_transpose {n : ℕ} (i j : Fin n) : (E i j)ᵀ = -(E i j) := by
  simp [E, Matrix.transpose_single, sub_eq_add_neg]

@[simp]
theorem E_self {n : ℕ} (i : Fin n) : E i i = 0 := by
  simp [E]

theorem E_swap {n : ℕ} (i j : Fin n) : E j i = -(E i j) := by
  simp [E, sub_eq_add_neg]

/-- One half of the Hilbert--Schmidt scalar product used in the paper. -/
def hsInner {n : ℕ} (A B : Mat n) : ℝ :=
  (1 / 2 : ℝ) * Matrix.trace (Aᵀ * B)

/-- The square of the associated Hilbert--Schmidt norm. -/
def hsNormSq {n : ℕ} (A : Mat n) : ℝ :=
  hsInner A A

/-- The Hilbert--Schmidt norm associated with `hsInner`. -/
def hsNorm {n : ℕ} (A : Mat n) : ℝ :=
  Real.sqrt (hsNormSq A)

theorem hsInner_eq_sum {n : ℕ} (A B : Mat n) :
    hsInner A B = (1 / 2 : ℝ) * ∑ i, ∑ j, A i j * B i j := by
  simp only [hsInner, one_div, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem hsNormSq_eq_sum {n : ℕ} (A : Mat n) :
    hsNormSq A = (1 / 2 : ℝ) * ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [hsNormSq, hsInner_eq_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem hsInner_add_left {n : ℕ} (A B C : Mat n) :
    hsInner (A + B) C = hsInner A C + hsInner B C := by
  simp [hsInner, add_mul]
  ring

theorem hsInner_add_right {n : ℕ} (A B C : Mat n) :
    hsInner A (B + C) = hsInner A B + hsInner A C := by
  simp [hsInner, Matrix.mul_add]
  ring

theorem hsInner_smul_left {n : ℕ} (c : ℝ) (A B : Mat n) :
    hsInner (c • A) B = c * hsInner A B := by
  simp [hsInner]
  ring

theorem hsInner_smul_right {n : ℕ} (c : ℝ) (A B : Mat n) :
    hsInner A (c • B) = c * hsInner A B := by
  simp [hsInner]
  ring

theorem hsInner_comm {n : ℕ} (A B : Mat n) : hsInner A B = hsInner B A := by
  rw [hsInner_eq_sum, hsInner_eq_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem hsInner_E_left {n : ℕ} (A : Mat n) (i j : Fin n) :
    hsInner (E i j) A = (A i j - A j i) / 2 := by
  rw [hsInner, E_transpose]
  simp [E, Matrix.sub_mul, Matrix.trace_single_mul]
  ring

/-- Pairing a skew matrix with a coordinate generator extracts its `(i,j)` entry. -/
theorem hsInner_skew_E {n : ℕ} (A : Mat n) (hA : Aᵀ = -A) (i j : Fin n) :
    hsInner A (E i j) = A i j := by
  have hij := congrFun₂ hA j i
  change A i j = -A j i at hij
  rw [hsInner_comm, hsInner_E_left]
  linarith

theorem hsInner_sum_left {n : ℕ} {κ : Type*} [Fintype κ]
    (A : κ → Mat n) (B : Mat n) :
    hsInner (∑ k, A k) B = ∑ k, hsInner (A k) B := by
  rw [hsInner, Matrix.transpose_sum Finset.univ A, Finset.sum_mul,
    Matrix.trace_sum, Finset.mul_sum]
  rfl

theorem hsInner_sum_right {n : ℕ} {κ : Type*} [Fintype κ]
    (A : Mat n) (B : κ → Mat n) :
    hsInner A (∑ k, B k) = ∑ k, hsInner A (B k) := by
  rw [hsInner, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  rfl

/-- The rank-two skew matrix `u vᵀ - v uᵀ`. -/
def wedge {n : ℕ} (u v : Fin n → ℝ) : Mat n :=
  Matrix.vecMulVec u v - Matrix.vecMulVec v u

@[simp]
theorem wedge_transpose {n : ℕ} (u v : Fin n → ℝ) :
    (wedge u v)ᵀ = -(wedge u v) := by
  simp [wedge, sub_eq_add_neg]

theorem wedge_swap {n : ℕ} (u v : Fin n → ℝ) :
    wedge v u = -(wedge u v) := by
  simp [wedge, sub_eq_add_neg]

/-- The determinant formula for scalar products of two simple bivectors. -/
theorem hsInner_wedge_wedge {n : ℕ} (u v x y : Fin n → ℝ) :
    hsInner (wedge u v) (wedge x y) =
      (u ⬝ᵥ x) * (v ⬝ᵥ y) - (u ⬝ᵥ y) * (v ⬝ᵥ x) := by
  simp [hsInner, wedge, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.vecMulVec_mul_vecMulVec]
  ring

/-- The standard coordinate vector. -/
def stdBasis {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  Pi.single i 1

@[simp]
theorem stdBasis_apply {n : ℕ} (i j : Fin n) :
    stdBasis i j = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp [stdBasis]
  · have h' : j ≠ i := Ne.symm h
    simp [stdBasis, h, h']

@[simp]
theorem dotProduct_stdBasis_right {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    u ⬝ᵥ stdBasis i = u i := by
  simp [stdBasis]

@[simp]
theorem dotProduct_stdBasis_left {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    stdBasis i ⬝ᵥ u = u i := by
  simp [stdBasis]

@[simp]
theorem stdBasis_dotProduct_stdBasis {n : ℕ} (i j : Fin n) :
    stdBasis i ⬝ᵥ stdBasis j = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp [stdBasis]
  · simp [stdBasis, h]

theorem E_eq_wedge {n : ℕ} (i j : Fin n) :
    E i j = wedge (stdBasis i) (stdBasis j) := by
  simp only [E, wedge, stdBasis, Matrix.single_eq_single_vecMulVec_single]

/-- The Gram matrix of the elementary coordinate generators. -/
theorem hsInner_E_E {n : ℕ} (i j k l : Fin n) :
    hsInner (E i j) (E k l) =
      (if i = k then 1 else 0) * (if j = l then 1 else 0) -
        (if i = l then 1 else 0) * (if j = k then 1 else 0) := by
  rw [E_eq_wedge, E_eq_wedge, hsInner_wedge_wedge]
  simp only [stdBasis_dotProduct_stdBasis]

@[simp]
theorem hsNormSq_E {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    hsNormSq (E i j) = 1 := by
  rw [hsNormSq, hsInner_E_E]
  simp [hij]

theorem hsNormSq_nonneg {n : ℕ} (A : Mat n) : 0 ≤ hsNormSq A := by
  rw [hsNormSq_eq_sum]
  positivity

theorem hsNormSq_eq_zero_iff {n : ℕ} (A : Mat n) : hsNormSq A = 0 ↔ A = 0 := by
  constructor
  · rw [hsNormSq_eq_sum]
    intro h
    have hsum : ∑ i, ∑ j, (A i j) ^ 2 = 0 := by linarith
    ext i j
    have hi : ∑ j, (A i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mp hsum i (Finset.mem_univ i)
    have hij : (A i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hi j (Finset.mem_univ j)
    simpa using (sq_eq_zero_iff.mp hij)
  · rintro rfl
    simp [hsNormSq, hsInner]

theorem hsNorm_nonneg {n : ℕ} (A : Mat n) : 0 ≤ hsNorm A :=
  Real.sqrt_nonneg _

theorem hsNorm_sq {n : ℕ} (A : Mat n) : (hsNorm A) ^ 2 = hsNormSq A := by
  exact Real.sq_sqrt (hsNormSq_nonneg A)

@[simp]
theorem hsNorm_E {n : ℕ} {i j : Fin n} (hij : i ≠ j) : hsNorm (E i j) = 1 := by
  rw [hsNorm, hsNormSq_E hij]
  norm_num

/-- Conjugation convention for a tangent generator transported by a sweep prefix. -/
def conjugatedGenerator {n : ℕ} (Q : Mat n) (i j : Fin n) : Mat n :=
  Qᵀ * E i j * Q

/-- A conjugated coordinate generator is the wedge of the two pulled-back basis vectors. -/
theorem conjugatedGenerator_eq_wedge {n : ℕ} (Q : Mat n) (i j : Fin n) :
    conjugatedGenerator Q i j =
      wedge (Qᵀ *ᵥ stdBasis i) (Qᵀ *ᵥ stdBasis j) := by
  simp only [conjugatedGenerator, E_eq_wedge, wedge, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.mulVec_transpose]

/-- If a prefix fixes the next coordinate, its conjugated generator has nested-wedge form. -/
theorem conjugatedGenerator_eq_nestedWedge {n : ℕ} (Q : Mat n) (i j : Fin n)
    (hfix : Qᵀ *ᵥ stdBasis j = stdBasis j) :
    conjugatedGenerator Q i j = wedge (Qᵀ *ᵥ stdBasis i) (stdBasis j) := by
  rw [conjugatedGenerator_eq_wedge, hfix]

/-- Rotation in the coordinate plane `(i,j)`, defined by the matrix exponential. -/
def coordRot {n : ℕ} (i j : Fin n) (theta : ℝ) : Mat n :=
  exp (theta • E i j)

@[simp]
theorem coordRot_zero {n : ℕ} (i j : Fin n) : coordRot i j 0 = 1 := by
  simp [coordRot]

theorem coordRot_transpose {n : ℕ} (i j : Fin n) (theta : ℝ) :
    (coordRot i j theta)ᵀ = coordRot i j (-theta) := by
  rw [coordRot, ← Matrix.exp_transpose]
  congr 1
  simp

theorem coordRot_mul_neg {n : ℕ} (i j : Fin n) (theta : ℝ) :
    coordRot i j theta * coordRot i j (-theta) = 1 := by
  rw [coordRot, coordRot, ← Matrix.exp_add_of_commute]
  · simp
  · simpa only [neg_smul] using (Commute.refl (theta • E i j)).neg_right

theorem coordRot_add {n : ℕ} (i j : Fin n) (theta phi : ℝ) :
    coordRot i j theta * coordRot i j phi = coordRot i j (theta + phi) := by
  rw [coordRot, coordRot, coordRot, ← Matrix.exp_add_of_commute]
  · congr 1
    exact (add_smul theta phi (E i j)).symm
  · exact ((Commute.refl (E i j)).smul_left theta).smul_right phi

theorem coordRot_mem_orthogonal {n : ℕ} (i j : Fin n) (theta : ℝ) :
    coordRot i j theta ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, coordRot_transpose]
  exact coordRot_mul_neg i j theta

theorem hasDerivAt_coordRot {n : ℕ} (i j : Fin n) (theta : ℝ) :
    HasDerivAt (coordRot i j) (coordRot i j theta * E i j) theta := by
  exact (hasStrictDerivAt_exp_smul_const (E i j) theta).hasDerivAt

/-- The abstract nested-wedge family used by the sweep frame. -/
def nestedWedge {n : ℕ} {κ : Type*} (p : κ → Fin n)
    (u : κ → Fin n → ℝ) (k : κ) : Mat n :=
  wedge (u k) (stdBasis (p k))

/--
The exact algebraic content of the orthonormal-frame assertion in Lemma 3.1.

The vectors `u k` are unit vectors whose coordinates along later pivots vanish;
they also vanish at their own pivot.  Distinct pivots then make the associated
simple bivectors an orthonormal family for `hsInner`.
-/
theorem hsInner_nestedWedge [LinearOrder κ] {n : ℕ}
    (p : κ → Fin n) (hp : Function.Injective p)
    (u : κ → Fin n → ℝ)
    (huNorm : ∀ k, u k ⬝ᵥ u k = 1)
    (huPivot : ∀ k, u k (p k) = 0)
    (huLater : ∀ k l, k < l → u k (p l) = 0)
    (k l : κ) :
    hsInner (nestedWedge p u k) (nestedWedge p u l) = if k = l then 1 else 0 := by
  classical
  rw [nestedWedge, nestedWedge, hsInner_wedge_wedge]
  simp only [dotProduct_stdBasis_right, dotProduct_stdBasis_left]
  by_cases hkl : k = l
  · subst l
    simp [huNorm, huPivot, stdBasis_apply]
  · have hpkl : p k ≠ p l := fun h => hkl (hp h)
    have hstd : stdBasis (p k) (p l) = 0 := by
      simp [stdBasis_apply, hpkl]
    have hite : (if k = l then (1 : ℝ) else 0) = 0 := by simp [hkl]
    rw [hite, hstd]
    simp only [mul_zero, zero_sub]
    rcases lt_or_gt_of_ne hkl with hlt | hgt
    · rw [huLater k l hlt]
      ring
    · rw [huLater l k hgt]
      ring

/-- Coefficients in an abstract nested-wedge frame are recovered by `hsInner`. -/
theorem hsInner_nestedWedge_sum [Fintype κ] [LinearOrder κ] {n : ℕ}
    (p : κ → Fin n) (hp : Function.Injective p)
    (u : κ → Fin n → ℝ)
    (huNorm : ∀ k, u k ⬝ᵥ u k = 1)
    (huPivot : ∀ k, u k (p k) = 0)
    (huLater : ∀ k l, k < l → u k (p l) = 0)
    (c : κ → ℝ) (k : κ) :
    hsInner (nestedWedge p u k) (∑ l, c l • nestedWedge p u l) = c k := by
  rw [hsInner_sum_right]
  simp_rw [hsInner_smul_right,
    hsInner_nestedWedge p hp u huNorm huPivot huLater]
  simp

/-- The Gram identity for two linear combinations of a nested-wedge frame. -/
theorem hsInner_nestedWedge_sums [Fintype κ] [LinearOrder κ] {n : ℕ}
    (p : κ → Fin n) (hp : Function.Injective p)
    (u : κ → Fin n → ℝ)
    (huNorm : ∀ k, u k ⬝ᵥ u k = 1)
    (huPivot : ∀ k, u k (p k) = 0)
    (huLater : ∀ k l, k < l → u k (p l) = 0)
    (c d : κ → ℝ) :
    hsInner (∑ k, c k • nestedWedge p u k) (∑ l, d l • nestedWedge p u l) =
      ∑ k, c k * d k := by
  rw [hsInner_sum_left]
  simp_rw [hsInner_smul_left,
    hsInner_nestedWedge_sum p hp u huNorm huPivot huLater d]

/-- Parseval's identity for a linear combination of a nested-wedge frame. -/
theorem hsNormSq_nestedWedge_sum [Fintype κ] [LinearOrder κ] {n : ℕ}
    (p : κ → Fin n) (hp : Function.Injective p)
    (u : κ → Fin n → ℝ)
    (huNorm : ∀ k, u k ⬝ᵥ u k = 1)
    (huPivot : ∀ k, u k (p k) = 0)
    (huLater : ∀ k l, k < l → u k (p l) = 0)
    (c : κ → ℝ) :
    hsNormSq (∑ k, c k • nestedWedge p u k) = ∑ k, (c k) ^ 2 := by
  rw [hsNormSq, hsInner_nestedWedge_sums p hp u huNorm huPivot huLater]
  congr 1
  funext k
  ring

/-- The pivot `e_(k+1)` for the `k`th adjacent coordinate plane. -/
def adjacentPivot {n : ℕ} (k : Fin n) : Fin (n + 1) :=
  Fin.succ k

/-- A sweep frame written in the nested-support normal form from Lemma 3.1. -/
def adjacentFrame {n : ℕ} (u : Fin n → Fin (n + 1) → ℝ) (k : Fin n) : Mat (n + 1) :=
  nestedWedge adjacentPivot u k

/--
Concrete adjacent-index form of Lemma 3.1: if `u k` is a unit vector supported
in coordinates at most `k`, then `u k ∧ e_(k+1)` is an orthonormal frame.
-/
theorem hsInner_adjacentFrame {n : ℕ} (u : Fin n → Fin (n + 1) → ℝ)
    (huNorm : ∀ k, u k ⬝ᵥ u k = 1)
    (huSupport : ∀ k j, k.val < j.val → u k j = 0)
    (k l : Fin n) :
    hsInner (adjacentFrame u k) (adjacentFrame u l) = if k = l then 1 else 0 := by
  apply hsInner_nestedWedge adjacentPivot (Fin.succ_injective n) u huNorm
  · intro r
    apply huSupport r (adjacentPivot r)
    change r.val < r.val + 1
    omega
  · intro r s hrs
    apply huSupport r (adjacentPivot s)
    change r.val < s.val + 1
    omega

/-- Parseval's identity in the adjacent-index normal form of the sweep frame. -/
theorem hsNormSq_adjacentFrame_sum {n : ℕ} (u : Fin n → Fin (n + 1) → ℝ)
    (huNorm : ∀ k, u k ⬝ᵥ u k = 1)
    (huSupport : ∀ k j, k.val < j.val → u k j = 0)
    (c : Fin n → ℝ) :
    hsNormSq (∑ k, c k • adjacentFrame u k) = ∑ k, (c k) ^ 2 := by
  rw [hsNormSq, hsInner_sum_left]
  simp_rw [hsInner_smul_left, hsInner_sum_right, hsInner_smul_right,
    hsInner_adjacentFrame u huNorm huSupport]
  simp [pow_two]

end

end RotationMixing
