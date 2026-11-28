import RotationMixing.OrderedTreeSweep
import RotationMixing.ContinuousIsotropy

/-!
# Covariance and permutation isotropy for ordered-tree frames

This module supplies the covariance input needed by the ordered-tree version
of the sweep coupling.  The vector pulled back from any vertex has a simple
three-way recursion at the last edge: the edge either leaves the vertex fixed,
rotates the parent into the fresh child, or constructs the fresh child from
its parent.  Averaging this recursion gives diagonal covariance and unit
covariance trace.  The generic weighted permutation identity from
`PermutationIsotropy` then gives the same fixed-parity `2/(d+1)` frame
isotropy as for the adjacent path.
-/

open Matrix MeasureTheory
open scoped BigOperators

namespace RotationMixing

noncomputable section

/-! ## Circle-valued ordered-tree prefixes -/

/-- The first `k` ordered-tree rotations, with exactly `k` circle-valued
angle coordinates. -/
def orderedTreeAnglePrefix {d : ℕ} (T : OrderedRootedTree d)
    (k : ℕ) (hk : k ≤ d) (theta : Fin k → Real.Angle) :
    OrthogonalMatrix (d + 1) :=
  (List.finRange k).foldl
    (fun Q i ↦ orderedTreeRotation T (Fin.castLE hk i) (theta i) * Q) 1

@[simp]
theorem orderedTreeAnglePrefix_zero {d : ℕ} (T : OrderedRootedTree d)
    (hk : 0 ≤ d) (theta : Fin 0 → Real.Angle) :
    orderedTreeAnglePrefix T 0 hk theta = 1 := by
  simp [orderedTreeAnglePrefix]

theorem orderedTreeAnglePrefix_succ {d k : ℕ} (T : OrderedRootedTree d)
    (hk : k + 1 ≤ d) (theta : Fin (k + 1) → Real.Angle) :
    orderedTreeAnglePrefix T (k + 1) hk theta =
      orderedTreeRotation T (Fin.castLE hk (Fin.last k))
          (theta (Fin.last k)) *
        orderedTreeAnglePrefix T k (by omega) (fun i ↦ theta i.castSucc) := by
  unfold orderedTreeAnglePrefix
  rw [finRange_succ_last, List.foldl_append]
  simp only [List.foldl_map, List.foldl_cons, List.foldl_nil]
  congr 1

/-- Pull back a coordinate vector through a circle-valued tree prefix. -/
def orderedTreePrefixVector {d : ℕ} (T : OrderedRootedTree d)
    (k : ℕ) (hk : k ≤ d) (theta : Fin k → Real.Angle)
    (p : Fin (d + 1)) : Fin (d + 1) → ℝ :=
  (orderedTreeAnglePrefix T k hk theta).1.transpose *ᵥ stdBasis p

@[simp]
theorem orderedTreePrefixVector_zero {d : ℕ} (T : OrderedRootedTree d)
    (hk : 0 ≤ d) (theta : Fin 0 → Real.Angle) (p : Fin (d + 1)) :
    orderedTreePrefixVector T 0 hk theta p = stdBasis p := by
  simp [orderedTreePrefixVector]

/-- A circle-valued prefix fixes coordinates introduced strictly after it. -/
theorem orderedTreeAnglePrefix_mulVec_stdBasis_of_lt {d : ℕ}
    (T : OrderedRootedTree d) :
    ∀ (k : ℕ) (hk : k ≤ d) (theta : Fin k → Real.Angle)
      (j : Fin (d + 1)), k < j.val →
      (orderedTreeAnglePrefix T k hk theta).1 *ᵥ stdBasis j = stdBasis j := by
  intro k
  induction k with
  | zero =>
      intro hk theta j hj
      simp [orderedTreeAnglePrefix]
  | succ k ih =>
      intro hk theta j hj
      rw [orderedTreeAnglePrefix_succ]
      change
        ((orderedTreeRotation T (Fin.castLE hk (Fin.last k))
            (theta (Fin.last k))).1 *
          (orderedTreeAnglePrefix T k (by omega)
            (fun i ↦ theta i.castSucc)).1) *ᵥ stdBasis j = stdBasis j
      rw [← Matrix.mulVec_mulVec,
        ih (by omega) (fun i ↦ theta i.castSucc) j (by omega)]
      apply angleCoordRot_mulVec_stdBasis_of_ne
      · apply Fin.ne_of_val_ne
        have hp : (T.parent (Fin.castLE hk (Fin.last k))).val < k + 1 := by
          simpa using T.parent_lt_child (Fin.castLE hk (Fin.last k))
        omega
      · apply Fin.ne_of_val_ne
        have hchild :
            (orderedTreeChild (Fin.castLE hk (Fin.last k))).val = k + 1 := rfl
        omega

theorem orderedTreeAnglePrefix_transpose_mulVec_stdBasis_of_lt {d : ℕ}
    (T : OrderedRootedTree d) (k : ℕ) (hk : k ≤ d)
    (theta : Fin k → Real.Angle) (j : Fin (d + 1)) (hkj : k < j.val) :
    (orderedTreeAnglePrefix T k hk theta).1.transpose *ᵥ stdBasis j =
      stdBasis j := by
  let Q := orderedTreeAnglePrefix T k hk theta
  have hfix : Q.1 *ᵥ stdBasis j = stdBasis j :=
    orderedTreeAnglePrefix_mulVec_stdBasis_of_lt T k hk theta j hkj
  calc
    Q.1.transpose *ᵥ stdBasis j =
        Q.1.transpose *ᵥ (Q.1 *ᵥ stdBasis j) :=
      congrArg (fun u ↦ Q.1.transpose *ᵥ u) hfix.symm
    _ = (Q.1.transpose * Q.1) *ᵥ stdBasis j :=
      Matrix.mulVec_mulVec _ _ _
    _ = stdBasis j := by
      rw [(Matrix.mem_orthogonalGroup_iff' (Fin (d + 1)) ℝ).mp Q.2]
      simp

/-- The companion to `angleCoordRot_transpose_mulVec_stdBasis_right`: the
transpose rotation sends its left basis vector to `cos e_i + sin e_j`. -/
theorem angleCoordRot_transpose_mulVec_stdBasis_left {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) (theta : Real.Angle) :
    (angleCoordRot i j theta)ᵀ *ᵥ stdBasis i =
      Real.Angle.cos theta • stdBasis i +
        Real.Angle.sin theta • stdBasis j := by
  rw [angleCoordRot_transpose]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, E_mulVec_stdBasis_left hij]
  rw [← Matrix.mulVec_mulVec, E_mulVec_stdBasis_left hij,
    Matrix.mulVec_neg, E_mulVec_stdBasis_right hij]
  ext q
  simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  by_cases hi : i = q <;> by_cases hj : j = q <;>
    simp_all [stdBasis_apply] <;> ring

/-- Exact last-edge recursion for pulled-back tree-coordinate vectors. -/
theorem orderedTreePrefixVector_succ {d k : ℕ} (T : OrderedRootedTree d)
    (hk : k + 1 ≤ d) (theta : Fin (k + 1) → Real.Angle)
    (p : Fin (d + 1)) :
    let edge : Fin d := Fin.castLE hk (Fin.last k)
    let eta : Fin k → Real.Angle := fun i ↦ theta i.castSucc
    orderedTreePrefixVector T (k + 1) hk theta p =
      if hp : p = T.parent edge then
        Real.Angle.cos (theta (Fin.last k)) •
            orderedTreePrefixVector T k (by omega) eta p +
          Real.Angle.sin (theta (Fin.last k)) •
            stdBasis (orderedTreeChild edge)
      else if hc : p = orderedTreeChild edge then
        (-Real.Angle.sin (theta (Fin.last k))) •
            orderedTreePrefixVector T k (by omega) eta (T.parent edge) +
          Real.Angle.cos (theta (Fin.last k)) •
            stdBasis (orderedTreeChild edge)
      else
        orderedTreePrefixVector T k (by omega) eta p := by
  dsimp only
  let edge : Fin d := Fin.castLE hk (Fin.last k)
  let Q := orderedTreeAnglePrefix T k (by omega) (fun i ↦ theta i.castSucc)
  rw [orderedTreePrefixVector, orderedTreeAnglePrefix_succ]
  change ((orderedTreeRotation T (Fin.castLE hk (Fin.last k))
      (theta (Fin.last k)) *
        orderedTreeAnglePrefix T k (by omega)
          (fun i ↦ theta i.castSucc)).1.transpose *ᵥ stdBasis p) = _
  rw [show (orderedTreeRotation T (Fin.castLE hk (Fin.last k))
      (theta (Fin.last k)) *
        orderedTreeAnglePrefix T k (by omega)
          (fun i ↦ theta i.castSucc)).1 =
      (orderedTreeRotation T (Fin.castLE hk (Fin.last k))
        (theta (Fin.last k))).1 *
      (orderedTreeAnglePrefix T k (by omega)
        (fun i ↦ theta i.castSucc)).1 by rfl]
  rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
  change Q.1.transpose *ᵥ
      ((orderedTreeRotation T edge
        (theta (Fin.last k))).1.transpose *ᵥ stdBasis p) =
    if hp : p = T.parent edge then
      Real.Angle.cos (theta (Fin.last k)) •
          orderedTreePrefixVector T k (by omega)
            (fun i ↦ theta i.castSucc) p +
        Real.Angle.sin (theta (Fin.last k)) •
          stdBasis (orderedTreeChild edge)
    else if hc : p = orderedTreeChild edge then
      (-Real.Angle.sin (theta (Fin.last k))) •
          orderedTreePrefixVector T k (by omega)
            (fun i ↦ theta i.castSucc) (T.parent edge) +
        Real.Angle.cos (theta (Fin.last k)) •
          stdBasis (orderedTreeChild edge)
    else orderedTreePrefixVector T k (by omega)
      (fun i ↦ theta i.castSucc) p
  by_cases hp : p = T.parent edge
  · rw [dif_pos hp]
    subst p
    rw [show (orderedTreeRotation T edge (theta (Fin.last k))).1 =
        angleCoordRot (T.parent edge) (orderedTreeChild edge)
          (theta (Fin.last k)) by rfl,
      angleCoordRot_transpose_mulVec_stdBasis_left (T.parent_ne_child edge),
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    change Real.Angle.cos (theta (Fin.last k)) •
        orderedTreePrefixVector T k (by omega)
          (fun i ↦ theta i.castSucc) (T.parent edge) +
      Real.Angle.sin (theta (Fin.last k)) •
        (Q.1.transpose *ᵥ stdBasis (orderedTreeChild edge)) = _
    rw [orderedTreeAnglePrefix_transpose_mulVec_stdBasis_of_lt T k (by omega)
      (fun i ↦ theta i.castSucc) (orderedTreeChild edge) (by
        simp only [edge, orderedTreeChild_val, Fin.castLE, Fin.last]
        omega)]
  · rw [dif_neg hp]
    by_cases hc : p = orderedTreeChild edge
    · rw [dif_pos hc]
      subst p
      rw [show (orderedTreeRotation T edge (theta (Fin.last k))).1 =
          angleCoordRot (T.parent edge) (orderedTreeChild edge)
            (theta (Fin.last k)) by rfl,
        angleCoordRot_transpose_mulVec_stdBasis_right (T.parent_ne_child edge),
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      change (-Real.Angle.sin (theta (Fin.last k))) •
          orderedTreePrefixVector T k (by omega)
            (fun i ↦ theta i.castSucc) (T.parent edge) +
        Real.Angle.cos (theta (Fin.last k)) •
          (Q.1.transpose *ᵥ stdBasis (orderedTreeChild edge)) = _
      rw [orderedTreeAnglePrefix_transpose_mulVec_stdBasis_of_lt T k (by omega)
        (fun i ↦ theta i.castSucc) (orderedTreeChild edge) (by
          simp only [edge, orderedTreeChild_val, Fin.castLE, Fin.last]
          omega)]
    · rw [dif_neg hc]
      rw [show (orderedTreeRotation T edge (theta (Fin.last k))).1 =
          angleCoordRot (T.parent edge) (orderedTreeChild edge)
            (theta (Fin.last k)) by rfl,
        angleCoordRot_transpose_mulVec_stdBasis_of_ne hp hc]
      rfl

/-- The last-edge recursion expressed through the product splitting used by
Fubini's theorem. -/
theorem orderedTreePrefixVector_succ_finSnoc {d k : ℕ}
    (T : OrderedRootedTree d) (hk : k + 1 ≤ d)
    (theta : Fin (k + 1) → Real.Angle) (p : Fin (d + 1)) :
    let z := finSnocEquiv Real.Angle k theta
    let edge : Fin d := Fin.castLE hk (Fin.last k)
    orderedTreePrefixVector T (k + 1) hk theta p =
      if hp : p = T.parent edge then
        Real.Angle.cos z.2 •
            orderedTreePrefixVector T k (by omega) z.1 p +
          Real.Angle.sin z.2 • stdBasis (orderedTreeChild edge)
      else if hc : p = orderedTreeChild edge then
        (-Real.Angle.sin z.2) •
            orderedTreePrefixVector T k (by omega) z.1 (T.parent edge) +
          Real.Angle.cos z.2 • stdBasis (orderedTreeChild edge)
      else orderedTreePrefixVector T k (by omega) z.1 p := by
  rw [orderedTreePrefixVector_succ]
  rw [finSnocEquiv_angle_apply]

theorem continuous_orderedTreeAnglePrefix {d : ℕ}
    (T : OrderedRootedTree d) (k : ℕ) (hk : k ≤ d) :
    Continuous (orderedTreeAnglePrefix T k hk) := by
  unfold orderedTreeAnglePrefix
  have aux : ∀ (l : List (Fin k))
      (f : (Fin k → Real.Angle) → OrthogonalMatrix (d + 1)),
      Continuous f →
      Continuous (fun theta ↦
        l.foldl
          (fun Q i ↦ orderedTreeRotation T (Fin.castLE hk i) (theta i) * Q)
          (f theta)) := by
    intro l
    induction l with
    | nil =>
        intro f hf
        simpa using hf
    | cons i l ih =>
        intro f hf
        simp only [List.foldl_cons]
        apply ih
        exact ((continuous_orderedTreeRotation T (Fin.castLE hk i)).comp
          (continuous_apply i)).mul hf
  exact aux (List.finRange k) (fun _ ↦ 1) continuous_const

theorem continuous_orderedTreePrefixVector {d : ℕ}
    (T : OrderedRootedTree d) (k : ℕ) (hk : k ≤ d)
    (p : Fin (d + 1)) :
    Continuous (fun theta ↦ orderedTreePrefixVector T k hk theta p) := by
  unfold orderedTreePrefixVector
  have hQ := continuous_orderedTreeAnglePrefix T k hk
  fun_prop

/-! ## Product-uniform covariance -/

/-- The alternate update `cos(theta) u + sin(theta) e` has exactly the same
second-moment recurrence as the standard recursive-prefix update. -/
theorem integral_uniformAngle_parent_update_product (x y ea eb : ℝ) :
    ∫ theta : Real.Angle,
      (Real.Angle.cos theta * x + Real.Angle.sin theta * ea) *
        (Real.Angle.cos theta * y + Real.Angle.sin theta * eb)
      ∂(uniformAngle : Measure Real.Angle) =
      (1 / 2) * (x * y) + (1 / 2) * (ea * eb) := by
  have h := integral_uniformAngle_update_product (-ea) (-eb) x y
  convert h using 1
  · apply integral_congr_ae
    filter_upwards with theta
    ring
  · ring

/-- Fubini form of the standard recursive-prefix covariance update. -/
theorem integral_prod_uniformAngle_child_update_product
    {k n : ℕ} (u : (Fin k → Real.Angle) → Fin n → ℝ)
    (hu : Continuous u) (p a b : Fin n) :
    (∫ z : (Fin k → Real.Angle) × Real.Angle,
      (-Real.Angle.sin z.2 * u z.1 a +
          Real.Angle.cos z.2 * stdBasis p a) *
        (-Real.Angle.sin z.2 * u z.1 b +
          Real.Angle.cos z.2 * stdBasis p b)
      ∂((Measure.pi fun _ : Fin k ↦
          (uniformAngle : Measure Real.Angle)).prod uniformAngle)) =
      (1 / 2) *
          (∫ eta : Fin k → Real.Angle, u eta a * u eta b
            ∂(Measure.pi fun _ : Fin k ↦
              (uniformAngle : Measure Real.Angle))) +
        (1 / 2) * (stdBasis p a * stdBasis p b) := by
  let mu : Measure (Fin k → Real.Angle) :=
    Measure.pi fun _ : Fin k ↦ (uniformAngle : Measure Real.Angle)
  let nu : Measure Real.Angle := uniformAngle
  have hcont : Continuous (fun z : (Fin k → Real.Angle) × Real.Angle ↦
      (-Real.Angle.sin z.2 * u z.1 a +
          Real.Angle.cos z.2 * stdBasis p a) *
        (-Real.Angle.sin z.2 * u z.1 b +
          Real.Angle.cos z.2 * stdBasis p b)) := by
    have hs : Continuous (fun z : (Fin k → Real.Angle) × Real.Angle ↦
        Real.Angle.sin z.2) :=
      Real.Angle.continuous_sin.comp continuous_snd
    have hc : Continuous (fun z : (Fin k → Real.Angle) × Real.Angle ↦
        Real.Angle.cos z.2) :=
      Real.Angle.continuous_cos.comp continuous_snd
    have hua : Continuous (fun z : (Fin k → Real.Angle) × Real.Angle ↦
        u z.1 a) := (continuous_apply a).comp (hu.comp continuous_fst)
    have hub : Continuous (fun z : (Fin k → Real.Angle) × Real.Angle ↦
        u z.1 b) := (continuous_apply b).comp (hu.comp continuous_fst)
    exact ((hs.neg.mul hua).add (hc.mul continuous_const)).mul
      ((hs.neg.mul hub).add (hc.mul continuous_const))
  have hintg : Integrable (fun z : (Fin k → Real.Angle) × Real.Angle ↦
      (-Real.Angle.sin z.2 * u z.1 a +
          Real.Angle.cos z.2 * stdBasis p a) *
        (-Real.Angle.sin z.2 * u z.1 b +
          Real.Angle.cos z.2 * stdBasis p b)) (mu.prod nu) := by
    exact integrableOn_univ.mp
      (ContinuousOn.integrableOn_compact
        (μ := mu.prod nu) isCompact_univ hcont.continuousOn)
  change (∫ z : (Fin k → Real.Angle) × Real.Angle,
      (-Real.Angle.sin z.2 * u z.1 a +
          Real.Angle.cos z.2 * stdBasis p a) *
        (-Real.Angle.sin z.2 * u z.1 b +
          Real.Angle.cos z.2 * stdBasis p b) ∂(mu.prod nu)) = _
  rw [integral_prod _ hintg]
  simp only [Prod.fst, Prod.snd, nu]
  simp_rw [integral_uniformAngle_update_product]
  simp only [zero_mul, sub_zero]
  have huab : Integrable (fun eta : Fin k → Real.Angle ↦
      u eta a * u eta b) mu := by
    exact integrableOn_univ.mp
      (ContinuousOn.integrableOn_compact
        (μ := mu) isCompact_univ
        (((continuous_apply a).comp hu).mul
          ((continuous_apply b).comp hu)).continuousOn)
  rw [integral_add (huab.const_mul (1 / 2)) (integrable_const _),
    integral_const_mul, integral_const]
  simp [mu]

/-- Fubini form of the parent-coordinate covariance update. -/
theorem integral_prod_uniformAngle_parent_update_product
    {k n : ℕ} (u : (Fin k → Real.Angle) → Fin n → ℝ)
    (hu : Continuous u) (p a b : Fin n) :
    (∫ z : (Fin k → Real.Angle) × Real.Angle,
      (Real.Angle.cos z.2 * u z.1 a +
          Real.Angle.sin z.2 * stdBasis p a) *
        (Real.Angle.cos z.2 * u z.1 b +
          Real.Angle.sin z.2 * stdBasis p b)
      ∂((Measure.pi fun _ : Fin k ↦
          (uniformAngle : Measure Real.Angle)).prod uniformAngle)) =
      (1 / 2) *
          (∫ eta : Fin k → Real.Angle, u eta a * u eta b
            ∂(Measure.pi fun _ : Fin k ↦
              (uniformAngle : Measure Real.Angle))) +
        (1 / 2) * (stdBasis p a * stdBasis p b) := by
  let mu : Measure (Fin k → Real.Angle) :=
    Measure.pi fun _ : Fin k ↦ (uniformAngle : Measure Real.Angle)
  let nu : Measure Real.Angle := uniformAngle
  have hcont : Continuous (fun z : (Fin k → Real.Angle) × Real.Angle ↦
      (Real.Angle.cos z.2 * u z.1 a +
          Real.Angle.sin z.2 * stdBasis p a) *
        (Real.Angle.cos z.2 * u z.1 b +
          Real.Angle.sin z.2 * stdBasis p b)) := by
    have hs : Continuous (fun z : (Fin k → Real.Angle) × Real.Angle ↦
        Real.Angle.sin z.2) :=
      Real.Angle.continuous_sin.comp continuous_snd
    have hc : Continuous (fun z : (Fin k → Real.Angle) × Real.Angle ↦
        Real.Angle.cos z.2) :=
      Real.Angle.continuous_cos.comp continuous_snd
    have hua : Continuous (fun z : (Fin k → Real.Angle) × Real.Angle ↦
        u z.1 a) := (continuous_apply a).comp (hu.comp continuous_fst)
    have hub : Continuous (fun z : (Fin k → Real.Angle) × Real.Angle ↦
        u z.1 b) := (continuous_apply b).comp (hu.comp continuous_fst)
    exact ((hc.mul hua).add (hs.mul continuous_const)).mul
      ((hc.mul hub).add (hs.mul continuous_const))
  have hintg : Integrable (fun z : (Fin k → Real.Angle) × Real.Angle ↦
      (Real.Angle.cos z.2 * u z.1 a +
          Real.Angle.sin z.2 * stdBasis p a) *
        (Real.Angle.cos z.2 * u z.1 b +
          Real.Angle.sin z.2 * stdBasis p b)) (mu.prod nu) := by
    exact integrableOn_univ.mp
      (ContinuousOn.integrableOn_compact
        (μ := mu.prod nu) isCompact_univ hcont.continuousOn)
  change (∫ z : (Fin k → Real.Angle) × Real.Angle,
      (Real.Angle.cos z.2 * u z.1 a +
          Real.Angle.sin z.2 * stdBasis p a) *
        (Real.Angle.cos z.2 * u z.1 b +
          Real.Angle.sin z.2 * stdBasis p b) ∂(mu.prod nu)) = _
  rw [integral_prod _ hintg]
  simp only [Prod.fst, Prod.snd, nu]
  simp_rw [integral_uniformAngle_parent_update_product]
  have huab : Integrable (fun eta : Fin k → Real.Angle ↦
      u eta a * u eta b) mu := by
    exact integrableOn_univ.mp
      (ContinuousOn.integrableOn_compact
        (μ := mu) isCompact_univ
        (((continuous_apply a).comp hu).mul
          ((continuous_apply b).comp hu)).continuousOn)
  rw [integral_add (huab.const_mul (1 / 2)) (integrable_const _),
    integral_const_mul, integral_const]
  simp [mu]

/-- Product-uniform covariance of a coordinate vector pulled back through a
tree prefix. -/
def orderedTreePrefixCovariance {d : ℕ} (T : OrderedRootedTree d)
    (k : ℕ) (hk : k ≤ d) (p a b : Fin (d + 1)) : ℝ :=
  ∫ theta : Fin k → Real.Angle,
    orderedTreePrefixVector T k hk theta p a *
      orderedTreePrefixVector T k hk theta p b
    ∂(Measure.pi fun _ : Fin k ↦ (uniformAngle : Measure Real.Angle))

theorem orderedTreePrefixCovariance_zero {d : ℕ}
    (T : OrderedRootedTree d) (hk : 0 ≤ d) (p a b : Fin (d + 1)) :
    orderedTreePrefixCovariance T 0 hk p a b =
      stdBasis p a * stdBasis p b := by
  simp [orderedTreePrefixCovariance, orderedTreePrefixVector]

/-- Exact covariance recurrence at the last ordered-tree edge. -/
theorem orderedTreePrefixCovariance_succ {d k : ℕ}
    (T : OrderedRootedTree d) (hk : k + 1 ≤ d)
    (p a b : Fin (d + 1)) :
    let edge : Fin d := Fin.castLE hk (Fin.last k)
    orderedTreePrefixCovariance T (k + 1) hk p a b =
      if hp : p = T.parent edge then
        (1 / 2) * orderedTreePrefixCovariance T k (by omega) p a b +
          (1 / 2) *
            (stdBasis (orderedTreeChild edge) a *
              stdBasis (orderedTreeChild edge) b)
      else if hc : p = orderedTreeChild edge then
        (1 / 2) *
            orderedTreePrefixCovariance T k (by omega) (T.parent edge) a b +
          (1 / 2) *
            (stdBasis (orderedTreeChild edge) a *
              stdBasis (orderedTreeChild edge) b)
      else orderedTreePrefixCovariance T k (by omega) p a b := by
  dsimp only
  unfold orderedTreePrefixCovariance
  let mu : Measure (Fin k → Real.Angle) :=
    Measure.pi fun _ : Fin k ↦ (uniformAngle : Measure Real.Angle)
  let nu : Measure Real.Angle := uniformAngle
  let split := finSnocEquiv Real.Angle k
  have hsplit := measurePreserving_finSnocEquiv nu k
  have hint := hsplit.integral_comp'
    (fun z ↦
      orderedTreePrefixVector T (k + 1) hk (split.symm z) p a *
        orderedTreePrefixVector T (k + 1) hk (split.symm z) p b)
  have hint' :
      (∫ theta : Fin (k + 1) → Real.Angle,
        orderedTreePrefixVector T (k + 1) hk theta p a *
          orderedTreePrefixVector T (k + 1) hk theta p b
        ∂(Measure.pi fun _ : Fin (k + 1) ↦ nu)) =
      ∫ z : (Fin k → Real.Angle) × Real.Angle,
        orderedTreePrefixVector T (k + 1) hk (split.symm z) p a *
          orderedTreePrefixVector T (k + 1) hk (split.symm z) p b
        ∂(mu.prod nu) := by
    simpa only [split, mu, MeasurableEquiv.symm_apply_apply] using hint
  rw [hint']
  simp_rw [orderedTreePrefixVector_succ_finSnoc]
  simp only [split, MeasurableEquiv.apply_symm_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  let edge : Fin d := Fin.castLE hk (Fin.last k)
  by_cases hp : p = T.parent (Fin.castLE hk (Fin.last k))
  · simp only [hp, ↓reduceDIte]
    subst p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simpa only [mu, nu, edge] using
      integral_prod_uniformAngle_parent_update_product
        (orderedTreePrefixVector T k (by omega) · (T.parent edge))
        (continuous_orderedTreePrefixVector T k (by omega) (T.parent edge))
        (orderedTreeChild edge) a b
  · simp only [hp, ↓reduceDIte]
    by_cases hc : p = orderedTreeChild (Fin.castLE hk (Fin.last k))
    · simp only [hc, ↓reduceDIte]
      subst p
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simpa only [mu, nu, edge] using
        integral_prod_uniformAngle_child_update_product
          (orderedTreePrefixVector T k (by omega) · (T.parent edge))
          (continuous_orderedTreePrefixVector T k (by omega) (T.parent edge))
          (orderedTreeChild edge) a b
    · simp only [hc, ↓reduceDIte]
      let f : (Fin k → Real.Angle) → ℝ := fun eta ↦
        orderedTreePrefixVector T k (by omega) eta p a *
          orderedTreePrefixVector T k (by omega) eta p b
      have hfcont : Continuous f :=
        ((continuous_apply a).comp
          (continuous_orderedTreePrefixVector T k (by omega) p)).mul
        ((continuous_apply b).comp
          (continuous_orderedTreePrefixVector T k (by omega) p))
      have hfint : Integrable (fun z : (Fin k → Real.Angle) × Real.Angle ↦
          f z.1) (mu.prod nu) := by
        exact integrableOn_univ.mp
          (ContinuousOn.integrableOn_compact
            (μ := mu.prod nu) isCompact_univ
            (hfcont.comp continuous_fst).continuousOn)
      change (∫ z : (Fin k → Real.Angle) × Real.Angle, f z.1
          ∂(mu.prod nu)) = ∫ eta, f eta ∂mu
      rw [integral_prod _ hfint]
      simp [nu]

theorem stdBasis_mul_eq_zero_of_ne {n : ℕ} (p a b : Fin n)
    (hab : a ≠ b) : stdBasis p a * stdBasis p b = 0 := by
  by_cases hpa : p = a
  · subst a
    simp [stdBasis_apply, hab]
  · simp [stdBasis_apply, hpa]

/-- Every pulled-back coordinate vector has diagonal covariance.  This is the
ordered-tree version of the recursive-prefix diagonal-covariance invariant. -/
theorem orderedTreePrefix_hasDiagonalCovariance {d : ℕ}
    (T : OrderedRootedTree d) :
    ∀ (k : ℕ) (hk : k ≤ d) (p a b : Fin (d + 1)), a ≠ b →
      orderedTreePrefixCovariance T k hk p a b = 0 := by
  intro k
  induction k with
  | zero =>
      intro hk p a b hab
      rw [orderedTreePrefixCovariance_zero]
      exact stdBasis_mul_eq_zero_of_ne p a b hab
  | succ k ih =>
      intro hk p a b hab
      rw [orderedTreePrefixCovariance_succ]
      let edge : Fin d := Fin.castLE hk (Fin.last k)
      change (if hp : p = T.parent edge then
          (1 / 2) * orderedTreePrefixCovariance T k (by omega) p a b +
            (1 / 2) * (stdBasis (orderedTreeChild edge) a *
              stdBasis (orderedTreeChild edge) b)
        else if hc : p = orderedTreeChild edge then
          (1 / 2) *
              orderedTreePrefixCovariance T k (by omega) (T.parent edge) a b +
            (1 / 2) * (stdBasis (orderedTreeChild edge) a *
              stdBasis (orderedTreeChild edge) b)
        else orderedTreePrefixCovariance T k (by omega) p a b) = 0
      have hbasis : stdBasis (orderedTreeChild edge) a *
          stdBasis (orderedTreeChild edge) b = 0 :=
        stdBasis_mul_eq_zero_of_ne _ _ _ hab
      by_cases hp : p = T.parent edge
      · rw [dif_pos hp, ih (by omega) p a b hab, hbasis]
        ring
      · rw [dif_neg hp]
        by_cases hc : p = orderedTreeChild edge
        · rw [dif_pos hc, ih (by omega) (T.parent edge) a b hab, hbasis]
          ring
        · rw [dif_neg hc, ih (by omega) p a b hab]

/-- Total coordinate second moment of a pulled-back tree-prefix vector. -/
def orderedTreePrefixCovarianceTrace {d : ℕ} (T : OrderedRootedTree d)
    (k : ℕ) (hk : k ≤ d) (p : Fin (d + 1)) : ℝ :=
  ∑ a, orderedTreePrefixCovariance T k hk p a a

theorem orderedTreePrefixCovarianceTrace_zero {d : ℕ}
    (T : OrderedRootedTree d) (hk : 0 ≤ d) (p : Fin (d + 1)) :
    orderedTreePrefixCovarianceTrace T 0 hk p = 1 := by
  unfold orderedTreePrefixCovarianceTrace
  simp_rw [orderedTreePrefixCovariance_zero]
  change stdBasis p ⬝ᵥ stdBasis p = 1
  simp

theorem orderedTreePrefixCovarianceTrace_succ {d k : ℕ}
    (T : OrderedRootedTree d) (hk : k + 1 ≤ d) (p : Fin (d + 1)) :
    let edge : Fin d := Fin.castLE hk (Fin.last k)
    orderedTreePrefixCovarianceTrace T (k + 1) hk p =
      if hp : p = T.parent edge then
        (1 / 2) * orderedTreePrefixCovarianceTrace T k (by omega) p + 1 / 2
      else if hc : p = orderedTreeChild edge then
        (1 / 2) *
            orderedTreePrefixCovarianceTrace T k (by omega) (T.parent edge) +
          1 / 2
      else orderedTreePrefixCovarianceTrace T k (by omega) p := by
  dsimp only
  unfold orderedTreePrefixCovarianceTrace
  let edge : Fin d := Fin.castLE hk (Fin.last k)
  have hterm (a : Fin (d + 1)) :=
    orderedTreePrefixCovariance_succ T hk p a a
  change (∑ a, orderedTreePrefixCovariance T (k + 1) hk p a a) = _
  simp_rw [hterm]
  change (∑ a, if hp : p = T.parent edge then
      (1 / 2) * orderedTreePrefixCovariance T k (by omega) p a a +
        (1 / 2) * (stdBasis (orderedTreeChild edge) a *
          stdBasis (orderedTreeChild edge) a)
    else if hc : p = orderedTreeChild edge then
      (1 / 2) *
          orderedTreePrefixCovariance T k (by omega) (T.parent edge) a a +
        (1 / 2) * (stdBasis (orderedTreeChild edge) a *
          stdBasis (orderedTreeChild edge) a)
    else orderedTreePrefixCovariance T k (by omega) p a a) = _
  have hbasis : ∑ a : Fin (d + 1),
      stdBasis (orderedTreeChild edge) a *
        stdBasis (orderedTreeChild edge) a = 1 := by
    change stdBasis (orderedTreeChild edge) ⬝ᵥ
      stdBasis (orderedTreeChild edge) = 1
    simp
  by_cases hp : p = T.parent edge
  · simp_rw [dif_pos hp]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hbasis, mul_one]
    have hp' : p = T.parent (Fin.castLE hk (Fin.last k)) := by
      simpa only [edge] using hp
    rw [dif_pos hp']
  · simp_rw [dif_neg hp]
    by_cases hc : p = orderedTreeChild edge
    · simp_rw [dif_pos hc]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hbasis, mul_one]
      have hp' : p ≠ T.parent (Fin.castLE hk (Fin.last k)) := by
        simpa only [edge] using hp
      have hc' : p = orderedTreeChild (Fin.castLE hk (Fin.last k)) := by
        simpa only [edge] using hc
      rw [dif_neg hp', dif_pos hc']
    · simp_rw [dif_neg hc]
      have hp' : p ≠ T.parent (Fin.castLE hk (Fin.last k)) := by
        simpa only [edge] using hp
      have hc' : p ≠ orderedTreeChild (Fin.castLE hk (Fin.last k)) := by
        simpa only [edge] using hc
      rw [dif_neg hp', dif_neg hc']

/-- The covariance trace remains one through every ordered-tree prefix. -/
theorem orderedTreePrefixCovarianceTrace_eq_one {d : ℕ}
    (T : OrderedRootedTree d) :
    ∀ (k : ℕ) (hk : k ≤ d) (p : Fin (d + 1)),
      orderedTreePrefixCovarianceTrace T k hk p = 1 := by
  intro k
  induction k with
  | zero => exact orderedTreePrefixCovarianceTrace_zero T
  | succ k ih =>
      intro hk p
      rw [orderedTreePrefixCovarianceTrace_succ]
      let edge : Fin d := Fin.castLE hk (Fin.last k)
      change (if hp : p = T.parent edge then
          (1 / 2) * orderedTreePrefixCovarianceTrace T k (by omega) p + 1 / 2
        else if hc : p = orderedTreeChild edge then
          (1 / 2) * orderedTreePrefixCovarianceTrace T k (by omega)
              (T.parent edge) + 1 / 2
        else orderedTreePrefixCovarianceTrace T k (by omega) p) = 1
      by_cases hp : p = T.parent edge
      · rw [dif_pos hp, ih (by omega) p]
        norm_num
      · rw [dif_neg hp]
        by_cases hc : p = orderedTreeChild edge
        · rw [dif_pos hc, ih (by omega) (T.parent edge)]
          norm_num
        · rw [dif_neg hc, ih (by omega) p]

/-! ## The concrete ordered-tree frame -/

/-- The circle-valued prefix agrees with the real-lifted prefix used in the
differential construction. -/
theorem orderedTreeAnglePrefix_eq_realPrefix {d k : ℕ}
    (T : OrderedRootedTree d) (hk : k ≤ d)
    (theta : Fin d → Real.Angle) :
    orderedTreeAnglePrefix T k hk (prefixAngles hk theta) =
      orderedTreeRealPrefix T (fun i ↦ (theta i).toReal) k := by
  unfold orderedTreeAnglePrefix orderedTreeRealPrefix
  rw [take_finRange_eq_map_finRange hk]
  simp only [List.foldl_map, prefixAngles, Real.Angle.coe_toReal]

/-- Precise representation of the concrete frame vector by the circle-valued
prefix recursion. -/
theorem orderedTreeFrameVector_eq_prefixVector {d : ℕ}
    (T : OrderedRootedTree d) (theta : Fin d → Real.Angle) (k : Fin d) :
    orderedTreeFrameVector T (fun i ↦ (theta i).toReal) k =
      orderedTreePrefixVector T k.val k.isLt.le
        (prefixAngles k.isLt.le theta) (T.parent k) := by
  unfold orderedTreeFrameVector orderedTreePrefixVector
  rw [orderedTreeAnglePrefix_eq_realPrefix]

/-- Circle-valued presentation of the ordered-tree tangent frame. -/
def orderedTreeCircleFrame {d : ℕ} (T : OrderedRootedTree d)
    (theta : Fin d → Real.Angle) (k : Fin d) : Mat (d + 1) :=
  wedge
    (orderedTreePrefixVector T k.val k.isLt.le
      (prefixAngles k.isLt.le theta) (T.parent k))
    (stdBasis (orderedTreeChild k))

theorem orderedTreeCircleFrame_eq_orderedTreeFrame {d : ℕ}
    (T : OrderedRootedTree d) (theta : Fin d → Real.Angle) (k : Fin d) :
    orderedTreeCircleFrame T theta k =
      orderedTreeFrame T (fun i ↦ (theta i).toReal) k := by
  unfold orderedTreeCircleFrame orderedTreeFrame nestedWedge
  rw [orderedTreeFrameVector_eq_prefixVector]

theorem continuous_orderedTreeCircleFrame {d : ℕ}
    (T : OrderedRootedTree d) (k : Fin d) :
    Continuous (fun theta : Fin d → Real.Angle ↦
      orderedTreeCircleFrame T theta k) := by
  unfold orderedTreeCircleFrame wedge
  have hu : Continuous (fun theta : Fin d → Real.Angle ↦
      orderedTreePrefixVector T k.val k.isLt.le
        (prefixAngles k.isLt.le theta) (T.parent k)) :=
    (continuous_orderedTreePrefixVector T k.val k.isLt.le (T.parent k)).comp
      (continuous_prefixAngles k.isLt.le)
  exact (hu.matrix_vecMulVec continuous_const).sub
    (continuous_const.matrix_vecMulVec hu)

/-- Covariance weights of the concrete ordered-tree frame vector under all
product-uniform angles. -/
def orderedTreeFrameCovariance {d : ℕ} (T : OrderedRootedTree d)
    (k : Fin d) (a b : Fin (d + 1)) : ℝ :=
  ∫ theta : Fin d → Real.Angle,
    orderedTreePrefixVector T k.val k.isLt.le
        (prefixAngles k.isLt.le theta) (T.parent k) a *
      orderedTreePrefixVector T k.val k.isLt.le
        (prefixAngles k.isLt.le theta) (T.parent k) b
    ∂(Measure.pi fun _ : Fin d ↦ (uniformAngle : Measure Real.Angle))

theorem orderedTreeFrameCovariance_eq_prefixCovariance {d : ℕ}
    (T : OrderedRootedTree d) (k : Fin d) (a b : Fin (d + 1)) :
    orderedTreeFrameCovariance T k a b =
      orderedTreePrefixCovariance T k.val k.isLt.le (T.parent k) a b := by
  let f : (Fin k.val → Real.Angle) → ℝ := fun eta ↦
    orderedTreePrefixVector T k.val k.isLt.le eta (T.parent k) a *
      orderedTreePrefixVector T k.val k.isLt.le eta (T.parent k) b
  have hf : AEStronglyMeasurable f
      (Measure.pi fun _ : Fin k.val ↦
        (uniformAngle : Measure Real.Angle)) := by
    apply Continuous.aestronglyMeasurable
    exact ((continuous_apply a).comp
      (continuous_orderedTreePrefixVector T k.val k.isLt.le (T.parent k))).mul
      ((continuous_apply b).comp
        (continuous_orderedTreePrefixVector T k.val k.isLt.le (T.parent k)))
  exact integral_comp_prefixAngles k.isLt.le f hf

/-- The covariance definition is literally the covariance of the frame vector
appearing in `orderedTreeFrame`. -/
theorem orderedTreeFrameCovariance_eq_integral_frameVector {d : ℕ}
    (T : OrderedRootedTree d) (k : Fin d) (a b : Fin (d + 1)) :
    orderedTreeFrameCovariance T k a b =
      ∫ theta : Fin d → Real.Angle,
        orderedTreeFrameVector T (fun i ↦ (theta i).toReal) k a *
          orderedTreeFrameVector T (fun i ↦ (theta i).toReal) k b
        ∂(Measure.pi fun _ : Fin d ↦
          (uniformAngle : Measure Real.Angle)) := by
  unfold orderedTreeFrameCovariance
  apply integral_congr_ae
  filter_upwards with theta
  rw [orderedTreeFrameVector_eq_prefixVector]

/-- Diagonal covariance for every concrete ordered-tree frame vector. -/
theorem orderedTreeFrame_hasDiagonalCovariance {d : ℕ}
    (T : OrderedRootedTree d) (k : Fin d) (a b : Fin (d + 1))
    (hab : a ≠ b) :
    orderedTreeFrameCovariance T k a b = 0 := by
  rw [orderedTreeFrameCovariance_eq_prefixCovariance]
  exact orderedTreePrefix_hasDiagonalCovariance T k.val k.isLt.le
    (T.parent k) a b hab

/-- The diagonal covariance weights of every tree-frame vector sum to one. -/
theorem orderedTreeFrameCovariance_sum_diag {d : ℕ}
    (T : OrderedRootedTree d) (k : Fin d) :
    ∑ a, orderedTreeFrameCovariance T k a a = 1 := by
  simp_rw [orderedTreeFrameCovariance_eq_prefixCovariance]
  exact orderedTreePrefixCovarianceTrace_eq_one T k.val k.isLt.le (T.parent k)

/-- The covariance weight at the fresh child pivot vanishes. -/
theorem orderedTreeFrameCovariance_child_eq_zero {d : ℕ}
    (T : OrderedRootedTree d) (k : Fin d) :
    orderedTreeFrameCovariance T k (orderedTreeChild k)
      (orderedTreeChild k) = 0 := by
  rw [orderedTreeFrameCovariance_eq_integral_frameVector]
  apply integral_eq_zero_of_ae
  filter_upwards with theta
  rw [orderedTreeFrameVector_child_zero]
  simp

/-! ## Frame energy and fixed-parity permutation isotropy -/

/-- Diagonal covariance removes all mixed terms in the second moment of a
linear form of an ordered-tree frame vector. -/
theorem integral_orderedTreeFrameVector_linearForm_sq {d : ℕ}
    (T : OrderedRootedTree d) (k : Fin d) (x : Fin (d + 1) → ℝ) :
    (∫ theta : Fin d → Real.Angle,
      (∑ a, orderedTreePrefixVector T k.val k.isLt.le
        (prefixAngles k.isLt.le theta) (T.parent k) a * x a) ^ 2
      ∂(Measure.pi fun _ : Fin d ↦
        (uniformAngle : Measure Real.Angle))) =
      ∑ a, orderedTreeFrameCovariance T k a a * (x a) ^ 2 := by
  let mu : Measure (Fin d → Real.Angle) :=
    Measure.pi fun _ : Fin d ↦ (uniformAngle : Measure Real.Angle)
  let u : (Fin d → Real.Angle) → Fin (d + 1) → ℝ := fun theta ↦
    orderedTreePrefixVector T k.val k.isLt.le
      (prefixAngles k.isLt.le theta) (T.parent k)
  have hu : Continuous u :=
    (continuous_orderedTreePrefixVector T k.val k.isLt.le (T.parent k)).comp
      (continuous_prefixAngles k.isLt.le)
  have hterm (a b : Fin (d + 1)) : Integrable
      (fun theta : Fin d → Real.Angle ↦
        (u theta a * u theta b) * (x a * x b)) mu := by
    have hc : Continuous (fun theta : Fin d → Real.Angle ↦
        (u theta a * u theta b) * (x a * x b)) :=
      (((continuous_apply a).comp hu).mul
        ((continuous_apply b).comp hu)).mul continuous_const
    exact integrableOn_univ.mp
      (ContinuousOn.integrableOn_compact
        (μ := mu) isCompact_univ hc.continuousOn)
  have hrow (a : Fin (d + 1)) : Integrable
      (fun theta : Fin d → Real.Angle ↦
        ∑ b, (u theta a * u theta b) * (x a * x b)) mu := by
    exact integrable_finsetSum Finset.univ (fun b _ ↦ hterm a b)
  have hmul (theta : Fin d → Real.Angle) (a b : Fin (d + 1)) :
      (u theta a * x a) * (u theta b * x b) =
        (u theta a * u theta b) * (x a * x b) := by ring
  change (∫ theta : Fin d → Real.Angle,
      (∑ a, u theta a * x a) ^ 2 ∂mu) = _
  simp only [pow_two]
  simp_rw [Finset.sum_mul_sum, hmul]
  rw [integral_finsetSum Finset.univ (fun a _ ↦ hrow a)]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum Finset.univ (fun b _ ↦ hterm a b)]
  rw [Finset.sum_eq_single a]
  · rw [integral_mul_const]
    change orderedTreeFrameCovariance T k a a * (x a * x a) = _
    ring
  · intro b _ hba
    rw [integral_mul_const]
    change orderedTreeFrameCovariance T k a b * (x a * x b) = 0
    rw [orderedTreeFrame_hasDiagonalCovariance T k a b (Ne.symm hba)]
    simp
  · simp

theorem integral_hsInner_orderedTreeCircleFrame_sq {d : ℕ}
    (T : OrderedRootedTree d) (k : Fin d)
    (A : Mat (d + 1)) (hA : Aᵀ = -A) :
    (∫ theta : Fin d → Real.Angle,
      (hsInner A (orderedTreeCircleFrame T theta k)) ^ 2
      ∂(Measure.pi fun _ : Fin d ↦
        (uniformAngle : Measure Real.Angle))) =
      ∑ a, orderedTreeFrameCovariance T k a a *
        (A a (orderedTreeChild k)) ^ 2 := by
  unfold orderedTreeCircleFrame
  simp_rw [hsInner_skew_wedge_stdBasis A hA]
  exact integral_orderedTreeFrameVector_linearForm_sq T k
    (fun a ↦ A a (orderedTreeChild k))

/-- Mean squared projection onto all concrete ordered-tree frame directions. -/
def orderedTreeFrameEnergy (d : ℕ) (T : OrderedRootedTree d)
    (A : Mat (d + 1)) : ℝ :=
  ∫ theta : Fin d → Real.Angle,
    ∑ k : Fin d,
      (hsInner A
        (orderedTreeFrame T (fun i ↦ (theta i).toReal) k)) ^ 2
    ∂(Measure.pi fun _ : Fin d ↦
      (uniformAngle : Measure Real.Angle))

/-- Expansion of ordered-tree frame energy in its diagonal covariance
weights. -/
theorem orderedTreeFrameEnergy_eq_weighted_sum {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1)) (hA : Aᵀ = -A) :
    orderedTreeFrameEnergy d T A =
      ∑ k : Fin d, ∑ a, orderedTreeFrameCovariance T k a a *
        (A a (orderedTreeChild k)) ^ 2 := by
  let mu : Measure (Fin d → Real.Angle) :=
    Measure.pi fun _ : Fin d ↦ (uniformAngle : Measure Real.Angle)
  have hterm (k : Fin d) : Integrable
      (fun theta : Fin d → Real.Angle ↦
        (hsInner A (orderedTreeCircleFrame T theta k)) ^ 2) mu := by
    have hc : Continuous (fun theta : Fin d → Real.Angle ↦
        (hsInner A (orderedTreeCircleFrame T theta k)) ^ 2) := by
      have hframe := continuous_orderedTreeCircleFrame T k
      unfold hsInner
      fun_prop
    exact integrableOn_univ.mp
      (ContinuousOn.integrableOn_compact
        (μ := mu) isCompact_univ hc.continuousOn)
  unfold orderedTreeFrameEnergy
  change (∫ theta : Fin d → Real.Angle,
      ∑ k : Fin d,
        (hsInner A
          (orderedTreeFrame T (fun i ↦ (theta i).toReal) k)) ^ 2
      ∂mu) = _
  calc
    (∫ theta : Fin d → Real.Angle,
        ∑ k : Fin d,
          (hsInner A
            (orderedTreeFrame T (fun i ↦ (theta i).toReal) k)) ^ 2 ∂mu) =
        ∫ theta : Fin d → Real.Angle,
          ∑ k : Fin d,
            (hsInner A (orderedTreeCircleFrame T theta k)) ^ 2 ∂mu := by
      apply integral_congr_ae
      filter_upwards with theta
      apply Finset.sum_congr rfl
      intro k _
      rw [orderedTreeCircleFrame_eq_orderedTreeFrame]
    _ = ∑ k : Fin d,
        ∫ theta : Fin d → Real.Angle,
          (hsInner A (orderedTreeCircleFrame T theta k)) ^ 2 ∂mu := by
      rw [integral_finsetSum Finset.univ (fun k _ ↦ hterm k)]
    _ = ∑ k : Fin d, ∑ a, orderedTreeFrameCovariance T k a a *
        (A a (orderedTreeChild k)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro k _
      exact integral_hsInner_orderedTreeCircleFrame_sq T k A hA

/-- Fixed-permutation-parity `2/(d+1)` isotropy for every ordered rooted tree. -/
theorem fixedParity_orderedTreeFrame_isotropy
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d)
    (odd : Bool) (A : Mat (d + 1)) (hA : Aᵀ = -A)
    {r s : Fin (d + 1)} (hrs : r ≠ s) :
    (𝔼 sigma : ContinuousParityGroup d,
      orderedTreeFrameEnergy d T
        (permuteConjugate (parityPermutation odd r s sigma) A)) =
      (2 / ((d + 1 : ℕ) : ℝ)) * hsNormSq A := by
  let pivot : Fin d → Fin (d + 1) := orderedTreeChild
  let w : Fin d → Fin (d + 1) → ℝ := fun k a ↦
    orderedTreeFrameCovariance T k a a
  have hwSum (k : Fin d) : ∑ a, w k a = 1 :=
    orderedTreeFrameCovariance_sum_diag T k
  have hwPivot (k : Fin d) : w k (pivot k) = 0 :=
    orderedTreeFrameCovariance_child_eq_zero T k
  calc
    (𝔼 sigma : ContinuousParityGroup d,
      orderedTreeFrameEnergy d T
        (permuteConjugate (parityPermutation odd r s sigma) A)) =
      𝔼 sigma : ContinuousParityGroup d,
        ∑ k : Fin d, ∑ a, w k a *
          (permuteConjugate (parityPermutation odd r s sigma) A a
            (pivot k)) ^ 2 := by
      apply Finset.expect_congr rfl
      intro sigma _
      simpa [w, pivot] using
        orderedTreeFrameEnergy_eq_weighted_sum T
          (permuteConjugate (parityPermutation odd r s sigma) A)
          (permuteConjugate_transpose
            (parityPermutation odd r s sigma) A hA)
    _ = (2 / ((d + 1 : ℕ) : ℝ)) * hsNormSq A := by
      simpa [w, pivot] using
        (expect_weighted_fixedParity_projection_isotropy
          (n := d + 1) (by omega) odd A hA hrs pivot w hwSum hwPivot)

end

end RotationMixing
