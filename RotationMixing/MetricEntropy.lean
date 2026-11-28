import RotationMixing.Sampler
import RotationMixing.MatrixGeometry

/-!
# Finite covers for products of rotation sweeps

This file isolates the finite-grid and telescoping parts of the support-entropy argument.  The
sampler parameter `n` is the number of adjacent rotations in a sweep, so its matrices have order
`n + 1`; consequently the exact parameter count below is
`((n + 1)!)^m q^(m*n)`.
-/

namespace RotationMixing

noncomputable section

open scoped BigOperators

/-! ## A concrete (coarse) one-sweep Lipschitz estimate -/

theorem hsInner_E_mul_self {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    hsInner (E i j) (E i j * E i j) = 0 := by
  rw [hsInner_E_left, E_sq i j hij]
  simp [hij, hij.symm]

theorem hsNormSq_E_mul_self {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    hsNormSq (E i j * E i j) = 1 := by
  rw [hsNormSq, hsInner, Matrix.transpose_mul, E_transpose]
  simp only [neg_mul_neg]
  rw [E_four i j hij, E_sq i j hij]
  simp [Matrix.trace, Matrix.single_apply, Finset.sum_add_distrib]
  norm_num

theorem hsNormSq_smul_E_add_smul_E_sq {N : ℕ} (i j : Fin N) (hij : i ≠ j)
    (s d : ℝ) :
    hsNormSq (s • E i j + d • (E i j * E i j)) = s ^ 2 + d ^ 2 := by
  have hEE : hsInner (E i j) (E i j) = 1 := hsNormSq_E hij
  have hE₂E₂ : hsInner (E i j * E i j) (E i j * E i j) = 1 :=
    hsNormSq_E_mul_self i j hij
  have hEE₂ : hsInner (E i j) (E i j * E i j) = 0 := hsInner_E_mul_self i j hij
  have hE₂E : hsInner (E i j * E i j) (E i j) = 0 := by
    rw [hsInner_comm, hEE₂]
  simp only [hsNormSq, hsInner_add_left, hsInner_add_right,
    hsInner_smul_left, hsInner_smul_right, hEE, hE₂E₂, hEE₂, hE₂E]
  ring

/-- Circle-parametrized coordinate rotations add their angles under multiplication. -/
theorem angleCoordRot_mul {N : ℕ} (i j : Fin N) (hij : i ≠ j)
    (theta phi : Real.Angle) :
    angleCoordRot i j theta * angleCoordRot i j phi = angleCoordRot i j (theta + phi) := by
  let B := E i j
  let s := Real.Angle.sin theta
  let t := Real.Angle.sin phi
  let d := 1 - Real.Angle.cos theta
  let e := 1 - Real.Angle.cos phi
  have hB3 : B * B * B = -B := E_cube i j hij
  have hBB3 : B * (B * B) = -B := by rw [← Matrix.mul_assoc, hB3]
  have hB4 : (B * B) * (B * B) = -(B * B) := E_four i j hij
  change (1 + s • B + d • (B * B)) * (1 + t • B + e • (B * B)) =
    1 + Real.Angle.sin (theta + phi) • B +
      (1 - Real.Angle.cos (theta + phi)) • (B * B)
  rw [show (1 + s • B + d • (B * B)) * (1 + t • B + e • (B * B)) =
      1 + (s + t - s * e - d * t) • B +
        (d + e + s * t - d * e) • (B * B) by
    simp only [Matrix.add_mul, Matrix.mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_smul, hB3, hBB3, hB4, smul_neg, smul_add]
    module]
  rw [Real.Angle.sin_add, Real.Angle.cos_add]
  dsimp [s, t, d, e]
  congr 1 <;> ring_nf

theorem angleOrthogonal_mul {N : ℕ} (i j : Fin N) (hij : i ≠ j)
    (theta phi : Real.Angle) :
    angleOrthogonal i j hij theta * angleOrthogonal i j hij phi =
      angleOrthogonal i j hij (theta + phi) := by
  apply Subtype.ext
  exact angleCoordRot_mul i j hij theta phi

/-- The canonical representative in `(-π,π]` realizes the quotient norm on `Real.Angle`. -/
theorem angle_norm_eq_abs_toReal (theta : Real.Angle) :
    ‖theta‖ = |theta.toReal| := by
  calc
    ‖theta‖ = ‖(theta.toReal : Real.Angle)‖ := by rw [Real.Angle.coe_toReal]
    _ = |theta.toReal| :=
      (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (by positivity)).2 <| by
        simpa [abs_of_pos Real.pi_pos] using Real.Angle.abs_toReal_le_pi theta

/-- Frobenius square is twice the half-Hilbert--Schmidt square used in `Frame`. -/
theorem frobeniusSq_eq_two_mul_hsNormSq {N : ℕ} (M : Mat N) :
    frobeniusSq M = 2 * hsNormSq M := by
  rw [frobeniusSq_eq_sum, hsNormSq_eq_sum]
  ring

/-- Exact chord-length square for one coordinate-plane rotation. -/
theorem frobeniusSq_angleCoordRot_sub_one {N : ℕ} (i j : Fin N) (hij : i ≠ j)
    (theta : Real.Angle) :
    frobeniusSq (angleCoordRot i j theta - 1) =
      4 * (1 - Real.Angle.cos theta) := by
  rw [frobeniusSq_eq_two_mul_hsNormSq]
  have hdiff : angleCoordRot i j theta - 1 =
      Real.Angle.sin theta • E i j +
        (1 - Real.Angle.cos theta) • (E i j * E i j) := by
    simp only [angleCoordRot]
    module
  rw [hdiff, hsNormSq_smul_E_add_smul_E_sq i j hij]
  nlinarith [Real.Angle.cos_sq_add_sin_sq theta]

@[simp] theorem angleOrthogonal_zero {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    angleOrthogonal i j hij 0 = 1 := by
  apply Subtype.ext
  exact angleCoordRot_zero i j

/-- Chord length is at most arc length for a single coordinate-plane rotation. -/
theorem frobeniusDistance_angleOrthogonal_one_le {N : ℕ} (i j : Fin N) (hij : i ≠ j)
    (theta : Real.Angle) :
    frobeniusDistance (angleOrthogonal i j hij theta) 1 ≤ Real.sqrt 2 * ‖theta‖ := by
  apply (sq_le_sq₀ (frobeniusDistance_nonneg _ _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [frobeniusDistance, frobenius_norm_sq]
  change frobeniusSq (angleCoordRot i j theta - 1) ≤ (Real.sqrt 2 * ‖theta‖) ^ 2
  rw [frobeniusSq_angleCoordRot_sub_one i j hij,
    mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), angle_norm_eq_abs_toReal, sq_abs,
    ← Real.Angle.cos_toReal]
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := theta.toReal)]

/-- The same chord--arc estimate between two arbitrary circle-valued angles. -/
theorem frobeniusDistance_angleOrthogonal_le {N : ℕ} (i j : Fin N) (hij : i ≠ j)
    (theta phi : Real.Angle) :
    frobeniusDistance (angleOrthogonal i j hij theta) (angleOrthogonal i j hij phi) ≤
      Real.sqrt 2 * dist theta phi := by
  calc
    frobeniusDistance (angleOrthogonal i j hij theta) (angleOrthogonal i j hij phi) =
        frobeniusDistance
          (angleOrthogonal i j hij theta * angleOrthogonal i j hij (-phi))
          (angleOrthogonal i j hij phi * angleOrthogonal i j hij (-phi)) :=
      (frobeniusDistance_mul_right _ _ _).symm
    _ = frobeniusDistance (angleOrthogonal i j hij (theta - phi)) 1 := by
      rw [angleOrthogonal_mul, angleOrthogonal_mul]
      simp [sub_eq_add_neg]
    _ ≤ Real.sqrt 2 * ‖theta - phi‖ :=
      frobeniusDistance_angleOrthogonal_one_le i j hij (theta - phi)
    _ = Real.sqrt 2 * dist theta phi := by rw [dist_eq_norm]

/-- Normalized version of the single-rotation chord--arc estimate. -/
theorem normalizedDistance_angleOrthogonal_le {N : ℕ} (i j : Fin N) (hij : i ≠ j)
    (theta phi : Real.Angle) :
    normalizedDistance (angleOrthogonal i j hij theta) (angleOrthogonal i j hij phi) ≤
      (Real.sqrt 2 * dist theta phi) / Real.sqrt N := by
  rw [normalizedDistance]
  exact div_le_div_of_nonneg_right
    (frobeniusDistance_angleOrthogonal_le i j hij theta phi) (Real.sqrt_nonneg _)

/-- Specialization to one adjacent rotation in the sampler's `(n+1)`-dimensional matrices. -/
theorem normalizedDistance_adjacentRotation_le {n : ℕ} (i : Fin n)
    (theta phi : Real.Angle) :
    normalizedDistance (adjacentRotation i theta) (adjacentRotation i phi) ≤
      (Real.sqrt 2 * dist theta phi) / Real.sqrt (↑(n + 1) : ℝ) :=
  normalizedDistance_angleOrthogonal_le i.castSucc i.succ
    (ne_of_lt Fin.castSucc_lt_succ) theta phi

/-! ## An equally spaced grid on the angle circle -/

/-- The normalized rescaling from `ℝ / ℤ` to the angle circle `ℝ / (2πℤ)`. -/
def unitCircleToAngle : UnitAddCircle ≃+ Real.Angle :=
  AddCircle.equivAddCircle 1 (2 * Real.pi) one_ne_zero (by positivity)

/-- The `q` equally spaced points on the angle circle, indexed by `ZMod q`. -/
def angleGridPoint (q : ℕ) [NeZero q] (k : ZMod q) : Real.Angle :=
  unitCircleToAngle (ZMod.toAddCircle k)

@[simp] theorem card_angleGridIndex (q : ℕ) [NeZero q] :
    Fintype.card (ZMod q) = q :=
  ZMod.card q

/-- Casting an integer into the grid gives its familiar real-angle representative. -/
theorem angleGridPoint_intCast (q : ℕ) [NeZero q] (z : ℤ) :
    angleGridPoint q (z : ZMod q) =
      (((z : ℝ) / (q : ℝ) * (2 * Real.pi) : ℝ) : Real.Angle) := by
  rw [angleGridPoint, ZMod.toAddCircle_intCast]
  change
    AddCircle.equivAddCircle 1 (2 * Real.pi) _ _
        (((z : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) = _
  rw [AddCircle.equivAddCircle_apply_mk]
  simp only [inv_one, one_mul]
  exact Quotient.sound (by simp)

/-- Every angle is within `π/q` of one of the `q` equally spaced grid points. -/
theorem exists_angleGridPoint_dist_le (q : ℕ) [NeZero q] (hq : 0 < q)
    (theta : Real.Angle) :
    ∃ k : ZMod q, dist theta (angleGridPoint q k) ≤ Real.pi / q := by
  let y : ℝ := (q : ℝ) * theta.toReal / (2 * Real.pi)
  let z : ℤ := round y
  refine ⟨(z : ZMod q), ?_⟩
  rw [angleGridPoint_intCast]
  rw [← Real.Angle.coe_toReal theta, dist_eq_norm]
  calc
    ‖(theta.toReal : Real.Angle) -
        (((z : ℝ) / (q : ℝ) * (2 * Real.pi) : ℝ) : Real.Angle)‖ =
        ‖((theta.toReal - (z : ℝ) / q * (2 * Real.pi) : ℝ) : Real.Angle)‖ := by
      congr 1
    _ ≤ ‖theta.toReal - (z : ℝ) / q * (2 * Real.pi)‖ :=
      QuotientAddGroup.norm_mk_le_norm
    _ ≤ Real.pi / q := by
      rw [Real.norm_eq_abs]
      have hround : |y - z| ≤ (1 : ℝ) / 2 := abs_sub_round y
      have hqR : (0 : ℝ) < q := by exact_mod_cast hq
      have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
      dsimp [y, z] at hround ⊢
      rw [show theta.toReal - (z : ℝ) / q * (2 * Real.pi) =
          ((2 * Real.pi) / q) * ((q : ℝ) * theta.toReal / (2 * Real.pi) - z) by
            field_simp]
      rw [abs_mul, abs_of_pos (div_pos hpi hqR)]
      calc
        (2 * Real.pi / q) *
            |(q : ℝ) * theta.toReal / (2 * Real.pi) - (z : ℝ)|
            ≤ (2 * Real.pi / q) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hround (div_nonneg hpi.le hqR.le)
        _ = Real.pi / q := by field_simp

/-- The coordinatewise product of the equally spaced angle grid. -/
def angleArrayGridPoint {ι : Type*} (q : ℕ) [NeZero q] (k : ι → ZMod q) :
    ι → Real.Angle :=
  fun i ↦ angleGridPoint q (k i)

@[simp] theorem card_angleArrayGridIndex (ι : Type*) [Fintype ι] [DecidableEq ι]
    (q : ℕ) [NeZero q] :
    Fintype.card (ι → ZMod q) = q ^ Fintype.card ι := by
  simp

/-- Coordinatewise rounding puts an arbitrary finite angle array within `π/q` in every
coordinate of a product grid point. -/
theorem exists_angleArrayGridPoint_dist_le {ι : Type*}
    (q : ℕ) [NeZero q] (hq : 0 < q) (theta : ι → Real.Angle) :
    ∃ k : ι → ZMod q,
      ∀ i, dist (theta i) (angleArrayGridPoint q k i) ≤ Real.pi / q := by
  choose k hk using fun i ↦ exists_angleGridPoint_dist_le q hq (theta i)
  exact ⟨k, hk⟩

/-! ## The exact finite parameter family for the sampler -/

/-- Grid indices for every continuous angle parameter and every discrete permutation parameter.
There are `m*n` angle indices because `processOutput n m` has matrix order `n + 1`. -/
abbrev ProcessGridIndex (n m q : ℕ) :=
  Fin m → (Fin n → ZMod q) × Equiv.Perm (Fin (n + 1))

/-- Turn a grid index into genuine randomness for `processOutput`. -/
def processGridRandomness (n m q : ℕ) [NeZero q] (g : ProcessGridIndex n m q) :
    ProcessRandomness n m :=
  fun t ↦ (angleArrayGridPoint q (g t).1, (g t).2)

/-- The concrete output centers obtained by gridding all angles and retaining every permutation. -/
def processGridCenter (n m q : ℕ) [NeZero q]
    (A : Fin (m + 1) → Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (g : ProcessGridIndex n m q) :
    Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
  processOutput n m A x (processGridRandomness n m q g)

/-- All outputs obtainable by varying the sampler randomness. -/
def processSupport (n m : ℕ)
    (A : Fin (m + 1) → Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    Set (Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :=
  Set.range (processOutput n m A x)

/-- Every grid center belongs to the full sampler support. -/
theorem processGridCenter_mem_support (n m q : ℕ) [NeZero q]
    (A : Fin (m + 1) → Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (g : ProcessGridIndex n m q) :
    processGridCenter n m q A x g ∈ processSupport n m A x :=
  ⟨processGridRandomness n m q g, rfl⟩

/-- Exact count of the gridded parameter family.  In the manuscript's matrix-order notation
`N = n + 1`, this is `(N!)^m q^(m*(N-1))`. -/
@[simp] theorem card_processGridIndex (n m q : ℕ) [NeZero q] :
    Fintype.card (ProcessGridIndex n m q) =
      Nat.factorial (n + 1) ^ m * q ^ (m * n) := by
  simp only [ProcessGridIndex, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_perm, ZMod.card]
  rw [mul_pow, ← pow_mul, Nat.mul_comm n m]
  ac_rfl

/-- The same count in the manuscript's matrix-order notation: for positive matrix order `N`,
there are exactly `(N!)^m q^(m*(N-1))` parameter indices. -/
theorem card_processGridIndex_matrixOrder (N m q : ℕ) [NeZero q] (hN : 0 < N) :
    Fintype.card (ProcessGridIndex (N - 1) m q) =
      Nat.factorial N ^ m * q ^ (m * (N - 1)) := by
  rw [card_processGridIndex]
  congr 3
  omega

/-- Simultaneously round every angle coordinate while leaving all permutation choices unchanged. -/
theorem exists_processGridRandomness_approx (n m q : ℕ) [NeZero q] (hq : 0 < q)
    (omega : ProcessRandomness n m) :
    ∃ g : ProcessGridIndex n m q,
      (∀ t i,
        dist ((omega t).1 i) ((processGridRandomness n m q g t).1 i) ≤ Real.pi / q) ∧
      (∀ t, (processGridRandomness n m q g t).2 = (omega t).2) := by
  choose k hk using fun t i ↦ exists_angleGridPoint_dist_le q hq ((omega t).1 i)
  let g : ProcessGridIndex n m q := fun t ↦ (fun i ↦ k t i, (omega t).2)
  refine ⟨g, ?_, ?_⟩
  · intro t i
    exact hk t i
  · intro t
    rfl

/-! ## Telescoping products of sweeps -/

/-- Changing both the new sweep factor and the previous state costs at most the sum of the two
changes.  This is the elementary bi-invariant telescoping step. -/
theorem normalizedDistance_update_le {N : ℕ}
    (A S T X Y : Matrix.orthogonalGroup (Fin N) ℝ) :
    normalizedDistance (A * S * X) (A * T * Y) ≤
      normalizedDistance S T + normalizedDistance X Y := by
  calc
    normalizedDistance (A * S * X) (A * T * Y) ≤
        normalizedDistance (A * S * X) (A * T * X) +
          normalizedDistance (A * T * X) (A * T * Y) :=
      normalizedDistance_triangle _ _ _
    _ = normalizedDistance S T + normalizedDistance X Y := by
      rw [normalizedDistance_mul_right, normalizedDistance_mul_left,
        normalizedDistance_mul_left]

/-- Telescoping an ordered list of adjacent rotations bounds its distance by the sum of the
single-rotation distances. -/
theorem normalizedDistance_foldl_adjacent_le (n : ℕ)
    (theta phi : Fin n → Real.Angle) (l : List (Fin n))
    (X Y : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    normalizedDistance
        (l.foldl (fun Z i ↦ adjacentRotation i (theta i) * Z) X)
        (l.foldl (fun Z i ↦ adjacentRotation i (phi i) * Z) Y) ≤
      normalizedDistance X Y +
        (l.map fun i ↦ normalizedDistance (adjacentRotation i (theta i))
          (adjacentRotation i (phi i))).sum := by
  induction l generalizing X Y with
  | nil => simp
  | cons i l ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      calc
        normalizedDistance
            (l.foldl (fun Z j ↦ adjacentRotation j (theta j) * Z)
              (adjacentRotation i (theta i) * X))
            (l.foldl (fun Z j ↦ adjacentRotation j (phi j) * Z)
              (adjacentRotation i (phi i) * Y)) ≤
            normalizedDistance (adjacentRotation i (theta i) * X)
                (adjacentRotation i (phi i) * Y) +
              (l.map fun j ↦ normalizedDistance (adjacentRotation j (theta j))
                (adjacentRotation j (phi j))).sum :=
          ih _ _
        _ ≤ (normalizedDistance (adjacentRotation i (theta i))
                (adjacentRotation i (phi i)) + normalizedDistance X Y) +
              (l.map fun j ↦ normalizedDistance (adjacentRotation j (theta j))
                (adjacentRotation j (phi j))).sum := by
          gcongr
          simpa using normalizedDistance_update_le (1 : OrthogonalMatrix (n + 1))
            (adjacentRotation i (theta i)) (adjacentRotation i (phi i)) X Y
        _ = normalizedDistance X Y +
              (normalizedDistance (adjacentRotation i (theta i))
                  (adjacentRotation i (phi i)) +
                (l.map fun j ↦ normalizedDistance (adjacentRotation j (theta j))
                  (adjacentRotation j (phi j))).sum) := by ring

/-- Concrete telescoping bound for one entire ordered adjacent sweep. -/
theorem normalizedDistance_adjacentSweep_le_sum (n : ℕ)
    (theta phi : Fin n → Real.Angle) :
    normalizedDistance (adjacentSweep n theta) (adjacentSweep n phi) ≤
      ∑ i, normalizedDistance (adjacentRotation i (theta i))
        (adjacentRotation i (phi i)) := by
  simpa only [adjacentSweep, normalizedDistance_self, zero_add,
      ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange] using
    normalizedDistance_foldl_adjacent_le n theta phi (List.finRange n) 1 1

/-- Exact listwise telescoping estimate for the update used by `processOutput`. -/
theorem normalizedDistance_foldl_sweeps_le (n m : ℕ)
    (A : Fin (m + 1) → Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (omega omega' : ProcessRandomness n m) (l : List (Fin m))
    (X Y : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    normalizedDistance
        (l.foldl (fun Z t ↦ A t.succ * sweepFactor n (omega t) * Z) X)
        (l.foldl (fun Z t ↦ A t.succ * sweepFactor n (omega' t) * Z) Y) ≤
      normalizedDistance X Y +
        (l.map fun t ↦ normalizedDistance (sweepFactor n (omega t))
          (sweepFactor n (omega' t))).sum := by
  induction l generalizing X Y with
  | nil => simp
  | cons t l ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      calc
        normalizedDistance
            (l.foldl (fun Z s ↦ A s.succ * sweepFactor n (omega s) * Z)
              (A t.succ * sweepFactor n (omega t) * X))
            (l.foldl (fun Z s ↦ A s.succ * sweepFactor n (omega' s) * Z)
              (A t.succ * sweepFactor n (omega' t) * Y)) ≤
            normalizedDistance
                (A t.succ * sweepFactor n (omega t) * X)
                (A t.succ * sweepFactor n (omega' t) * Y) +
              (l.map fun s ↦ normalizedDistance (sweepFactor n (omega s))
                (sweepFactor n (omega' s))).sum :=
          ih _ _
        _ ≤ (normalizedDistance (sweepFactor n (omega t))
                (sweepFactor n (omega' t)) + normalizedDistance X Y) +
              (l.map fun s ↦ normalizedDistance (sweepFactor n (omega s))
                (sweepFactor n (omega' s))).sum := by
          gcongr
          exact normalizedDistance_update_le _ _ _ _ _
        _ = normalizedDistance X Y +
              (normalizedDistance (sweepFactor n (omega t))
                  (sweepFactor n (omega' t)) +
                (l.map fun s ↦ normalizedDistance (sweepFactor n (omega s))
                  (sweepFactor n (omega' s))).sum) := by ring

/-- The distance between two complete outputs is at most the sum of their one-sweep distances. -/
theorem normalizedDistance_processOutput_le_sum (n m : ℕ)
    (A : Fin (m + 1) → Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (omega omega' : ProcessRandomness n m) :
    normalizedDistance (processOutput n m A x omega) (processOutput n m A x omega') ≤
      ∑ t, normalizedDistance (sweepFactor n (omega t))
        (sweepFactor n (omega' t)) := by
  simpa only [processOutput, normalizedDistance_self, zero_add,
      ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange] using
    normalizedDistance_foldl_sweeps_le n m A omega omega' (List.finRange m) (A 0 * x) (A 0 * x)

/-- When the permutations agree, the one-sweep-factor distance is exactly the distance between
the corresponding ordered rotation sweeps. -/
theorem normalizedDistance_sweepFactor_of_perm_eq (n : ℕ)
    (omega omega' : SweepRandomness n) (hperm : omega.2 = omega'.2) :
    normalizedDistance (sweepFactor n omega) (sweepFactor n omega') =
      normalizedDistance (adjacentSweep n omega.1) (adjacentSweep n omega'.1) := by
  rcases omega with ⟨theta, sigma⟩
  rcases omega' with ⟨theta', sigma'⟩
  dsimp only at hperm ⊢
  subst sigma'
  exact normalizedDistance_mul_right _ _ _

/-- A uniform bound on each sweep factor propagates linearly through `m` complete sweeps. -/
theorem normalizedDistance_processOutput_le_mul (n m : ℕ)
    (A : Fin (m + 1) → Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (omega omega' : ProcessRandomness n m) (b : ℝ)
    (hperm : ∀ t, (omega t).2 = (omega' t).2)
    (hsweep : ∀ t,
      normalizedDistance (adjacentSweep n (omega t).1) (adjacentSweep n (omega' t).1) ≤ b) :
    normalizedDistance (processOutput n m A x omega) (processOutput n m A x omega') ≤
      (m : ℝ) * b := by
  calc
    normalizedDistance (processOutput n m A x omega) (processOutput n m A x omega') ≤
        ∑ t, normalizedDistance (sweepFactor n (omega t)) (sweepFactor n (omega' t)) :=
      normalizedDistance_processOutput_le_sum n m A x omega omega'
    _ = ∑ t, normalizedDistance (adjacentSweep n (omega t).1)
          (adjacentSweep n (omega' t).1) := by
      apply Finset.sum_congr rfl
      intro t _
      exact normalizedDistance_sweepFactor_of_perm_eq n _ _ (hperm t)
    _ ≤ ∑ _ : Fin m, b := Finset.sum_le_sum fun t _ ↦ hsweep t
    _ = (m : ℝ) * b := by simp

/-- The exact one-sweep estimate needed by the entropy argument, isolated as a reusable property.
For the manuscript's sharp frame estimate one takes `C = √2`. -/
def AdjacentSweepSupLipschitz (n : ℕ) (C : ℝ) : Prop :=
  ∀ (theta phi : Fin n → Real.Angle) (a : ℝ),
    (∀ i, dist (theta i) (phi i) ≤ a) →
      normalizedDistance (adjacentSweep n theta) (adjacentSweep n phi) ≤ C * a

/-- A completely concrete one-sweep estimate obtained by telescoping the individual rotations.
It is weaker by a factor of order `sqrt n` than the manuscript's sharp frame estimate, but requires
no differential-geometric bridge. -/
theorem adjacentSweepSupLipschitz_coarse (n : ℕ) :
    AdjacentSweepSupLipschitz n
      ((n : ℝ) * Real.sqrt 2 / Real.sqrt (↑(n + 1) : ℝ)) := by
  intro theta phi a hcoord
  calc
    normalizedDistance (adjacentSweep n theta) (adjacentSweep n phi) ≤
        ∑ i, normalizedDistance (adjacentRotation i (theta i))
          (adjacentRotation i (phi i)) :=
      normalizedDistance_adjacentSweep_le_sum n theta phi
    _ ≤ ∑ _ : Fin n, (Real.sqrt 2 * a) / Real.sqrt (↑(n + 1) : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact (normalizedDistance_adjacentRotation_le i (theta i) (phi i)).trans <| by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hcoord i) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ = ((n : ℝ) * Real.sqrt 2 / Real.sqrt (↑(n + 1) : ℝ)) * a := by
      simp
      ring

/-- Coordinatewise angle control and equal permutations give the expected `m*C*a` output bound. -/
theorem normalizedDistance_processOutput_le_of_sup (n m : ℕ) {C a : ℝ}
    (hLip : AdjacentSweepSupLipschitz n C)
    (A : Fin (m + 1) → Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (omega omega' : ProcessRandomness n m)
    (hcoord : ∀ t i, dist ((omega t).1 i) ((omega' t).1 i) ≤ a)
    (hperm : ∀ t, (omega t).2 = (omega' t).2) :
    normalizedDistance (processOutput n m A x omega) (processOutput n m A x omega') ≤
      (m : ℝ) * (C * a) := by
  apply normalizedDistance_processOutput_le_mul n m A x omega omega' (C * a) hperm
  intro t
  exact hLip _ _ _ (hcoord t)

/-! ## The finite support cover -/

/-- Under a one-sweep coordinate Lipschitz estimate, the concrete grid centers cover the entire
sampler support at radius `m*C*(π/q)`.  Centers are themselves genuine sampler outputs. -/
theorem processGrid_covers_support (n m q : ℕ) [NeZero q] (hq : 0 < q) {C : ℝ}
    (hLip : AdjacentSweepSupLipschitz n C)
    (A : Fin (m + 1) → Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    ∀ y ∈ processSupport n m A x,
      ∃ g : ProcessGridIndex n m q,
        processGridCenter n m q A x g ∈ processSupport n m A x ∧
        normalizedDistance y (processGridCenter n m q A x g) ≤
          (m : ℝ) * (C * (Real.pi / q)) := by
  rintro y ⟨omega, rfl⟩
  obtain ⟨g, hcoord, hperm⟩ := exists_processGridRandomness_approx n m q hq omega
  refine ⟨g, processGridCenter_mem_support n m q A x g, ?_⟩
  apply normalizedDistance_processOutput_le_of_sup n m hLip A x
      omega (processGridRandomness n m q g) hcoord
  intro t
  exact (hperm t).symm

/-- The actual finite set of (possibly deduplicated) concrete grid centers. -/
def processGridCenters (n m q : ℕ) [NeZero q]
    (A : Fin (m + 1) → Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    Finset (Matrix.orthogonalGroup (Fin (n + 1)) ℝ) := by
  classical
  exact Finset.univ.image (processGridCenter n m q A x)

/-- Deduplication can only decrease the exact gridded parameter count. -/
theorem card_processGridCenters_le (n m q : ℕ) [NeZero q]
    (A : Fin (m + 1) → Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    (processGridCenters n m q A x).card ≤
      Nat.factorial (n + 1) ^ m * q ^ (m * n) := by
  classical
  calc
    (processGridCenters n m q A x).card ≤
        (Finset.univ : Finset (ProcessGridIndex n m q)).card := by
      exact Finset.card_image_le
    _ = Fintype.card (ProcessGridIndex n m q) := Finset.card_univ
    _ = Nat.factorial (n + 1) ^ m * q ^ (m * n) := card_processGridIndex n m q

/-- Each point in the support is close to a member of the finite set of grid centers. -/
theorem processGridCenters_isNet (n m q : ℕ) [NeZero q] (hq : 0 < q) {C : ℝ}
    (hLip : AdjacentSweepSupLipschitz n C)
    (A : Fin (m + 1) → Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    ∀ y ∈ processSupport n m A x,
      ∃ z ∈ processGridCenters n m q A x,
        z ∈ processSupport n m A x ∧
        normalizedDistance y z ≤ (m : ℝ) * (C * (Real.pi / q)) := by
  classical
  intro y hy
  obtain ⟨g, hgS, hdist⟩ := processGrid_covers_support n m q hq hLip A x y hy
  refine ⟨processGridCenter n m q A x g, ?_, hgS, hdist⟩
  exact Finset.mem_image.2 ⟨g, Finset.mem_univ _, rfl⟩

/-- Fully unconditional concrete cover obtained from the elementary, coarser one-sweep bound. -/
theorem processGridCenters_isNet_coarse (n m q : ℕ) [NeZero q] (hq : 0 < q)
    (A : Fin (m + 1) → Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    ∀ y ∈ processSupport n m A x,
      ∃ z ∈ processGridCenters n m q A x,
        z ∈ processSupport n m A x ∧
        normalizedDistance y z ≤
          (m : ℝ) *
            (((n : ℝ) * Real.sqrt 2 / Real.sqrt (↑(n + 1) : ℝ)) * (Real.pi / q)) :=
  processGridCenters_isNet n m q hq (adjacentSweepSupLipschitz_coarse n) A x

/-- The grid size from TeX Lemma `lem:cover`. -/
def coverGridSize (m : ℕ) (delta : ℝ) : ℕ :=
  ⌈Real.pi * Real.sqrt 2 * m / delta⌉₊

/-- The prescribed grid size is positive at positive radius and with at least one sweep. -/
theorem coverGridSize_pos {m : ℕ} (hm : 0 < m) {delta : ℝ} (hdelta : 0 < delta) :
    0 < coverGridSize m delta := by
  rw [coverGridSize, Nat.ceil_pos]
  positivity

/-- The choice `q = ceil(π*sqrt(2)*m/delta)` makes the grid-cover radius at most `delta`. -/
theorem coverGridSize_radius_le {m : ℕ} (hm : 0 < m) {delta : ℝ} (hdelta : 0 < delta) :
    (m : ℝ) * (Real.sqrt 2 * (Real.pi / coverGridSize m delta)) ≤ delta := by
  have hq : 0 < coverGridSize m delta := coverGridSize_pos hm hdelta
  have hqR : (0 : ℝ) < coverGridSize m delta := by exact_mod_cast hq
  have hceil : Real.pi * Real.sqrt 2 * (m : ℝ) / delta ≤
      (coverGridSize m delta : ℕ) := by
    exact Nat.le_ceil _
  have hnum : Real.pi * Real.sqrt 2 * (m : ℝ) ≤
      (coverGridSize m delta : ℝ) * delta :=
    (div_le_iff₀ hdelta).mp hceil
  calc
    (m : ℝ) * (Real.sqrt 2 * (Real.pi / coverGridSize m delta)) =
        (Real.pi * Real.sqrt 2 * (m : ℝ)) / coverGridSize m delta := by ring
    _ ≤ delta := (div_le_iff₀ hqR).2 (by simpa [mul_comm] using hnum)

/-- Concrete finite-cover form of TeX Lemma `lem:cover`, conditional only on its sharp
one-sweep geometric estimate.  The index shift is explicit: `processOutput n m` has matrix order
`n+1`, so the cardinality is `((n+1)!)^m q^(m*n)`. -/
theorem exists_processSupport_cover (n : ℕ) {m : ℕ} (hm : 0 < m)
    {delta : ℝ} (hdelta : 0 < delta)
    (hLip : AdjacentSweepSupLipschitz n (Real.sqrt 2))
    (A : Fin (m + 1) → Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    ∃ Z : Finset (Matrix.orthogonalGroup (Fin (n + 1)) ℝ),
      Z.card ≤ Nat.factorial (n + 1) ^ m * coverGridSize m delta ^ (m * n) ∧
      (∀ z ∈ Z, z ∈ processSupport n m A x) ∧
      ∀ y ∈ processSupport n m A x, ∃ z ∈ Z, normalizedDistance y z ≤ delta := by
  classical
  let q := coverGridSize m delta
  have hq : 0 < q := coverGridSize_pos hm hdelta
  let _ : NeZero q := ⟨hq.ne'⟩
  refine ⟨processGridCenters n m q A x, card_processGridCenters_le n m q A x, ?_, ?_⟩
  · intro z hz
    rw [processGridCenters] at hz
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hz
    exact processGridCenter_mem_support n m q A x g
  · intro y hy
    obtain ⟨z, hz, _, hzy⟩ := processGridCenters_isNet n m q hq hLip A x y hy
    refine ⟨z, hz, hzy.trans ?_⟩
    exact coverGridSize_radius_le hm hdelta

/-- At radius `1/4`, the manuscript's coarse but convenient estimate `q ≤ 40m` holds. -/
theorem coverGridSize_one_div_four_le (m : ℕ) :
    coverGridSize m (1 / 4 : ℝ) ≤ 40 * m := by
  rw [coverGridSize, Nat.ceil_le]
  norm_num [div_eq_mul_inv]
  calc
    Real.pi * Real.sqrt 2 * (m : ℝ) * 4 ≤
        4 * (3 / 2 : ℝ) * (m : ℝ) * 4 := by
      gcongr
      · exact Real.pi_le_four
      · exact Real.sqrt_two_lt_three_halves.le
    _ ≤ (40 : ℝ) * m := by
      have hm0 : (0 : ℝ) ≤ m := by positivity
      nlinarith

/-- The `delta = 1/4` specialization of the concrete cover, with the paper's `40m` base. -/
theorem exists_processSupport_cover_one_div_four (n : ℕ) {m : ℕ} (hm : 0 < m)
    (hLip : AdjacentSweepSupLipschitz n (Real.sqrt 2))
    (A : Fin (m + 1) → Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    ∃ Z : Finset (Matrix.orthogonalGroup (Fin (n + 1)) ℝ),
      Z.card ≤ Nat.factorial (n + 1) ^ m * (40 * m) ^ (m * n) ∧
      (∀ z ∈ Z, z ∈ processSupport n m A x) ∧
      ∀ y ∈ processSupport n m A x, ∃ z ∈ Z,
        normalizedDistance y z ≤ (1 / 4 : ℝ) := by
  obtain ⟨Z, hcard, hZS, hnet⟩ :=
    exists_processSupport_cover n hm (by norm_num : (0 : ℝ) < 1 / 4) hLip A x
  refine ⟨Z, hcard.trans ?_, hZS, hnet⟩
  exact Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (coverGridSize_one_div_four_le m) (m * n))

end

end RotationMixing
