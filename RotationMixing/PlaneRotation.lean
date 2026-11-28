import RotationMixing.Frame

/-!
# Coordinate-plane rotations parametrized by the circle

The calculus file `Frame` uses the matrix exponential with a real parameter.  For
the probability space of angles it is more convenient to have the same rotation
defined directly on `Real.Angle = ℝ / 2πℤ`.  The polynomial formula below is
continuous on the circle and avoids choosing a discontinuous real representative.
-/

namespace RotationMixing

open Matrix

noncomputable section

/-- The circle of angles is preconnected.  Unfolding the abbreviation exposes
the standard connected additive-circle instance. -/
instance anglePreconnectedSpace : PreconnectedSpace Real.Angle := by
  change PreconnectedSpace (AddCircle (2 * Real.pi))
  infer_instance

/-- The square of a coordinate skew generator. -/
theorem E_sq {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    E i j * E i j = -(Matrix.single i i 1 + Matrix.single j j 1) := by
  simp [E, hij, hij.symm, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne, sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add]

/-- The cubic relation for a coordinate skew generator. -/
theorem E_cube {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    E i j * E i j * E i j = -(E i j) := by
  rw [E_sq i j hij]
  simp [E, hij, hij.symm, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne, sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add,
    add_comm]

/-- The fourth-power relation used to verify orthogonality. -/
theorem E_four {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (E i j * E i j) * (E i j * E i j) = -(E i j * E i j) := by
  calc
    (E i j * E i j) * (E i j * E i j) =
        (E i j * E i j * E i j) * E i j := (mul_assoc _ _ _).symm
    _ = -(E i j) * E i j := by rw [E_cube i j hij]
    _ = -(E i j * E i j) := neg_mul _ _

/-- A coordinate-plane rotation depending continuously on a circle-valued angle. -/
def angleCoordRot {n : ℕ} (i j : Fin n) (theta : Real.Angle) : Mat n :=
  1 + Real.Angle.sin theta • E i j +
    (1 - Real.Angle.cos theta) • (E i j * E i j)

@[simp]
theorem angleCoordRot_zero {n : ℕ} (i j : Fin n) :
    angleCoordRot i j 0 = 1 := by
  simp [angleCoordRot, Real.Angle.sin_zero, Real.Angle.cos_zero]

theorem angleCoordRot_transpose {n : ℕ} (i j : Fin n) (theta : Real.Angle) :
    (angleCoordRot i j theta)ᵀ =
      1 - Real.Angle.sin theta • E i j +
        (1 - Real.Angle.cos theta) • (E i j * E i j) := by
  simp [angleCoordRot, Matrix.transpose_add, Matrix.transpose_mul, sub_eq_add_neg]

/-- Rotations in one fixed coordinate plane form an additive-circle
homomorphism.  This identity is also the algebraic input for the exact
two-dimensional Haar statement. -/
theorem angleCoordRot_add {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (theta phi : Real.Angle) :
    angleCoordRot i j (theta + phi) =
      angleCoordRot i j theta * angleCoordRot i j phi := by
  let A : Mat n := E i j
  let P : Mat n := A * A
  let s := Real.Angle.sin theta
  let c := Real.Angle.cos theta
  let t := Real.Angle.sin phi
  let q := Real.Angle.cos phi
  have hPA : P * A = -A := by
    dsimp [P, A]
    exact E_cube i j hij
  have hAP : A * P = -A := by
    rw [← mul_assoc, hPA]
  have hPP : P * P = -P := by
    dsimp [P, A]
    exact E_four i j hij
  change 1 + Real.Angle.sin (theta + phi) • A +
      (1 - Real.Angle.cos (theta + phi)) • P =
    (1 + s • A + (1 - c) • P) * (1 + t • A + (1 - q) • P)
  rw [Real.Angle.sin_add, Real.Angle.cos_add]
  rw [show
      (1 + s • A + (1 - c) • P) * (1 + t • A + (1 - q) • P) =
        1 + (s * q + c * t) • A + (1 - (c * q - s * t)) • P by
    simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_smul, hPA, hAP, hPP, smul_neg, smul_add]
    module]

/-- Circle-valued coordinate rotations are orthogonal. -/
theorem angleCoordRot_mem_orthogonal {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (theta : Real.Angle) :
    angleCoordRot i j theta ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, angleCoordRot_transpose]
  let A := E i j
  let s := Real.Angle.sin theta
  let d := 1 - Real.Angle.cos theta
  simp only [angleCoordRot]
  change (1 + s • A + d • (A * A)) * (1 - s • A + d • (A * A)) = 1
  have hPA : (A * A) * A = -A := E_cube i j hij
  have hAP : A * (A * A) = -A := by rw [← mul_assoc, hPA]
  have hPP : (A * A) * (A * A) = -(A * A) := E_four i j hij
  rw [show (1 + s • A + d • (A * A)) * (1 - s • A + d • (A * A)) =
      1 + (2 * d - s ^ 2 - d ^ 2) • (A * A) by
    simp only [mul_add, add_mul, mul_sub, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, smul_smul, hPA, hAP, hPP, smul_neg,
      smul_add]
    module]
  rw [show 2 * d - s ^ 2 - d ^ 2 = 0 by
    dsimp [s, d]
    nlinarith [Real.Angle.cos_sq_add_sin_sq theta]]
  simp

/-- The circle parametrization of a coordinate rotation is continuous. -/
theorem continuous_angleCoordRot {n : ℕ} (i j : Fin n) :
    Continuous (angleCoordRot i j) := by
  unfold angleCoordRot
  exact (continuous_const.add
    (Real.Angle.continuous_sin.smul continuous_const)).add
      ((continuous_const.sub Real.Angle.continuous_cos).smul continuous_const)

/-- A coordinate-plane rotation has determinant one. -/
@[simp]
theorem angleCoordRot_det {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (theta : Real.Angle) :
    (angleCoordRot i j theta).det = 1 := by
  let f : Real.Angle → ℝ := fun phi ↦ (angleCoordRot i j phi).det
  have hf : Continuous f := (continuous_angleCoordRot i j).matrix_det
  have hsq : ∀ phi, f phi * f phi = 1 := by
    intro phi
    have horth := angleCoordRot_mem_orthogonal i j hij phi
    rw [Matrix.mem_orthogonalGroup_iff] at horth
    have hdet := congrArg Matrix.det horth
    simpa [f, Matrix.det_mul, Matrix.det_transpose] using hdet
  have hzero : f 0 = 1 := by simp [f]
  rcases (mul_self_eq_one_iff.mp (hsq theta)) with h | h
  · exact h
  · exfalso
    have hzmem : (0 : ℝ) ∈ Set.Icc (f theta) (f 0) := by
      rw [h, hzero]
      norm_num
    obtain ⟨phi, hphi⟩ := intermediate_value_univ theta 0 hf hzmem
    have hcontra := hsq phi
    rw [hphi] at hcontra
    norm_num at hcontra

/-- Circle-valued coordinate rotations lie in the special orthogonal group. -/
theorem angleCoordRot_mem_specialOrthogonal {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (theta : Real.Angle) :
    angleCoordRot i j theta ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  exact ⟨angleCoordRot_mem_orthogonal i j hij theta, angleCoordRot_det i j hij theta⟩

/-- The bundled orthogonal coordinate-plane rotation. -/
def angleOrthogonal {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (theta : Real.Angle) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨angleCoordRot i j theta, angleCoordRot_mem_orthogonal i j hij theta⟩

theorem continuous_angleOrthogonal {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    Continuous (angleOrthogonal i j hij) := by
  exact (continuous_angleCoordRot i j).subtype_mk _

/-- The bundled special-orthogonal coordinate-plane rotation. -/
def angleSpecialOrthogonal {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (theta : Real.Angle) : Matrix.specialOrthogonalGroup (Fin n) ℝ :=
  ⟨angleCoordRot i j theta, angleCoordRot_mem_specialOrthogonal i j hij theta⟩

end

end RotationMixing
