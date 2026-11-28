import RotationMixing.OrderedTreeLocal

/-!
# Topological regularity of the triangular angle changes

The triangular changes of variables used by the path and ordered-tree couplings are already
bundled as explicit recursive equivalences in `TriangularMap`.  Their concrete forward maps are
continuous.  Since a finite product of angle circles is compact Hausdorff, each such continuous
equivalence is a homeomorphism.  In particular, this also supplies continuity of the exact
recursive inverse, without choosing local real representatives for the angles.

This is the strongest intrinsic regularity statement presently available from mathlib's
`Real.Angle` API: `Real.Angle` has its quotient topology, but is not equipped with a
`SmoothManifoldWithCorners` instance.
-/

namespace RotationMixing

noncomputable section

open Matrix

namespace TriangularMap

/-- A continuous triangular equivalence of a compact Hausdorff space is a homeomorphism.

The inverse in the result is definitionally the recursive inverse from `TriangularMap.toEquiv`.
-/
def toHomeomorphOfContinuous {G : Type*} [MeasurableSpace G] [TopologicalSpace G]
    [AddGroup G] [CompactSpace G] [T2Space G] {n : ℕ} (T : TriangularMap G n)
    (hT : Continuous T) : (Fin n → G) ≃ₜ (Fin n → G) :=
  Continuous.homeoOfEquivCompactToT2 (f := T.toEquiv) hT

@[simp]
theorem toHomeomorphOfContinuous_apply {G : Type*} [MeasurableSpace G] [TopologicalSpace G]
    [AddGroup G] [CompactSpace G] [T2Space G] {n : ℕ} (T : TriangularMap G n)
    (hT : Continuous T) (x : Fin n → G) :
    T.toHomeomorphOfContinuous hT x = T x :=
  rfl

end TriangularMap

/-! ## Adjacent-path triangular change -/

/-- Continuity of the path-coupling angle change with the matrix and displacement fixed. -/
theorem continuous_coupledAngles_fixed (n : ℕ) (A : Mat (n + 1)) (h : ℝ) :
    Continuous (coupledAngles n A h) := by
  have hp : Continuous
      (fun theta : Fin n → Real.Angle ↦ ((A, theta), h)) :=
    (continuous_const.prodMk continuous_id).prodMk continuous_const
  exact (continuous_coupledAngles_joint n).comp hp

/-- The recursive triangular equivalence has exactly the concrete path-coupling formula. -/
theorem localCouplingTriangular_coe_eq_coupledAngles (n : ℕ)
    (A : Mat (n + 1)) (h : ℝ) :
    (localCouplingTriangular n A h :
      (Fin n → Real.Angle) → (Fin n → Real.Angle)) =
      coupledAngles n A h := by
  funext theta
  calc
    localCouplingTriangular n A h theta =
        manuscriptCoupledAngles n A h theta :=
      localCouplingTriangular_apply n A h theta
    _ = coupledAngles n A h theta :=
      (coupledAngles_eq_manuscriptCoupledAngles n A h theta).symm

/-- Continuity of the exact recursively bundled path triangular map. -/
theorem continuous_localCouplingTriangular (n : ℕ)
    (A : Mat (n + 1)) (h : ℝ) :
    Continuous (localCouplingTriangular n A h) := by
  rw [localCouplingTriangular_coe_eq_coupledAngles]
  exact continuous_coupledAngles_fixed n A h

/-- The path-coupling triangular change of angle variables as a homeomorphism of the torus. -/
def coupledAnglesHomeomorph (n : ℕ) (A : Mat (n + 1)) (h : ℝ) :
    (Fin n → Real.Angle) ≃ₜ (Fin n → Real.Angle) :=
  (localCouplingTriangular n A h).toHomeomorphOfContinuous
    (continuous_localCouplingTriangular n A h)

@[simp]
theorem coupledAnglesHomeomorph_apply (n : ℕ) (A : Mat (n + 1))
    (h : ℝ) (theta : Fin n → Real.Angle) :
    coupledAnglesHomeomorph n A h theta = coupledAngles n A h theta := by
  change localCouplingTriangular n A h theta = coupledAngles n A h theta
  exact congrFun (localCouplingTriangular_coe_eq_coupledAngles n A h) theta

/-- The exact recursive inverse of the path-coupling triangular change. -/
def coupledAnglesInverse (n : ℕ) (A : Mat (n + 1)) (h : ℝ) :
    (Fin n → Real.Angle) → (Fin n → Real.Angle) :=
  (coupledAnglesHomeomorph n A h).symm

/-- The exact recursive inverse of the path-coupling triangular change is continuous. -/
theorem continuous_coupledAnglesInverse (n : ℕ) (A : Mat (n + 1)) (h : ℝ) :
    Continuous (coupledAnglesInverse n A h) :=
  (coupledAnglesHomeomorph n A h).symm.continuous

theorem coupledAnglesInverse_leftInverse (n : ℕ) (A : Mat (n + 1)) (h : ℝ) :
    Function.LeftInverse (coupledAnglesInverse n A h) (coupledAngles n A h) := by
  intro theta
  change (coupledAnglesHomeomorph n A h).symm
      (coupledAngles n A h theta) = theta
  rw [← coupledAnglesHomeomorph_apply]
  exact (coupledAnglesHomeomorph n A h).left_inv theta

theorem coupledAnglesInverse_rightInverse (n : ℕ) (A : Mat (n + 1)) (h : ℝ) :
    Function.RightInverse (coupledAnglesInverse n A h) (coupledAngles n A h) := by
  intro theta
  change coupledAngles n A h
      ((coupledAnglesHomeomorph n A h).symm theta) = theta
  rw [← coupledAnglesHomeomorph_apply]
  exact (coupledAnglesHomeomorph n A h).right_inv theta

/-- The concrete path-coupling angle change is a homeomorphism. -/
theorem isHomeomorph_coupledAngles (n : ℕ) (A : Mat (n + 1)) (h : ℝ) :
    IsHomeomorph (coupledAngles n A h) := by
  rw [← localCouplingTriangular_coe_eq_coupledAngles]
  exact (coupledAnglesHomeomorph n A h).isHomeomorph

/-! ## Ordered-tree triangular change -/

/-- Continuity of the ordered-tree angle change with the matrix and displacement fixed. -/
theorem continuous_orderedTreeCoupledAngles_fixed {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1)) (h : ℝ) :
    Continuous (orderedTreeCoupledAngles T A h) := by
  have hp : Continuous
      (fun theta : Fin d → Real.Angle ↦ ((A, theta), h)) :=
    (continuous_const.prodMk continuous_id).prodMk continuous_const
  exact (continuous_orderedTreeCoupledAngles_joint T).comp hp

/-- The recursive triangular equivalence has exactly the concrete ordered-tree formula. -/
theorem orderedTreeCouplingTriangular_coe_eq_coupledAngles {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1)) (h : ℝ) :
    (orderedTreeCouplingTriangular T A h :
      (Fin d → Real.Angle) → (Fin d → Real.Angle)) =
      orderedTreeCoupledAngles T A h := by
  funext theta
  exact orderedTreeCouplingTriangular_apply T A h theta

/-- Continuity of the exact recursively bundled ordered-tree triangular map. -/
theorem continuous_orderedTreeCouplingTriangular {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1)) (h : ℝ) :
    Continuous (orderedTreeCouplingTriangular T A h) := by
  rw [orderedTreeCouplingTriangular_coe_eq_coupledAngles]
  exact continuous_orderedTreeCoupledAngles_fixed T A h

/-- The ordered-tree triangular change of angle variables as a homeomorphism of the torus. -/
def orderedTreeCoupledAnglesHomeomorph {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1)) (h : ℝ) :
    (Fin d → Real.Angle) ≃ₜ (Fin d → Real.Angle) :=
  (orderedTreeCouplingTriangular T A h).toHomeomorphOfContinuous
    (continuous_orderedTreeCouplingTriangular T A h)

@[simp]
theorem orderedTreeCoupledAnglesHomeomorph_apply {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1)) (h : ℝ)
    (theta : Fin d → Real.Angle) :
    orderedTreeCoupledAnglesHomeomorph T A h theta =
      orderedTreeCoupledAngles T A h theta := by
  change orderedTreeCouplingTriangular T A h theta =
    orderedTreeCoupledAngles T A h theta
  exact orderedTreeCouplingTriangular_apply T A h theta

/-- The exact recursive inverse of the ordered-tree triangular change. -/
def orderedTreeCoupledAnglesInverse {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1)) (h : ℝ) :
    (Fin d → Real.Angle) → (Fin d → Real.Angle) :=
  (orderedTreeCoupledAnglesHomeomorph T A h).symm

/-- The exact recursive inverse of the ordered-tree triangular change is continuous. -/
theorem continuous_orderedTreeCoupledAnglesInverse {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1)) (h : ℝ) :
    Continuous (orderedTreeCoupledAnglesInverse T A h) :=
  (orderedTreeCoupledAnglesHomeomorph T A h).symm.continuous

theorem orderedTreeCoupledAnglesInverse_leftInverse {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1)) (h : ℝ) :
    Function.LeftInverse (orderedTreeCoupledAnglesInverse T A h)
      (orderedTreeCoupledAngles T A h) := by
  intro theta
  change (orderedTreeCoupledAnglesHomeomorph T A h).symm
      (orderedTreeCoupledAngles T A h theta) = theta
  rw [← orderedTreeCoupledAnglesHomeomorph_apply]
  exact (orderedTreeCoupledAnglesHomeomorph T A h).left_inv theta

theorem orderedTreeCoupledAnglesInverse_rightInverse {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1)) (h : ℝ) :
    Function.RightInverse (orderedTreeCoupledAnglesInverse T A h)
      (orderedTreeCoupledAngles T A h) := by
  intro theta
  change orderedTreeCoupledAngles T A h
      ((orderedTreeCoupledAnglesHomeomorph T A h).symm theta) = theta
  rw [← orderedTreeCoupledAnglesHomeomorph_apply]
  exact (orderedTreeCoupledAnglesHomeomorph T A h).right_inv theta

/-- The concrete ordered-tree angle change is a homeomorphism. -/
theorem isHomeomorph_orderedTreeCoupledAngles {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1)) (h : ℝ) :
    IsHomeomorph (orderedTreeCoupledAngles T A h) := by
  rw [← orderedTreeCouplingTriangular_coe_eq_coupledAngles]
  exact (orderedTreeCoupledAnglesHomeomorph T A h).isHomeomorph

end

end RotationMixing
