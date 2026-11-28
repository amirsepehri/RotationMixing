import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Normalized Haar probability measures

This file packages the Haar measure of a compact topological group as a
`ProbabilityMeasure`.  It also supplies the metric, compact, and Borel
instances needed to apply that construction to real orthogonal groups.
-/

open Set
open scoped Matrix.Norms.Frobenius
open TopologicalSpace

namespace RotationMixing

open MeasureTheory

section CompactGroup

variable (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G]

/-- The whole of a compact group, regarded as a positive compact set. -/
def compactGroupPositiveCompacts : TopologicalSpace.PositiveCompacts G where
  toCompacts := ⟨Set.univ, isCompact_univ⟩
  interior_nonempty' := by simp

variable [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]

/-- Haar measure on a compact topological group, normalized to have total mass one. -/
noncomputable def haarProbability : ProbabilityMeasure G :=
  ⟨Measure.haarMeasure (compactGroupPositiveCompacts G), by
    constructor
    simpa [compactGroupPositiveCompacts] using
      (Measure.haarMeasure_self (K₀ := compactGroupPositiveCompacts G))⟩

@[simp]
theorem haarProbability_toMeasure :
    (haarProbability G : Measure G) =
      Measure.haarMeasure (compactGroupPositiveCompacts G) :=
  rfl

noncomputable instance haarProbability.isHaarMeasure :
    Measure.IsHaarMeasure (haarProbability G : Measure G) := by
  change Measure.IsHaarMeasure (Measure.haarMeasure (compactGroupPositiveCompacts G))
  infer_instance

/-- Normalized Haar probability is invariant under left multiplication. -/
theorem haarProbability_map_mul_left (g : G) :
    (haarProbability G).map (measurable_const_mul g).aemeasurable = haarProbability G := by
  apply ProbabilityMeasure.toMeasure_injective
  exact map_mul_left_eq_self (haarProbability G : Measure G) g

/-- A left-invariant probability measure on a compact group is normalized Haar measure. -/
theorem probabilityMeasure_eq_haarProbability_of_isMulLeftInvariant
    (mu : ProbabilityMeasure G) [Measure.IsMulLeftInvariant (mu : Measure G)] :
    mu = haarProbability G := by
  apply ProbabilityMeasure.toMeasure_injective
  exact @Measure.isHaarMeasure_eq_of_isProbabilityMeasure G _ _ _ _ _ _
    (mu : Measure G) (haarProbability G : Measure G)
    inferInstance inferInstance inferInstance
    (Measure.isHaarMeasure_of_isCompact_nonempty_interior
      (mu : Measure G) Set.univ isCompact_univ (by simp) (by simp) (by simp))

end CompactGroup

section OrthogonalGroup

/-- The Frobenius metric on the real orthogonal group. -/
noncomputable instance orthogonalGroupMetricSpace (n : ℕ) :
    MetricSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
  inferInstance

/-- The real orthogonal group is compact. -/
noncomputable instance orthogonalGroupCompactSpace (n : ℕ) :
    CompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) := by
  exact isCompact_iff_compactSpace.mp <|
    (isCompact_Icc.matrix).of_isClosed_subset isClosed_unitary fun A hA ↦ by
      simpa [Set.mem_matrix, mem_Icc, Real.norm_eq_abs, abs_le] using
        (fun i j ↦ entry_norm_bound_of_unitary hA i j)

/-- The real orthogonal group carries its Borel measurable structure. -/
instance orthogonalGroupMeasurableSpace (n : ℕ) :
    MeasurableSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
  borel _

instance orthogonalGroupBorelSpace (n : ℕ) :
    BorelSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
  ⟨rfl⟩

noncomputable instance orthogonalGroupSecondCountableTopology (n : ℕ) :
    SecondCountableTopology (Matrix.orthogonalGroup (Fin n) ℝ) := by
  exact @Topology.IsEmbedding.secondCountableTopology
    _ _ _ Subtype.val _
    (inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ)))
    Topology.IsEmbedding.subtypeVal

end OrthogonalGroup

section SpecialOrthogonalGroup

/-- The Frobenius metric on the real special orthogonal group. -/
noncomputable instance specialOrthogonalGroupMetricSpace (n : ℕ) :
    MetricSpace (Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  inferInstance

instance specialOrthogonalGroupContinuousStar (n : ℕ) :
    ContinuousStar (Matrix.specialOrthogonalGroup (Fin n) ℝ) where
  continuous_star := continuous_induced_rng.mpr continuous_subtype_val.star

instance specialOrthogonalGroupContinuousInv (n : ℕ) :
    ContinuousInv (Matrix.specialOrthogonalGroup (Fin n) ℝ) where
  continuous_inv := continuous_star

instance specialOrthogonalGroupIsTopologicalGroup (n : ℕ) :
    IsTopologicalGroup (Matrix.specialOrthogonalGroup (Fin n) ℝ) where

/-- The real special orthogonal group is compact. -/
noncomputable instance specialOrthogonalGroupCompactSpace (n : ℕ) :
    CompactSpace (Matrix.specialOrthogonalGroup (Fin n) ℝ) := by
  have hclosed : IsClosed (Matrix.specialOrthogonalGroup (Fin n) ℝ :
      Set (Matrix (Fin n) (Fin n) ℝ)) := by
    rw [show (Matrix.specialOrthogonalGroup (Fin n) ℝ :
            Set (Matrix (Fin n) (Fin n) ℝ)) =
          (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) ∩
            {A | A.det = 1} by
        ext A
        exact Matrix.mem_specialOrthogonalGroup_iff]
    exact isClosed_unitary.inter (isClosed_singleton.preimage continuous_id.matrix_det)
  exact isCompact_iff_compactSpace.mp <|
    (isCompact_Icc.matrix).of_isClosed_subset hclosed fun A hA ↦ by
      simpa [Set.mem_matrix, mem_Icc, Real.norm_eq_abs, abs_le] using
        (fun i j ↦ entry_norm_bound_of_unitary hA.1 i j)

/-- The real special orthogonal group carries its Borel measurable structure. -/
instance specialOrthogonalGroupMeasurableSpace (n : ℕ) :
    MeasurableSpace (Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  borel _

instance specialOrthogonalGroupBorelSpace (n : ℕ) :
    BorelSpace (Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  ⟨rfl⟩

noncomputable instance specialOrthogonalGroupSecondCountableTopology (n : ℕ) :
    SecondCountableTopology (Matrix.specialOrthogonalGroup (Fin n) ℝ) := by
  exact @Topology.IsEmbedding.secondCountableTopology
    _ _ _ Subtype.val _
    (inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ)))
    Topology.IsEmbedding.subtypeVal

end SpecialOrthogonalGroup

end RotationMixing
