import RotationMixing.SharpSweepLipschitz
import RotationMixing.TotalVariation
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff dimension of the sampler range

The discrete permutation choices split the sampler into finitely many branches.  On each
branch we lift every circle coordinate to a real coordinate; the resulting map out of
`m * d` real parameters is Lipschitz.  Countable stability of Hausdorff dimension then gives
the dimension bound for the exact sampler range.

The final results turn this bound into Haar-nullity, and hence maximal total variation, under
the explicit geometric hypothesis that Haar probability is absolutely continuous with respect
to Hausdorff measure in the manifold dimension of `O(d + 1)`.
-/

open MeasureTheory Set
open scoped ENNReal Matrix.Norms.Frobenius

namespace RotationMixing

noncomputable section

/-- Real lifts of all circle coordinates used in `m` sweeps of length `d`.  The product index
is chosen so that its Hausdorff dimension is directly available from mathlib. -/
abbrev RealProcessAngles (d m : ℕ) := Fin m × Fin d → ℝ

/-- The finite collection of permutation choices used by the sampler. -/
abbrev ProcessPermutations (d m : ℕ) := Fin m → Equiv.Perm (Fin (d + 1))

/-- Insert real angle lifts and a fixed permutation branch into the sampler parameter space. -/
def realProcessRandomness (d m : ℕ) (sigma : ProcessPermutations d m)
    (theta : RealProcessAngles d m) : ProcessRandomness d m :=
  fun t ↦ (fun i ↦ (theta (t, i) : Real.Angle), sigma t)

/-- The sampler output with all permutation choices fixed and its circle coordinates lifted to
real coordinates. -/
def processBranch (d m : ℕ)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) (sigma : ProcessPermutations d m)
    (theta : RealProcessAngles d m) : OrthogonalMatrix (d + 1) :=
  processOutput d m A x (realProcessRandomness d m sigma theta)

/-- A convenient bundled constant for the Lipschitz estimate on a real-angle branch. -/
noncomputable def processBranchLipschitzConstant (d m : ℕ) : NNReal :=
  ⟨Real.sqrt (d + 1) * ((m : ℝ) * Real.sqrt 2),
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))⟩

/-- Passing from real angles to their classes modulo `2π` does not increase distance. -/
theorem dist_coe_angle_le (x y : ℝ) :
    dist (x : Real.Angle) (y : Real.Angle) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  calc
    ‖(x : Real.Angle) - (y : Real.Angle)‖ = ‖((x - y : ℝ) : Real.Angle)‖ := by
      exact congrArg norm
        (QuotientAddGroup.mk_sub (AddSubgroup.zmultiples (2 * Real.pi)) x y).symm
    _ ≤ ‖x - y‖ := QuotientAddGroup.norm_mk_le_norm

/-- On a fixed permutation branch, the sampler is Lipschitz as a function of its real angle
coordinates. -/
theorem processBranch_lipschitz (d m : ℕ) (hd : 0 < d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) (sigma : ProcessPermutations d m) :
    LipschitzWith (processBranchLipschitzConstant d m)
      (processBranch d m A x sigma) := by
  apply LipschitzWith.of_dist_le_mul
  intro theta phi
  have hcoord : ∀ t i,
      dist ((realProcessRandomness d m sigma theta t).1 i)
          ((realProcessRandomness d m sigma phi t).1 i) ≤ dist theta phi := by
    intro t i
    calc
      dist ((theta (t, i) : ℝ) : Real.Angle) ((phi (t, i) : ℝ) : Real.Angle) ≤
          dist (theta (t, i)) (phi (t, i)) := dist_coe_angle_le _ _
      _ = ‖(theta - phi) (t, i)‖ := by simp [dist_eq_norm]
      _ ≤ ‖theta - phi‖ := norm_le_pi_norm _ (t, i)
      _ = dist theta phi := by rw [dist_eq_norm]
  have hnorm := normalizedDistance_processOutput_le_of_sup d m
    (adjacentSweepSupLipschitz_sharp d hd) A x
    (realProcessRandomness d m sigma theta)
    (realProcessRandomness d m sigma phi) hcoord (by simp [realProcessRandomness])
  have hnorm' : normalizedDistance (processBranch d m A x sigma theta)
      (processBranch d m A x sigma phi) ≤
        (m : ℝ) * (Real.sqrt 2 * dist theta phi) := by
    simpa [processBranch] using hnorm
  have hmetric : dist (processBranch d m A x sigma theta)
      (processBranch d m A x sigma phi) =
        Real.sqrt (d + 1) * normalizedDistance
          (processBranch d m A x sigma theta) (processBranch d m A x sigma phi) := by
    rw [normalizedDistance, frobeniusDistance, Subtype.dist_eq, dist_eq_norm]
    field_simp
    norm_num [Nat.cast_add]
  rw [hmetric]
  calc
    Real.sqrt (d + 1) * normalizedDistance
        (processBranch d m A x sigma theta) (processBranch d m A x sigma phi) ≤
      Real.sqrt (d + 1) * ((m : ℝ) * (Real.sqrt 2 * dist theta phi)) := by
        exact mul_le_mul_of_nonneg_left hnorm' (Real.sqrt_nonneg _)
    _ = (processBranchLipschitzConstant d m : ℝ) * dist theta phi := by
      change Real.sqrt (d + 1) * ((m : ℝ) * (Real.sqrt 2 * dist theta phi)) =
        (Real.sqrt (d + 1) * ((m : ℝ) * Real.sqrt 2)) * dist theta phi
      ring

/-- Every circle-parameter array has a coordinatewise real lift. -/
theorem realProcessRandomness_toReal (d m : ℕ) (omega : ProcessRandomness d m) :
    realProcessRandomness d m (fun t ↦ (omega t).2)
      (fun ti ↦ ((omega ti.1).1 ti.2).toReal) = omega := by
  funext t
  apply Prod.ext
  · funext i
    exact Real.Angle.coe_toReal _
  · rfl

/-- The exact sampler range is the finite union of its fixed-permutation real-angle branches. -/
theorem samplerRange_eq_iUnion_processBranch (d m : ℕ)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    samplerRange d m A x =
      ⋃ sigma : ProcessPermutations d m, Set.range (processBranch d m A x sigma) := by
  ext y
  constructor
  · rintro ⟨omega, rfl⟩
    apply Set.mem_iUnion.2
    refine ⟨(fun t ↦ (omega t).2), ?_⟩
    refine ⟨(fun ti ↦ ((omega ti.1).1 ti.2).toReal), ?_⟩
    simp only [processBranch, realProcessRandomness_toReal]
  · intro hy
    rcases Set.mem_iUnion.1 hy with ⟨sigma, theta, rfl⟩
    exact ⟨realProcessRandomness d m sigma theta, rfl⟩

/-- The real coordinate space for a branch has exactly `m * d` Hausdorff dimension. -/
theorem dimH_univ_realProcessAngles (d m : ℕ) :
    dimH (Set.univ : Set (RealProcessAngles d m)) = (m * d : ℕ) := by
  rw [Real.dimH_univ_pi]
  simp

/-- A nontrivial fixed-permutation branch has Hausdorff dimension at most its number of real
angle coordinates. -/
theorem dimH_range_processBranch_le (d m : ℕ) (hd : 0 < d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) (sigma : ProcessPermutations d m) :
    dimH (Set.range (processBranch d m A x sigma)) ≤ (m * d : ℕ) := by
  calc
    dimH (Set.range (processBranch d m A x sigma)) ≤
        dimH (Set.univ : Set (RealProcessAngles d m)) :=
      (processBranch_lipschitz d m hd A x sigma).dimH_range_le
    _ = (m * d : ℕ) := dimH_univ_realProcessAngles d m

/-- In sweep length zero the sampler range is a singleton, since there are neither angles nor
nontrivial permutations. -/
theorem samplerRange_subsingleton_zero (m : ℕ)
    (A : Fin (m + 1) → OrthogonalMatrix 1) (x : OrthogonalMatrix 1) :
    (samplerRange 0 m A x).Subsingleton := by
  rintro _ ⟨omega, rfl⟩ _ ⟨omega', rfl⟩
  congr 1
  funext t
  apply Prod.ext
  · funext i
    exact Fin.elim0 i
  · apply Equiv.ext
    intro i
    apply Fin.ext
    omega

/-- The exact range of `m` sweeps with `d` angles per sweep has Hausdorff dimension at most
`m * d`.  This includes the degenerate case `d = 0`. -/
theorem dimH_samplerRange_le (d m : ℕ)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    dimH (samplerRange d m A x) ≤ (m * d : ℕ) := by
  by_cases hd : d = 0
  · subst d
    rw [(samplerRange_subsingleton_zero m A x).dimH_zero]
    simp
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    rw [samplerRange_eq_iUnion_processBranch, dimH_iUnion]
    exact iSup_le fun sigma ↦ dimH_range_processBranch_le d m hdpos A x sigma

/-- The real manifold dimension `N(N - 1) / 2` of the orthogonal group of matrices of order
`N`. -/
def orthogonalGroupDimension (N : ℕ) : ℕ := N * (N - 1) / 2

@[simp]
theorem orthogonalGroupDimension_succ (d : ℕ) :
    orthogonalGroupDimension (d + 1) = (d + 1) * d / 2 := by
  simp [orthogonalGroupDimension]

/-- Hausdorff measure for the Frobenius metric on `O(n)`, with all metric/Borel instances supplied
explicitly.  This is definitionally the usual `μH[s]`; the explicit packaging avoids an elaborator
ambiguity between the inherited subtype topology and the topology bundled with the Frobenius
metric instance. -/
noncomputable def orthogonalHausdorffMeasure (n : ℕ) (s : ℝ) :
    Measure (OrthogonalMatrix n) :=
  @Measure.hausdorffMeasure (OrthogonalMatrix n) inferInstance
    (orthogonalGroupMeasurableSpace n) (orthogonalGroupBorelSpace n) s

/-- If Haar probability is absolutely continuous with respect to Hausdorff measure in the
ambient orthogonal-group dimension, then every sampler range below that dimension is Haar-null. -/
theorem haarProbability_samplerRange_eq_zero_of_ac_hausdorff (d m : ℕ)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hac : (haarProbability (OrthogonalMatrix (d + 1)) :
      Measure (OrthogonalMatrix (d + 1))) ≪
        orthogonalHausdorffMeasure (d + 1) (orthogonalGroupDimension (d + 1)))
    (hdim : m * d < orthogonalGroupDimension (d + 1)) :
    (haarProbability (OrthogonalMatrix (d + 1)) :
      Measure (OrthogonalMatrix (d + 1))) (samplerRange d m A x) = 0 := by
  apply @measure_zero_of_dimH_lt (OrthogonalMatrix (d + 1)) inferInstance
    (orthogonalGroupMeasurableSpace (d + 1)) (orthogonalGroupBorelSpace (d + 1))
    _ (orthogonalGroupDimension (d + 1) : NNReal) hac
  exact (dimH_samplerRange_le d m A x).trans_lt (by exact_mod_cast hdim)

/-- Under the same geometric absolute-continuity hypothesis, a sampler with fewer continuous
parameters than the dimension of `O(d + 1)` is singular from Haar probability and therefore has
total-variation distance one. -/
theorem processLaw_totalVariation_eq_one_of_dimension (d m : ℕ)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hac : (haarProbability (OrthogonalMatrix (d + 1)) :
      Measure (OrthogonalMatrix (d + 1))) ≪
        orthogonalHausdorffMeasure (d + 1) (orthogonalGroupDimension (d + 1)))
    (hdim : m * d < orthogonalGroupDimension (d + 1)) :
    totalVariationDistance (processLaw d m A x)
      (haarProbability (OrthogonalMatrix (d + 1))) = 1 :=
  processLaw_totalVariation_eq_one_of_haar_null d m A x
    (haarProbability_samplerRange_eq_zero_of_ac_hausdorff d m A x hac hdim)

end

end RotationMixing
