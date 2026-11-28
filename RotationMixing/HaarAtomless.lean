import RotationMixing.Haar
import RotationMixing.MatrixGeometry
import RotationMixing.PlaneRotation

/-!
# Atomlessness of Haar probability on nontrivial orthogonal groups

For matrix order at least two, the identity is not isolated: arbitrarily small nonzero
coordinate-plane rotations converge to it.  Mathlib's general theorem for Haar measures on
non-discrete locally compact groups then gives zero mass to every singleton.
-/

open MeasureTheory Set Filter Topology

namespace RotationMixing

noncomputable section

/-- The identity of `O(d+1)` is an accumulation point when there is at least one rotation
plane. -/
theorem orthogonalGroup_punctured_nhds_neBot (d : ℕ) (hd : 0 < d) :
    (𝓝[≠] (1 : OrthogonalMatrix (d + 1))).NeBot := by
  let i : Fin (d + 1) := ⟨0, by omega⟩
  let j : Fin (d + 1) := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have := congrArg Fin.val h
    simp [i, j] at this
  rw [← mem_closure_iff_nhdsWithin_neBot]
  apply mem_closure_iff_seq_limit.mpr
  let theta : ℕ → ℝ := fun k ↦ (Real.pi / 2) * (1 / ((k : ℝ) + 1))
  let f : ℕ → OrthogonalMatrix (d + 1) := fun k ↦
    angleOrthogonal i j hij (theta k : Real.Angle)
  refine ⟨f, ?_, ?_⟩
  · intro k
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro heq
    have hentry := congrArg (fun U : OrthogonalMatrix (d + 1) ↦ U.1 i j) heq
    have htheta0 : 0 < theta k := by
      dsimp [theta]
      positivity
    have hone : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      norm_num
    have hthetaHalf : theta k ≤ Real.pi / 2 := by
      dsimp [theta]
      nlinarith [Real.pi_pos]
    have hthetaPi : theta k < Real.pi :=
      hthetaHalf.trans_lt (half_lt_self Real.pi_pos)
    have hsin : 0 < Real.sin (theta k) :=
      Real.sin_pos_of_pos_of_lt_pi htheta0 hthetaPi
    have hz : Real.sin (theta k) = 0 := by
      simpa [f, angleOrthogonal, E_sq i j hij, angleCoordRot, E_apply, hij, hij.symm,
        Real.Angle.sin_coe] using hentry
    exact hsin.ne' hz
  · change Tendsto
      (fun k ↦ angleOrthogonal i j hij ((theta k : ℝ) : Real.Angle)) atTop (𝓝 1)
    rw [show (1 : OrthogonalMatrix (d + 1)) = angleOrthogonal i j hij 0 by
      apply Subtype.ext
      simp [angleOrthogonal]]
    apply (continuous_angleOrthogonal i j hij).continuousAt.tendsto.comp
    apply (AddCircle.continuous_mk' (2 * Real.pi)).continuousAt.tendsto.comp
    have hbase := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [theta] using (tendsto_const_nhds.mul hbase)

/-- Haar probability on `O(d+1)` has no atoms when `d > 0`. -/
theorem haarProbability_singleton_eq_zero (d : ℕ) (hd : 0 < d)
    (x : OrthogonalMatrix (d + 1)) :
    (haarProbability (OrthogonalMatrix (d + 1)) : Measure (OrthogonalMatrix (d + 1)))
        ({x} : Set (OrthogonalMatrix (d + 1))) = 0 := by
  let _ : (𝓝[≠] (1 : OrthogonalMatrix (d + 1))).NeBot :=
    orthogonalGroup_punctured_nhds_neBot d hd
  exact measure_singleton x

end

end RotationMixing
