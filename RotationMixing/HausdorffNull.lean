import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Turning local power bounds into Hausdorff absolute continuity

This file records the measure-theoretic bridge used by the singular-support argument.  If a
measure has no atoms and every sufficiently small closed ball has mass at most `C r ^ D`, then
it is absolutely continuous with respect to every Hausdorff measure of dimension at most `D`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace RotationMixing

/-- A uniform local `D`-power upper bound, together with atomlessness, implies absolute
continuity with respect to `d`-dimensional Hausdorff measure for every `d ≤ D`.

The proof uses the defining comparison theorem for Hausdorff measure.  Singletons are separated
out because a set of zero extended diameter cannot be fed to a hypothesis requiring a positive
radius. -/
theorem absolutelyContinuous_hausdorffMeasure_of_local_closedEBall_rpow
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) {D d : ℝ} (hdD : d ≤ D)
    (C ε : ℝ≥0∞) (hC0 : C ≠ 0) (hCtop : C ≠ ∞)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hatom : ∀ x, μ ({x} : Set X) = 0)
    (hball : ∀ (x : X) (r : ℝ≥0∞), 0 < r → r ≤ ε →
      μ (Metric.closedEBall x r) ≤ C * r ^ D) :
    μ ≪ μH[d] := by
  have hscaled : C⁻¹ • μ ≤ (μH[d] : Measure X) := by
    apply Measure.le_hausdorffMeasure d (C⁻¹ • μ) ε hε0
    intro s hs
    by_cases hempty : s = ∅
    · simp [hempty]
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hempty
    by_cases hdiam : Metric.ediam s = 0
    · have hsub : s ⊆ {x} := by
        intro y hy
        have hxy : edist x y ≤ Metric.ediam s := Metric.edist_le_ediam_of_mem hx hy
        rw [hdiam] at hxy
        have hxy0 : edist x y = 0 := bot_unique hxy
        exact Set.mem_singleton_iff.mpr (edist_eq_zero.mp hxy0).symm
      have hμs : μ s = 0 := measure_mono_null hsub (hatom x)
      simp [hμs]
    · have hdiampos : 0 < Metric.ediam s := bot_lt_iff_ne_bot.2 hdiam
      have hsub : s ⊆ Metric.closedEBall x (Metric.ediam s) := by
        intro y hy
        exact Metric.mem_closedEBall.2 (Metric.edist_le_ediam_of_mem hy hx)
      have hμ : μ s ≤ C * Metric.ediam s ^ D :=
        (measure_mono hsub).trans (hball x (Metric.ediam s) hdiampos hs)
      rw [Measure.smul_apply]
      calc
        C⁻¹ * μ s ≤ C⁻¹ * (C * Metric.ediam s ^ D) := by gcongr
        _ = Metric.ediam s ^ D := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hC0 hCtop, one_mul]
        _ ≤ Metric.ediam s ^ d :=
          ENNReal.rpow_le_rpow_of_exponent_ge (hs.trans hε1) hdD
  intro s hs
  have hz : (C⁻¹ • μ) s = 0 := le_zero_iff.mp ((hscaled s).trans_eq hs)
  rw [Measure.smul_apply] at hz
  have hCi0 : C⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hCtop
  exact (mul_eq_zero.mp hz).resolve_left hCi0

end RotationMixing
