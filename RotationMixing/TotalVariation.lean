import RotationMixing.Haar
import RotationMixing.MetricEntropy

/-!
# Total variation and the sampler's compact support

The manuscript uses the probability-theory convention
`‖μ - ν‖_TV = sup_A |μ(A)-ν(A)|`, whose maximum is one.  We define the same quantity in
`ℝ≥0∞` and prove the support/null-set criterion used by the singularity theorem.  We also prove
that the exact sampler range is compact and that the sampler law gives it full mass.
-/

open MeasureTheory Set
open scoped ENNReal

namespace RotationMixing

noncomputable section

universe u

/-- Measurable subsets, bundled for use as the index of a supremum. -/
abbrev MeasurableSubset (α : Type u) [MeasurableSpace α] :=
  {s : Set α // MeasurableSet s}

/-- The discrepancy of two probability measures on one measurable event. -/
def eventDiscrepancy {α : Type u} [MeasurableSpace α]
    (μ ν : ProbabilityMeasure α) (s : Set α) : ℝ≥0∞ :=
  max ((μ : Measure α) s - (ν : Measure α) s)
    ((ν : Measure α) s - (μ : Measure α) s)

/-- Total variation distance in the convention with range `[0,1]`. -/
def totalVariationDistance {α : Type u} [MeasurableSpace α]
    (μ ν : ProbabilityMeasure α) : ℝ≥0∞ :=
  ⨆ s : MeasurableSubset α, eventDiscrepancy μ ν s.1

theorem eventDiscrepancy_le_one {α : Type u} [MeasurableSpace α]
    (μ ν : ProbabilityMeasure α) (s : Set α) :
    eventDiscrepancy μ ν s ≤ 1 := by
  apply max_le
  · exact (tsub_le_self.trans <| (measure_mono (subset_univ s)).trans_eq measure_univ)
  · exact (tsub_le_self.trans <| (measure_mono (subset_univ s)).trans_eq measure_univ)

theorem totalVariationDistance_le_one {α : Type u} [MeasurableSpace α]
    (μ ν : ProbabilityMeasure α) :
    totalVariationDistance μ ν ≤ 1 := by
  apply iSup_le
  intro s
  exact eventDiscrepancy_le_one μ ν s.1

/-- Every measurable event gives a lower bound on total variation. -/
theorem eventDiscrepancy_le_totalVariationDistance {α : Type u} [MeasurableSpace α]
    (μ ν : ProbabilityMeasure α) {s : Set α} (hs : MeasurableSet s) :
    eventDiscrepancy μ ν s ≤ totalVariationDistance μ ν := by
  exact le_iSup (fun t : MeasurableSubset α ↦ eventDiscrepancy μ ν t.1) ⟨s, hs⟩

/-- Two probability laws have maximal total variation when one gives full mass to a
measurable set that is null for the other. -/
theorem totalVariationDistance_eq_one_of_full_null {α : Type u} [MeasurableSpace α]
    (μ ν : ProbabilityMeasure α) {s : Set α} (hs : MeasurableSet s)
    (hμ : (μ : Measure α) s = 1) (hν : (ν : Measure α) s = 0) :
    totalVariationDistance μ ν = 1 := by
  apply le_antisymm (totalVariationDistance_le_one μ ν)
  calc
    1 = eventDiscrepancy μ ν s := by simp [eventDiscrepancy, hμ, hν]
    _ ≤ totalVariationDistance μ ν :=
      eventDiscrepancy_le_totalVariationDistance μ ν hs

/-- The exact set of outputs obtained as all continuous and discrete sampler parameters vary. -/
def samplerRange (n m : ℕ)
    (A : Fin (m + 1) → OrthogonalMatrix (n + 1))
    (x : OrthogonalMatrix (n + 1)) : Set (OrthogonalMatrix (n + 1)) :=
  Set.range (processOutput n m A x)

/-- The sampler range is compact: its parameter space is a finite product of compact circles
and finite discrete permutation spaces. -/
theorem isCompact_samplerRange (n m : ℕ)
    (A : Fin (m + 1) → OrthogonalMatrix (n + 1))
    (x : OrthogonalMatrix (n + 1)) :
    IsCompact (samplerRange n m A x) := by
  rw [samplerRange, ← image_univ]
  exact isCompact_univ.image (continuous_processOutput n m A x)

theorem measurableSet_samplerRange (n m : ℕ)
    (A : Fin (m + 1) → OrthogonalMatrix (n + 1))
    (x : OrthogonalMatrix (n + 1)) :
    MeasurableSet (samplerRange n m A x) :=
  (isCompact_samplerRange n m A x).isClosed.measurableSet

/-- The pushforward sampler law assigns probability one to its exact compact range. -/
theorem processLaw_samplerRange_eq_one (n m : ℕ)
    (A : Fin (m + 1) → OrthogonalMatrix (n + 1))
    (x : OrthogonalMatrix (n + 1)) :
    (processLaw n m A x : Measure (OrthogonalMatrix (n + 1)))
      (samplerRange n m A x) = 1 := by
  rw [processLaw]
  rw [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_apply (measurable_processOutput n m A x)
    (measurableSet_samplerRange n m A x)]
  have hpre : processOutput n m A x ⁻¹' samplerRange n m A x = Set.univ := by
    apply Set.eq_univ_of_forall
    intro omega
    exact ⟨omega, rfl⟩
  rw [hpre]
  exact measure_univ

/-- The total-variation conclusion of the manuscript's singularity theorem, reduced exactly
to the geometric null-image statement. -/
theorem processLaw_totalVariation_eq_one_of_haar_null (n m : ℕ)
    (A : Fin (m + 1) → OrthogonalMatrix (n + 1))
    (x : OrthogonalMatrix (n + 1))
    (hnull : (haarProbability (OrthogonalMatrix (n + 1)) :
      Measure (OrthogonalMatrix (n + 1))) (samplerRange n m A x) = 0) :
    totalVariationDistance (processLaw n m A x)
      (haarProbability (OrthogonalMatrix (n + 1))) = 1 :=
  totalVariationDistance_eq_one_of_full_null _ _
    (measurableSet_samplerRange n m A x)
    (processLaw_samplerRange_eq_one n m A x) hnull

end

end RotationMixing
