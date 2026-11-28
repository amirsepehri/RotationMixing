import RotationMixing.ConcreteProcessComponents
import RotationMixing.ComponentMetricComparison
import RotationMixing.LocalSweepContraction

/-!
# Certificate-free assembly of the Wasserstein upper bound

This module assembles the concrete determinant-component process, its exact
sampler-law realization, Haar stationarity, the intrinsic contraction, and
the sharp intrinsic diameter.  The first lemmas expose the assembly from the
last two analytic facts; the manuscript-facing theorems at the end discharge
those facts using their concrete proofs.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace RotationMixing

noncomputable section

/-- Iterate the concrete corrected component kernel and insert a uniform
intrinsic diameter bound at time zero. -/
theorem processComponentPair_wasserstein_le_of
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hcontract : (correctedComponentParityCouplingKernel d hd).Contracts
      (contractionRateNNReal (d + 1)))
    (hdiameter : ∀ U V : OrthogonalDetComponent (d + 1) 1,
      edist U V ≤ ENNReal.ofReal (intrinsicDiameterBound (d + 1))) :
    (processComponentPair d m hd A x).wasserstein ≤
      (contractionRateNNReal (d + 1) : ℝ≥0∞) ^ m *
        ENNReal.ofReal (intrinsicDiameterBound (d + 1)) := by
  calc
    (processComponentPair d m hd A x).wasserstein ≤
        (contractionRateNNReal (d + 1) : ℝ≥0∞) ^ m *
          (initialComponentPair d hd
            (processInitialMatrix d m A x)).wasserstein := by
      unfold processComponentPair
      exact componentWasserstein_iterateSweepPairsRelabel_le
        (fun _ ↦ correctedComponentParityCouplingKernel d hd)
        (processComponentFactor d m hd A)
        (processComponentFactorParity d m A)
        (initialComponentPair d hd (processInitialMatrix d m A x))
        (contractionRateNNReal (d + 1)) (fun _ ↦ hcontract) m
    _ ≤ (contractionRateNNReal (d + 1) : ℝ≥0∞) ^ m *
        ENNReal.ofReal (intrinsicDiameterBound (d + 1)) :=
      mul_le_mul_of_nonneg_left
        (initialComponentPair_wasserstein_le d hd
          (processInitialMatrix d m A x)
          (ENNReal.ofReal (intrinsicDiameterBound (d + 1))) hdiameter)
        bot_le

/-- The concrete component estimate, exact endpoint identities, and decoded
metric comparison imply the normalized sampler bound. -/
theorem sampler_normalized_rate_bound_of_component_facts
    (d m : ℕ) (hd : 1 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hcontract : (correctedComponentParityCouplingKernel d hd).Contracts
      (contractionRateNNReal (d + 1)))
    (hdiameter : ∀ U V : OrthogonalDetComponent (d + 1) 1,
      edist U V ≤ ENNReal.ofReal (intrinsicDiameterBound (d + 1))) :
    normalizedWasserstein 2 (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal
        (diameterConstant (d + 1) * contractionRate (d + 1) ^ m) := by
  rw [← processComponentPair_realizedLeft_eq_processLaw d m hd A x,
    ← processComponentPair_realizedRight_eq_haar d m hd hm A x]
  calc
    normalizedWasserstein 2 (d + 1)
        ((processComponentPair d m hd A x).realizedLeft
          (componentParityDecodeRealization d hd)
          (measurable_componentParityDecodeRealization d hd))
        ((processComponentPair d m hd A x).realizedRight
          (componentParityDecodeRealization d hd)
          (measurable_componentParityDecodeRealization d hd)) ≤
      ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
        (processComponentPair d m hd A x).wasserstein :=
      normalizedWasserstein_componentRealization_le d hd _
    _ ≤ ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
        ((contractionRateNNReal (d + 1) : ℝ≥0∞) ^ m *
          ENNReal.ofReal (intrinsicDiameterBound (d + 1))) :=
      mul_le_mul_of_nonneg_left
        (processComponentPair_wasserstein_le_of d m hd A x
          hcontract hdiameter) bot_le
    _ = ENNReal.ofReal
        (diameterConstant (d + 1) * contractionRate (d + 1) ^ m) := by
      rw [ENNReal.coe_nnreal_eq, coe_contractionRateNNReal]
      rw [← ENNReal.ofReal_pow (contractionRate_nonneg (d + 1)) m]
      rw [show ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
          (ENNReal.ofReal (contractionRate (d + 1) ^ m) *
            ENNReal.ofReal (intrinsicDiameterBound (d + 1))) =
          (ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
            ENNReal.ofReal (intrinsicDiameterBound (d + 1))) *
              ENNReal.ofReal (contractionRate (d + 1) ^ m) by ac_rfl]
      rw [← ENNReal.ofReal_mul (normalizedComparisonFactor_nonneg (d + 1))]
      rw [comparison_mul_intrinsicDiameterBound]
      rw [ENNReal.ofReal_mul (diameterConstant_nonneg (d + 1))]

/-- The local-to-global contraction theorem discharges the sweep-kernel
input, leaving only the sharp component diameter to obtain the manuscript's
normalized rate bound. -/
theorem sampler_normalized_rate_bound_of_component_diameter
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hdiameter : ∀ U V : OrthogonalDetComponent (d + 1) 1,
      edist U V ≤ ENNReal.ofReal (intrinsicDiameterBound (d + 1))) :
    normalizedWasserstein 2 (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal
        (diameterConstant (d + 1) * contractionRate (d + 1) ^ m) := by
  exact sampler_normalized_rate_bound_of_component_facts d m (by omega) hm A x
    (correctedComponentParityCouplingKernel_contracts d hd) hdiameter

/-- **Sharp normalized Wasserstein rate bound (Theorem 2.1).**  All analytic
inputs are discharged: the only assumptions are the manuscript's dimension
and positive-depth hypotheses. -/
theorem sampler_normalized_rate_bound_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal
        (diameterConstant (d + 1) * contractionRate (d + 1) ^ m) := by
  exact sampler_normalized_rate_bound_of_component_diameter d m hd hm A x
    (orthogonalDetComponent_edist_le_intrinsicDiameterBound (d + 1))

/-- Exponential form `π exp (-m/n)` of the normalized bound. -/
theorem sampler_normalized_exponential_bound_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal
        (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
  exact (sampler_normalized_rate_bound_unconditional d m hd hm A x).trans
    (ENNReal.ofReal_le_ofReal
      (diameter_mul_contraction_pow_le (n := d + 1) (m := m) (by omega)))

/-- Combine the sharp-rate estimate with the universal independent-Haar
`sqrt 2` cap. -/
theorem sampler_normalized_upper_min_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (diameterConstant (d + 1) * contractionRate (d + 1) ^ m)) := by
  apply le_min
  · exact normalizedWasserstein_two_orthogonalHaar_le_sqrt_two
      (by omega) (processLaw d m A x)
  · exact sampler_normalized_rate_bound_unconditional d m hd hm A x

/-- Exponential majorant inside the minimum. -/
theorem sampler_normalized_upper_min_exp_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
  apply le_min
  · exact normalizedWasserstein_two_orthogonalHaar_le_sqrt_two
      (by omega) (processLaw d m A x)
  · exact sampler_normalized_exponential_bound_unconditional d m hd hm A x

/-- Unnormalized Frobenius version of the sharp-rate estimate. -/
theorem sampler_frobenius_rate_bound_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    frobeniusWasserstein 2 (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * ((d + 1) / 2 : ℕ)) *
          contractionRate (d + 1) ^ m) := by
  rw [frobeniusWasserstein_eq_sqrt_mul_normalized (by omega)]
  calc
    ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        normalizedWasserstein 2 (d + 1) (processLaw d m A x)
          (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        ENNReal.ofReal
          (diameterConstant (d + 1) * contractionRate (d + 1) ^ m) :=
      mul_le_mul_of_nonneg_left
        (sampler_normalized_rate_bound_unconditional d m hd hm A x) bot_le
    _ = ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * ((d + 1) / 2 : ℕ)) *
          contractionRate (d + 1) ^ m) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      rw [← mul_assoc,
        sqrt_mul_diameterConstant (by omega : 1 ≤ d + 1)]

/-- Unnormalized Frobenius exponential estimate. -/
theorem sampler_frobenius_exponential_bound_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    frobeniusWasserstein 2 (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (d + 1 : ℕ) *
          Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
  rw [frobeniusWasserstein_eq_sqrt_mul_normalized (by omega)]
  calc
    ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        normalizedWasserstein 2 (d + 1) (processLaw d m A x)
          (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        ENNReal.ofReal
          (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (sampler_normalized_exponential_bound_unconditional d m hd hm A x)
        bot_le
    _ = ENNReal.ofReal
        (Real.pi * Real.sqrt (d + 1 : ℕ) *
          Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      ring

/-- The four finite inequalities in the manuscript's Wasserstein upper
theorem, with no certificate or hidden hypothesis. -/
theorem manuscript_wasserstein_upper_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (normalizedWasserstein 2 (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (diameterConstant (d + 1) * contractionRate (d + 1) ^ m))) ∧
    (min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (diameterConstant (d + 1) * contractionRate (d + 1) ^ m)) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))))) ∧
    (frobeniusWasserstein 2 (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * ((d + 1) / 2 : ℕ)) *
          contractionRate (d + 1) ^ m)) ∧
    (frobeniusWasserstein 2 (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (d + 1 : ℕ) *
          Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
  refine ⟨sampler_normalized_upper_min_unconditional d m hd hm A x, ?_,
    sampler_frobenius_rate_bound_unconditional d m hd hm A x,
    sampler_frobenius_exponential_bound_unconditional d m hd hm A x⟩
  exact min_le_min le_rfl <| ENNReal.ofReal_le_ofReal <|
    diameter_mul_contraction_pow_le (n := d + 1) (m := m) (by omega)

end

end RotationMixing
