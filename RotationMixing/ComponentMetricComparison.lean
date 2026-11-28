import RotationMixing.ComponentInitialization

/-!
# Metric comparison for determinant-component decoding

The component construction uses the intrinsic skew-exponential metric, while
the ambient sampler is measured with the Frobenius metric.  Right
multiplication by the parity reflection does not change the Frobenius chord,
so the usual chord-versus-intrinsic estimate applies uniformly in the
external determinant label.
-/

open MeasureTheory
open scoped ENNReal NNReal Matrix.Norms.Frobenius

namespace RotationMixing

noncomputable section

/-- Decoding either determinant label is `sqrt 2`-Lipschitz from the
intrinsic component metric to the ambient Frobenius metric. -/
theorem edist_componentParityDecodeRealization_le
    (d : ℕ) (hd : 1 ≤ d) (sigma : Bool)
    (U V : OrthogonalDetComponent (d + 1) 1) :
    edist (componentParityDecodeRealization d hd sigma U)
        (componentParityDecodeRealization d hd sigma V) ≤
      (sqrtTwoNNReal : ℝ≥0∞) * edist U V := by
  rw [edist_dist, edist_orthogonalDetComponent]
  change ENNReal.ofReal
      (frobeniusDistance
        (U.1 * componentParityReflection d hd sigma)
        (V.1 * componentParityReflection d hd sigma)) ≤
    (sqrtTwoNNReal : ℝ≥0∞) *
      (componentIntrinsicNNDist U V : ℝ≥0∞)
  rw [frobeniusDistance_mul_right]
  rw [ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq, coe_sqrtTwoNNReal]
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  exact frobeniusDistance_le_sqrtTwo_mul_skewIntrinsicNNDist_of_chain
    (Classical.choice (component_expChain U V))

/-- Family form of the decoding Lipschitz estimate, ready for
`MatchedComponentPair.wasserstein_realized_le`. -/
theorem componentParityDecodeRealization_lipschitz
    (d : ℕ) (hd : 1 ≤ d) :
    ∀ sigma (U V : OrthogonalDetComponent (d + 1) 1),
      edist (componentParityDecodeRealization d hd sigma U)
          (componentParityDecodeRealization d hd sigma V) ≤
        (sqrtTwoNNReal : ℝ≥0∞) * edist U V :=
  fun sigma U V ↦ edist_componentParityDecodeRealization_le d hd sigma U V

/-- After label-aware decoding and Frobenius normalization, component
Wasserstein distance is multiplied by the manuscript's factor
`sqrt (2 / n)`. -/
theorem normalizedWasserstein_componentRealization_le
    (d : ℕ) (hd : 1 ≤ d)
    (L : MatchedComponentPair (OrthogonalDetComponent (d + 1) 1)) :
    normalizedWasserstein 2 (d + 1)
        (L.realizedLeft (componentParityDecodeRealization d hd)
          (measurable_componentParityDecodeRealization d hd))
        (L.realizedRight (componentParityDecodeRealization d hd)
          (measurable_componentParityDecodeRealization d hd)) ≤
      ENNReal.ofReal (normalizedComparisonFactor (d + 1)) * L.wasserstein := by
  unfold normalizedWasserstein frobeniusWasserstein
  have hrealized :=
    @MatchedComponentPair.wasserstein_realized_le
      (OrthogonalDetComponent (d + 1) 1)
      (OrthogonalMatrix (d + 1))
      (orthogonalDetComponentIntrinsicMetricSpace (d + 1) 1).toPseudoMetricSpace.toPseudoEMetricSpace
      (inferInstance : MeasurableSpace (OrthogonalDetComponent (d + 1) 1))
      (orthogonalGroupMetricSpace (d + 1)).toPseudoMetricSpace.toPseudoEMetricSpace
      (orthogonalGroupMeasurableSpace (d + 1))
      (inferInstance : BorelSpace (OrthogonalDetComponent (d + 1) 1))
      (inferInstance : SecondCountableTopology
        (OrthogonalDetComponent (d + 1) 1))
      (orthogonalGroupBorelSpace (d + 1))
      (orthogonalGroupSecondCountableTopology (d + 1))
      L (componentParityDecodeRealization d hd)
      (measurable_componentParityDecodeRealization d hd)
      sqrtTwoNNReal
      (componentParityDecodeRealization_lipschitz d hd)
  calc
    wasserstein 2
          (L.realizedLeft (componentParityDecodeRealization d hd)
            (measurable_componentParityDecodeRealization d hd))
          (L.realizedRight (componentParityDecodeRealization d hd)
            (measurable_componentParityDecodeRealization d hd)) /
        ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) ≤
      ((sqrtTwoNNReal : ℝ≥0∞) * L.wasserstein) /
        ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) :=
      ENNReal.div_le_div_right hrealized _
    _ = ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
        L.wasserstein := by
      have hnreal : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
      have hsqrtn : 0 < Real.sqrt ((d + 1 : ℕ) : ℝ) :=
        Real.sqrt_pos.2 hnreal
      rw [ENNReal.coe_nnreal_eq, coe_sqrtTwoNNReal]
      calc
        ENNReal.ofReal (Real.sqrt 2) * L.wasserstein /
            ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) =
          (ENNReal.ofReal (Real.sqrt 2) /
              ENNReal.ofReal (Real.sqrt (d + 1 : ℕ))) * L.wasserstein := by
            simp only [div_eq_mul_inv]
            ac_rfl
        _ = ENNReal.ofReal
              (Real.sqrt 2 / Real.sqrt (d + 1 : ℕ)) * L.wasserstein := by
          rw [ENNReal.ofReal_div_of_pos hsqrtn]
        _ = ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
            L.wasserstein := by
          congr 2
          rw [normalizedComparisonFactor, ← Real.sqrt_div (by positivity)]

end

end RotationMixing
