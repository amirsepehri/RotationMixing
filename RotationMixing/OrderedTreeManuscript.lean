import RotationMixing.OrderedTreeLocal
import RotationMixing.OrderedTreeUpper
import RotationMixing.OrderedTreeResults

/-!
# Unconditional ordered-tree manuscript theorems

This module discharges the analytic contraction hypothesis in the structural
ordered-tree upper bounds.  Together with `OrderedTreeResults`, it gives the
four main theorems for a deterministic tree that may change at every sweep.
-/

open Matrix MeasureTheory
open scoped ENNReal NNReal

namespace RotationMixing

noncomputable section

theorem orderedTree_normalized_rate_bound_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1) (orderedTreeProcessLaw d m T A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal
        (diameterConstant (d + 1) * contractionRate (d + 1) ^ m) := by
  apply orderedTree_normalized_rate_bound_of_contraction d m hd hm T A x
  intro S
  exact correctedOrderedTreeComponentParityCouplingKernel_contracts_tree
    d hd S

theorem orderedTree_normalized_exponential_bound_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1) (orderedTreeProcessLaw d m T A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal
        (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
  apply orderedTree_normalized_exponential_bound_of_contraction d m hd hm T A x
  intro S
  exact correctedOrderedTreeComponentParityCouplingKernel_contracts_tree
    d hd S

theorem orderedTree_normalized_upper_min_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1) (orderedTreeProcessLaw d m T A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (diameterConstant (d + 1) * contractionRate (d + 1) ^ m)) := by
  apply orderedTree_normalized_upper_min_of_contraction d m hd hm T A x
  intro S
  exact correctedOrderedTreeComponentParityCouplingKernel_contracts_tree
    d hd S

theorem orderedTree_normalized_upper_min_exp_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1) (orderedTreeProcessLaw d m T A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
  apply orderedTree_normalized_upper_min_exp_of_contraction d m hd hm T A x
  intro S
  exact correctedOrderedTreeComponentParityCouplingKernel_contracts_tree
    d hd S

theorem orderedTree_frobenius_rate_bound_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    frobeniusWasserstein 2 (d + 1) (orderedTreeProcessLaw d m T A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * ((d + 1) / 2 : ℕ)) *
          contractionRate (d + 1) ^ m) := by
  apply orderedTree_frobenius_rate_bound_of_contraction d m hd hm T A x
  intro S
  exact correctedOrderedTreeComponentParityCouplingKernel_contracts_tree
    d hd S

theorem orderedTree_frobenius_exponential_bound_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    frobeniusWasserstein 2 (d + 1) (orderedTreeProcessLaw d m T A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (d + 1 : ℕ) *
          Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
  apply orderedTree_frobenius_exponential_bound_of_contraction d m hd hm T A x
  intro S
  exact correctedOrderedTreeComponentParityCouplingKernel_contracts_tree
    d hd S

/-- The four ordered-tree upper inequalities from the manuscript, packaged
with the sharp local contraction theorem fully discharged. -/
theorem orderedTree_manuscript_wasserstein_upper_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (normalizedWasserstein 2 (d + 1)
        (orderedTreeProcessLaw d m T A x)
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
    (frobeniusWasserstein 2 (d + 1)
        (orderedTreeProcessLaw d m T A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * ((d + 1) / 2 : ℕ)) *
          contractionRate (d + 1) ^ m)) ∧
    (frobeniusWasserstein 2 (d + 1)
        (orderedTreeProcessLaw d m T A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (d + 1 : ℕ) *
          Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
  refine ⟨orderedTree_normalized_upper_min_unconditional
      d m hd hm T A x, ?_,
    orderedTree_frobenius_rate_bound_unconditional d m hd hm T A x,
    orderedTree_frobenius_exponential_bound_unconditional
      d m hd hm T A x⟩
  exact min_le_min le_rfl <| ENNReal.ofReal_le_ofReal <|
    diameter_mul_contraction_pow_le (n := d + 1) (m := m) (by omega)

end

end RotationMixing
