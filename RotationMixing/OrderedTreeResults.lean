import RotationMixing.OrderedTreeSweep
import RotationMixing.ExplicitLower
import RotationMixing.StrongLower
import RotationMixing.HaarHausdorff
import RotationMixing.RealExponentWasserstein

/-!
# Quantitative results for ordered rooted-tree sweeps

This file transfers the lower-bound and singularity arguments of the manuscript
to a deterministic, possibly time-varying schedule of ordered rooted trees.  The
proofs use the exact tree-process support and its sharp entropy bound from
`OrderedTreeSweep`; no identification with the adjacent-path sampler is used.
-/

open Filter MeasureTheory Set Asymptotics
open scoped ENNReal Topology Matrix.Norms.Frobenius

namespace RotationMixing

noncomputable section

/-! ## Explicit finite-dimensional lower bound -/

/-- The explicit finite-dimensional Wasserstein lower bound is unchanged for
an arbitrary deterministic ordered-tree schedule. -/
theorem orderedTree_explicitLowerBound_succ
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    {p : ℕ} (hp : 0 < p) :
    ENNReal.ofReal (1 / 4 : ℝ) *
        ENNReal.ofReal (1 - separationError (d + 1) m) ^ ((p : ℝ)⁻¹) ≤
      normalizedWasserstein p (d + 1) (orderedTreeProcessLaw d m T A x)
        (haarProbability (OrthogonalMatrix (d + 1))) := by
  obtain ⟨Z, hZcard, _hZS, hnet⟩ :=
    exists_orderedTreeProcessSupport_cover_one_div_four_sharp
      (by omega : 0 < d) hm T A x
  have hcard : Z.card ≤ supportCoverCard (d + 1) m := by
    simpa [supportCoverCard] using hZcard
  have hRlt : (1 / 2 : ℝ) < Real.sqrt 2 := by
    have hsqrt : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt0 : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have hball : ∀ z ∈ Z,
      (haarProbability (OrthogonalMatrix (d + 1)) :
        Measure (OrthogonalMatrix (d + 1)))
          (normalizedBallEvent z (1 / 2 : ℝ)) ≤
        ENNReal.ofReal (haarBallConstant (d + 1)) := by
    intro z _hz
    rw [← haarSmallBallBound_oneHalf_threeFourths (d + 1)]
    exact haarProbability_normalizedBallEvent_le_haarSmallBallBound
      (by omega : 0 < d + 1) (by norm_num) hRlt (by norm_num) (by norm_num)
      (orthogonalHaar_hasOneStepHaarColumnCapBound
        (a := (3 / 4 : ℝ)) (by norm_num) (by norm_num)) z
  have hsep := normalizedFiniteNetSeparation (n := d + 1) (by omega)
    (source := orderedTreeProcessLaw d m T A x)
    (target := haarProbability (OrthogonalMatrix (d + 1))) Z
    (measurableSet_orderedTreeProcessSupport d m T A x)
    (orderedTreeProcessLaw_support_eq_one d m T A x)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    hnet hball hp
  have hcardENN : (Z.card : ℝ≥0∞) ≤
      (supportCoverCard (d + 1) m : ℝ≥0∞) := by
    exact_mod_cast hcard
  have hprod : (Z.card : ℝ≥0∞) * ENNReal.ofReal (haarBallConstant (d + 1)) ≤
      (supportCoverCard (d + 1) m : ℝ≥0∞) *
        ENNReal.ofReal (haarBallConstant (d + 1)) :=
    mul_le_mul_of_nonneg_right hcardENN (by positivity)
  have hmin : min 1 ((Z.card : ℝ≥0∞) * ENNReal.ofReal (haarBallConstant (d + 1))) ≤
      min 1 ((supportCoverCard (d + 1) m : ℝ≥0∞) *
        ENNReal.ofReal (haarBallConstant (d + 1))) :=
    min_le_min_left 1 hprod
  have hq : ENNReal.ofReal (1 - separationError (d + 1) m) ≤
      1 - min 1 ((Z.card : ℝ≥0∞) * ENNReal.ofReal (haarBallConstant (d + 1))) := by
    calc
      ENNReal.ofReal (1 - separationError (d + 1) m) =
          1 - ENNReal.ofReal (separationError (d + 1) m) := by
        rw [ENNReal.ofReal_sub 1 (separationError_mem_unitInterval (d + 1) m).1]
        norm_num
      _ = 1 - min 1 ((supportCoverCard (d + 1) m : ℝ≥0∞) *
          ENNReal.ofReal (haarBallConstant (d + 1))) := by
        rw [ofReal_separationError]
      _ ≤ 1 - min 1 ((Z.card : ℝ≥0∞) *
          ENNReal.ofReal (haarBallConstant (d + 1))) :=
        tsub_le_tsub_left hmin 1
  have hroot := ENNReal.rpow_le_rpow hq
    (show 0 ≤ ((p : ℝ)⁻¹) by positivity)
  calc
    ENNReal.ofReal (1 / 4 : ℝ) *
        ENNReal.ofReal (1 - separationError (d + 1) m) ^ ((p : ℝ)⁻¹) ≤
        ENNReal.ofReal (1 / 4 : ℝ) *
          (1 - min 1 ((Z.card : ℝ≥0∞) *
            ENNReal.ofReal (haarBallConstant (d + 1)))) ^ ((p : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    _ ≤ normalizedWasserstein p (d + 1) (orderedTreeProcessLaw d m T A x)
          (haarProbability (OrthogonalMatrix (d + 1))) := by
      rw [← normalized_quarter_scale_cancel (d + 1) (by omega)]
      exact hsep

/-- The exact real-exponent form of the ordered-tree lower bound, matching
the manuscript's quantifier `p ≥ 1`. -/
theorem orderedTree_explicitLowerBound_realExponent_succ
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    {p : ℝ} (hp : 1 ≤ p) :
    ENNReal.ofReal (1 / 4 : ℝ) *
        ENNReal.ofReal (1 - separationError (d + 1) m) ^ p⁻¹ ≤
      normalizedWassersteinReal p (d + 1)
        (orderedTreeProcessLaw d m T A x)
        (haarProbability (OrthogonalMatrix (d + 1))) := by
  obtain ⟨Z, hZcard, _hZS, hnet⟩ :=
    exists_orderedTreeProcessSupport_cover_one_div_four_sharp
      (by omega : 0 < d) hm T A x
  have hcard : Z.card ≤ supportCoverCard (d + 1) m := by
    simpa [supportCoverCard] using hZcard
  have hRlt : (1 / 2 : ℝ) < Real.sqrt 2 := by
    have hsqrt : Real.sqrt (2 : ℝ) ^ 2 = 2 :=
      Real.sq_sqrt (by norm_num)
    have hsqrt0 : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have hball : ∀ z ∈ Z,
      (haarProbability (OrthogonalMatrix (d + 1)) :
        Measure (OrthogonalMatrix (d + 1)))
          (normalizedBallEvent z (1 / 2 : ℝ)) ≤
        ENNReal.ofReal (haarBallConstant (d + 1)) := by
    intro z _hz
    rw [← haarSmallBallBound_oneHalf_threeFourths (d + 1)]
    exact haarProbability_normalizedBallEvent_le_haarSmallBallBound
      (by omega : 0 < d + 1) (by norm_num) hRlt (by norm_num) (by norm_num)
      (orthogonalHaar_hasOneStepHaarColumnCapBound
        (a := (3 / 4 : ℝ)) (by norm_num) (by norm_num)) z
  have hsep := normalizedFiniteNetSeparationReal (n := d + 1) (by omega)
    (source := orderedTreeProcessLaw d m T A x)
    (target := haarProbability (OrthogonalMatrix (d + 1))) Z
    (measurableSet_orderedTreeProcessSupport d m T A x)
    (orderedTreeProcessLaw_support_eq_one d m T A x)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    hnet hball (lt_of_lt_of_le zero_lt_one hp)
  have hcardENN : (Z.card : ℝ≥0∞) ≤
      (supportCoverCard (d + 1) m : ℝ≥0∞) := by
    exact_mod_cast hcard
  have hprod :
      (Z.card : ℝ≥0∞) * ENNReal.ofReal (haarBallConstant (d + 1)) ≤
        (supportCoverCard (d + 1) m : ℝ≥0∞) *
          ENNReal.ofReal (haarBallConstant (d + 1)) :=
    mul_le_mul_of_nonneg_right hcardENN (by positivity)
  have hmin :
      min 1 ((Z.card : ℝ≥0∞) *
          ENNReal.ofReal (haarBallConstant (d + 1))) ≤
        min 1 ((supportCoverCard (d + 1) m : ℝ≥0∞) *
          ENNReal.ofReal (haarBallConstant (d + 1))) :=
    min_le_min_left 1 hprod
  have hq : ENNReal.ofReal (1 - separationError (d + 1) m) ≤
      1 - min 1 ((Z.card : ℝ≥0∞) *
        ENNReal.ofReal (haarBallConstant (d + 1))) := by
    calc
      ENNReal.ofReal (1 - separationError (d + 1) m) =
          1 - ENNReal.ofReal (separationError (d + 1) m) := by
        rw [ENNReal.ofReal_sub 1
          (separationError_mem_unitInterval (d + 1) m).1]
        norm_num
      _ = 1 - min 1 ((supportCoverCard (d + 1) m : ℝ≥0∞) *
          ENNReal.ofReal (haarBallConstant (d + 1))) := by
        rw [ofReal_separationError]
      _ ≤ 1 - min 1 ((Z.card : ℝ≥0∞) *
          ENNReal.ofReal (haarBallConstant (d + 1))) :=
        tsub_le_tsub_left hmin 1
  have hroot := ENNReal.rpow_le_rpow hq
    (inv_nonneg.2 (lt_of_lt_of_le zero_lt_one hp).le)
  calc
    ENNReal.ofReal (1 / 4 : ℝ) *
        ENNReal.ofReal (1 - separationError (d + 1) m) ^ p⁻¹ ≤
      ENNReal.ofReal (1 / 4 : ℝ) *
        (1 - min 1 ((Z.card : ℝ≥0∞) *
          ENNReal.ofReal (haarBallConstant (d + 1)))) ^ p⁻¹ :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    _ ≤ normalizedWassersteinReal p (d + 1)
        (orderedTreeProcessLaw d m T A x)
        (haarProbability (OrthogonalMatrix (d + 1))) := by
      norm_num at hsep ⊢
      exact hsep

/-! ## Hausdorff dimension and total variation -/

/-- Real-lifted angle parameters on a fixed permutation branch of a tree schedule. -/
def orderedTreeProcessBranch (d m : ℕ)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) (sigma : ProcessPermutations d m)
    (theta : RealProcessAngles d m) : OrthogonalMatrix (d + 1) :=
  orderedTreeProcessOutput d m T A x
    (realProcessRandomness d m sigma theta)

/-- Every fixed-permutation branch of a tree schedule is Lipschitz in its
`m*d` real angle coordinates. -/
theorem orderedTreeProcessBranch_lipschitz
    (d m : ℕ) (hd : 0 < d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) (sigma : ProcessPermutations d m) :
    LipschitzWith (processBranchLipschitzConstant d m)
      (orderedTreeProcessBranch d m T A x sigma) := by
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
  have hnorm := normalizedDistance_orderedTreeProcessOutput_le_of_sup d m T
    (fun t ↦ orderedTreeSweepSupLipschitz_sharp d (T t) hd) A x
    (realProcessRandomness d m sigma theta)
    (realProcessRandomness d m sigma phi) hcoord (by simp [realProcessRandomness])
  have hmetric : dist (orderedTreeProcessBranch d m T A x sigma theta)
      (orderedTreeProcessBranch d m T A x sigma phi) =
        Real.sqrt (d + 1) * normalizedDistance
          (orderedTreeProcessBranch d m T A x sigma theta)
          (orderedTreeProcessBranch d m T A x sigma phi) := by
    rw [normalizedDistance, frobeniusDistance, Subtype.dist_eq, dist_eq_norm]
    field_simp
    norm_num [Nat.cast_add]
  rw [hmetric]
  calc
    Real.sqrt (d + 1) * normalizedDistance
        (orderedTreeProcessBranch d m T A x sigma theta)
        (orderedTreeProcessBranch d m T A x sigma phi) ≤
      Real.sqrt (d + 1) * ((m : ℝ) * (Real.sqrt 2 * dist theta phi)) := by
        exact mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)
    _ = (processBranchLipschitzConstant d m : ℝ) * dist theta phi := by
      change Real.sqrt (d + 1) * ((m : ℝ) * (Real.sqrt 2 * dist theta phi)) =
        (Real.sqrt (d + 1) * ((m : ℝ) * Real.sqrt 2)) * dist theta phi
      ring

theorem orderedTreeProcessSupport_eq_iUnion_branches
    (d m : ℕ) (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    orderedTreeProcessSupport d m T A x =
      ⋃ sigma : ProcessPermutations d m,
        Set.range (orderedTreeProcessBranch d m T A x sigma) := by
  ext y
  constructor
  · rintro ⟨omega, rfl⟩
    apply Set.mem_iUnion.2
    refine ⟨(fun t ↦ (omega t).2), ?_⟩
    refine ⟨(fun ti ↦ ((omega ti.1).1 ti.2).toReal), ?_⟩
    simp only [orderedTreeProcessBranch, realProcessRandomness_toReal]
  · intro hy
    rcases Set.mem_iUnion.1 hy with ⟨sigma, theta, rfl⟩
    exact ⟨realProcessRandomness d m sigma theta, rfl⟩

theorem dimH_range_orderedTreeProcessBranch_le
    (d m : ℕ) (hd : 0 < d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) (sigma : ProcessPermutations d m) :
    dimH (Set.range (orderedTreeProcessBranch d m T A x sigma)) ≤
      (m * d : ℕ) := by
  calc
    dimH (Set.range (orderedTreeProcessBranch d m T A x sigma)) ≤
        dimH (Set.univ : Set (RealProcessAngles d m)) :=
      (orderedTreeProcessBranch_lipschitz d m hd T A x sigma).dimH_range_le
    _ = (m * d : ℕ) := dimH_univ_realProcessAngles d m

theorem dimH_orderedTreeProcessSupport_le
    (d m : ℕ) (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    dimH (orderedTreeProcessSupport d m T A x) ≤ (m * d : ℕ) := by
  by_cases hd : d = 0
  · subst d
    have hsub : (orderedTreeProcessSupport 0 m T A x).Subsingleton := by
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
    rw [hsub.dimH_zero]
    simp
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    rw [orderedTreeProcessSupport_eq_iUnion_branches, dimH_iUnion]
    exact iSup_le fun sigma ↦
      dimH_range_orderedTreeProcessBranch_le d m hdpos T A x sigma

theorem haarProbability_orderedTreeProcessSupport_eq_zero
    (d m : ℕ) (hd : 0 < d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hdim : m * d < orthogonalGroupDimension (d + 1)) :
    (haarProbability (OrthogonalMatrix (d + 1)) :
      Measure (OrthogonalMatrix (d + 1)))
        (orderedTreeProcessSupport d m T A x) = 0 := by
  apply @measure_zero_of_dimH_lt (OrthogonalMatrix (d + 1)) inferInstance
    (orthogonalGroupMeasurableSpace (d + 1)) (orthogonalGroupBorelSpace (d + 1))
    _ (orthogonalGroupDimension (d + 1) : NNReal)
    (haarProbability_absolutelyContinuous_orthogonalHausdorffMeasure d hd
      (fun a ha0 ha1 ↦ orthogonalHaar_hasOneStepHaarColumnCapBound ha0 ha1))
  exact (dimH_orderedTreeProcessSupport_le d m T A x).trans_lt
    (by exact_mod_cast hdim)

/-- Ordered-tree processes are singular from Haar below half the matrix
order, including at zero sweeps. -/
theorem orderedTreeProcessLaw_totalVariation_eq_one
    (d m : ℕ) (hd : 0 < d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hm : 2 * m < d + 1) :
    totalVariationDistance (orderedTreeProcessLaw d m T A x)
      (haarProbability (OrthogonalMatrix (d + 1))) = 1 := by
  apply totalVariationDistance_eq_one_of_full_null _ _
    (measurableSet_orderedTreeProcessSupport d m T A x)
    (orderedTreeProcessLaw_support_eq_one d m T A x)
  apply haarProbability_orderedTreeProcessSupport_eq_zero d m hd T A x
  rw [orthogonalGroupDimension_succ]
  have heven : 2 ∣ (d + 1) * d := by
    simpa [mul_comm] using (even_iff_two_dvd.mp (Nat.even_mul_succ_self d))
  have hcastdim : (↑((d + 1) * d / 2) : ℝ) = (d + 1 : ℝ) * d / 2 := by
    rw [Nat.cast_div heven (by norm_num : (2 : ℝ) ≠ 0), Nat.cast_mul]
    norm_num [Nat.cast_add]
  have hmR : (2 : ℝ) * m < d + 1 := by exact_mod_cast hm
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hreal : (↑(m * d) : ℝ) < (↑((d + 1) * d / 2) : ℝ) := by
    rw [hcastdim, Nat.cast_mul]
    nlinarith
  exact_mod_cast hreal

/-! ## Strong sublinear-depth lower bound -/

/-- The common strong-lower-bound witness is eventually below normalized
`W₁` for every dimension-indexed ordered-tree schedule. -/
theorem orderedTree_strongLowerWitness_le_wasserstein_one_eventually
    {m : ℕ → ℕ} (hmpos : ∀ d, 0 < m d)
    (T : (d : ℕ) → Fin (m d) → OrderedRootedTree d)
    (A : (d : ℕ) → Fin (m d + 1) → OrthogonalMatrix (d + 1))
    (x : (d : ℕ) → OrthogonalMatrix (d + 1))
    {r : ℝ} (hr0 : 0 < r) (hr : r < Real.sqrt 2) :
    ∀ᶠ d : ℕ in atTop,
      strongLowerWitness m r d ≤
        normalizedWasserstein 1 (d + 1)
          (orderedTreeProcessLaw d (m d) (T d) (A d) (x d))
          (haarProbability (OrthogonalMatrix (d + 1))) := by
  have hdpos : ∀ᶠ d : ℕ in atTop, 0 < d :=
    eventually_atTop.2 ⟨1, fun d hd ↦ by omega⟩
  filter_upwards [hdpos] with d hd
  let delta := strongLowerDelta r
  let R := strongLowerRadius r
  let a := strongLowerCap r
  obtain ⟨Z, hZcard, _hZS, hnet⟩ :=
    exists_orderedTreeProcessSupport_cover_sharp hd (hmpos d)
      (strongLowerDelta_pos hr) (T d) (A d) (x d)
  have hR0 : 0 < R := strongLowerRadius_pos hr0
  have hRlt : R < Real.sqrt 2 := strongLowerRadius_lt_sqrt_two hr
  have ha0 : 0 < a := strongLowerCap_pos hr0 hr
  have haR : a < 1 - R ^ 2 / 2 := strongLowerCap_lt_traceThreshold hr0 hr
  have ha1 : a < 1 := strongLowerCap_lt_one hr0 hr
  let B := haarSmallBallBound (d + 1) R a
  have hball : ∀ z ∈ Z,
      (haarProbability (OrthogonalMatrix (d + 1)) :
        Measure (OrthogonalMatrix (d + 1))) (normalizedBallEvent z R) ≤ B := by
    intro z _hz
    exact haarProbability_normalizedBallEvent_le_haarSmallBallBound (by omega)
      hR0 hRlt ha0 haR
      (orthogonalHaar_hasOneStepHaarColumnCapBound ha0 ha1) z
  have hsep := normalizedFiniteNetSeparation (n := d + 1) (by omega)
    (source := orderedTreeProcessLaw d (m d) (T d) (A d) (x d))
    (target := haarProbability (OrthogonalMatrix (d + 1))) Z
    (measurableSet_orderedTreeProcessSupport d (m d) (T d) (A d) (x d))
    (orderedTreeProcessLaw_support_eq_one d (m d) (T d) (A d) (x d))
    (strongLowerDelta_pos hr).le
    (show delta < R by
      dsimp [delta, R]
      rw [strongLowerRadius, add_comm]
      linarith)
    hnet hball (p := 1) (by norm_num)
  have hsep' : ENNReal.ofReal r *
      (1 - min 1 ((Z.card : ℝ≥0∞) * B)) ≤
        normalizedWasserstein 1 (d + 1)
          (orderedTreeProcessLaw d (m d) (T d) (A d) (x d))
          (haarProbability (OrthogonalMatrix (d + 1))) := by
    rw [show R - strongLowerDelta r = r by
      dsimp [R]
      exact strongLowerRadius_sub_delta r] at hsep
    rw [normalized_scale_cancel (by omega) hr0.le] at hsep
    simpa using hsep
  have hcard : Z.card ≤ strongLowerCoverCard d (m d) delta := by
    simpa [strongLowerCoverCard, delta] using hZcard
  have hprod : (Z.card : ℝ≥0∞) * B ≤ strongLowerError m r d := by
    dsimp [strongLowerError, B, R, a, delta]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) bot_le
  have hmin : min 1 ((Z.card : ℝ≥0∞) * B) ≤
      min 1 (strongLowerError m r d) := min_le_min_left 1 hprod
  exact (mul_le_mul_of_nonneg_left (tsub_le_tsub_left hmin 1) bot_le).trans hsep'

/-- Under `m d = o((d+1)/log(d+1))`, every time-varying ordered-tree
process stays asymptotically at the maximal normalized `W₁` scale. -/
theorem orderedTree_strongLower_wasserstein_one_tendsto
    {m : ℕ → ℕ} (hdepth : SublinearLogDepth m) (hmpos : ∀ d, 0 < m d)
    (T : (d : ℕ) → Fin (m d) → OrderedRootedTree d)
    (A : (d : ℕ) → Fin (m d + 1) → OrthogonalMatrix (d + 1))
    (x : (d : ℕ) → OrthogonalMatrix (d + 1)) :
    Tendsto (fun d : ℕ ↦
      normalizedWasserstein 1 (d + 1)
        (orderedTreeProcessLaw d (m d) (T d) (A d) (x d))
        (haarProbability (OrthogonalMatrix (d + 1)))) atTop
      (nhds (ENNReal.ofReal (Real.sqrt 2))) := by
  rw [tendsto_order]
  constructor
  · intro q hq
    have hqtop : q ≠ ∞ := ne_top_of_lt hq
    have htargetTop : ENNReal.ofReal (Real.sqrt 2) ≠ ∞ := ENNReal.ofReal_ne_top
    have hqreal : q.toReal < Real.sqrt 2 := by
      rw [← ENNReal.toReal_ofReal (Real.sqrt_nonneg 2)]
      exact (ENNReal.toReal_lt_toReal hqtop htargetTop).2 hq
    let r : ℝ := (q.toReal + Real.sqrt 2) / 2
    have hr0 : 0 < r := by
      dsimp [r]
      have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
      nlinarith [ENNReal.toReal_nonneg (a := q)]
    have hr : r < Real.sqrt 2 := by
      dsimp [r]
      linarith
    have hqr : q < ENNReal.ofReal r := by
      rw [ENNReal.lt_ofReal_iff_toReal_lt hqtop]
      dsimp [r]
      linarith
    have hwitness := tendsto_strongLowerWitness hdepth hr0 hr
    have hqlower := hwitness.eventually_const_lt hqr
    have hsep := orderedTree_strongLowerWitness_le_wasserstein_one_eventually
      hmpos T A x hr0 hr
    filter_upwards [hqlower, hsep] with d hd hle
    exact hd.trans_le hle
  · intro q hq
    filter_upwards [] with d
    exact ((normalizedWasserstein_one_le_two _ _).trans
      (normalizedWasserstein_two_orthogonalHaar_le_sqrt_two (by omega)
        (orderedTreeProcessLaw d (m d) (T d) (A d) (x d)))).trans_lt hq

/-- The corresponding strong normalized `W₂` obstruction. -/
theorem orderedTree_strongLower_wasserstein_two_tendsto
    {m : ℕ → ℕ} (hdepth : SublinearLogDepth m) (hmpos : ∀ d, 0 < m d)
    (T : (d : ℕ) → Fin (m d) → OrderedRootedTree d)
    (A : (d : ℕ) → Fin (m d + 1) → OrthogonalMatrix (d + 1))
    (x : (d : ℕ) → OrthogonalMatrix (d + 1)) :
    Tendsto (fun d : ℕ ↦
      normalizedWasserstein 2 (d + 1)
        (orderedTreeProcessLaw d (m d) (T d) (A d) (x d))
        (haarProbability (OrthogonalMatrix (d + 1)))) atTop
      (nhds (ENNReal.ofReal (Real.sqrt 2))) := by
  rw [tendsto_order]
  constructor
  · intro q hq
    have hW1 := orderedTree_strongLower_wasserstein_one_tendsto
      hdepth hmpos T A x
    have hqW1 := hW1.eventually_const_lt hq
    filter_upwards [hqW1] with d hd
    exact hd.trans_le (normalizedWasserstein_one_le_two _ _)
  · intro q hq
    filter_upwards [] with d
    exact (normalizedWasserstein_two_orthogonalHaar_le_sqrt_two (by omega)
      (orderedTreeProcessLaw d (m d) (T d) (A d) (x d))).trans_lt hq

/-- TeX Proposition `prop:tree`, lower-bound half: both normalized
Wasserstein obstructions hold for arbitrary ordered-tree schedules. -/
theorem orderedTree_sublinearDepth_obstruction
    {m : ℕ → ℕ} (hdepth : SublinearLogDepth m) (hmpos : ∀ d, 0 < m d)
    (T : (d : ℕ) → Fin (m d) → OrderedRootedTree d)
    (A : (d : ℕ) → Fin (m d + 1) → OrthogonalMatrix (d + 1))
    (x : (d : ℕ) → OrthogonalMatrix (d + 1)) :
    Tendsto (fun d : ℕ ↦
      normalizedWasserstein 1 (d + 1)
        (orderedTreeProcessLaw d (m d) (T d) (A d) (x d))
        (haarProbability (OrthogonalMatrix (d + 1)))) atTop
        (nhds (ENNReal.ofReal (Real.sqrt 2))) ∧
      Tendsto (fun d : ℕ ↦
        normalizedWasserstein 2 (d + 1)
          (orderedTreeProcessLaw d (m d) (T d) (A d) (x d))
          (haarProbability (OrthogonalMatrix (d + 1)))) atTop
        (nhds (ENNReal.ofReal (Real.sqrt 2))) :=
  ⟨orderedTree_strongLower_wasserstein_one_tendsto hdepth hmpos T A x,
    orderedTree_strongLower_wasserstein_two_tendsto hdepth hmpos T A x⟩

end

end RotationMixing
