import RotationMixing.StrongLower
import RotationMixing.AbsoluteLower
import RotationMixing.MainUpperUnconditional

/-!
# Sweep mixing times

This file formalizes the two mixing-time conventions used in the manuscript.  As elsewhere in
the sampler API, `d` denotes the number of adjacent rotations and the matrix order is `d + 1`.
A single infinite deterministic insertion schedule is restricted to the prefix required at each
proposed sweep count.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.Frobenius

namespace RotationMixing

noncomputable section

/-! ## Infinite insertion schedules and first hitting times -/

/-- Restrict an infinite deterministic insertion schedule to the first `m + 1` factors. -/
def insertionPrefix {n : ℕ} (A : ℕ → OrthogonalMatrix n) (m : ℕ) :
    Fin (m + 1) → OrthogonalMatrix n :=
  fun t ↦ A t

/-- The worst-start normalized `W₂` accuracy assertion after exactly `m` sweeps. -/
def NormalizedSweepAccurate (d : ℕ) (A : ℕ → OrthogonalMatrix (d + 1))
    (eps : ℝ≥0∞) (m : ℕ) : Prop :=
  ∀ x : OrthogonalMatrix (d + 1),
    normalizedWasserstein 2 (d + 1) (processLaw d m (insertionPrefix A m) x)
      (haarProbability (OrthogonalMatrix (d + 1))) ≤ eps

/-- The worst-start unnormalized Frobenius `W₂` accuracy assertion after `m` sweeps. -/
def FrobeniusSweepAccurate (d : ℕ) (A : ℕ → OrthogonalMatrix (d + 1))
    (eps : ℝ≥0∞) (m : ℕ) : Prop :=
  ∀ x : OrthogonalMatrix (d + 1),
    frobeniusWasserstein 2 (d + 1) (processLaw d m (insertionPrefix A m) x)
      (haarProbability (OrthogonalMatrix (d + 1))) ≤ eps

/-- The first natural number satisfying a predicate, with value zero only when the predicate is
never satisfied.  The latter branch is irrelevant once an upper bound supplies a hitting time. -/
noncomputable def firstNatSatisfying (P : ℕ → Prop) : ℕ :=
  by
    classical
    exact if h : ∃ m, P m then Nat.find h else 0

theorem firstNatSatisfying_spec {P : ℕ → Prop} (h : ∃ m, P m) :
    P (firstNatSatisfying P) := by
  classical
  rw [firstNatSatisfying, dif_pos h]
  exact Nat.find_spec h

theorem firstNatSatisfying_le {P : ℕ → Prop} (h : ∃ m, P m)
    {m : ℕ} (hm : P m) :
    firstNatSatisfying P ≤ m := by
  classical
  rw [firstNatSatisfying, dif_pos h]
  exact Nat.find_min' h hm

theorem lt_firstNatSatisfying {P : ℕ → Prop} (h : ∃ m, P m)
    {k : ℕ} (hk : ∀ m ≤ k, ¬ P m) :
    k < firstNatSatisfying P := by
  classical
  rw [firstNatSatisfying, dif_pos h]
  by_contra hnot
  exact hk (Nat.find h) (Nat.le_of_not_gt hnot) (Nat.find_spec h)

theorem firstNatSatisfying_congr {P Q : ℕ → Prop}
    (hPQ : ∀ m, P m ↔ Q m) :
    firstNatSatisfying P = firstNatSatisfying Q := by
  classical
  by_cases hP : ∃ m, P m
  · have hQ : ∃ m, Q m := by
      obtain ⟨m, hm⟩ := hP
      exact ⟨m, (hPQ m).1 hm⟩
    apply le_antisymm
    · exact firstNatSatisfying_le hP ((hPQ _).2 (firstNatSatisfying_spec hQ))
    · exact firstNatSatisfying_le hQ ((hPQ _).1 (firstNatSatisfying_spec hP))
  · have hQ : ¬ ∃ m, Q m := by
      intro h
      obtain ⟨m, hm⟩ := h
      exact hP ⟨m, (hPQ m).2 hm⟩
    simp [firstNatSatisfying, hP, hQ]

/-- The manuscript's normalized sweep mixing time `t_{d+1}^A(eps)`. -/
noncomputable def normalizedSweepMixingTime (d : ℕ)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) : ℕ :=
  firstNatSatisfying (NormalizedSweepAccurate d A eps)

/-- The manuscript's absolute-accuracy sweep mixing time `t_{d+1,F}^A(eps)`. -/
noncomputable def frobeniusSweepMixingTime (d : ℕ)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) : ℕ :=
  firstNatSatisfying (FrobeniusSweepAccurate d A eps)

theorem normalizedSweepMixingTime_spec {d : ℕ}
    {A : ℕ → OrthogonalMatrix (d + 1)} {eps : ℝ≥0∞}
    (h : ∃ m, NormalizedSweepAccurate d A eps m) :
    NormalizedSweepAccurate d A eps (normalizedSweepMixingTime d A eps) :=
  firstNatSatisfying_spec h

theorem normalizedSweepMixingTime_le {d : ℕ}
    {A : ℕ → OrthogonalMatrix (d + 1)} {eps : ℝ≥0∞} {m : ℕ}
    (hm : NormalizedSweepAccurate d A eps m) :
    normalizedSweepMixingTime d A eps ≤ m := by
  exact firstNatSatisfying_le ⟨m, hm⟩ hm

theorem frobeniusSweepMixingTime_le {d : ℕ}
    {A : ℕ → OrthogonalMatrix (d + 1)} {eps : ℝ≥0∞} {m : ℕ}
    (hm : FrobeniusSweepAccurate d A eps m) :
    frobeniusSweepMixingTime d A eps ≤ m := by
  exact firstNatSatisfying_le ⟨m, hm⟩ hm

/-! ## Exact change of metric -/

theorem frobeniusSweepAccurate_iff_normalized {d m : ℕ}
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) :
    FrobeniusSweepAccurate d A eps m ↔
      NormalizedSweepAccurate d A
        (eps / ENNReal.ofReal (Real.sqrt (d + 1 : ℕ))) m := by
  let s : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (d + 1 : ℕ))
  have hs0 : s ≠ 0 := by
    dsimp [s]
    positivity
  have hst : s ≠ ∞ := by simp [s]
  constructor
  · intro h x
    apply (ENNReal.le_div_iff_mul_le (Or.inl hs0) (Or.inl hst)).2
    rw [mul_comm]
    rw [← frobeniusWasserstein_eq_sqrt_mul_normalized (n := d + 1) (by omega)]
    exact h x
  · intro h x
    rw [frobeniusWasserstein_eq_sqrt_mul_normalized (n := d + 1) (by omega)]
    rw [mul_comm]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hs0) (Or.inl hst)).1 (h x)

/-- Equation `(mixingtimescaling)`, first direction, stated directly in extended nonnegative
accuracy units. -/
theorem frobeniusSweepMixingTime_eq_normalized_div (d : ℕ)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) :
    frobeniusSweepMixingTime d A eps =
      normalizedSweepMixingTime d A
        (eps / ENNReal.ofReal (Real.sqrt (d + 1 : ℕ))) := by
  apply firstNatSatisfying_congr
  exact fun m ↦ frobeniusSweepAccurate_iff_normalized A eps

/-- Equation `(mixingtimescaling)`, converse direction. -/
theorem normalizedSweepMixingTime_eq_frobenius_mul (d : ℕ)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) :
    normalizedSweepMixingTime d A eps =
      frobeniusSweepMixingTime d A
        (ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) * eps) := by
  rw [frobeniusSweepMixingTime_eq_normalized_div]
  have hs0 : ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) ≠ 0 := by positivity
  have hst : ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) ≠ ∞ := by simp
  rw [show ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) * eps =
    eps * ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) by ac_rfl]
  rw [ENNReal.mul_div_cancel_right hs0 hst]

/-- Real-accuracy form of the first equality in `(mixingtimescaling)`. -/
theorem frobeniusSweepMixingTime_ofReal_eq_normalized_ofReal_div
    (d : ℕ) (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ) :
    frobeniusSweepMixingTime d A (ENNReal.ofReal eps) =
      normalizedSweepMixingTime d A
        (ENNReal.ofReal (eps / Real.sqrt ((d + 1 : ℕ) : ℝ))) := by
  rw [frobeniusSweepMixingTime_eq_normalized_div,
    ENNReal.ofReal_div_of_pos (by positivity : 0 < Real.sqrt ((d + 1 : ℕ) : ℝ))]

/-- Real-accuracy form of the converse equality in `(mixingtimescaling)`. -/
theorem normalizedSweepMixingTime_ofReal_eq_frobenius_ofReal_mul
    (d : ℕ) (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ) :
    normalizedSweepMixingTime d A (ENNReal.ofReal eps) =
      frobeniusSweepMixingTime d A
        (ENNReal.ofReal (eps * Real.sqrt ((d + 1 : ℕ) : ℝ))) := by
  rw [normalizedSweepMixingTime_eq_frobenius_mul]
  congr 1
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  ring

/-! ## The deterministic starting law -/

theorem coupling_diracProba_fst_ae {alpha beta : Type*} [MeasurableSpace alpha]
    [MeasurableSingletonClass alpha] [MeasurableSpace beta]
    (a : alpha) (nu : ProbabilityMeasure beta)
    (pi : Coupling (MeasureTheory.diracProba a) nu) :
    ∀ᵐ z ∂(pi.joint : Measure (alpha × beta)), z.1 = a := by
  apply (MeasureTheory.ae_map_iff measurable_fst.aemeasurable
    (measurableSet_singleton a)).1
  rw [pi.map_fst_toMeasure]
  change ∀ᵐ y ∂Measure.dirac a, y = a
  simp

theorem measurable_const_edist_sq_orthogonal {n : ℕ} (V : OrthogonalMatrix n) :
    Measurable (fun U : OrthogonalMatrix n ↦ edist V U ^ 2) := by
  let f : OrthogonalMatrix n → OrthogonalMatrix n × OrthogonalMatrix n :=
    fun U ↦ (V, U)
  have hf : Measurable f := measurable_const.prodMk measurable_id
  have h := (measurable_edist_sq_orthogonal n).comp hf
  exact h

/-- Every coupling from a point mass to Haar has the Haar second moment `2n`. -/
theorem coupling_diracProba_haar_pCost_two {n : ℕ} (V : OrthogonalMatrix n)
    (pi : Coupling (MeasureTheory.diracProba V)
      (haarProbability (OrthogonalMatrix n))) :
    pi.pCost 2 = ENNReal.ofReal (2 * (n : ℝ)) := by
  have hfst := coupling_diracProba_fst_ae V (haarProbability (OrthogonalMatrix n)) pi
  rw [Coupling.pCost]
  calc
    (∫⁻ z : OrthogonalMatrix n × OrthogonalMatrix n,
        edist z.1 z.2 ^ 2 ∂(pi.joint : Measure _)) =
        ∫⁻ z : OrthogonalMatrix n × OrthogonalMatrix n,
          edist V z.2 ^ 2 ∂(pi.joint : Measure _) := by
      apply lintegral_congr_ae
      filter_upwards [hfst] with z hz
      rw [hz]
    _ = ∫⁻ U, edist V U ^ 2
          ∂(haarProbability (OrthogonalMatrix n) : Measure _) := by
      rw [← pi.map_snd_toMeasure]
      have hcost' : AEMeasurable (fun U : OrthogonalMatrix n ↦ edist V U ^ 2)
          (Measure.map Prod.snd (pi.joint : Measure
            (OrthogonalMatrix n × OrthogonalMatrix n))) :=
        (measurable_const_edist_sq_orthogonal V).aemeasurable
      have hsnd : AEMeasurable
          (Prod.snd : OrthogonalMatrix n × OrthogonalMatrix n → OrthogonalMatrix n)
          (pi.joint : Measure _) := measurable_snd.aemeasurable
      exact (MeasureTheory.lintegral_map' hcost' hsnd).symm
    _ = ENNReal.ofReal (2 * (n : ℝ)) := lintegral_edist_sq_orthogonalHaar V

/-- Exact quadratic Wasserstein distance from a deterministic orthogonal matrix to Haar. -/
theorem wasserstein_diracProba_haar_two {n : ℕ} (V : OrthogonalMatrix n) :
    wasserstein 2 (MeasureTheory.diracProba V) (haarProbability (OrthogonalMatrix n)) =
      (ENNReal.ofReal (2 * (n : ℝ))) ^ ((2 : ℝ)⁻¹) := by
  rw [wasserstein, optimalCost, sInf_range]
  simp_rw [coupling_diracProba_haar_pCost_two V]
  simp

@[simp] theorem processLaw_zero_eq_diracProba (d : ℕ)
    (A : Fin 1 → OrthogonalMatrix (d + 1)) (x : OrthogonalMatrix (d + 1)) :
    processLaw d 0 A x = MeasureTheory.diracProba (A 0 * x) := by
  exact processLaw_eq_samplerProcessLawRec d 0 A x

/-- At time zero the normalized `W₂` distance is exactly `sqrt 2`. -/
theorem processLaw_zero_normalizedWasserstein_two {d : ℕ}
    (A : Fin 1 → OrthogonalMatrix (d + 1)) (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1) (processLaw d 0 A x)
      (haarProbability (OrthogonalMatrix (d + 1))) = ENNReal.ofReal (Real.sqrt 2) := by
  rw [processLaw_zero_eq_diracProba, normalizedWasserstein,
    frobeniusWasserstein, wasserstein_diracProba_haar_two]
  exact independent_normalized_cost_eq_sqrt_two (by omega)

/-- The corresponding exact unnormalized distance at time zero. -/
theorem processLaw_zero_frobeniusWasserstein_two {d : ℕ}
    (A : Fin 1 → OrthogonalMatrix (d + 1)) (x : OrthogonalMatrix (d + 1)) :
    frobeniusWasserstein 2 (d + 1) (processLaw d 0 A x)
      (haarProbability (OrthogonalMatrix (d + 1))) =
      ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) * ENNReal.ofReal (Real.sqrt 2) := by
  rw [frobeniusWasserstein_eq_sqrt_mul_normalized (by omega),
    processLaw_zero_normalizedWasserstein_two]

/-! ## A cover valid also at time zero -/

/-- The sharp support cover, extended to the deterministic zero-sweep output. -/
theorem exists_processSupport_cover_sharp_all
    (d m : ℕ) (hd : 0 < d) {delta : ℝ} (hdelta : 0 < delta)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ∃ Z : Finset (OrthogonalMatrix (d + 1)),
      Z.card ≤ strongLowerCoverCard d m delta ∧
      (∀ z ∈ Z, z ∈ processSupport d m A x) ∧
      ∀ y ∈ processSupport d m A x,
        ∃ z ∈ Z, normalizedDistance y z ≤ delta := by
  by_cases hm : 0 < m
  · obtain ⟨Z, hcard, hZS, hnet⟩ :=
      exists_processSupport_cover_sharp hd hm hdelta A x
    exact ⟨Z, by simpa [strongLowerCoverCard] using hcard, hZS, hnet⟩
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst m
    let z : OrthogonalMatrix (d + 1) := A 0 * x
    refine ⟨{z}, ?_, ?_, ?_⟩
    · simp [strongLowerCoverCard]
    · intro y hy
      simp only [Finset.mem_singleton] at hy
      subst y
      exact ⟨default, by simp [z, processOutput_zero]⟩
    · intro y hy
      obtain ⟨omega, rfl⟩ := hy
      refine ⟨z, by simp, ?_⟩
      rw [processOutput_zero]
      simp [z, hdelta.le]

/-- Pointwise fixed-radius separation, including the deterministic output at `m = 0`. -/
theorem strongLowerWitness_le_wasserstein_one_pointwise
    (d m : ℕ) (hd : 0 < d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    {r : ℝ} (hr0 : 0 < r) (hr : r < Real.sqrt 2) :
    ENNReal.ofReal r *
        (1 - min 1
          ((strongLowerCoverCard d m (strongLowerDelta r) : ℝ≥0∞) *
            haarSmallBallBound (d + 1) (strongLowerRadius r) (strongLowerCap r))) ≤
      normalizedWasserstein 1 (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) := by
  let delta := strongLowerDelta r
  let R := strongLowerRadius r
  let a := strongLowerCap r
  obtain ⟨Z, hZcard, _hZS, hnet⟩ :=
    exists_processSupport_cover_sharp_all d m hd (strongLowerDelta_pos hr) A x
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
    (source := processLaw d m A x)
    (target := haarProbability (OrthogonalMatrix (d + 1))) Z
    (measurableSet_samplerRange d m A x)
    (processLaw_samplerRange_eq_one d m A x)
    (strongLowerDelta_pos hr).le
    (show delta < R by
      dsimp [delta, R]
      rw [strongLowerRadius, add_comm]
      linarith)
    (by simpa [samplerRange, processSupport, delta] using hnet)
    hball (p := 1) (by norm_num)
  have hsep' : ENNReal.ofReal r *
      (1 - min 1 ((Z.card : ℝ≥0∞) * B)) ≤
        normalizedWasserstein 1 (d + 1) (processLaw d m A x)
          (haarProbability (OrthogonalMatrix (d + 1))) := by
    rw [show R - strongLowerDelta r = r by
      dsimp [R]
      exact strongLowerRadius_sub_delta r] at hsep
    rw [normalized_scale_cancel (by omega) hr0.le] at hsep
    simpa using hsep
  have hprod : (Z.card : ℝ≥0∞) * B ≤
      (strongLowerCoverCard d m delta : ℝ≥0∞) * B := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hZcard) bot_le
  have hmin : min 1 ((Z.card : ℝ≥0∞) * B) ≤
      min 1 ((strongLowerCoverCard d m delta : ℝ≥0∞) * B) :=
    min_le_min_left 1 hprod
  exact (mul_le_mul_of_nonneg_left (tsub_le_tsub_left hmin 1) bot_le).trans
    (by simpa [B, R, a, delta] using hsep')

/-! ## Uniform entropy estimate at depth `c n / log n` -/

/-- Pointwise version of the elementary power bound for the sharp support cover. -/
theorem strongLowerCoverCard_le_power_of_bounds
    {d m : ℕ} {delta : ℝ} (_hdelta : 0 < delta)
    (hm : m ≤ d + 1)
    (hgrid : Nat.ceil (Real.pi * Real.sqrt 2 / delta) + 1 ≤ d + 1) :
    strongLowerCoverCard d m delta ≤
      (d + 1) ^ (3 * m * (d + 1)) := by
  let K : ℕ := Nat.ceil (Real.pi * Real.sqrt 2 / delta) + 1
  let N : ℕ := d + 1
  have hq : coverGridSize m delta ≤ K * m := by
    rw [coverGridSize, Nat.ceil_le]
    change Real.pi * Real.sqrt 2 * (m : ℝ) / delta ≤ ((K * m : ℕ) : ℝ)
    have hcK : Real.pi * Real.sqrt 2 / delta ≤ (K : ℝ) := by
      calc
        Real.pi * Real.sqrt 2 / delta ≤
            (Nat.ceil (Real.pi * Real.sqrt 2 / delta) : ℕ) := Nat.le_ceil _
        _ ≤ (K : ℕ) := by simp [K]
    push_cast
    rw [show Real.pi * Real.sqrt 2 * (m : ℝ) / delta =
      (Real.pi * Real.sqrt 2 / delta) * (m : ℝ) by ring]
    exact mul_le_mul_of_nonneg_right hcK (by positivity)
  have hqN : coverGridSize m delta ≤ N ^ 2 := by
    calc
      coverGridSize m delta ≤ K * m := hq
      _ ≤ N * N := Nat.mul_le_mul (by simpa [K, N] using hgrid)
        (by simpa [N] using hm)
      _ = N ^ 2 := by ring
  have hfac : Nat.factorial N ≤ N ^ N := Nat.factorial_le_pow N
  have hfirst : Nat.factorial N ^ m ≤ (N ^ N) ^ m := Nat.pow_le_pow_left hfac _
  have hsecond : coverGridSize m delta ^ (m * d) ≤
      (N ^ 2) ^ (m * d) := Nat.pow_le_pow_left hqN _
  have hexp : N * m + 2 * (m * d) ≤ 3 * m * N := by
    dsimp [N]
    nlinarith
  calc
    strongLowerCoverCard d m delta ≤
        (N ^ N) ^ m * (N ^ 2) ^ (m * d) := Nat.mul_le_mul hfirst hsecond
    _ = N ^ (N * m + 2 * (m * d)) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
    _ ≤ N ^ (3 * m * N) := Nat.pow_le_pow_right (by omega) hexp

/-- At depth at most `(c/12) n / log n`, an `exp (-c n²)` Haar-ball bound
dominates the complete support cover, uniformly in the particular depth. -/
theorem strongLower_cover_mul_smallBall_le_uniformExponential
    {d m : ℕ} {r c : ℝ} (hr : r < Real.sqrt 2) (hc : 0 < c)
    (hlog : c / 12 ≤ Real.log ((d + 1 : ℕ) : ℝ))
    (hdepth : (m : ℝ) ≤ (c / 12) *
      (((d + 1 : ℕ) : ℝ) / Real.log ((d + 1 : ℕ) : ℝ)))
    (hgrid : Nat.ceil (Real.pi * Real.sqrt 2 / strongLowerDelta r) + 1 ≤ d + 1)
    (hball : haarSmallBallBound (d + 1) (strongLowerRadius r) (strongLowerCap r) ≤
      ENNReal.ofReal (Real.exp (-c * (((d + 1 : ℕ) : ℝ) ^ 2)))) :
    (strongLowerCoverCard d m (strongLowerDelta r) : ℝ≥0∞) *
        haarSmallBallBound (d + 1) (strongLowerRadius r) (strongLowerCap r) ≤
      ENNReal.ofReal
        (Real.exp (-(3 * c / 4) * (((d + 1 : ℕ) : ℝ) ^ 2))) := by
  let N : ℕ := d + 1
  have hN0 : (0 : ℝ) < N := by positivity
  have hlog0 : 0 < Real.log (N : ℝ) :=
    lt_of_lt_of_le (by positivity : 0 < c / 12) (by simpa [N] using hlog)
  have hratio : (c / 12) * ((N : ℝ) / Real.log (N : ℝ)) ≤ (N : ℝ) := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hlog0).2
    nlinarith
  have hmR : (m : ℝ) ≤ (N : ℝ) := hdepth.trans (by simpa [N] using hratio)
  have hm : m ≤ N := by exact_mod_cast hmR
  have hcardNat := strongLowerCoverCard_le_power_of_bounds
    (strongLowerDelta_pos hr) hm (by simpa [N] using hgrid)
  have hentropy : (((3 * m * N : ℕ) : ℝ) * Real.log (N : ℝ)) ≤
      (c / 4) * (N : ℝ) ^ 2 := by
    push_cast
    change (3 : ℝ) * (m : ℝ) * (N : ℝ) * Real.log (N : ℝ) ≤ _
    calc
      (3 : ℝ) * (m : ℝ) * (N : ℝ) * Real.log (N : ℝ) ≤
          3 * ((c / 12) * ((N : ℝ) / Real.log (N : ℝ))) *
            (N : ℝ) * Real.log (N : ℝ) := by
        gcongr
      _ = (c / 4) * (N : ℝ) ^ 2 := by
        field_simp
        ring
  have hcardReal : (strongLowerCoverCard d m (strongLowerDelta r) : ℝ) ≤
      Real.exp ((c / 4) * (N : ℝ) ^ 2) := by
    calc
      (strongLowerCoverCard d m (strongLowerDelta r) : ℝ) ≤
          ((N ^ (3 * m * N) : ℕ) : ℝ) := by exact_mod_cast hcardNat
      _ = ((N : ℝ) ^ (3 * m * N)) := by norm_num
      _ = Real.exp (((3 * m * N : ℕ) : ℝ) * Real.log (N : ℝ)) := by
        rw [Real.exp_nat_mul, Real.exp_log hN0]
      _ ≤ Real.exp ((c / 4) * (N : ℝ) ^ 2) := Real.exp_le_exp.mpr hentropy
  have hcardENN : (strongLowerCoverCard d m (strongLowerDelta r) : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp ((c / 4) * (N : ℝ) ^ 2)) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcardReal
  calc
    (strongLowerCoverCard d m (strongLowerDelta r) : ℝ≥0∞) *
        haarSmallBallBound (d + 1) (strongLowerRadius r) (strongLowerCap r) ≤
      ENNReal.ofReal (Real.exp ((c / 4) * (N : ℝ) ^ 2)) *
        ENNReal.ofReal (Real.exp (-c * (N : ℝ) ^ 2)) :=
      mul_le_mul hcardENN (by simpa [N] using hball) bot_le bot_le
    _ = ENNReal.ofReal (Real.exp (-(3 * c / 4) * (N : ℝ) ^ 2)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    _ = ENNReal.ofReal
        (Real.exp (-(3 * c / 4) * (((d + 1 : ℕ) : ℝ) ^ 2))) := by rfl

/-- If the support-cover error is below the displayed fraction of the radius gap, the
separation witness is strictly larger than `eps`. -/
theorem ofReal_lt_strongLowerWitness_of_error_lt
    {eps r : ℝ} (heps : 0 ≤ eps) (her : eps < r)
    {E : ℝ≥0∞} (hE : E < ENNReal.ofReal ((r - eps) / (2 * r))) :
    ENNReal.ofReal eps < ENNReal.ofReal r * (1 - min 1 E) := by
  let q : ℝ := (r - eps) / (2 * r)
  have hr0 : 0 < r := heps.trans_lt her
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    dsimp [q]
    apply (div_lt_one (by positivity : 0 < 2 * r)).2
    nlinarith
  have hmin : min 1 E ≤ ENNReal.ofReal q := (min_le_right 1 E).trans hE.le
  have hsub : 1 - ENNReal.ofReal q ≤ 1 - min 1 E := tsub_le_tsub_left hmin 1
  have hreal : eps < r * (1 - q) := by
    have hrne : r ≠ 0 := ne_of_gt hr0
    dsimp [q]
    field_simp
    nlinarith
  have hbase : ENNReal.ofReal eps < ENNReal.ofReal r * (1 - ENNReal.ofReal q) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hq0.le]
    rw [← ENNReal.ofReal_mul hr0.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hreal
  exact hbase.trans_le (mul_le_mul_of_nonneg_left hsub bot_le)

/-- Quantitative fixed-normalized-accuracy obstruction.  This is the retained-constants
version of the manuscript's strong lower bound: one positive constant works uniformly for
all depths through `c_eps n / log n`, all insertions, and all starts. -/
theorem exists_eventually_normalized_lower_at_n_div_log_n
    {eps : ℝ} (heps : 0 < eps) (hepslt : eps < Real.sqrt 2) :
    ∃ cDepth : ℝ, 0 < cDepth ∧
      ∀ᶠ d : ℕ in atTop,
        ∀ (m : ℕ), (m : ℝ) ≤ cDepth *
            (((d + 1 : ℕ) : ℝ) / Real.log ((d + 1 : ℕ) : ℝ)) →
          ∀ (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
            (x : OrthogonalMatrix (d + 1)),
            ENNReal.ofReal eps <
              normalizedWasserstein 2 (d + 1) (processLaw d m A x)
                (haarProbability (OrthogonalMatrix (d + 1))) := by
  let r : ℝ := (eps + Real.sqrt 2) / 2
  have her : eps < r := by dsimp [r]; linarith
  have hr0 : 0 < r := heps.trans her
  have hr : r < Real.sqrt 2 := by dsimp [r]; linarith
  let q : ℝ := (r - eps) / (2 * r)
  have hq0 : 0 < q := by dsimp [q]; positivity
  obtain ⟨c, hc, hball⟩ := exists_haarSmallBallBound_le_exp_neg_sq
    (strongLowerRadius_pos hr0) (strongLowerRadius_lt_sqrt_two hr)
    (strongLowerCap_pos hr0 hr) (strongLowerCap_lt_traceThreshold hr0 hr)
  refine ⟨c / 12, by positivity, ?_⟩
  have hN : Tendsto (fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hball' : ∀ᶠ d : ℕ in atTop,
      haarSmallBallBound (d + 1) (strongLowerRadius r) (strongLowerCap r) ≤
        ENNReal.ofReal (Real.exp (-c * (((d + 1 : ℕ) : ℝ) ^ 2))) :=
    (tendsto_add_atTop_nat 1).eventually hball
  let K : ℕ := Nat.ceil (Real.pi * Real.sqrt 2 / strongLowerDelta r) + 1
  have hgrid : ∀ᶠ d : ℕ in atTop, K ≤ d + 1 :=
    eventually_atTop.2 ⟨K, fun d hd ↦ by omega⟩
  have hlog : ∀ᶠ d : ℕ in atTop,
      c / 12 ≤ Real.log (((d + 1 : ℕ) : ℝ)) :=
    (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop _
  have hNsq : Tendsto (fun d : ℕ ↦ (((d + 1 : ℕ) : ℝ) ^ 2)) atTop atTop := by
    simpa only [pow_two] using hN.atTop_mul_atTop₀ hN
  have hexponent : Tendsto
      (fun d : ℕ ↦ -(3 * c / 4) * (((d + 1 : ℕ) : ℝ) ^ 2)) atTop atBot := by
    have hneg := tendsto_neg_atTop_atBot.comp hNsq
    have hscaled := hneg.const_mul_atBot (show 0 < 3 * c / 4 by positivity)
    simpa only [Function.comp_apply, mul_neg, neg_mul] using hscaled
  have hupper : Tendsto
      (fun d : ℕ ↦ ENNReal.ofReal
        (Real.exp (-(3 * c / 4) * (((d + 1 : ℕ) : ℝ) ^ 2))))
      atTop (nhds 0) := by
    simpa [Function.comp_def] using
      ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hexponent)
  have hsmall := hupper.eventually_lt_const (ENNReal.ofReal_pos.mpr hq0)
  have hdpos : ∀ᶠ d : ℕ in atTop, 0 < d :=
    eventually_atTop.2 ⟨1, fun d hd ↦ by omega⟩
  filter_upwards [hball', hgrid, hlog, hsmall, hdpos] with
    d hbd hgd hld hsd hdp
  intro m hmd A x
  have hprod := strongLower_cover_mul_smallBall_le_uniformExponential
    hr hc hld hmd (by simpa [K] using hgd) hbd
  have herr :
      (strongLowerCoverCard d m (strongLowerDelta r) : ℝ≥0∞) *
          haarSmallBallBound (d + 1) (strongLowerRadius r) (strongLowerCap r) <
        ENNReal.ofReal q := hprod.trans_lt (by simpa using hsd)
  have hwitness := ofReal_lt_strongLowerWitness_of_error_lt heps.le her herr
  exact hwitness.trans_le <|
    (strongLowerWitness_le_wasserstein_one_pointwise d m hdp A x hr0 hr).trans
      (normalizedWasserstein_one_le_two _ _)

/-! ## Mixing-time lower bounds -/

/-- The quantitative normalized obstruction converted into a lower bound for the first
worst-start hitting time.  The explicit existence hypothesis is discharged by either of the
upper-threshold theorems below. -/
theorem exists_eventually_normalizedSweepMixingTime_lower
    {eps : ℝ} (heps : 0 < eps) (hepslt : eps < Real.sqrt 2) :
    ∃ cDepth : ℝ, 0 < cDepth ∧
      ∀ᶠ d : ℕ in atTop,
        ∀ (A : ℕ → OrthogonalMatrix (d + 1)),
          (∃ m, NormalizedSweepAccurate d A (ENNReal.ofReal eps) m) →
          cDepth * (((d + 1 : ℕ) : ℝ) / Real.log ((d + 1 : ℕ) : ℝ)) ≤
            (normalizedSweepMixingTime d A (ENNReal.ofReal eps) : ℝ) := by
  obtain ⟨cDepth, hcDepth, hlower⟩ :=
    exists_eventually_normalized_lower_at_n_div_log_n heps hepslt
  refine ⟨cDepth, hcDepth, ?_⟩
  filter_upwards [hlower] with d hd
  intro A hhit
  let t := normalizedSweepMixingTime d A (ENNReal.ofReal eps)
  have htAcc : NormalizedSweepAccurate d A (ENNReal.ofReal eps) t :=
    normalizedSweepMixingTime_spec hhit
  apply le_of_not_gt
  intro ht
  have hfar := hd t ht.le (insertionPrefix A t)
  exact (not_lt_of_ge (htAcc 1)) (hfar 1)

/-- Fixed absolute accuracy requires at least `(d+1)/100` sweeps, eventually. -/
theorem eventually_frobeniusSweepMixingTime_lower_oneHundred
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ d : ℕ in atTop,
      ∀ (A : ℕ → OrthogonalMatrix (d + 1)),
        (∃ m, FrobeniusSweepAccurate d A (ENNReal.ofReal eps) m) →
        ((d + 1 : ℕ) : ℝ) / 100 ≤
          (frobeniusSweepMixingTime d A (ENNReal.ofReal eps) : ℝ) := by
  have hN : Tendsto (fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hsqrt : Tendsto (fun d : ℕ ↦ Real.sqrt (((d + 1 : ℕ) : ℝ)))
      atTop atTop := Real.tendsto_sqrt_atTop.comp hN
  have hscale : Tendsto
      (fun d : ℕ ↦ Real.sqrt (((d + 1 : ℕ) : ℝ)) * Real.sqrt 2)
      atTop atTop := hsqrt.atTop_mul_const (Real.sqrt_pos.2 (by norm_num))
  have hzero := hscale.eventually_gt_atTop eps
  filter_upwards [eventually_absoluteLower_wasserstein_two heps, hzero] with
    d hlower hzero
  intro A hhit
  let t := frobeniusSweepMixingTime d A (ENNReal.ofReal eps)
  have htAcc : FrobeniusSweepAccurate d A (ENNReal.ofReal eps) t :=
    firstNatSatisfying_spec hhit
  apply le_of_not_gt
  intro ht
  by_cases ht0 : t = 0
  · have htAcc0 : FrobeniusSweepAccurate d A (ENNReal.ofReal eps) 0 := by
      simpa [t, ht0] using htAcc
    let x : OrthogonalMatrix (d + 1) := 1
    have hfar : ENNReal.ofReal eps <
        frobeniusWasserstein 2 (d + 1)
          (processLaw d 0 (insertionPrefix A 0) x)
          (haarProbability (OrthogonalMatrix (d + 1))) := by
      rw [processLaw_zero_frobeniusWasserstein_two]
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hzero
    exact (not_lt_of_ge (htAcc0 x)) hfar
  · have htpos : 0 < t := Nat.pos_of_ne_zero ht0
    have hdepth : 100 * t ≤ d + 1 := by
      have htR : (t : ℝ) < ((d + 1 : ℕ) : ℝ) / 100 := ht
      have hcast : ((100 * t : ℕ) : ℝ) < ((d + 1 : ℕ) : ℝ) := by
        push_cast
        have := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 100)).1 htR
        simpa [mul_comm] using this
      exact_mod_cast hcast.le
    let x : OrthogonalMatrix (d + 1) := 1
    have hfar := hlower t htpos hdepth (insertionPrefix A t) x
    exact (not_lt_of_ge (htAcc x)) hfar

/-! ## Explicit sufficient sweep counts -/

/-- The manuscript's normalized sufficient count
`ceil ((d+1) log (pi / eps))`. -/
noncomputable def normalizedSweepUpperCount (d : ℕ) (eps : ℝ) : ℕ :=
  Nat.ceil (((d + 1 : ℕ) : ℝ) * Real.log (Real.pi / eps))

/-- The manuscript's absolute sufficient count
`ceil ((d+1) log (pi sqrt(d+1) / eps))`. -/
noncomputable def frobeniusSweepUpperCount (d : ℕ) (eps : ℝ) : ℕ :=
  Nat.ceil (((d + 1 : ℕ) : ℝ) *
    Real.log (Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ) / eps))

theorem sqrt_two_lt_pi : Real.sqrt 2 < Real.pi := by
  have hs : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 := Real.sqrt_nonneg (2 : ℝ)
  have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

theorem normalizedSweepUpperCount_pos (d : ℕ) {eps : ℝ}
    (heps : 0 < eps) (hepslt : eps < Real.sqrt 2) :
    0 < normalizedSweepUpperCount d eps := by
  rw [normalizedSweepUpperCount, Nat.ceil_pos]
  have hratio : 1 < Real.pi / eps := by
    apply (lt_div_iff₀ heps).2
    simpa using hepslt.trans sqrt_two_lt_pi
  exact mul_pos (by positivity) (Real.log_pos hratio)

theorem normalized_exponential_at_upperCount_le
    (d : ℕ) {eps : ℝ} (heps : 0 < eps) :
    Real.pi * Real.exp
        (-(normalizedSweepUpperCount d eps : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤ eps := by
  let N : ℝ := ((d + 1 : ℕ) : ℝ)
  let q : ℝ := Real.pi / eps
  have hN : 0 < N := by dsimp [N]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hceil : N * Real.log q ≤ (normalizedSweepUpperCount d eps : ℝ) := by
    exact Nat.le_ceil (N * Real.log q)
  have hexp : Real.exp (-(normalizedSweepUpperCount d eps : ℝ) / N) ≤
      Real.exp (-Real.log q) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    apply neg_le_neg
    exact (le_div_iff₀ hN).2 (by simpa [mul_comm] using hceil)
  calc
    Real.pi * Real.exp (-(normalizedSweepUpperCount d eps : ℝ) /
        ((d + 1 : ℕ) : ℝ)) =
        Real.pi * Real.exp (-(normalizedSweepUpperCount d eps : ℝ) / N) := by rfl
    _ ≤ Real.pi * Real.exp (-Real.log q) :=
      mul_le_mul_of_nonneg_left hexp Real.pi_pos.le
    _ = eps := by
      rw [Real.exp_neg, Real.exp_log hq]
      dsimp [q]
      field_simp

/-- The numerical normalized threshold is accurate uniformly over the starting matrix. -/
theorem normalizedSweepAccurate_upperCount
    (d : ℕ) (hd : 2 ≤ d) {eps : ℝ}
    (heps : 0 < eps) (hepslt : eps < Real.sqrt 2)
    (A : ℕ → OrthogonalMatrix (d + 1)) :
    NormalizedSweepAccurate d A (ENNReal.ofReal eps)
      (normalizedSweepUpperCount d eps) := by
  intro x
  exact (sampler_normalized_exponential_bound_unconditional d
    (normalizedSweepUpperCount d eps) hd
    (normalizedSweepUpperCount_pos d heps hepslt)
    (insertionPrefix A (normalizedSweepUpperCount d eps)) x).trans
      (ENNReal.ofReal_le_ofReal (normalized_exponential_at_upperCount_le d heps))

/-- Numeric upper bound in Corollary 2.6 of arXiv v2. -/
theorem normalizedSweepMixingTime_le_upperCount
    (d : ℕ) (hd : 2 ≤ d) {eps : ℝ}
    (heps : 0 < eps) (hepslt : eps < Real.sqrt 2)
    (A : ℕ → OrthogonalMatrix (d + 1)) :
    normalizedSweepMixingTime d A (ENNReal.ofReal eps) ≤
      normalizedSweepUpperCount d eps :=
  normalizedSweepMixingTime_le
    (normalizedSweepAccurate_upperCount d hd heps hepslt A)

theorem frobeniusSweepUpperCount_pos_of_lt
    (d : ℕ) {eps : ℝ} (heps : 0 < eps)
    (hepslt : eps < Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ)) :
    0 < frobeniusSweepUpperCount d eps := by
  rw [frobeniusSweepUpperCount, Nat.ceil_pos]
  have hratio : 1 < Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ) / eps := by
    exact (lt_div_iff₀ heps).2 (by simpa using hepslt)
  exact mul_pos (by positivity) (Real.log_pos hratio)

theorem frobenius_exponential_at_upperCount_le_of_lt
    (d : ℕ) {eps : ℝ} (heps : 0 < eps) :
    Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ) *
        Real.exp (-(frobeniusSweepUpperCount d eps : ℝ) /
          ((d + 1 : ℕ) : ℝ)) ≤ eps := by
  let N : ℝ := ((d + 1 : ℕ) : ℝ)
  let q : ℝ := Real.pi * Real.sqrt N / eps
  have hN : 0 < N := by dsimp [N]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hceil : N * Real.log q ≤ (frobeniusSweepUpperCount d eps : ℝ) := by
    exact Nat.le_ceil (N * Real.log q)
  have hexp : Real.exp (-(frobeniusSweepUpperCount d eps : ℝ) / N) ≤
      Real.exp (-Real.log q) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    apply neg_le_neg
    exact (le_div_iff₀ hN).2 (by simpa [mul_comm] using hceil)
  calc
    Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ) *
        Real.exp (-(frobeniusSweepUpperCount d eps : ℝ) /
          ((d + 1 : ℕ) : ℝ)) =
      (Real.pi * Real.sqrt N) *
        Real.exp (-(frobeniusSweepUpperCount d eps : ℝ) / N) := by rfl
    _ ≤ (Real.pi * Real.sqrt N) * Real.exp (-Real.log q) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = eps := by
      rw [Real.exp_neg, Real.exp_log hq]
      dsimp [q]
      field_simp

/-- The numerical absolute threshold is accurate.  If the requested accuracy already exceeds
`pi sqrt n`, the ceiling is zero and the exact deterministic-start distance handles that case. -/
theorem frobeniusSweepAccurate_upperCount
    (d : ℕ) (hd : 2 ≤ d) {eps : ℝ} (heps : 0 < eps)
    (A : ℕ → OrthogonalMatrix (d + 1)) :
    FrobeniusSweepAccurate d A (ENNReal.ofReal eps)
      (frobeniusSweepUpperCount d eps) := by
  by_cases hepslt : eps < Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ)
  · intro x
    exact (sampler_frobenius_exponential_bound_unconditional d
      (frobeniusSweepUpperCount d eps) hd
      (frobeniusSweepUpperCount_pos_of_lt d heps hepslt)
      (insertionPrefix A (frobeniusSweepUpperCount d eps)) x).trans
        (ENNReal.ofReal_le_ofReal (frobenius_exponential_at_upperCount_le_of_lt d heps))
  · have hepsge : Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ) ≤ eps :=
      le_of_not_gt hepslt
    have hcount : frobeniusSweepUpperCount d eps = 0 := by
      rw [frobeniusSweepUpperCount, Nat.ceil_eq_zero]
      have hratio : Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ) / eps ≤ 1 :=
        (div_le_one heps).2 hepsge
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (Real.log_nonpos (by positivity) hratio)
    rw [hcount]
    intro x
    rw [processLaw_zero_frobeniusWasserstein_two]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.sqrt 2 ≤
          Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.pi :=
        mul_le_mul_of_nonneg_left sqrt_two_lt_pi.le (Real.sqrt_nonneg _)
      _ = Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ) := by ring
      _ ≤ eps := hepsge

/-- Numeric upper bound in Corollary 2.7 of arXiv v2. -/
theorem frobeniusSweepMixingTime_le_upperCount
    (d : ℕ) (hd : 2 ≤ d) {eps : ℝ} (heps : 0 < eps)
    (A : ℕ → OrthogonalMatrix (d + 1)) :
    frobeniusSweepMixingTime d A (ENNReal.ofReal eps) ≤
      frobeniusSweepUpperCount d eps :=
  frobeniusSweepMixingTime_le (frobeniusSweepAccurate_upperCount d hd heps A)

/-! ## Manuscript mixing-time corollaries -/

/-- **Logarithmic gap at fixed normalized accuracy.**  For each
`0 < eps < sqrt 2`, one positive `c_eps` works for every sufficiently large matrix order and
every fixed infinite deterministic insertion sequence. -/
theorem normalizedSweepMixingTime_gap
    {eps : ℝ} (heps : 0 < eps) (hepslt : eps < Real.sqrt 2) :
    ∃ cDepth : ℝ, 0 < cDepth ∧
      ∀ᶠ d : ℕ in atTop,
        ∀ A : ℕ → OrthogonalMatrix (d + 1),
          cDepth *
              (((d + 1 : ℕ) : ℝ) / Real.log ((d + 1 : ℕ) : ℝ)) ≤
              (normalizedSweepMixingTime d A (ENNReal.ofReal eps) : ℝ) ∧
            normalizedSweepMixingTime d A (ENNReal.ofReal eps) ≤
              normalizedSweepUpperCount d eps := by
  obtain ⟨cDepth, hcDepth, hlower⟩ :=
    exists_eventually_normalizedSweepMixingTime_lower heps hepslt
  refine ⟨cDepth, hcDepth, ?_⟩
  have hdlarge : ∀ᶠ d : ℕ in atTop, 2 ≤ d :=
    eventually_atTop.2 ⟨2, fun d hd ↦ hd⟩
  filter_upwards [hlower, hdlarge] with d hld hd
  intro A
  have hacc := normalizedSweepAccurate_upperCount d hd heps hepslt A
  exact ⟨hld A ⟨normalizedSweepUpperCount d eps, hacc⟩,
    normalizedSweepMixingTime_le hacc⟩

/-- **Logarithmic gap at fixed absolute accuracy**, with the manuscript's explicit universal
constant `c_* = 1/100`. -/
theorem frobeniusSweepMixingTime_gap_oneHundred
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ d : ℕ in atTop,
      ∀ A : ℕ → OrthogonalMatrix (d + 1),
        ((d + 1 : ℕ) : ℝ) / 100 ≤
            (frobeniusSweepMixingTime d A (ENNReal.ofReal eps) : ℝ) ∧
          frobeniusSweepMixingTime d A (ENNReal.ofReal eps) ≤
            frobeniusSweepUpperCount d eps := by
  have hdlarge : ∀ᶠ d : ℕ in atTop, 2 ≤ d :=
    eventually_atTop.2 ⟨2, fun d hd ↦ hd⟩
  filter_upwards [eventually_frobeniusSweepMixingTime_lower_oneHundred heps,
      hdlarge] with d hld hd
  intro A
  have hacc := frobeniusSweepAccurate_upperCount d hd heps A
  exact ⟨hld A ⟨frobeniusSweepUpperCount d eps, hacc⟩,
    frobeniusSweepMixingTime_le hacc⟩

end

end RotationMixing
