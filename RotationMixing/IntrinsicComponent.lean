import RotationMixing.OrthogonalLog
import RotationMixing.LocalOrthogonalLog

/-!
# Determinant components for the intrinsic skew-exponential distance

This file turns the algebraic exponential-chain distance into a genuine metric
on a fixed determinant component of the real orthogonal group.  The key point
is that equal-determinant endpoints admit an exponential chain, by the
Cartan--Dieudonne construction in `OrthogonalLog`.
-/

open Matrix Filter Set
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius

namespace RotationMixing

noncomputable section

/-- Every exponential of a real skew matrix has determinant one.  This is
proved without a matrix-logarithm or determinant-of-exponential theorem: the
determinant is a continuous function of the scalar parameter, its square is
identically one by orthogonality, and it equals one at zero. -/
theorem det_skewExp_eq_one {n : ℕ} (A : SkewMatrix n) :
    (skewExp A : Mat n).det = 1 := by
  let f : ℝ → ℝ := fun t ↦ (NormedSpace.exp (t • A.1)).det
  let g : ℝ → ℝ := fun _ ↦ 1
  have hf : Continuous f := by
    apply Continuous.matrix_det
    exact NormedSpace.exp_continuous.comp
      (continuous_id.smul continuous_const)
  have hg : Continuous g := continuous_const
  have hsq : Set.EqOn (f ^ 2) (g ^ 2) Set.univ := by
    intro t _
    let tA : SkewMatrix n := ⟨t • A.1, by simp [A.2]⟩
    have horth : (NormedSpace.exp (t • A.1)).transpose *
        NormedSpace.exp (t • A.1) = 1 := by
      change (skewExp tA : Mat n)ᵀ * (skewExp tA : Mat n) = 1
      exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (skewExp tA).2
    have hdet := congrArg Matrix.det horth
    simpa [f, g, Matrix.det_mul, Matrix.det_transpose, pow_two] using hdet
  have hfg : Set.EqOn f g Set.univ :=
    isPreconnected_univ.eq_of_sq_eq hf.continuousOn hg.continuousOn hsq
      (by simp [g]) (Set.mem_univ (0 : ℝ)) (by simp [f, g])
  simpa [f, g] using hfg (Set.mem_univ (1 : ℝ))

@[simp] theorem det_skewExpProduct_eq_one {n : ℕ}
    (steps : List (SkewMatrix n)) :
    (skewExpProduct steps : Mat n).det = 1 := by
  induction steps with
  | nil => simp
  | cons A steps ih =>
      rw [skewExpProduct_cons]
      change Matrix.det ((skewExp A : Mat n) *
        (skewExpProduct steps : Mat n)) = 1
      rw [Matrix.det_mul, det_skewExp_eq_one, ih, one_mul]

theorem ExpChain.det_eq {n : ℕ} {U V : OrthogonalMatrix n}
    (C : ExpChain U V) : U.1.det = V.1.det := by
  have h := congrArg (fun W : OrthogonalMatrix n ↦ W.1.det) C.endpoint
  calc
    U.1.det = 1 * U.1.det := by simp
    _ = (skewExpProduct C.steps : Mat n).det * U.1.det := by
      rw [det_skewExpProduct_eq_one]
    _ = ((skewExpProduct C.steps * U : OrthogonalMatrix n).1).det := by
      change (skewExpProduct C.steps : Mat n).det * U.1.det =
        ((skewExpProduct C.steps : Mat n) * U.1).det
      rw [Matrix.det_mul]
    _ = V.1.det := h

/-- Every intermediate point of an exponential execution stays in the
determinant component of its starting point. -/
theorem exponentialExecutionChain_point_det {n : ℕ}
    (exec : List (SkewMatrix n)) (U : OrthogonalMatrix n) (i : ℕ) :
    ((exponentialExecutionChain exec U).point i).1.det = U.1.det := by
  induction exec generalizing U i with
  | nil => rfl
  | cons A rest ih =>
      cases i with
      | zero => rfl
      | succ i =>
          change ((exponentialExecutionChain rest (skewExp A * U)).point i).1.det =
            U.1.det
          calc
            ((exponentialExecutionChain rest (skewExp A * U)).point i).1.det =
                (skewExp A * U : OrthogonalMatrix n).1.det := ih _ _
            _ = (skewExp A : Mat n).det * U.1.det := by
              change (((skewExp A : Mat n) * U.1).det) = _
              rw [Matrix.det_mul]
            _ = U.1.det := by rw [det_skewExp_eq_one, one_mul]

theorem ExpChain.toLocalChain_point_det {n : ℕ}
    {U V : OrthogonalMatrix n} (C : ExpChain U V) (i : ℕ) :
    (C.toLocalChain.point i).1.det = U.1.det := by
  change ((exponentialExecutionChain C.steps.reverse U).point i).1.det = U.1.det
  exact exponentialExecutionChain_point_det C.steps.reverse U i

/-- A fixed determinant component of the orthogonal group. -/
def OrthogonalDetComponent (n : ℕ) (s : ℝ) :=
  {U : OrthogonalMatrix n // U.1.det = s}

/-- The determinant-one component as a subgroup of the orthogonal group. -/
def orthogonalDetOneSubgroup (n : ℕ) : Subgroup (OrthogonalMatrix n) where
  carrier := {U | U.1.det = 1}
  one_mem' := by simp
  mul_mem' := by
    intro U V hU hV
    change ((U * V : OrthogonalMatrix n).1).det = 1
    change (U.1 * V.1).det = 1
    rw [Matrix.det_mul, hU, hV, one_mul]
  inv_mem' := by
    intro U hU
    have hmul : U⁻¹ * U = (1 : OrthogonalMatrix n) := by simp
    change (U⁻¹ : OrthogonalMatrix n).1.det = 1
    have hdet : (U⁻¹ : OrthogonalMatrix n).1.det * U.1.det = 1 := by
      calc
        (U⁻¹ : OrthogonalMatrix n).1.det * U.1.det =
            ((U⁻¹ : OrthogonalMatrix n).1 * U.1).det := by
              rw [Matrix.det_mul]
        _ = ((U⁻¹ * U : OrthogonalMatrix n).1).det := rfl
        _ = 1 := by rw [hmul]; simp
    calc
      (U⁻¹ : OrthogonalMatrix n).1.det =
          (U⁻¹ : OrthogonalMatrix n).1.det * U.1.det := by rw [hU, mul_one]
      _ = 1 := hdet

noncomputable instance (n : ℕ) : Group (OrthogonalDetComponent n 1) :=
  inferInstanceAs (Group ↥(orthogonalDetOneSubgroup n))

@[simp] theorem orthogonalDetComponent_one_val {n : ℕ} :
    ((1 : OrthogonalDetComponent n 1).1 : OrthogonalMatrix n) = 1 := rfl

@[simp] theorem orthogonalDetComponent_mul_val {n : ℕ}
    (U V : OrthogonalDetComponent n 1) : (U * V).1 = U.1 * V.1 := rfl

@[simp] theorem orthogonalDetComponent_inv_val {n : ℕ}
    (U : OrthogonalDetComponent n 1) : U⁻¹.1 = U.1⁻¹ := rfl

instance orthogonalDetComponentTopologicalSpace (n : ℕ) (s : ℝ) :
    TopologicalSpace (OrthogonalDetComponent n s) :=
  TopologicalSpace.induced
    (fun U : OrthogonalDetComponent n s ↦ U.1)
    inferInstance

theorem orthogonalDetComponent_val_isEmbedding (n : ℕ) (s : ℝ) :
    Topology.IsEmbedding (fun U : OrthogonalDetComponent n s ↦ U.1) :=
  ⟨⟨rfl⟩, Subtype.coe_injective⟩

theorem orthogonalDetComponent_val_isClosedEmbedding (n : ℕ) (s : ℝ) :
    Topology.IsClosedEmbedding
      (fun U : OrthogonalDetComponent n s ↦ U.1) := by
  refine ⟨orthogonalDetComponent_val_isEmbedding n s, ?_⟩
  have hrange : Set.range
      (fun U : OrthogonalDetComponent n s ↦ U.1) =
      {U : OrthogonalMatrix n | U.1.det = s} := by
    ext U
    constructor
    · rintro ⟨V, rfl⟩
      exact V.2
    · intro hU
      exact ⟨⟨U, hU⟩, rfl⟩
  rw [hrange]
  exact isClosed_eq
    continuous_subtype_val.matrix_det
    continuous_const

instance (n : ℕ) : ContinuousMul (OrthogonalDetComponent n 1) where
  continuous_mul := by
    apply (orthogonalDetComponent_val_isEmbedding n 1).continuous_iff.mpr
    exact
      ((orthogonalDetComponent_val_isEmbedding n 1).continuous.comp continuous_fst).mul
        ((orthogonalDetComponent_val_isEmbedding n 1).continuous.comp continuous_snd)

instance (n : ℕ) : ContinuousInv (OrthogonalDetComponent n 1) where
  continuous_inv := by
    apply (orthogonalDetComponent_val_isEmbedding n 1).continuous_iff.mpr
    exact (orthogonalDetComponent_val_isEmbedding n 1).continuous.inv

instance (n : ℕ) : IsTopologicalGroup (OrthogonalDetComponent n 1) where

instance (n : ℕ) (s : ℝ) : SecondCountableTopology
    (OrthogonalDetComponent n s) :=
  (orthogonalDetComponent_val_isEmbedding n s).secondCountableTopology

noncomputable instance (n : ℕ) (s : ℝ) :
    CompactSpace (OrthogonalDetComponent n s) :=
  (orthogonalDetComponent_val_isClosedEmbedding n s).compactSpace

/-- Intrinsic skew-exponential distance on one determinant component. -/
noncomputable def componentIntrinsicNNDist {n : ℕ} {s : ℝ}
    (U V : OrthogonalDetComponent n s) : ℝ≥0 :=
  skewIntrinsicNNDist U.1 V.1

theorem component_expChain {n : ℕ} {s : ℝ}
    (U V : OrthogonalDetComponent n s) : Nonempty (ExpChain U.1 V.1) :=
  exists_expChain_of_det_eq U.1 V.1 (U.2.trans V.2.symm)

/-- Lift the point chain underlying an exponential chain to its fixed
determinant component. -/
def ExpChain.toComponentChain {n : ℕ} {s : ℝ}
    {U V : OrthogonalDetComponent n s} (C : ExpChain U.1 V.1) :
    LocalToGlobal.Chain U V := by
  let P := C.toLocalChain
  refine
    { steps := P.steps
      point := fun i ↦ ⟨P.point i, ?_⟩
      start := ?_
      finish := ?_ }
  · calc
      (P.point i).1.det = U.1.1.det := C.toLocalChain_point_det i
      _ = s := U.2
  · apply Subtype.ext
    exact P.start
  · apply Subtype.ext
    exact P.finish

@[simp] theorem ExpChain.toComponentChain_steps {n : ℕ} {s : ℝ}
    {U V : OrthogonalDetComponent n s} (C : ExpChain U.1 V.1) :
    C.toComponentChain.steps = C.toLocalChain.steps := rfl

theorem ExpChain.toComponentChain_mesh {n : ℕ} {s : ℝ}
    {U V : OrthogonalDetComponent n s} (C : ExpChain U.1 V.1)
    (δ : ℝ≥0) (hmesh : C.toLocalChain.MeshLE skewIntrinsicNNDist δ) :
    C.toComponentChain.MeshLE componentIntrinsicNNDist δ := by
  intro i hi
  change skewIntrinsicNNDist (C.toLocalChain.point i)
      (C.toLocalChain.point (i + 1)) ≤ δ
  exact hmesh i hi

@[simp] theorem ExpChain.toComponentChain_length {n : ℕ} {s : ℝ}
    {U V : OrthogonalDetComponent n s} (C : ExpChain U.1 V.1) :
    C.toComponentChain.length componentIntrinsicNNDist =
      C.toLocalChain.length skewIntrinsicNNDist := by
  rfl

/-- Fixed determinant components admit arbitrarily fine intrinsic chains with
arbitrarily small excess length.  This is the precise chainability hypothesis
used to globalize the local sweep contraction. -/
theorem componentIntrinsic_epsilonChainable {n : ℕ} {s : ℝ} :
    LocalToGlobal.EpsilonChainable
      (componentIntrinsicNNDist : OrthogonalDetComponent n s →
        OrthogonalDetComponent n s → ℝ≥0) := by
  intro U V δ η hδ hη
  let C₀ : ExpChain U.1 V.1 := Classical.choice (component_expChain U V)
  have hdtop : skewIntrinsicEDist U.1 V.1 ≠ ⊤ :=
    skewIntrinsicEDist_ne_top_of_chain C₀
  have hηcoe : (η : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hη.ne'
  have hlt : skewIntrinsicEDist U.1 V.1 <
      skewIntrinsicEDist U.1 V.1 + (η : ℝ≥0∞) :=
    ENNReal.lt_add_right hdtop hηcoe
  have hInf : (⨅ C : ExpChain U.1 V.1, C.cost) <
      skewIntrinsicEDist U.1 V.1 + (η : ℝ≥0∞) := by
    simpa only [skewIntrinsicEDist] using hlt
  obtain ⟨C, hC⟩ := iInf_lt_iff.mp hInf
  obtain ⟨D, hcost, hmesh⟩ := C.exists_subdivide_with_mesh δ hδ
  refine ⟨D.toComponentChain, D.toComponentChain_mesh δ hmesh, ?_⟩
  rw [D.toComponentChain_length]
  apply ENNReal.coe_le_coe.mp
  calc
    ((D.toLocalChain.length skewIntrinsicNNDist : ℝ≥0) : ℝ≥0∞) ≤
        ENNReal.ofReal (skewExpStepsLength D.steps) := by
      rw [ENNReal.coe_nnreal_eq]
      apply ENNReal.ofReal_le_ofReal
      exact_mod_cast D.toLocalChain_length_le
    _ = D.cost := D.cost_eq_ofReal_stepsLength.symm
    _ = C.cost := hcost
    _ ≤ skewIntrinsicEDist U.1 V.1 + (η : ℝ≥0∞) := hC.le
    _ = ((componentIntrinsicNNDist U V + η : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_add]
      exact congrArg (fun q : ℝ≥0∞ ↦ q + (η : ℝ≥0∞))
        (coe_skewIntrinsicNNDist_of_chain C₀).symm

@[simp] theorem componentIntrinsicNNDist_self {n : ℕ} {s : ℝ}
    (U : OrthogonalDetComponent n s) : componentIntrinsicNNDist U U = 0 :=
  skewIntrinsicNNDist_self U.1

theorem componentIntrinsicNNDist_comm {n : ℕ} {s : ℝ}
    (U V : OrthogonalDetComponent n s) :
    componentIntrinsicNNDist U V = componentIntrinsicNNDist V U :=
  skewIntrinsicNNDist_comm U.1 V.1

theorem componentIntrinsicNNDist_triangle {n : ℕ} {s : ℝ}
    (U V W : OrthogonalDetComponent n s) :
    componentIntrinsicNNDist U W ≤
      componentIntrinsicNNDist U V + componentIntrinsicNNDist V W := by
  exact skewIntrinsicNNDist_triangle_of_chains
    (Classical.choice (component_expChain U V))
    (Classical.choice (component_expChain V W))

theorem componentIntrinsicNNDist_eq_zero_iff {n : ℕ} {s : ℝ}
    {U V : OrthogonalDetComponent n s} :
    componentIntrinsicNNDist U V = 0 ↔ U = V := by
  rw [componentIntrinsicNNDist]
  constructor
  · intro h
    have huv : U.1 = V.1 :=
      (skewIntrinsicNNDist_eq_zero_iff_of_chain
        (Classical.choice (component_expChain U V))).mp h
    exact Subtype.ext huv
  · rintro rfl
    exact skewIntrinsicNNDist_self U.1

/-- In the ordinary matrix topology, the intrinsic distance from a fixed
point tends to zero.  Right invariance reduces this to the local logarithm
chart at the identity. -/
theorem componentIntrinsicNNDist_tendsto {n : ℕ} {s : ℝ}
    (U : OrthogonalDetComponent n s) :
    Tendsto
      (fun V : OrthogonalDetComponent n s ↦
        (componentIntrinsicNNDist U V : ℝ))
      (nhds U) (nhds 0) := by
  have hmul : Tendsto
      (fun V : OrthogonalDetComponent n s ↦ V.1 * U.1⁻¹)
      (nhds U) (nhds (1 : OrthogonalMatrix n)) := by
    have hc : Continuous
        (fun V : OrthogonalDetComponent n s ↦ V.1 * U.1⁻¹) :=
      (orthogonalDetComponent_val_isEmbedding n s).continuous.mul continuous_const
    have hcU : Tendsto
        (fun V : OrthogonalDetComponent n s ↦ V.1 * U.1⁻¹)
        (nhds U) (nhds (U.1 * U.1⁻¹)) := hc.continuousAt
    simpa using hcU
  have h := (skewIntrinsicNNDist_one_tendsto n).comp hmul
  have heq :
      (fun V : OrthogonalDetComponent n s ↦
        (componentIntrinsicNNDist U V : ℝ)) =
      (fun V : OrthogonalDetComponent n s ↦
        (skewIntrinsicNNDist 1 (V.1 * U.1⁻¹) : ℝ)) := by
    funext V
    change (skewIntrinsicNNDist U.1 V.1 : ℝ) =
      (skewIntrinsicNNDist 1 (V.1 * U.1⁻¹) : ℝ)
    rw [← skewIntrinsicNNDist_mul_right U.1 V.1 U.1⁻¹]
    simp
  rw [heq]
  change Tendsto
    (fun V : OrthogonalDetComponent n s ↦
      (skewIntrinsicNNDist 1 (V.1 * U.1⁻¹) : ℝ))
    (nhds U) (nhds 0) at h
  exact h

/-- The ambient topology on a determinant component is precisely the metric
topology generated by the intrinsic chain distance. -/
theorem isOpen_iff_componentIntrinsicNNDist {n : ℕ} {s : ℝ}
    (S : Set (OrthogonalDetComponent n s)) :
    IsOpen S ↔ ∀ U ∈ S, ∃ ε > 0, ∀ V,
      (componentIntrinsicNNDist U V : ℝ) < ε → V ∈ S := by
  constructor
  · intro hS U hUS
    have hEmbMat : Topology.IsEmbedding
        (fun V : OrthogonalDetComponent n s ↦ V.1.1) :=
      Topology.IsEmbedding.subtypeVal.comp
        (orthogonalDetComponent_val_isEmbedding n s)
    letI : MetricSpace (OrthogonalDetComponent n s) :=
      hEmbMat.comapMetricSpace
        (fun V : OrthogonalDetComponent n s ↦ V.1.1)
    have hSmetric :
        @IsOpen (OrthogonalDetComponent n s)
          this.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace S := hS
    rw [Metric.isOpen_iff] at hSmetric
    obtain ⟨r, hr, hball⟩ := hSmetric U hUS
    let ε : ℝ := r / Real.sqrt 2
    have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hε : 0 < ε := div_pos hr hsqrt
    refine ⟨ε, hε, fun V hV ↦ hball ?_⟩
    rw [Metric.mem_ball]
    have hchord : frobeniusDistance U.1 V.1 ≤
        Real.sqrt 2 * (componentIntrinsicNNDist U V : ℝ) :=
      frobeniusDistance_le_sqrtTwo_mul_skewIntrinsicNNDist_of_chain
        (Classical.choice (component_expChain U V))
    have hlt : Real.sqrt 2 * (componentIntrinsicNNDist U V : ℝ) < r := by
      rw [show r = Real.sqrt 2 * ε by
        dsimp only [ε]
        field_simp]
      exact mul_lt_mul_of_pos_left hV hsqrt
    change frobeniusDistance V.1 U.1 < r
    rw [frobeniusDistance_comm]
    exact hchord.trans_lt hlt
  · intro hlocal
    rw [isOpen_iff_mem_nhds]
    intro U hUS
    obtain ⟨ε, hε, hball⟩ := hlocal U hUS
    have hevent : ∀ᶠ V in nhds U,
        (componentIntrinsicNNDist U V : ℝ) < ε :=
      ((componentIntrinsicNNDist_tendsto U).eventually
        (Iio_mem_nhds hε))
    filter_upwards [hevent] with V hV
    exact hball V hV

/-- The intrinsic metric structure, installed without changing the ordinary
subspace topology. -/
@[instance_reducible] noncomputable def orthogonalDetComponentIntrinsicMetricSpace
    (n : ℕ) (s : ℝ) : MetricSpace (OrthogonalDetComponent n s) :=
  MetricSpace.ofDistTopology
    (fun U V ↦ (componentIntrinsicNNDist U V : ℝ))
    (fun U ↦ by simp)
    (fun U V ↦ congrArg (fun q : ℝ≥0 ↦ (q : ℝ))
      (componentIntrinsicNNDist_comm U V))
    (fun U V W ↦ by exact_mod_cast componentIntrinsicNNDist_triangle U V W)
    isOpen_iff_componentIntrinsicNNDist
    (fun U V h ↦ (componentIntrinsicNNDist_eq_zero_iff.mp
      (NNReal.eq h)))

@[instance_reducible] noncomputable instance (priority := 2000)
    (n : ℕ) (s : ℝ) :
    MetricSpace (OrthogonalDetComponent n s) :=
  orthogonalDetComponentIntrinsicMetricSpace n s

instance (n : ℕ) (s : ℝ) : MeasurableSpace
    (OrthogonalDetComponent n s) := borel _

instance (n : ℕ) (s : ℝ) : BorelSpace
    (OrthogonalDetComponent n s) := ⟨rfl⟩

@[simp] theorem nndist_orthogonalDetComponent {n : ℕ} {s : ℝ}
    (U V : OrthogonalDetComponent n s) :
    nndist U V = componentIntrinsicNNDist U V := by
  apply NNReal.eq
  rw [coe_nndist]
  rfl

@[simp] theorem edist_orthogonalDetComponent {n : ℕ} {s : ℝ}
    (U V : OrthogonalDetComponent n s) :
    edist U V = (componentIntrinsicNNDist U V : ℝ≥0∞) := by
  rw [edist_nndist, nndist_orthogonalDetComponent]

/-- Sharp intrinsic diameter bound on every fixed determinant component. -/
theorem componentIntrinsicNNDist_le_pi_sqrt_floor {n : ℕ} {s : ℝ}
    (U V : OrthogonalDetComponent n s) :
    componentIntrinsicNNDist U V ≤
      ⟨Real.pi * Real.sqrt (n / 2 : ℕ),
        mul_nonneg Real.pi_nonneg (Real.sqrt_nonneg _)⟩ := by
  obtain ⟨A, hAend, _, hAnorm⟩ :=
    exists_sharp_single_exp_of_det_eq U.1 V.1 (U.2.trans V.2.symm)
  have hstep := skewIntrinsicNNDist_skewExp_mul_le A U.1
  rw [hAend] at hstep
  exact hstep.trans (by exact_mod_cast hAnorm)

/-- ENNReal form of the sharp component diameter bound. -/
theorem orthogonalDetComponent_edist_le_pi_sqrt_floor {n : ℕ} {s : ℝ}
    (U V : OrthogonalDetComponent n s) :
    edist U V ≤ ENNReal.ofReal
      (Real.pi * Real.sqrt (n / 2 : ℕ)) := by
  rw [edist_orthogonalDetComponent,
    ENNReal.ofReal_eq_coe_nnreal
      (mul_nonneg Real.pi_nonneg (Real.sqrt_nonneg _))]
  exact ENNReal.coe_le_coe.mpr (componentIntrinsicNNDist_le_pi_sqrt_floor U V)

end
end RotationMixing
