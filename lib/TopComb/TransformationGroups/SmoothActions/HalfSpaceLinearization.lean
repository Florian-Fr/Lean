module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# The fixed points of a germ of a finite group action on a half-space

Let `R = {v | 0 ≤ ℓ v}` for a continuous linear functional `ℓ` on a real Banach space `V`, so that
`R` is a closed half-space, or `V` if `ℓ = 0`, and let `ℓ c = 0`. A finite group `G` acts near `c`
on `R` by maps `g a` that are `C¹` within `R` at `c` and fix `c`. Let `A a` be the derivative of
`g a` at `c` and `P = |G|⁻¹ ∑ A a` the projection onto the vectors fixed by all `A a`.

* `HalfSpaceGerm.apply_derivative`: `ℓ (A a v) = ℓ v`;
* `HalfSpaceGerm.exists_fixed_chart`: near `c` the map `v ↦ P (v - c)` is a homeomorphism of the
  fixed points of `G` in `R` onto the vectors `w` of the image of `P` with `0 ≤ ℓ w` and `‖w‖ < r`,
  for some `r > 0`, and it carries `ℓ` to `ℓ`;
* `HalfSpaceGerm.exists_isOpenEmbedding`: for `ℓ ≠ 0` the fixed points near `c` are homeomorphic to
  an open subset of a Euclidean half-space, with the points of `ℓ = 0` in the boundary.

The average `ψ v = c + |G|⁻¹ ∑ A a⁻¹ (g a v - c)` satisfies `ψ (g b v) = c + A b (ψ v - c)` and has
derivative `1` at `c`, as in the linearization of the action near an interior point. Since `ℓ`
vanishes on the kernel of `P`, the equation `P (v - c) = w` for a fixed point `v` is solved in
`w + ker P`, inside `R`, by a contraction. No equivariant collar is used.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

open scoped NNReal

namespace TopComb

/-- **Germs of finite group actions on a half-space**: maps `g a` of `V`, defined near the point `c`
of `R = {v | 0 ≤ ℓ v}` and `C¹` within `R` at `c`, that fix `c`, preserve `R` near `c` and satisfy
the laws of an action near `c`; the point `c` lies on the hyperplane `ℓ = 0`. For `ℓ = 0` this is a
germ of an action on `V`. -/
structure HalfSpaceGerm (G : Type*) [Group G] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ℓ : V →L[ℝ] ℝ) (c : V) (g : G → V → V) : Prop where
  apply_center : ℓ c = 0
  contDiffWithinAt : ∀ a, ContDiffWithinAt ℝ 1 (g a) {v | 0 ≤ ℓ v} c
  map_center : ∀ a, g a c = c
  nonneg : ∀ a, ∀ᶠ v in 𝓝[{v | 0 ≤ ℓ v}] c, 0 ≤ ℓ (g a v)
  map_one : ∀ᶠ v in 𝓝[{v | 0 ≤ ℓ v}] c, g 1 v = v
  map_mul : ∀ a b, ∀ᶠ v in 𝓝[{v | 0 ≤ ℓ v}] c, g a (g b v) = g (a * b) v

namespace HalfSpaceGerm

variable {G : Type*} [Group G] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ℓ : V →L[ℝ] ℝ} {c : V} {g : G → V → V}

theorem convex_nonneg (ℓ : V →L[ℝ] ℝ) : Convex ℝ {v | 0 ≤ ℓ v} :=
  convex_halfSpace_ge ℓ.toLinearMap.isLinear 0

theorem uniqueDiffWithinAt (hc : ℓ c = 0) : UniqueDiffWithinAt ℝ {v | 0 ≤ ℓ v} c := by
  refine uniqueDiffWithinAt_convex (convex_nonneg ℓ) ?_ (subset_closure hc.ge)
  by_cases h : ℓ = 0
  · simp [h]
  · obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := by
      by_contra! h'
      exact h (ContinuousLinearMap.ext h')
    have ho : IsOpen {v | 0 < ℓ v} := isOpen_lt continuous_const ℓ.continuous
    have hsub : {v | 0 < ℓ v} ⊆ {v | 0 ≤ ℓ v} := fun w hw => le_of_lt (mem_ofPred_eq ▸ hw)
    exact ⟨(ℓ v)⁻¹ • v, interior_mono hsub (ho.interior_eq.ge (by simp [hv]))⟩

variable (ℓ c g) in
/-- The derivative `A a` of `g a` at `c` within the half-space. -/
def derivative (a : G) : V →L[ℝ] V := fderivWithin ℝ (g a) {v | 0 ≤ ℓ v} c

variable (h : HalfSpaceGerm G ℓ c g)

include h

theorem hasFDerivWithinAt (a : G) :
    HasFDerivWithinAt (g a) (derivative ℓ c g a) {v | 0 ≤ ℓ v} c :=
  ((h.contDiffWithinAt a).differentiableWithinAt one_ne_zero).hasFDerivWithinAt

theorem center_mem : c ∈ {v | 0 ≤ ℓ v} := h.apply_center.ge

theorem tendsto (a : G) : Tendsto (g a) (𝓝[{v | 0 ≤ ℓ v}] c) (𝓝[{v | 0 ≤ ℓ v}] c) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, h.nonneg a⟩
  have := (h.contDiffWithinAt a).continuousWithinAt.tendsto
  rwa [h.map_center a] at this

theorem derivative_one : derivative ℓ c g 1 = .id ℝ V := by
  refine (uniqueDiffWithinAt h.apply_center).eq (h.hasFDerivWithinAt 1) ?_
  exact (hasFDerivWithinAt_id c _).congr_of_eventuallyEq h.map_one (h.map_center 1)

theorem derivative_mul (a b : G) :
    derivative ℓ c g (a * b) = (derivative ℓ c g a).comp (derivative ℓ c g b) := by
  refine (uniqueDiffWithinAt h.apply_center).eq (h.hasFDerivWithinAt _) ?_
  have ha : HasFDerivWithinAt (g a) (derivative ℓ c g a) {v | 0 ≤ ℓ v} (g b c) := by
    rw [h.map_center b]
    exact h.hasFDerivWithinAt a
  have hb : Tendsto (g b) (𝓝[{v | 0 ≤ ℓ v}] c) (𝓝[{v | 0 ≤ ℓ v}] (g b c)) := by
    rw [h.map_center b]
    exact h.tendsto b
  refine (ha.comp_of_tendsto c (h.hasFDerivWithinAt b) hb).congr_of_eventuallyEq ?_ ?_
  · exact (h.map_mul a b).mono fun v hv => hv.symm
  · simp only [Function.comp_apply, h.map_center]

theorem derivative_mul_apply (a b : G) (v : V) :
    derivative ℓ c g (a * b) v = derivative ℓ c g a (derivative ℓ c g b v) := by
  rw [h.derivative_mul]
  rfl

theorem nonneg_apply_derivative (a : G) {v : V} (hv : 0 ≤ ℓ v) : 0 ≤ ℓ (derivative ℓ c g a v) := by
  have hline : HasDerivWithinAt (fun t : ℝ => c + t • v) v (Ici 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add c |>.hasDerivWithinAt
  have hmaps : MapsTo (fun t : ℝ => c + t • v) (Ici 0) {v | 0 ≤ ℓ v} := fun t ht => by
    simpa [h.apply_center] using mul_nonneg (mem_Ici.1 ht) hv
  have hzero : c + (0 : ℝ) • v = c := by simp
  have hg : HasFDerivWithinAt (g a) (derivative ℓ c g a) {v | 0 ≤ ℓ v} (c + (0 : ℝ) • v) := by
    rw [hzero]
    exact h.hasFDerivWithinAt a
  have hcomp := HasFDerivWithinAt.comp_hasDerivWithinAt (t := univ) (0 : ℝ)
    ℓ.hasFDerivAt.hasFDerivWithinAt
    (HasFDerivWithinAt.comp_hasDerivWithinAt (0 : ℝ) hg hline hmaps) (mapsTo_univ _ _)
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1
    (hcomp.mono Ioi_subset_Ici_self)
  refine ge_of_tendsto hlim ?_
  have hcont : Tendsto (fun t : ℝ => c + t • v) (𝓝[>] 0) (𝓝[{v | 0 ≤ ℓ v}] c) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hline.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      simpa using this
    · exact eventually_nhdsWithin_of_forall fun t ht => hmaps (mem_Ici.2 (le_of_lt ht))
  filter_upwards [hcont.eventually (h.nonneg a), self_mem_nhdsWithin] with t ht ht0
  have h0 : ℓ (g a (c + (0 : ℝ) • v)) = 0 := by rw [hzero, h.map_center, h.apply_center]
  rw [slope_def_field]
  simp only [Function.comp_apply, h0, sub_zero]
  exact div_nonneg ht (le_of_lt ht0)

variable [Finite G]

/-- **The derivatives preserve the functional**: `ℓ (A a v) = ℓ v`. On the hyperplane `ℓ = 0` both
sides vanish, so `ℓ ∘ A a = α ℓ` with `α ≥ 0`, and `α` has finite order. -/
theorem apply_derivative (a : G) (v : V) : ℓ (derivative ℓ c g a v) = ℓ v := by
  by_cases hl : ∀ v, ℓ v = 0
  · rw [hl, hl]
  push Not at hl
  obtain ⟨w, hw⟩ := hl
  have hker : ∀ (b : G) (u : V), ℓ u = 0 → ℓ (derivative ℓ c g b u) = 0 := fun b u hu => by
    refine le_antisymm ?_ (h.nonneg_apply_derivative b hu.ge)
    have := h.nonneg_apply_derivative b (v := -u) (by simp [hu])
    simpa using this
  set e := (ℓ w)⁻¹ • w with he
  have he1 : ℓ e = 1 := by simp [he, hw]
  have hform : ∀ (b : G) (u : V), ℓ (derivative ℓ c g b u) = ℓ (derivative ℓ c g b e) * ℓ u :=
    fun b u => by
      have := hker b (u - ℓ u • e) (by simp [he1])
      rw [_root_.map_sub, _root_.map_sub, _root_.map_smul, _root_.map_smul, sub_eq_zero] at this
      rw [this, smul_eq_mul, mul_comm]
  have hpow : ∀ n : ℕ, ℓ (derivative ℓ c g (a ^ n) e) = ℓ (derivative ℓ c g a e) ^ n := fun n => by
    induction n with
    | zero => rw [pow_zero, pow_zero, h.derivative_one, ContinuousLinearMap.id_apply, he1]
    | succ n ih => rw [pow_succ, h.derivative_mul_apply, hform, ih, pow_succ]
  have h1 := hpow (Nat.card G)
  rw [pow_card_eq_one', h.derivative_one, ContinuousLinearMap.id_apply, he1] at h1
  rw [hform a v, (pow_eq_one_iff_of_nonneg (h.nonneg_apply_derivative a (he1 ▸ zero_le_one))
    Nat.card_pos.ne').1 h1.symm, one_mul]

omit h [Finite G]

variable [Fintype G]

variable (ℓ c g) in
/-- The projection `P = |G|⁻¹ ∑ A a` onto the vectors fixed by the derivatives `A a`. -/
def projection : V →L[ℝ] V := (Fintype.card G : ℝ)⁻¹ • ∑ a, derivative ℓ c g a

variable (ℓ c g) in
/-- The average `ψ v - c = |G|⁻¹ ∑ A a⁻¹ (g a v - c)`. -/
def average (v : V) : V := (Fintype.card G : ℝ)⁻¹ • ∑ a, derivative ℓ c g a⁻¹ (g a v - c)

omit [Group G] in
theorem projection_apply (v : V) :
    projection ℓ c g v = (Fintype.card G : ℝ)⁻¹ • ∑ a, derivative ℓ c g a v := by
  simp [projection]

theorem card_inv_smul_sum_const (v : V) : (Fintype.card G : ℝ)⁻¹ • ∑ _a : G, v = v := by
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

theorem projection_of_forall_eq {v : V} (hv : ∀ a, derivative ℓ c g a v = v) :
    projection ℓ c g v = v := by
  simp_rw [projection_apply, hv, card_inv_smul_sum_const]

include h

theorem derivative_projection (b : G) (v : V) :
    derivative ℓ c g b (projection ℓ c g v) = projection ℓ c g v := by
  rw [projection_apply, _root_.map_smul, map_sum]
  refine congrArg _ (Fintype.sum_equiv (Equiv.mulLeft b) _ _ fun a => ?_)
  exact (h.derivative_mul_apply b a v).symm

theorem projection_projection (v : V) :
    projection ℓ c g (projection ℓ c g v) = projection ℓ c g v :=
  projection_of_forall_eq fun b => h.derivative_projection b v

/-- The projection preserves the functional. -/
theorem apply_projection (v : V) : ℓ (projection ℓ c g v) = ℓ v := by
  rw [projection_apply, _root_.map_smul, map_sum]
  simp_rw [h.apply_derivative]
  exact card_inv_smul_sum_const (G := G) (ℓ v)

/-- The average is equivariant, at every point at which the maps `g a` satisfy the laws of an
action. -/
theorem average_apply {b : G} {v : V} (hv : ∀ a, g a (g b v) = g (a * b) v) :
    average ℓ c g (g b v) = derivative ℓ c g b (average ℓ c g v) := by
  rw [average, average, _root_.map_smul, map_sum]
  refine congrArg _ (Fintype.sum_equiv (Equiv.mulRight b) _ _ fun a => ?_)
  rw [Equiv.coe_mulRight, ← h.derivative_mul_apply, hv, mul_inv_rev, mul_inv_cancel_left]

omit h in
/-- At a fixed point the average is the projection. -/
theorem average_of_forall_eq {v : V} (hv : ∀ a, g a v = v) :
    average ℓ c g v = projection ℓ c g (v - c) := by
  simp_rw [average, projection_apply, hv]
  exact congrArg _ (Fintype.sum_equiv (Equiv.inv G) _ _ fun a => rfl)

omit [Fintype G] in
theorem derivative_inv_comp (a : G) :
    (derivative ℓ c g a⁻¹).comp (derivative ℓ c g a) = .id ℝ V := by
  rw [← h.derivative_mul, inv_mul_cancel, h.derivative_one]

/-- **The average is close to a translation**: `v ↦ ψ v - v` is `ε`-Lipschitz near `c`. -/
theorem exists_lipschitz_average {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ δ > 0, LipschitzOnWith ε (fun v => average ℓ c g v - (v - c))
      (Metric.ball c δ ∩ {v | 0 ≤ ℓ v}) := by
  have hd : ContDiffWithinAt ℝ 1 (fun v => average ℓ c g v - (v - c)) {v | 0 ≤ ℓ v} c :=
    ((ContDiffWithinAt.sum fun a _ =>
      (derivative ℓ c g a⁻¹).contDiff.contDiffAt.comp_contDiffWithinAt c
        ((h.contDiffWithinAt a).sub contDiffWithinAt_const)).const_smul _).sub
      (contDiffWithinAt_id.sub contDiffWithinAt_const)
  have hf : HasFDerivWithinAt (fun v => average ℓ c g v - (v - c)) (0 : V →L[ℝ] V)
      {v | 0 ≤ ℓ v} c := by
    have h1 := (HasFDerivWithinAt.fun_sum (u := Finset.univ) fun a _ =>
      (derivative ℓ c g a⁻¹).hasFDerivAt.hasFDerivWithinAt (s := univ) |>.comp c
        ((h.hasFDerivWithinAt a).sub_const c) (mapsTo_univ _ _)).const_smul
          (Fintype.card G : ℝ)⁻¹
    have h2 := h1.sub ((hasFDerivWithinAt_id c {v | 0 ≤ ℓ v}).sub_const c)
    refine h2.congr_fderiv ?_
    simp_rw [h.derivative_inv_comp]
    rw [sub_eq_zero]
    ext v
    simpa using card_inv_smul_sum_const (G := G) v
  obtain ⟨t, hst, p, hp⟩ := hd 1 le_rfl
  obtain ⟨δ, hδ, hδt⟩ := Metric.mem_nhdsWithin_iff.1 hst
  rw [insert_eq_of_mem h.center_mem] at hδt
  have hc : c ∈ Metric.ball c δ ∩ {v | 0 ≤ ℓ v} := ⟨Metric.mem_ball_self hδ, h.center_mem⟩
  have hp0 : p c 1 = 0 := by
    have h1 := ((hp.mono hδt).hasFDerivWithinAt one_ne_zero hc)
    have h2 := ((uniqueDiffWithinAt h.apply_center).inter' (inter_mem_nhdsWithin _
      (Metric.ball_mem_nhds c hδ))).mono (t := Metric.ball c δ ∩ {v | 0 ≤ ℓ v})
        (fun v hv => ⟨hv.2.2, hv.1⟩) |>.eq h1 (hf.mono inter_subset_right)
    simpa using h2
  obtain ⟨s, hs, hsL⟩ := HasFTaylorSeriesUpToOn.exists_lipschitzOnWith_of_nnNorm_lt
    (f := fun v => average ℓ c g v - (v - c)) (s := Metric.ball c δ ∩ {v | 0 ≤ ℓ v}) (x := c)
    (by rw [insert_eq_of_mem hc]; exact hp.mono hδt) ((convex_ball c δ).inter (convex_nonneg ℓ)) ε
    (by rw [hp0, nnNorm_zero]; exact hε)
  obtain ⟨δ', hδ', hs'⟩ := Metric.mem_nhdsWithin_iff.1 hs
  exact ⟨min δ δ', lt_min hδ hδ', hsL.mono fun v hv =>
    hs' ⟨Metric.ball_subset_ball (min_le_right _ _) hv.1,
      Metric.ball_subset_ball (min_le_left _ _) hv.1, hv.2⟩⟩

/-- **The fixed points near a point of the hyperplane.** There are an open neighbourhood `U` of `c`,
inside any given one, and `r > 0` such that `v ↦ P (v - c)` maps the points of `U ∩ {0 ≤ ℓ}` fixed
by `G` bijectively onto the vectors `w = P w` with `0 ≤ ℓ w` and `‖w‖ < r`, and expands distances by
a factor of at least `1/2`. By `HalfSpaceGerm.apply_projection` it carries `ℓ` to `ℓ`. -/
theorem exists_fixed_chart [CompleteSpace V] {N : Set V} (hN : N ∈ 𝓝 c) :
    ∃ U ⊆ N, IsOpen U ∧ c ∈ U ∧ ∃ r > 0,
      BijOn (fun v => projection ℓ c g (v - c)) (U ∩ {v | 0 ≤ ℓ v ∧ ∀ a, g a v = v})
        {w | projection ℓ c g w = w ∧ 0 ≤ ℓ w ∧ ‖w‖ < r} ∧
      ∀ v ∈ U ∩ {v | 0 ≤ ℓ v ∧ ∀ a, g a v = v}, ∀ v' ∈ U ∩ {v | 0 ≤ ℓ v ∧ ∀ a, g a v = v},
        ‖v - v'‖ ≤ 2 * ‖projection ℓ c g (v - c) - projection ℓ c g (v' - c)‖ := by
  set π := projection ℓ c g with hπ
  set e : V → V := fun v => average ℓ c g v - (v - c) with he
  set K : ℝ := ‖ContinuousLinearMap.id ℝ V - π‖ with hK
  have hK0 : 0 ≤ K := norm_nonneg _
  set ε : ℝ≥0 := ⟨(2 * (1 + K))⁻¹, by positivity⟩ with hε
  have hεv : (ε : ℝ) = (2 * (1 + K))⁻¹ := rfl
  have hεpos : 0 < ε := NNReal.coe_pos.1 (by rw [hεv]; positivity)
  have hε2 : (ε : ℝ) ≤ 1 / 2 := by
    rw [hεv, one_div]
    exact inv_anti₀ two_pos (by linarith)
  have hKε : K * ε ≤ 1 / 2 := by
    rw [hεv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  obtain ⟨δ₀, hδ₀, hL⟩ := h.exists_lipschitz_average hεpos
  -- the points at which the maps `g a` obey the laws of an action and stay near `c`
  obtain ⟨ρ, hρ, hρN⟩ := Metric.mem_nhds_iff.1 (inter_mem hN (Metric.ball_mem_nhds c hδ₀))
  have hev : ∀ᶠ v in 𝓝[{v | 0 ≤ ℓ v}] c, v ∈ Metric.ball c ρ ∧
      (∀ a, g a v ∈ Metric.ball c δ₀ ∩ {v | 0 ≤ ℓ v}) ∧ ∀ b a, g a (g b v) = g (a * b) v := by
    refine Eventually.and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds c hρ))
      ((eventually_all.2 fun a => ?_).and (eventually_all.2 fun b => eventually_all.2 fun a =>
        h.map_mul a b))
    exact (h.tendsto a).eventually (inter_comm _ _ ▸ inter_mem_nhdsWithin _
      (Metric.ball_mem_nhds c hδ₀))
  obtain ⟨σ₀, hσ₀, hσ₀e⟩ := Metric.mem_nhdsWithin_iff.1 hev
  obtain ⟨σ, hσ, hσσ, hσρ⟩ : ∃ σ > 0, σ ≤ σ₀ ∧ Metric.ball c σ ⊆ Metric.ball c ρ :=
    ⟨min σ₀ ρ, lt_min hσ₀ hρ, min_le_left _ _, Metric.ball_subset_ball (min_le_right _ _)⟩
  have hσe : ∀ v ∈ Metric.ball c σ ∩ {v | 0 ≤ ℓ v}, v ∈ Metric.ball c ρ ∧
      (∀ a, g a v ∈ Metric.ball c δ₀ ∩ {v | 0 ≤ ℓ v}) ∧ ∀ b a, g a (g b v) = g (a * b) v :=
    fun v hv => hσ₀e ⟨Metric.ball_subset_ball hσσ hv.1, hv.2⟩
  have hσδ : ∀ v ∈ Metric.ball c σ ∩ {v | 0 ≤ ℓ v}, v ∈ Metric.ball c δ₀ ∩ {v | 0 ≤ ℓ v} :=
    fun v hv => ⟨(hρN (hσe v hv).1).2, hv.2⟩
  have hLip : ∀ v ∈ Metric.ball c δ₀ ∩ {v | 0 ≤ ℓ v}, ∀ v' ∈ Metric.ball c δ₀ ∩ {v | 0 ≤ ℓ v},
      ‖e v - e v'‖ ≤ ε * ‖v - v'‖ := fun v hv v' hv' => by
    simpa only [dist_eq_norm] using hL.dist_le_mul v hv v' hv'
  -- the average is injective near `c`, with an inverse that is `2`-Lipschitz
  have hanti : ∀ v ∈ Metric.ball c δ₀ ∩ {v | 0 ≤ ℓ v}, ∀ v' ∈ Metric.ball c δ₀ ∩ {v | 0 ≤ ℓ v},
      ‖v - v'‖ ≤ 2 * ‖average ℓ c g v - average ℓ c g v'‖ := fun v hv v' hv' => by
    have h1 := hLip v hv v' hv'
    have h2 : v - v' = (average ℓ c g v - average ℓ c g v') - (e v - e v') := by
      simp only [he]
      abel
    have h3 := norm_sub_le (average ℓ c g v - average ℓ c g v') (e v - e v')
    rw [← h2] at h3
    have h4 := mul_le_mul_of_nonneg_right hε2 (norm_nonneg (v - v'))
    linarith
  have hr : 0 < σ / 2 := half_pos hσ
  have hπc : Continuous fun v => ‖π (v - c)‖ := by fun_prop
  have hfix : ∀ v ∈ (Metric.ball c σ ∩ {v | ‖π (v - c)‖ < σ / 2}) ∩
      {v | 0 ≤ ℓ v ∧ ∀ a, g a v = v}, ∀ v' ∈ (Metric.ball c σ ∩ {v | ‖π (v - c)‖ < σ / 2}) ∩
      {v | 0 ≤ ℓ v ∧ ∀ a, g a v = v}, ‖v - v'‖ ≤ 2 * ‖π (v - c) - π (v' - c)‖ :=
    fun v hv v' hv' => by
      have := hanti v (hσδ v ⟨hv.1.1, hv.2.1⟩) v' (hσδ v' ⟨hv'.1.1, hv'.2.1⟩)
      rwa [average_of_forall_eq hv.2.2, average_of_forall_eq hv'.2.2] at this
  refine ⟨Metric.ball c σ ∩ {v | ‖π (v - c)‖ < σ / 2}, ?_, ?_, ?_, σ / 2, hr, ?_, ?_⟩
  · exact fun v hv => (hρN (hσρ hv.1)).1
  · exact Metric.isOpen_ball.inter (isOpen_lt hπc continuous_const)
  · exact ⟨Metric.mem_ball_self hσ, by simpa using hr⟩
  · refine ⟨fun v hv => ⟨h.projection_projection _, ?_, hv.1.2⟩, fun v hv v' hv' hvv => ?_, ?_⟩
    · rw [h.apply_projection, _root_.map_sub, h.apply_center, sub_zero]
      exact hv.2.1
    · have := hfix v hv v' hv'
      rw [show π (v - c) = π (v' - c) from hvv, sub_self, norm_zero, mul_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    · rintro w ⟨hπw, hw0, hwr⟩
      -- the correction `u` in the kernel of the projection
      set s : Set V := Metric.closedBall 0 (σ / 2) ∩ {u | π u = 0} with hs
      have hsc : IsComplete s :=
        (Metric.isClosed_closedBall.inter (isClosed_eq π.continuous continuous_const)).isComplete
      have hsR : ∀ u ∈ s, c + w + u ∈ Metric.ball c σ ∩ {v | 0 ≤ ℓ v} := fun u hu => by
        have hu1 : ‖u‖ ≤ σ / 2 := mem_closedBall_zero_iff.1 hu.1
        refine ⟨?_, ?_⟩
        · rw [mem_ball_iff_norm, add_assoc, add_sub_cancel_left]
          linarith [norm_add_le w u]
        · have hu2 : ℓ u = 0 := by rw [← h.apply_projection, show projection ℓ c g u = 0 from hu.2,
            _root_.map_zero]
          rw [mem_ofPred_eq, _root_.map_add, _root_.map_add, h.apply_center, hu2]
          simpa using hw0
      set f : V → V := fun u => -((ContinuousLinearMap.id ℝ V - π) (e (c + w + u))) with hf
      have hec : e c = 0 := by simp [he, average, h.map_center]
      have hKe : ∀ x : V, ‖(ContinuousLinearMap.id ℝ V - π) x‖ ≤ K * ‖x‖ :=
        ContinuousLinearMap.le_opNorm _
      have hfs : MapsTo f s s := fun u hu => by
        refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
        · have h1 := hLip _ (hσδ _ (hsR u hu)) c ⟨Metric.mem_ball_self hδ₀, h.center_mem⟩
          rw [hec, sub_zero, add_assoc, add_sub_cancel_left] at h1
          have h2 : ‖w + u‖ ≤ σ :=
            (norm_add_le w u).trans (by linarith [mem_closedBall_zero_iff.1 hu.1])
          rw [norm_neg, add_assoc]
          calc _ ≤ K * ‖e (c + (w + u))‖ := hKe _
            _ ≤ K * (ε * ‖w + u‖) := by gcongr
            _ = K * ε * ‖w + u‖ := (mul_assoc _ _ _).symm
            _ ≤ 1 / 2 * σ := by gcongr
            _ = σ / 2 := by ring
        · simp only [hf, mem_ofPred_eq, _root_.map_neg, sub_apply,
            ContinuousLinearMap.id_apply, _root_.map_sub]
          rw [show π (π _) = π _ from h.projection_projection _, sub_self, neg_zero]
      have hfc : ContractingWith (1 / 2 : ℝ≥0) (hfs.restrict f s s) := by
        refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u u' => ?_⟩
        have h1 := hLip _ (hσδ _ (hsR u u.2)) _ (hσδ _ (hsR u' u'.2))
        rw [add_sub_add_left_eq_sub] at h1
        rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.val_restrict_apply, MapsTo.val_restrict_apply,
          dist_eq_norm, dist_eq_norm]
        have h2 : f u - f u' = -((ContinuousLinearMap.id ℝ V - π)
            (e (c + w + u) - e (c + w + u'))) := by
          simp only [hf, _root_.map_sub]
          abel
        rw [h2, norm_neg]
        calc _ ≤ K * ‖e (c + w + u) - e (c + w + u')‖ := hKe _
          _ ≤ K * (ε * ‖(u : V) - u'‖) := by gcongr
          _ = K * ε * ‖(u : V) - u'‖ := (mul_assoc _ _ _).symm
          _ ≤ 1 / 2 * ‖(u : V) - u'‖ := by gcongr
          _ = _ := by simp
      obtain ⟨u, hu, hfu, -⟩ := hfc.exists_fixedPoint' hsc hfs
        (x := 0) ⟨Metric.mem_closedBall_self hr.le, _root_.map_zero π⟩ (edist_ne_top _ _)
      have hπu : π u = 0 := hu.2
      have hvm := hsR u hu
      set v := c + w + u with hv
      have hvc : v - c = w + u := by rw [hv, add_assoc, add_sub_cancel_left]
      -- the average at `v` is fixed by the derivatives, so `v` is fixed by `G`
      have hav : π (average ℓ c g v) = average ℓ c g v := by
        have h1 : -((ContinuousLinearMap.id ℝ V - π) (average ℓ c g v - (v - c))) = u := hfu
        rw [hvc, sub_apply, ContinuousLinearMap.id_apply, _root_.map_sub,
          _root_.map_add, show π w = w from hπw, hπu, add_zero] at h1
        have h2 : π (average ℓ c g v) - average ℓ c g v = 0 := by
          have : π (average ℓ c g v) - average ℓ c g v + u = u := by
            conv_rhs => rw [← h1]
            abel
          simpa using this
        exact sub_eq_zero.1 h2
      have hgv : ∀ b, g b v = v := fun b => by
        have h1 : average ℓ c g (g b v) = average ℓ c g v := by
          rw [h.average_apply ((hσe v hvm).2.2 b), ← hav]
          exact h.derivative_projection b _
        have h2 := hanti _ ((hσe v hvm).2.1 b) _ (hσδ v hvm)
        rw [h1, sub_self, norm_zero, mul_zero] at h2
        exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
      have hπv : π (v - c) = w := by rw [hvc, _root_.map_add, hπu, add_zero]; exact hπw
      exact ⟨v, ⟨⟨hvm.1, by rwa [mem_ofPred_eq, hπv]⟩, hvm.2, hgv⟩, hπv⟩
  · exact hfix

/-- **The chart of the fixed points**: `HalfSpaceGerm.exists_fixed_chart` as an open embedding of
the fixed points near `c` into the half-space `0 ≤ ℓ` of the image of the projection. -/
theorem exists_isOpenEmbedding [CompleteSpace V] {N : Set V} (hN : N ∈ 𝓝 c) :
    ∃ U ⊆ N, IsOpen U ∧ c ∈ U ∧ ∃ j : ↥(U ∩ {v | 0 ≤ ℓ v ∧ ∀ a, g a v = v}) →
      {w : LinearMap.range (projection ℓ c g).toLinearMap | 0 ≤ ℓ w},
      IsOpenEmbedding j ∧ ∀ v, ℓ (j v).1 = ℓ v := by
  obtain ⟨U, hUN, hU, hcU, r, hr, hbij, hexp⟩ := h.exists_fixed_chart hN
  set S := U ∩ {v | 0 ≤ ℓ v ∧ ∀ a, g a v = v}
  let j : S → {w : LinearMap.range (projection ℓ c g).toLinearMap | 0 ≤ ℓ w} := fun v =>
    ⟨⟨projection ℓ c g (v - c), v - c, rfl⟩, (hbij.1 v.2).2.1⟩
  have hj : ∀ v : S, ((j v).1 : V) = projection ℓ c g (v - c) := fun _ => rfl
  have hanti : AntilipschitzWith 2 j := .of_le_mul_dist fun v v' => by
    rw [Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hj, hj]
    exact hexp v v.2 v' v'.2
  have hunif : UniformContinuous j := by
    refine UniformContinuous.subtype_mk (UniformContinuous.subtype_mk ?_ _) _
    exact (projection ℓ c g).uniformContinuous.comp
      (uniformContinuous_subtype_val.sub uniformContinuous_const)
  refine ⟨U, hUN, hU, hcU, j, ⟨(hanti.isUniformEmbedding hunif).isEmbedding, ?_⟩, fun v => ?_⟩
  · have : range j = {w | ‖(w.1 : V)‖ < r} := by
      ext w
      refine ⟨fun ⟨v, hv⟩ => hv ▸ (hbij.1 v.2).2.2, fun hw => ?_⟩
      obtain ⟨u, hu⟩ : ∃ u, projection ℓ c g u = w.1.1 := w.1.2
      have hw' : (w.1 : V) ∈ {w | projection ℓ c g w = w ∧ 0 ≤ ℓ w ∧ ‖w‖ < r} :=
        ⟨by rw [← hu]; exact h.projection_projection u, w.2, hw⟩
      obtain ⟨v, hv, hvw⟩ := hbij.surjOn hw'
      exact ⟨⟨v, hv⟩, Subtype.ext (Subtype.ext hvw)⟩
    rw [this]
    exact isOpen_lt (continuous_subtype_val.comp continuous_subtype_val).norm continuous_const
  · rw [hj, h.apply_projection, _root_.map_sub, h.apply_center, sub_zero]

end HalfSpaceGerm

/-- **Half-spaces of finite-dimensional spaces**: a nonzero linear functional on a
finite-dimensional space is the first coordinate for a suitable linear isomorphism with `ℝᵏ⁺¹`. -/
theorem exists_continuousLinearEquiv_apply_zero {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {l : W →ₗ[ℝ] ℝ} (hl : l ≠ 0) :
    ∃ (k : ℕ) (e : W ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1))), ∀ w, e w 0 = l w := by
  obtain ⟨w₀, hw₀⟩ : ∃ w, l w = 1 := LinearMap.surjective hl 1
  have hdim := l.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (LinearMap.surjective hl), finrank_top, Module.finrank_self,
    add_comm] at hdim
  let f := LinearEquiv.ofFinrankEq (LinearMap.ker l) (Fin (Module.finrank ℝ (LinearMap.ker l)) → ℝ)
    (Module.finrank_fin_fun ℝ).symm
  let q : W →ₗ[ℝ] LinearMap.ker l := (LinearMap.id - l.smulRight w₀).codRestrict _ fun w => by
    simp [hw₀]
  have hq : ∀ w, (q w : W) = w - l w • w₀ := fun _ => rfl
  let T : W →ₗ[ℝ] Fin (Module.finrank ℝ (LinearMap.ker l) + 1) → ℝ :=
    LinearMap.pi (Fin.cons l fun i => LinearMap.proj i ∘ₗ f.toLinearMap ∘ₗ q)
  have hT0 : ∀ w, T w 0 = l w := fun _ => rfl
  have hTs : ∀ w i, T w (Fin.succ i) = f (q w) i := fun _ _ => rfl
  have hinj : Function.Injective T := (injective_iff_map_eq_zero _).2 fun w hw => by
    have h0 : l w = 0 := by rw [← hT0, hw, Pi.zero_apply]
    have h1 : f (q w) = 0 := funext fun i => by rw [← hTs, hw, Pi.zero_apply, Pi.zero_apply]
    have h2 := hq w
    rwa [f.map_eq_zero_iff.1 h1, h0, zero_smul, sub_zero, ZeroMemClass.coe_zero, eq_comm] at h2
  let e := LinearEquiv.ofInjectiveOfFinrankEq T hinj 
    (by rw [Module.finrank_fin_fun, hdim])
  exact ⟨_, (e.trans (WithLp.linearEquiv 2 ℝ _).symm).toContinuousLinearEquiv, hT0⟩

end TopComb
