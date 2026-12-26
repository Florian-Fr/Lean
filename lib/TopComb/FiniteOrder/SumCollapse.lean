module

public import TauCeti.Geometry.Manifold.ConnectedSum.Topology
public import TopComb.Cech.OrientationCovering

@[expose] public section

/-!
# The collapse maps of a connected sum

Let `e₁ : E → M` and `e₂ : E → N` be balls, and let `M # N` be the union of `M ∖ e₁(0)` and
`N ∖ e₂(0)`, where `e₁(v)` is identified with `e₂(v / ‖v‖²)`. The collapse `M # N → M` is the
inclusion on `M ∖ e₁(0)`, and it maps `N ∖ e₂(0)` to the ball `e₁(E)`, by `e₂(w) ↦ e₁(w / ‖w‖²)` and
`y ↦ e₁(0)` for the points `y` outside of `e₂(E)`. There is a similar collapse `M # N → N`.

* `TopComb.FiniteOrder.sphereInversion`: the inversion `v ↦ v / ‖v‖²` of `E ∪ {∞}`;
* `TopComb.FiniteOrder.collapseLeft`, `TopComb.FiniteOrder.collapseRight`: the collapse maps;
* `TopComb.FiniteOrder.openCollapse_collapseRight`: followed by the collapses `M → E ∪ {∞}` and
  `N → E ∪ {∞}` onto the balls, they differ by the inversion.
-/

noncomputable section

open Set Function Topology TauCeti EuclideanGeometry OnePoint TopologicalSpace
open TauCeti.ConnectedSum TopComb.Cech

namespace TopComb.FiniteOrder

section Inversion

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The map `v ↦ v / ‖v‖²` from `E ∪ {∞}` to `E`, with `∞ ↦ 0`. -/
def pointInversion (z : OnePoint E) : E := z.elim 0 (inversion 0 1)

@[simp]
theorem pointInversion_infty : pointInversion (∞ : OnePoint E) = 0 := rfl

@[simp]
theorem pointInversion_coe (v : E) : pointInversion (v : OnePoint E) = inversion 0 1 v := rfl

theorem norm_inversion_zero_one (v : E) : ‖inversion 0 1 v‖ = ‖v‖⁻¹ := by
  have h := dist_inversion_center (0 : E) v 1
  rwa [dist_zero_right, dist_zero_right, one_pow, one_div] at h

theorem inversion_ne_zero {v : E} (hv : v ≠ 0) : inversion 0 1 v ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_inversion_zero_one]
  exact inv_ne_zero (norm_ne_zero_iff.2 hv)

open Classical in
/-- **The inversion** `v ↦ v / ‖v‖²` of the sphere `E ∪ {∞}`, which exchanges `0` and `∞`. -/
def inversionFun (z : OnePoint E) : OnePoint E :=
  if z = ((0 : E) : OnePoint E) then ∞ else (pointInversion z : E)

theorem inversionFun_zero : inversionFun ((0 : E) : OnePoint E) = ∞ := ite_eq_left rfl

theorem inversionFun_infty : inversionFun (∞ : OnePoint E) = ((0 : E) : OnePoint E) :=
  ite_eq_right (OnePoint.infty_ne_coe _)

theorem inversionFun_coe {v : E} (hv : v ≠ 0) :
    inversionFun (v : OnePoint E) = (inversion 0 1 v : E) :=
  ite_eq_right (OnePoint.coe_injective.ne hv)

theorem inversionFun_inversionFun (z : OnePoint E) : inversionFun (inversionFun z) = z := by
  induction z using OnePoint.rec with
  | infty => rw [inversionFun_infty, inversionFun_zero]
  | coe v =>
    by_cases hv : v = 0
    · rw [hv, inversionFun_zero, inversionFun_infty]
    · rw [inversionFun_coe hv, inversionFun_coe (inversion_ne_zero hv),
        inversion_inversion _ one_ne_zero]

variable [ProperSpace E]

theorem continuousOn_pointInversion :
    ContinuousOn (pointInversion : OnePoint E → E) {((0 : E) : OnePoint E)}ᶜ := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  induction z using OnePoint.rec with
  | infty =>
    refine continuousAt_infty'.2 ?_
    rw [Filter.coclosedCompact_eq_cocompact, pointInversion_infty,
      tendsto_zero_iff_norm_tendsto_zero]
    exact ((tendsto_inv_atTop_zero.comp (tendsto_norm_cocompact_atTop (E := E)))).congr fun v ↦
      (norm_inversion_zero_one v).symm
  | coe v =>
    have hv : v ≠ 0 := fun h ↦ hz (h ▸ rfl)
    refine continuousAt_coe.2 ?_
    exact (continuousOn_const.inversion continuousOn_const continuousOn_id fun _ ↦ id :
      ContinuousOn (inversion (0 : E) 1) {0}ᶜ).continuousAt (isOpen_compl_singleton.mem_nhds hv)

theorem continuous_inversionFun : Continuous (inversionFun : OnePoint E → OnePoint E) := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  by_cases hz : z = ((0 : E) : OnePoint E)
  · subst hz
    refine continuousAt_coe.2 ?_
    rw [ContinuousAt, comp_apply, inversionFun_zero]
    have h1 : Filter.Tendsto (fun v : E ↦ inversion 0 1 v) (𝓝[≠] 0) (Filter.cocompact E) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      exact (tendsto_norm_nhdsNE_zero.inv_tendsto_nhdsGT_zero).congr fun v ↦
        (norm_inversion_zero_one v).symm
    rw [← nhdsNE_sup_pure (0 : E), Filter.tendsto_sup]
    constructor
    · have h2 := tendsto_coe_infty (X := E)
      rw [Filter.coclosedCompact_eq_cocompact] at h2
      refine (h2.comp h1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv using (inversionFun_coe hv).symm
    · exact (Filter.tendsto_pure_pure _ _).mono_right (by
        rw [comp_apply, inversionFun_zero]
        exact pure_le_nhds _)
  · refine ((continuous_coe.comp_continuousOn continuousOn_pointInversion).continuousAt
      (isOpen_compl_singleton.mem_nhds hz)).congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with y hy using (ite_eq_right hy).symm

variable (E) in
/-- The inversion as a homeomorphism of `E ∪ {∞}`. -/
def sphereInversion : OnePoint E ≃ₜ OnePoint E where
  toFun := inversionFun
  invFun := inversionFun
  left_inv := inversionFun_inversionFun
  right_inv := inversionFun_inversionFun
  continuous_toFun := continuous_inversionFun
  continuous_invFun := continuous_inversionFun

end Inversion

section Collapse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M N : Type}
  {e₁ : E → M} {e₂ : E → N}

variable (e₁ e₂) in
/-- The map `N → M` with `e₂(w) ↦ e₁(w / ‖w‖²)` and `y ↦ e₁(0)` outside of the ball `e₂(E)`. -/
def flipBall (y : N) : M := e₁ (pointInversion (openCollapse e₂ y))

theorem flipBall_apply (he₂ : Injective e₂) (w : E) :
    flipBall e₁ e₂ (e₂ w) = e₁ (inversion 0 1 w) := by
  rw [flipBall, openCollapse_apply he₂, pointInversion_coe]

theorem flipBall_of_notMem {y : N} (hy : y ∉ range e₂) : flipBall e₁ e₂ y = e₁ 0 := by
  rw [flipBall, openCollapse_of_notMem hy, pointInversion_infty]

theorem flipBall_mem_range (y : N) : flipBall e₁ e₂ y ∈ range e₁ := mem_range_self _

omit [InnerProductSpace ℝ E] in
theorem openCollapse_eq_zero_iff (he₂ : Injective e₂) {y : N} :
    openCollapse e₂ y = ((0 : E) : OnePoint E) ↔ y = e₂ 0 := by
  by_cases hy : y ∈ range e₂
  · obtain ⟨w, rfl⟩ := hy
    rw [openCollapse_apply he₂, OnePoint.coe_eq_coe, he₂.eq_iff]
  · rw [openCollapse_of_notMem hy]
    exact iff_of_false (OnePoint.infty_ne_coe _) fun h ↦ hy ⟨0, h.symm⟩

variable [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]

omit [T2Space M] in
theorem continuous_flipBall [ProperSpace E] (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) :
    Continuous fun y : puncture e₂ ↦ flipBall e₁ e₂ y :=
  h₁.continuous.comp (continuousOn_pointInversion.comp_continuous
    ((continuous_openCollapse h₂).comp continuous_subtype_val) fun y ↦
      fun h ↦ mem_puncture.1 y.2 ((openCollapse_eq_zero_iff h₂.injective).1 h))

variable [ProperSpace E] (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂)

/-- **The collapse** `M # N → M`. -/
def collapseLeft : C(ConnectedSum e₁ e₂, M) where
  toFun := lift (fun x ↦ (x : M)) (fun y ↦ flipBall e₁ e₂ y) fun v _ _ _ ↦ by
    rw [flipBall_apply h₂.injective, inversion_inversion _ one_ne_zero]
  continuous_toFun := continuous_lift _ _ _ continuous_subtype_val (continuous_flipBall h₁ h₂)

/-- **The collapse** `M # N → N`. -/
def collapseRight : C(ConnectedSum e₁ e₂, N) where
  toFun := lift (fun x ↦ flipBall e₂ e₁ x) (fun y ↦ (y : N)) fun _ _ _ _ ↦
    flipBall_apply h₁.injective _
  continuous_toFun := continuous_lift _ _ _ (continuous_flipBall h₂ h₁) continuous_subtype_val

@[simp]
theorem collapseLeft_inl (x : puncture e₁) : collapseLeft h₁ h₂ (inl e₁ e₂ x) = x := lift_inl ..

@[simp]
theorem collapseLeft_inr (y : puncture e₂) :
    collapseLeft h₁ h₂ (inr e₁ e₂ y) = flipBall e₁ e₂ y := lift_inr ..

@[simp]
theorem collapseRight_inl (x : puncture e₁) :
    collapseRight h₁ h₂ (inl e₁ e₂ x) = flipBall e₂ e₁ x := lift_inl ..

@[simp]
theorem collapseRight_inr (y : puncture e₂) : collapseRight h₁ h₂ (inr e₁ e₂ y) = y := lift_inr ..

omit [ProperSpace E] in
theorem mem_range_inl_or_inr (z : ConnectedSum e₁ e₂) :
    z ∈ range (inl e₁ e₂) ∨ z ∈ range (inr e₁ e₂) :=
  (range_inl_union_range_inr e₁ e₂).ge (mem_univ z)

include h₁ h₂

omit [ProperSpace E] in
theorem inl_mem_range_inr_iff {x : puncture e₁} :
    inl e₁ e₂ x ∈ range (inr e₁ e₂) ↔ (x : M) ∈ range e₁ := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨v, -, hv, -⟩ := (inl_eq_inr_iff h₁.injective h₂.injective).1 hy.symm
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    have hv₀ : v ≠ 0 := fun h ↦ mem_puncture.1 x.2 (by rw [← hv, h])
    exact ⟨⟨e₂ (inversion 0 1 v), apply_inversion_mem_puncture h₂.injective hv₀⟩,
      ((inl_eq_inr_iff h₁.injective h₂.injective).2 ⟨v, hv₀, hv, rfl⟩).symm⟩

omit [ProperSpace E] in
theorem inr_mem_range_inl_iff {y : puncture e₂} :
    inr e₁ e₂ y ∈ range (inl e₁ e₂) ↔ (y : N) ∈ range e₂ := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨v, -, -, hv⟩ := (inl_eq_inr_iff h₁.injective h₂.injective).1 hx
    exact ⟨_, hv⟩
  · rintro ⟨w, hw⟩
    have hw₀ : w ≠ 0 := fun h ↦ mem_puncture.1 y.2 (by rw [← hw, h])
    exact ⟨⟨e₁ (inversion 0 1 w), apply_inversion_mem_puncture h₁.injective hw₀⟩,
      (inl_eq_inr_iff h₁.injective h₂.injective).2 ⟨inversion 0 1 w, inversion_ne_zero hw₀, rfl,
        by rw [inversion_inversion _ one_ne_zero, hw]⟩⟩

/-- The preimage of the ball `e₁(E)` under the collapse to `M` is the image of `N ∖ e₂(0)`. -/
theorem collapseLeft_mem_range_iff {z : ConnectedSum e₁ e₂} :
    collapseLeft h₁ h₂ z ∈ range e₁ ↔ z ∈ range (inr e₁ e₂) := by
  rcases mem_range_inl_or_inr z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · rw [collapseLeft_inl, inl_mem_range_inr_iff h₁ h₂]
  · exact iff_of_true (by rw [collapseLeft_inr]; exact flipBall_mem_range _) (mem_range_self _)

/-- The preimage of the ball `e₂(E)` under the collapse to `N` is the image of `M ∖ e₁(0)`. -/
theorem collapseRight_mem_range_iff {z : ConnectedSum e₁ e₂} :
    collapseRight h₁ h₂ z ∈ range e₂ ↔ z ∈ range (inl e₁ e₂) := by
  rcases mem_range_inl_or_inr z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact iff_of_true (by rw [collapseRight_inl]; exact flipBall_mem_range _) (mem_range_self _)
  · rw [collapseRight_inr, inr_mem_range_inl_iff h₁ h₂]

/-- **The two collapses to the sphere** `E ∪ {∞}` differ by the inversion. -/
theorem openCollapse_collapseRight (z : ConnectedSum e₁ e₂) :
    openCollapse e₂ (collapseRight h₁ h₂ z) =
      sphereInversion E (openCollapse e₁ (collapseLeft h₁ h₂ z)) := by
  change _ = inversionFun _
  rcases mem_range_inl_or_inr z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · rw [collapseLeft_inl, collapseRight_inl]
    by_cases hx : (x : M) ∈ range e₁
    · obtain ⟨v, hv⟩ := hx
      have hv₀ : v ≠ 0 := fun h ↦ mem_puncture.1 x.2 (by rw [← hv, h])
      rw [← hv, flipBall_apply h₁.injective, openCollapse_apply h₁.injective,
        openCollapse_apply h₂.injective, inversionFun_coe hv₀]
    · rw [flipBall_of_notMem hx, openCollapse_of_notMem hx, openCollapse_apply h₂.injective,
        inversionFun_infty]
  · rw [collapseLeft_inr, collapseRight_inr]
    by_cases hy : (y : N) ∈ range e₂
    · obtain ⟨w, hw⟩ := hy
      have hw₀ : w ≠ 0 := fun h ↦ mem_puncture.1 y.2 (by rw [← hw, h])
      rw [← hw, flipBall_apply h₂.injective, openCollapse_apply h₁.injective,
        openCollapse_apply h₂.injective, inversionFun_coe (inversion_ne_zero hw₀),
        inversion_inversion _ one_ne_zero]
    · rw [flipBall_of_notMem hy, openCollapse_of_notMem hy, openCollapse_apply h₁.injective,
        inversionFun_zero]

end Collapse

end TopComb.FiniteOrder
