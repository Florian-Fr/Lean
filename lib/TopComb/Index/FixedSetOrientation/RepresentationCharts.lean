module

public import TopComb.Index.OrbitDegree.CoefficientTransport
public import TopComb.Index.OrbitDegree.TypeSum
public import TopComb.Index.OrbitDegreeCorollaries.ChainCoefficients

/-!
# Charts of a locally linear action with one representation

Let a subgroup `H` of `G` act on `M`, and let `T` be an orthogonal representation of `H`. An
equivariant open embedding of `T` into `M` is called a chart of `M` with the representation `T`. Two
such charts whose images meet in a point of the fixed set `M^H` agree near this point up to
equivariant open embeddings of `T`. If the action is locally linear and `M^H` is connected, all
points of `M^H` have charts with the same representation.

* `TopComb.OrbitDegree.IsRepChart`: the charts;
* `TopComb.OrbitDegree.IsRepChart.exists_transition`: the change of the charts;
* `TopComb.OrbitDegree.IsRepChart.exists_of_isPreconnected`: charts with the same representation.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module MulAction

namespace TopComb.OrbitDegree

variable {G : Type*} [Group G] {M T T' : Type} [TopologicalSpace M] [MulAction G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [NormedAddCommGroup T'] [InnerProductSpace ℝ T']
  {H : Subgroup G} {θ : H →* (T ≃ₗᵢ[ℝ] T)} {θ' : H →* (T' ≃ₗᵢ[ℝ] T')}

/-- **A chart with the representation `θ`**: an equivariant open embedding. -/
structure IsRepChart (θ : H →* (T ≃ₗᵢ[ℝ] T)) (e : C(T, M)) : Prop where
  isOpenEmbedding : IsOpenEmbedding e
  apply_rep : ∀ (k : H) t, e (θ k t) = (k : G) • e t

namespace IsRepChart

variable {e : C(T, M)} {e' : C(T', M)}

/-- The chart as a linear chart at the image of the origin. -/
def tube (h : IsRepChart θ e) : LinearTube M T H (e 0) where
  rep := θ
  e := e
  isOpenEmbedding := h.isOpenEmbedding
  apply_zero := rfl
  apply_smul := h.apply_rep

/-- The chart of the fixed set. -/
def fixedChart (h : IsRepChart θ e) : C(fixedVec θ ⊤, fixedSubMulAction H M) where
  toFun u := ⟨e u, fun k hk => by rw [← h.apply_rep ⟨k, hk⟩, u.2 _ (Subgroup.mem_top _)]⟩
  continuous_toFun := by fun_prop

theorem coe_fixedChart (h : IsRepChart θ e) (u : fixedVec θ ⊤) : (h.fixedChart u : M) = e u := rfl

theorem isOpenEmbedding_fixedChart (h : IsRepChart θ e) : IsOpenEmbedding h.fixedChart :=
  h.tube.isOpenEmbedding_fix

/-- A linear chart is a chart with its representation. -/
theorem of_tube {a : M} (τ : LinearTube M T H a) : IsRepChart τ.rep τ.e :=
  ⟨τ.isOpenEmbedding, τ.apply_smul⟩

/-- **The change of the charts.** If the images of `u` and `u'` are equal, two fixed vectors, the
charts agree near these points up to equivariant open embeddings. -/
theorem exists_transition (h : IsRepChart θ e) (h' : IsRepChart θ' e') {u : fixedVec θ ⊤}
    {u' : fixedVec θ' ⊤} (hu : e u = e' u') :
    ∃ (i : C(T, T)) (k : C(T, T')), IsOpenEmbedding i ∧ IsOpenEmbedding k ∧
      (∀ g t, i (θ g t) = θ g (i t)) ∧ (∀ g t, k (θ g t) = θ' g (k t)) ∧ i 0 = u ∧ k 0 = u' ∧
        e.comp i = e'.comp k := by
  have h₁ : e ⁻¹' range e' ∈ 𝓝 (u : T) :=
    (h'.isOpenEmbedding.isOpen_range.preimage e.continuous).mem_nhds ⟨u', hu.symm⟩
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp h₁
  let i : C(T, T) := ⟨fun t => u + shrink T r t, by fun_prop⟩
  have hi : IsOpenEmbedding i :=
    (Homeomorph.addLeft (u : T)).isOpenEmbedding.comp (isOpenEmbedding_shrink hr)
  have hie (g : H) (t : T) : i (θ g t) = θ g (i t) := by
    change (u : T) + shrink T r (θ g t) = θ g (u + shrink T r t)
    rw [map_add, u.2 g (Subgroup.mem_top g), shrink_apply, shrink_apply, map_smul,
      LinearIsometryEquiv.norm_map]
  have hir (t : T) : e (i t) ∈ range e' := hr' (by
    rw [mem_ball_iff_norm']
    change ‖(u : T) - (u + shrink T r t)‖ < r
    rw [sub_add_cancel_left, norm_neg]
    exact norm_shrink_lt hr t)
  let q := h'.isOpenEmbedding.isEmbedding.toHomeomorph
  let k : C(T, T') := ⟨fun t => q.symm ⟨e (i t), hir t⟩, by fun_prop⟩
  have hk (t : T) : e' (k t) = e (i t) := congrArg Subtype.val (q.apply_symm_apply ⟨e (i t), hir t⟩)
  have hik : (e' ∘ k : T → M) = e ∘ i := funext hk
  have hi₀ : i 0 = u := by
    change (u : T) + shrink T r 0 = u
    rw [shrink_zero, add_zero]
  refine ⟨i, k, hi, .of_comp _ h'.isOpenEmbedding (hik ▸ h.isOpenEmbedding.comp hi), hie,
    fun g t => h'.isOpenEmbedding.injective ?_, hi₀, h'.isOpenEmbedding.injective ?_,
    ContinuousMap.ext fun t => (hk t).symm⟩
  · rw [hk, hie, h.apply_rep, h'.apply_rep, hk]
  · rw [hk, hi₀, hu]

/-- **Charts with the same representation.** If the action is locally linear, and if the fixed set
of `H` is connected and contains a point in the image of a chart with the representation `θ`, all
points of the fixed set are images of fixed vectors under such charts. -/
theorem exists_of_isPreconnected (hM : IsLocallyLinear G M)
    (hH : IsPreconnected (fixedSubMulAction H M : Set M)) (h : IsRepChart θ e)
    (x : fixedSubMulAction H M) :
    ∃ (e₁ : C(T, M)) (h₁ : IsRepChart θ e₁) (u : fixedVec θ ⊤), h₁.fixedChart u = x := by
  have : PreconnectedSpace (fixedSubMulAction H M) := isPreconnected_iff_preconnectedSpace.mp hH
  let S : Set (fixedSubMulAction H M) :=
    {x | ∃ (e₁ : C(T, M)) (h₁ : IsRepChart θ e₁) (u : fixedVec θ ⊤), h₁.fixedChart u = x}
  suffices hS : S = univ from hS.ge (mem_univ x)
  refine IsClopen.eq_univ ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun y hy => ?_),
    isOpen_iff_mem_nhds.mpr ?_⟩ ⟨_, e, h, 0, rfl⟩
  · obtain ⟨T', _, _, _, ⟨τ⟩⟩ := hM.exists_linearTube H y y.2
    have h' := of_tube τ
    have hy' : h'.fixedChart 0 = y := Subtype.ext τ.apply_zero
    refine Filter.mem_of_superset (h'.isOpenEmbedding_fixedChart.isOpen_range.mem_nhds ⟨0, hy'⟩) ?_
    rintro _ ⟨v, rfl⟩ ⟨e₁, h₁, u, hu⟩
    obtain ⟨i, k, -, hk, -, hke, -, hk₀, -⟩ := h₁.exists_transition h' (congrArg Subtype.val hu)
    -- move the chart to the centre
    let e₂ : C(T, M) := ⟨fun t => τ.e (k t - v), by fun_prop⟩
    have h₂ : IsRepChart θ e₂ := by
      refine ⟨τ.isOpenEmbedding.comp ((Homeomorph.subRight (v : T')).isOpenEmbedding.comp hk),
        fun g t => ?_⟩
      change τ.e (k (θ g t) - v) = (g : G) • τ.e (k t - v)
      rw [← τ.apply_smul, map_sub (τ.rep g), hke, v.2 g (Subgroup.mem_top g)]
    refine hy ⟨e₂, h₂, 0, Subtype.ext ?_⟩
    change τ.e (k 0 - v) = y
    rw [hk₀, sub_self, τ.apply_zero]
  · rintro _ ⟨e₁, h₁, u, rfl⟩
    refine Filter.mem_of_superset (h₁.isOpenEmbedding_fixedChart.isOpen_range.mem_nhds ⟨u, rfl⟩) ?_
    rintro _ ⟨v, rfl⟩
    exact ⟨e₁, h₁, v, rfl⟩

end IsRepChart

end TopComb.OrbitDegree
