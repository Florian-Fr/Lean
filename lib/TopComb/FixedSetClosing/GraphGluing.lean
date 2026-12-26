module

public import TopComb.CircleBoundaryIndex.OpenGluing
public import TopComb.TransformationGroups.SphereInvolutions.Graft

@[expose] public section

/-!
# The union of two manifolds along an open subset

Let `f` be a diffeomorphism of an open subset `Ω` of `X₂` onto an open subset of the open set
`O ⊆ X₁`. If the graph of `f` is closed in `O × X₂`, then the union `O ∪_f X₂` is a Hausdorff
manifold.

* `TopComb.FixedSetClosing.IsOpenGluing`: a manifold `Y` is the union of `O` and `X₂`;
* `TopComb.FixedSetClosing.exists_isOpenGluing`: the union exists.
-/

noncomputable section

open Set Function Topology Manifold TauCeti

open scoped ContDiff Manifold

namespace TopComb.FixedSetClosing

section Topology

variable {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]

/-- **The union of two spaces along open subsets** whose identification `φ` has a closed graph. -/
theorem exists_openUnion [T2Space X₁] [T2Space X₂] (φ : OpenPartialHomeomorph X₁ X₂)
    (hφ : IsClosed {p : X₁ × X₂ | p.1 ∈ φ.source ∧ φ p.1 = p.2}) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (s₁ : X₁ → Y) (s₂ : X₂ → Y), T2Space Y ∧
      IsOpenEmbedding s₁ ∧ IsOpenEmbedding s₂ ∧ (∀ z, z ∈ range s₁ ∨ z ∈ range s₂) ∧
      ∀ x y, s₁ x = s₂ y ↔ x ∈ φ.source ∧ φ x = y := by
  classical
  let Y : Type := X₁ ⊕ {y : X₂ // y ∉ φ.target}
  let s₁ : X₁ → Y := Sum.inl
  let s₂ : X₂ → Y := fun y ↦ if h : y ∈ φ.target then .inl (φ.symm y) else .inr ⟨y, h⟩
  let _ : TopologicalSpace Y :=
    TopologicalSpace.coinduced s₁ inferInstance ⊔ TopologicalSpace.coinduced s₂ inferInstance
  have ho : ∀ U : Set Y, IsOpen U ↔ IsOpen (s₁ ⁻¹' U) ∧ IsOpen (s₂ ⁻¹' U) := fun U ↦ Iff.rfl
  have i₁ : Injective s₁ := Sum.inl_injective
  have e₂ : ∀ y ∈ φ.target, s₂ y = s₁ (φ.symm y) := fun y hy ↦ dite_eq_left hy
  have n₂ : ∀ y (hy : y ∉ φ.target), s₂ y = .inr ⟨y, hy⟩ := fun y hy ↦ dite_eq_right hy
  have hs : ∀ x y, s₁ x = s₂ y ↔ x ∈ φ.source ∧ φ x = y := fun x y ↦ by
    by_cases hy : y ∈ φ.target
    · rw [e₂ y hy]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [i₁ h]
        exact ⟨φ.map_target hy, φ.right_inv hy⟩
      · rw [← h.2, φ.left_inv h.1]
    · rw [n₂ y hy]
      exact ⟨fun h ↦ (Sum.inl_ne_inr h).elim, fun h ↦ (hy (h.2 ▸ φ.map_source h.1)).elim⟩
  have i₂ : Injective s₂ := fun y y' h ↦ by
    by_cases hy : y ∈ φ.target
    · rw [e₂ y hy] at h
      rw [← ((hs _ _).1 h).2, φ.right_inv hy]
    · by_cases hy' : y' ∈ φ.target
      · rw [e₂ y' hy'] at h
        rw [← ((hs _ _).1 h.symm).2, φ.right_inv hy']
      · rw [n₂ y hy, n₂ y' hy'] at h
        exact congrArg Subtype.val (Sum.inr_injective h)
  have c₁ : Continuous s₁ := continuous_def.2 fun U hU ↦ ((ho U).1 hU).1
  have c₂ : Continuous s₂ := continuous_def.2 fun U hU ↦ ((ho U).1 hU).2
  have o₁ : IsOpenMap s₁ := fun U hU ↦ by
    refine (ho _).2 ⟨by rwa [preimage_image_eq _ i₁], ?_⟩
    have : s₂ ⁻¹' (s₁ '' U) = φ.target ∩ φ.symm ⁻¹' U := by
      ext y
      refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun ⟨hy, hx⟩ ↦ ⟨_, hx, (e₂ y hy).symm⟩⟩
      obtain ⟨h1, h2⟩ := (hs x y).1 hxy
      rw [← h2]
      exact ⟨φ.map_source h1, by rwa [mem_preimage, φ.left_inv h1]⟩
    rw [this]
    exact φ.symm.isOpen_inter_preimage hU
  have o₂ : IsOpenMap s₂ := fun U hU ↦ by
    refine (ho _).2 ⟨?_, by rwa [preimage_image_eq _ i₂]⟩
    have : s₁ ⁻¹' (s₂ '' U) = φ.source ∩ φ ⁻¹' U := by
      ext x
      refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ⟨_, hy, ((hs x _).2 ⟨hx, rfl⟩).symm⟩⟩
      obtain ⟨h1, h2⟩ := (hs x y).1 hxy.symm
      exact ⟨h1, by rwa [mem_preimage, h2]⟩
    rw [this]
    exact φ.isOpen_inter_preimage hU
  have E₁ : IsOpenEmbedding s₁ := .of_continuous_injective_isOpenMap c₁ i₁ o₁
  have E₂ : IsOpenEmbedding s₂ := .of_continuous_injective_isOpenMap c₂ i₂ o₂
  have hc : ∀ z, z ∈ range s₁ ∨ z ∈ range s₂ := by
    rintro (x | ⟨y, hy⟩)
    · exact .inl ⟨x, rfl⟩
    · exact .inr ⟨y, n₂ y hy⟩
  have key : ∀ x y, s₁ x ≠ s₂ y → ∃ U V : Set Y, IsOpen U ∧ IsOpen V ∧ s₁ x ∈ U ∧ s₂ y ∈ V ∧
      Disjoint U V := fun x y hxy ↦ by
    have h1 : (x, y) ∈ {p : X₁ × X₂ | p.1 ∈ φ.source ∧ φ p.1 = p.2}ᶜ := fun h ↦
      hxy ((hs x y).2 h)
    obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := isOpen_prod_iff.1 hφ.isOpen_compl x y h1
    refine ⟨s₁ '' U, s₂ '' V, o₁ U hU, o₂ V hV, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, ?_⟩
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x', hx', rfl⟩ ⟨y', hy', h⟩
    exact hUV (mk_mem_prod hx' hy') ((hs x' y').1 h.symm)
  have hT : ∀ {X : Type} [TopologicalSpace X] [T2Space X] {s : X → Y}, IsOpenEmbedding s →
      ∀ x y, s x ≠ s y → ∃ U V : Set Y, IsOpen U ∧ IsOpen V ∧ s x ∈ U ∧ s y ∈ V ∧
        Disjoint U V := fun {X _ _ s} E x y hxy ↦ by
    obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation (ne_of_apply_ne s hxy)
    exact ⟨s '' U, s '' V, E.isOpenMap U hU, E.isOpenMap V hV, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩,
      (disjoint_image_iff E.injective).2 hUV⟩
  refine ⟨Y, inferInstance, s₁, s₂, ⟨fun a b hab ↦ ?_⟩, E₁, E₂, hc, hs⟩
  rcases hc a with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases hc b with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact hT E₁ x y hab
  · exact key x y hab
  · obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := key y x hab.symm
    exact ⟨V, U, hV, hU, hy, hx, hUV.symm⟩
  · exact hT E₂ x y hab

end Topology

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X₁ X₂ Y : Type} [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y]
  [ChartedSpace E X₁] [ChartedSpace E X₂] [ChartedSpace E Y]

/-- A local diffeomorphism maps the neighbourhoods of a point onto the neighbourhoods of its
image. -/
theorem _root_.IsLocalDiffeomorphAt.map_nhds_eq {H₁ H₂ F M N : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H₁]
    [TopologicalSpace H₂] {I : ModelWithCorners ℝ F H₁} {J : ModelWithCorners ℝ G H₂}
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H₁ M] [ChartedSpace H₂ N]
    {f : M → N} {x : M} (hf : IsLocalDiffeomorphAt I J ∞ f x) :
    Filter.map f (𝓝 x) = 𝓝 (f x) := by
  have h1 : IsLocalDiffeomorphOn I J ∞ f {x} := fun y ↦ by
    rw [show (y : M) = x from y.2]
    exact hf
  exact h1.isLocalHomeomorphOn.map_nhds_eq rfl

variable (E) in
/-- **A manifold `Y` is the union** of the open subset `O` of `X₁` and of the manifold `X₂`, which
are glued along the open subset `Ω` of `X₂` by the map `f : Ω → O`. -/
structure IsOpenGluing (O : Set X₁) (Ω : Set X₂) (f : X₂ → X₁) (s₁ : X₁ → Y) (s₂ : X₂ → Y) :
    Prop where
  isOpen₁ : IsOpen O
  isOpen₂ : IsOpen Ω
  isLocalDiffeomorphAt₁ : ∀ x ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s₁ x
  isLocalDiffeomorph₂ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s₂
  injOn₁ : InjOn s₁ O
  injective₂ : Injective s₂
  mapsTo : MapsTo f Ω O
  isLocalDiffeomorphAt : ∀ p ∈ Ω, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f p
  glue : ∀ p ∈ Ω, s₁ (f p) = s₂ p
  mem_of_eq : ∀ x ∈ O, ∀ p, s₁ x = s₂ p → p ∈ Ω
  cover : ∀ z, (∃ x ∈ O, s₁ x = z) ∨ ∃ p, s₂ p = z

namespace IsOpenGluing

variable {O : Set X₁} {Ω : Set X₂} {f : X₂ → X₁} {s₁ : X₁ → Y} {s₂ : X₂ → Y}
  (h : IsOpenGluing E O Ω f s₁ s₂)

include h

theorem isOpenEmbedding₂ : IsOpenEmbedding s₂ :=
  h.isLocalDiffeomorph₂.isLocalHomeomorph.isOpenEmbedding_of_injective h.injective₂

theorem eq_of_eq {x : X₁} (hx : x ∈ O) {p : X₂} (hp : s₁ x = s₂ p) : f p = x :=
  h.injOn₁ (h.mapsTo (h.mem_of_eq x hx p hp)) hx ((h.glue p (h.mem_of_eq x hx p hp)).trans hp.symm)

theorem injOn : InjOn f Ω := fun p hp q hq hpq ↦ h.injective₂ (by
  rw [← h.glue p hp, ← h.glue q hq, hpq])

theorem continuousOn₁ : ContinuousOn s₁ O := fun x hx ↦
  (h.isLocalDiffeomorphAt₁ x hx).contMDiffAt.continuousAt.continuousWithinAt

theorem isOpen_image {U : Set X₁} (hU : IsOpen U) (hUO : U ⊆ O) : IsOpen (s₁ '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  have h1 := (h.isLocalDiffeomorphAt₁ x (hUO hx)).map_nhds_eq
  rw [← h1]
  exact Filter.image_mem_map (hU.mem_nhds hx)

/-- The part `O` as an open subspace of the union. -/
theorem isOpenEmbedding₁ : IsOpenEmbedding (fun x : O ↦ s₁ x) := by
  refine .of_continuous_injective_isOpenMap (continuousOn_iff_continuous_domRestrict.1
    h.continuousOn₁) (injOn_iff_injective.1 h.injOn₁) fun U hU ↦ ?_
  have := h.isOpen_image (h.isOpen₁.isOpenMap_subtype_val U hU) (image_subset_iff.2 fun x _ ↦ x.2)
  rwa [image_image] at this

end IsOpenGluing

variable [IsManifold 𝓘(ℝ, E) ∞ X₁] [IsManifold 𝓘(ℝ, E) ∞ X₂]

/-- **The union exists** if the graph of `f` is closed in `O × X₂`. -/
theorem exists_isOpenGluing [T2Space X₁] [T2Space X₂] [Nonempty X₂] {O : Set X₁}
    {Ω : Set X₂} {f : X₂ → X₁} (hO : IsOpen O) (hΩ : IsOpen Ω) (hm : MapsTo f Ω O) (hi : InjOn f Ω)
    (hf : ∀ p ∈ Ω, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f p)
    (hcl : ∀ x ∈ O, ∀ p, (x, p) ∈ closure ((fun q ↦ (f q, q)) '' Ω) → p ∈ Ω) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y) (s₁ : X₁ → Y) (s₂ : X₂ → Y),
      T2Space Y ∧ IsManifold 𝓘(ℝ, E) ∞ Y ∧ IsOpenGluing E O Ω f s₁ s₂ := by
  classical
  let O' : TopologicalSpace.Opens X₁ := ⟨O, hO⟩
  have hv : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Subtype.val : O' → X₁) :=
    isLocalDiffeomorph_subtype_val
  -- the identification as a partial homeomorphism from `X₂` to `O`
  by_cases hne : Nonempty O'
  swap
  · have hO0 : ∀ x, x ∉ O := fun x hx ↦ hne ⟨⟨x, hx⟩⟩
    have hΩ0 : ∀ p, p ∉ Ω := fun p hp ↦ hO0 _ (hm hp)
    exact ⟨X₂, inferInstance, inferInstance, fun _ ↦ Classical.arbitrary X₂, id, inferInstance,
      inferInstance, hO, hΩ, fun x hx ↦ (hO0 x hx).elim,
      (Diffeomorph.refl 𝓘(ℝ, E) X₂ ∞).isLocalDiffeomorph, fun x hx ↦ (hO0 x hx).elim, injective_id,
      hm, hf, fun p hp ↦ (hΩ0 p hp).elim, fun x hx ↦ (hO0 x hx).elim, fun z ↦ .inr ⟨z, rfl⟩⟩
  let g : X₂ → O' := fun p ↦ if hp : f p ∈ O then ⟨f p, hp⟩ else Classical.choice hne
  have hg : ∀ p ∈ Ω, (g p : X₁) = f p := fun p hp ↦
    congrArg Subtype.val (dite_eq_left (hm hp) : g p = ⟨f p, hm hp⟩)
  have hgc : ContinuousOn g Ω := by
    refine continuousOn_iff_continuous_domRestrict.2 (continuous_induced_rng.2 ?_)
    refine (continuousOn_iff_continuous_domRestrict.1 fun p hp ↦
      (hf p hp).contMDiffAt.continuousAt.continuousWithinAt : Continuous (Ω.domRestrict f)).congr ?_
    exact fun p ↦ (hg p p.2).symm
  have hgl : ∀ p ∈ Ω, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g p := fun p hp ↦ by
    refine IsLocalDiffeomorphAt.of_comp_left (f := (Subtype.val : O' → X₁)) ?_ (hv _)
      (hgc.continuousAt (hΩ.mem_nhds hp))
    refine isLocalDiffeomorphAt_congr (hf p hp) ?_
    filter_upwards [hΩ.mem_nhds hp] with q hq using hg q hq
  have hgi : InjOn g Ω := fun p hp q hq hpq ↦ hi hp hq (by rw [← hg p hp, ← hg q hq, hpq])
  let φ : OpenPartialHomeomorph X₂ O' := .ofContinuousOpenRestrict (hgi.toPartialEquiv g Ω) hgc
    (fun U hU ↦ by
      have h1 : Ω.domRestrict g '' U = g '' (Subtype.val '' U) :=
        (image_image g Subtype.val U).symm
      change IsOpen (Ω.domRestrict g '' U)
      rw [h1]
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rw [← (hgl p p.2).map_nhds_eq]
      exact Filter.image_mem_map ((hΩ.isOpenMap_subtype_val U hU).mem_nhds ⟨p, hp, rfl⟩)) hΩ
  have hφ : IsClosed {p : X₂ × O' | p.1 ∈ φ.source ∧ φ p.1 = p.2} := by
    refine isClosed_of_closure_subset fun p hp ↦ ?_
    have h1 : ((p.2 : X₁), p.1) ∈ closure ((fun q ↦ (f q, q)) '' Ω) := by
      refine map_mem_closure (f := fun p : X₂ × O' ↦ ((p.2 : X₁), p.1)) (by fun_prop) hp ?_
      rintro ⟨q, x⟩ ⟨hq, hqx⟩
      have h2 : g q = x := hqx
      exact ⟨q, hq, Prod.ext ((hg q hq).symm.trans (congrArg _ h2)) rfl⟩
    have h2 : p.1 ∈ Ω := hcl _ p.2.2 _ h1
    refine ⟨h2, ?_⟩
    have h3 : ∀ q ∈ {p : X₂ × O' | p.1 ∈ φ.source ∧ φ p.1 = p.2}, φ q.1 = q.2 := fun q hq ↦ hq.2
    have h4 : ContinuousAt (fun q : X₂ × O' ↦ (φ q.1, q.2)) p :=
      ((φ.continuousAt h2).comp continuousAt_fst).prodMk continuousAt_snd
    have := mem_closure_iff_nhdsWithin_neBot.1 hp
    have h5 : (φ p.1, p.2) ∈ closure (diagonal O') :=
      mem_closure_of_tendsto (h4.tendsto.mono_left (nhdsWithin_le_nhds (s := {p : X₂ × O' |
        p.1 ∈ φ.source ∧ φ p.1 = p.2}))) (by
          filter_upwards [self_mem_nhdsWithin] with q hq using h3 q hq)
    rwa [isClosed_diagonal.closure_eq] at h5
  obtain ⟨Y, _, t₂, t₁, hT, o₂, o₁, hc, hs⟩ := exists_openUnion φ hφ
  have hsymm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm φ.target := fun x hx ↦ by
    have hx' := φ.map_target hx
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm (φ (φ.symm x)) := by
      refine IsLocalDiffeomorphAt.of_comp_right ?_ (hgl _ hx')
      refine isLocalDiffeomorphAt_congr
        ((Diffeomorph.refl 𝓘(ℝ, E) X₂ ∞).isLocalDiffeomorph _) ?_
      filter_upwards [hΩ.mem_nhds hx'] with q hq using φ.left_inv hq
    rw [φ.right_inv hx] at h1
    exact h1.contMDiffAt.contMDiffWithinAt
  obtain ⟨_, hM, d₂, d₁⟩ := exists_chartedSpace_of_openCover φ
    (fun p hp ↦ (hgl p hp).contMDiffAt.contMDiffWithinAt) hsymm o₂ o₁ hc hs
  let s₁ : X₁ → Y := fun x ↦ if hx : x ∈ O then t₁ ⟨x, hx⟩ else t₁ (Classical.choice hne)
  have hs₁ : ∀ x (hx : x ∈ O), s₁ x = t₁ ⟨x, hx⟩ := fun x hx ↦ dite_eq_left hx
  have e₁ : s₁ ∘ Subtype.val = t₁ := funext fun x ↦ hs₁ x x.2
  refine ⟨Y, inferInstance, inferInstance, s₁, t₂, hT, hM, hO, hΩ, fun x hx ↦ ?_, d₂,
    fun x hx y hy hxy ↦ ?_, o₂.injective, hm, hf, fun p hp ↦ ?_, fun x hx p hxp ↦ ?_, fun z ↦ ?_⟩
  · refine IsLocalDiffeomorphAt.of_comp_right (e := (Subtype.val : O' → X₁)) (x := ⟨x, hx⟩) ?_
      (hv _)
    rw [e₁]
    exact d₁ _
  · rw [hs₁ x hx, hs₁ y hy] at hxy
    exact congrArg Subtype.val (o₁.injective hxy)
  · rw [hs₁ _ (hm hp)]
    refine ((hs p _).2 ⟨hp, ?_⟩).symm
    exact Subtype.ext (hg p hp)
  · rw [hs₁ x hx] at hxp
    exact ((hs p _).1 hxp.symm).1
  · rcases hc z with ⟨p, hp⟩ | ⟨x, hx⟩
    · exact .inr ⟨p, hp⟩
    · exact .inl ⟨x, x.2, (hs₁ x x.2).trans hx⟩

end Smooth

end TopComb.FixedSetClosing
