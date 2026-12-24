module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.FiberBundle.Trivialization
public import TopComb.TransformationGroups.PrincipalBundleMaps

/-!
# Maps of fibre bundles which are homeomorphisms on the fibres

Let `p : E → B` and `q : E' → B'` be locally trivial maps, and let `φ : E → E'` be a map over
`f : B → B'` which maps each fibre of `p` homeomorphically to a fibre of `q`. If the fibre of `p` is
a locally compact, locally connected Hausdorff space (for instance a discrete space, a topological
manifold, or a locally finite CW complex), then `E` is homeomorphic over `B` to the pullback of `q`
along `f` (`TopComb.exists_homeomorph_inducedBundle_of_fiberwise`).

The main point is `TopComb.continuous_of_leftInverse_family`: for such a space `F`, the inverses of
a continuous family of homeomorphisms `F ≃ F'` form a continuous family. This is the reason why the
group of homeomorphisms of `F` with the compact-open topology is a topological group (R. Arens,
*Topologies for homeomorphism groups*, Amer. J. Math. 68 (1946)).
-/

@[expose] public section

noncomputable section

open Set Topology Function Bundle

namespace TopComb

variable {U F F' : Type*} [TopologicalSpace U] [TopologicalSpace F] [TopologicalSpace F']

/-- **The inverses of a continuous family of homeomorphisms.** Let `F` be a locally compact, locally
connected Hausdorff space, and let `g : U × F → F'` be a continuous map such that each
`g(u, ·)` is a homeomorphism with inverse `k(u, ·)`. Then `k` is continuous. -/
theorem continuous_of_leftInverse_family [T2Space F] [LocallyCompactSpace F]
    [LocallyConnectedSpace F] {g : U × F → F'} (hg : Continuous g) {k : U × F' → F}
    (hgu : ∀ u, IsHomeomorph fun v ↦ g (u, v)) (hk : ∀ u v, k (u, g (u, v)) = v) :
    Continuous k := by
  have hk' (u : U) (w : F') : g (u, k (u, w)) = w := by
    obtain ⟨v, rfl⟩ := (hgu u).surjective w
    exact congrArg (fun v ↦ g (u, v)) (hk u v)
  refine continuous_iff_continuousAt.2 fun ⟨u₀, w₀⟩ ↦ ?_
  obtain ⟨v₀, rfl⟩ := (hgu u₀).surjective w₀
  intro N hN
  rw [hk] at hN
  rw [Filter.mem_map]
  -- compact neighbourhoods `K ⊆ N` and `K' ⊆ interior K` of `v₀`
  obtain ⟨K, hK, hKN, hKc⟩ := local_compact_nhds hN
  obtain ⟨K', hK', hK'K, hK'c⟩ := local_compact_nhds (interior_mem_nhds.2 hK)
  -- a connected open neighbourhood `V ⊆ K'` of `v₀`
  obtain ⟨V, hVK, hVo, hv₀, hVc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› v₀ _ hK'
  -- near `u₀`, the image of the frontier of `K` under `g(u, ·)` stays away from the image of `K'`
  have h1 : ∀ᶠ u in 𝓝 u₀, ∀ v ∈ K \ interior K, g (u, v) ∉ (fun v ↦ g (u₀, v)) '' K' := by
    refine (hKc.diff isOpen_interior).eventually_forall_of_forall_eventually fun v hv ↦ ?_
    refine hg.continuousAt.eventually_mem (IsOpen.mem_nhds
      ((hgu u₀).isClosedMap _ hK'c.isClosed).isOpen_compl ?_)
    rintro ⟨v', hv', h⟩
    exact hv.2 (hK'K ((hgu u₀).injective h ▸ hv'))
  have hVo' : IsOpen ((fun v ↦ g (u₀, v)) '' V) := (hgu u₀).isOpenMap _ hVo
  have h2 : ∀ᶠ u in 𝓝 u₀, g (u, v₀) ∈ (fun v ↦ g (u₀, v)) '' V :=
    (hg.comp (Continuous.prodMk_left v₀)).continuousAt.eventually_mem
      (hVo'.mem_nhds ⟨v₀, hv₀, rfl⟩)
  rw [nhds_prod_eq]
  filter_upwards [(h1.and h2).prod_mk (hVo'.mem_nhds ⟨v₀, hv₀, rfl⟩)] with ⟨u, w⟩ hz
  obtain ⟨⟨h1, h2⟩, hw⟩ := hz
  -- the preimage of the connected image of `V` under `g(u, ·)` is contained in `K`
  have hc : Continuous fun w ↦ k (u, w) := by
    have h3 : (fun w ↦ k (u, w)) = ((hgu u).homeomorph _).symm := funext fun w ↦ by
      obtain ⟨v, rfl⟩ := (hgu u).surjective w
      exact (hk u v).trans (((hgu u).homeomorph _).symm_apply_apply v).symm
    exact h3 ▸ ((hgu u).homeomorph _).symm.continuous
  have hS : IsPreconnected ((fun w ↦ k (u, w)) '' ((fun v ↦ g (u₀, v)) '' V)) :=
    (hVc.isPreconnected.image _ (hgu u₀).continuous.continuousOn).image _ hc.continuousOn
  refine hKN (interior_subset (hS.subset_left_of_subset_union isOpen_interior
    hKc.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset) ?_ ?_
    ⟨w, hw, rfl⟩))
  swap
  · exact ⟨v₀, ⟨_, h2, hk u v₀⟩, hK'K (mem_of_mem_nhds hK')⟩
  intro v hv
  by_cases hvK : v ∈ K
  · refine .inl (by_contra fun hvi ↦ h1 v ⟨hvK, hvi⟩ ?_)
    obtain ⟨w', hw', rfl⟩ := hv
    rw [hk']
    exact image_mono hVK hw'
  · exact .inr hvK

variable {E E' B B' : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B]
  [TopologicalSpace B'] {p : E → B} {q : E' → B'}

/-- **Bundle maps are pullbacks.** Let `p : E → B` and `q : E' → B'` be locally trivial maps, where
the fibre `F` of `p` is a locally compact, locally connected Hausdorff space, and let `φ : E → E'`
be a map over `f : B → B'` whose restriction to each fibre `p⁻¹(b)` is a homeomorphism to
`q⁻¹(f(b))`. Then `e ↦ (p(e), φ(e))` is a homeomorphism from `E` to the pullback of `q` along
`f`. -/
theorem exists_homeomorph_inducedBundle_of_fiberwise [T2Space F] [LocallyCompactSpace F]
    [LocallyConnectedSpace F] (hp : Continuous p)
    (hloc : ∀ b, ∃ τ : Trivialization F p, b ∈ τ.baseSet)
    (hloc' : ∀ b, ∃ σ : Trivialization F' q, b ∈ σ.baseSet) {φ : E → E'} {f : B → B'}
    (hφ : Continuous φ) (hf : Continuous f) (h : ∀ e, q (φ e) = f (p e))
    (hfib : ∀ b, IsHomeomorph (MapsTo.restrict φ (p ⁻¹' {b}) (q ⁻¹' {f b})
      fun e he ↦ (h e).trans (congrArg f he))) :
    ∃ Φ : E ≃ₜ InducedBundle q f, ∀ e, (Φ e).proj = p e ∧ (Φ e).toTotal = φ e := by
  let Φ (e : E) : InducedBundle q f := ⟨(p e, φ e), (h e).symm⟩
  have hΦ : Continuous Φ := (hp.prodMk hφ).subtype_mk _
  have hinj : Injective Φ := by
    intro e e' hee
    have h1 : p e = p e' := congrArg (fun z ↦ z.1.1) hee
    have h2 : φ e = φ e' := congrArg (fun z ↦ z.1.2) hee
    exact congrArg Subtype.val ((hfib (p e')).injective (a₁ := ⟨e, h1⟩) (a₂ := ⟨e', rfl⟩)
      (Subtype.ext h2))
  have hsurj : Surjective Φ := by
    rintro ⟨⟨b, e'⟩, hz⟩
    obtain ⟨⟨e, he⟩, he'⟩ := (hfib b).surjective ⟨e', hz.symm⟩
    exact ⟨e, Subtype.ext (Prod.ext he (congrArg Subtype.val he'))⟩
  let Ψ := Equiv.ofBijective Φ ⟨hinj, hsurj⟩
  have hΨ : Continuous Ψ.symm := by
    refine continuous_iff_continuousAt.2 fun z₀ ↦ ?_
    obtain ⟨τ, hτ⟩ := hloc z₀.proj
    obtain ⟨σ, hσ⟩ := hloc' (f z₀.proj)
    let U : Set B := τ.baseSet ∩ f ⁻¹' σ.baseSet
    have hU : IsOpen U := τ.open_baseSet.inter (σ.open_baseSet.preimage hf)
    let H (u : U) : F ≃ₜ F' := (τ.preimageSingletonHomeomorph u.2.1).symm.trans
      (((hfib u).homeomorph _).trans (σ.preimageSingletonHomeomorph u.2.2))
    let g (z : U × F) : F' := (σ (φ (τ.toOpenPartialHomeomorph.symm (z.1.1, z.2)))).2
    have hgH (u : U) (v : F) : H u v = g (u, v) := rfl
    have hτc : Continuous fun z : U × F ↦ τ.toOpenPartialHomeomorph.symm (z.1.1, z.2) :=
      τ.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous (by fun_prop)
        fun z ↦ τ.mem_target.2 z.1.2.1
    have hg : Continuous g := by
      refine continuous_snd.comp (σ.toOpenPartialHomeomorph.continuousOn.comp_continuous
        (hφ.comp hτc) fun z ↦ σ.mem_source.2 ?_)
      rw [h, τ.proj_symm_apply' z.1.2.1]
      exact z.1.2.2
    have hk : Continuous fun z : U × F' ↦ (H z.1).symm z.2 :=
      continuous_of_leftInverse_family hg (fun u ↦ (H u).isHomeomorph)
        fun u v ↦ (H u).symm_apply_apply v
    refine ContinuousOn.continuousAt (s := InducedBundle.proj ⁻¹' U) ?_
      ((hU.preimage InducedBundle.continuous_proj).mem_nhds ⟨hτ, hσ⟩)
    rw [continuousOn_iff_continuous_domRestrict]
    have hσc : Continuous fun z : (InducedBundle.proj ⁻¹' U : Set (InducedBundle q f)) ↦
        σ z.1.toTotal :=
      σ.toOpenPartialHomeomorph.continuousOn.comp_continuous
        (InducedBundle.continuous_toTotal.comp continuous_subtype_val) fun z ↦
          σ.mem_source.2 (z.1.proj_eq ▸ z.2.2)
    have hu : Continuous fun z : (InducedBundle.proj ⁻¹' U : Set (InducedBundle q f)) ↦
        (⟨z.1.proj, z.2⟩ : U) :=
      (InducedBundle.continuous_proj.comp continuous_subtype_val).subtype_mk _
    refine (hτc.comp (hu.prodMk (hk.comp (hu.prodMk (continuous_snd.comp hσc))))).congr
      fun z ↦ ?_
    obtain ⟨z, hz⟩ := z
    obtain ⟨e, rfl⟩ := hsurj z
    have he : p e ∈ τ.baseSet := hz.1
    have h1 : τ.toOpenPartialHomeomorph.symm (p e, (τ e).2) = e :=
      τ.symm_apply_mk_proj (τ.mem_source.2 he)
    have h2 : (H ⟨p e, hz⟩).symm (σ (φ e)).2 = (τ e).2 := by
      rw [Homeomorph.symm_apply_eq, hgH]
      change _ = (σ (φ (τ.toOpenPartialHomeomorph.symm (p e, (τ e).2)))).2
      rw [h1]
    refine Eq.trans ?_ (Ψ.symm_apply_apply e).symm
    change τ.toOpenPartialHomeomorph.symm (p e, (H ⟨p e, hz⟩).symm (σ (φ e)).2) = e
    rw [h2, h1]
  exact ⟨⟨Ψ, hΦ, hΨ⟩, fun _ ↦ ⟨rfl, rfl⟩⟩

end TopComb
