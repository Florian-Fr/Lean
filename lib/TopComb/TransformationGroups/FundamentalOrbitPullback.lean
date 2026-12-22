module

public import TopComb.TransformationGroups.FundamentalOrbitCover

/-!
# Topological pullbacks used by the fundamental category

The cover of the component automorphism group and the space of representatives
for its lifts are both pullbacks. The first inherits local covering charts and
the second inherits openness of the quotient map on based paths.
-/

@[expose] public section

open Topology Filter Set TauCeti

universe u

namespace TopComb.FundamentalOrbit

section Pullback

variable {A B C D : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D]

/-- If an open map factors through a local injection then the first map
in the factorization is open as well, provided both maps are continuous. -/
theorem open_of_comp_locally_injective {f : A → B} {g : B → C}
    (hf : Continuous f) (hg : Continuous g)
    (ho : IsOpenMap (g ∘ f)) (hi : IsLocallyInjective g) : IsOpenMap f := by
  apply isOpenMap_iff_nhds_le.mpr
  intro x s hs
  obtain ⟨V, hv, hx, hinj⟩ := hi (f x)
  have hm : f ⁻¹' s ∩ f ⁻¹' V ∈ 𝓝 x :=
    inter_mem hs (hf.continuousAt (hv.mem_nhds hx))
  have hn := ho.nhds_le x (image_mem_map hm)
  apply mem_of_superset (inter_mem (hv.mem_nhds hx) (hg.continuousAt hn))
  rintro b ⟨hb, z, ⟨hz, hz'⟩, h⟩
  exact hinj hz' hb h ▸ (show f z ∈ s from hz)

/-- The pullback of an open map is open. -/
theorem open_pullback {p : D → A} {q : D → B} {f : A → C} {g : B → C}
    (ht : IsInducing fun z => (p z, q z))
    (hs : ∀ a b, g b = f a → ∃ z, p z = a ∧ q z = b)
    (hc : ∀ z, g (q z) = f (p z)) (hf : Continuous f) (hg : IsOpenMap g) : IsOpenMap p := by
  apply isOpenMap_iff_nhds_le.mpr
  intro z s h
  change p ⁻¹' s ∈ 𝓝 z at h
  rw [ht.nhds_eq_comap] at h
  obtain ⟨W, hw, he⟩ := mem_comap.mp h
  obtain ⟨U, hu, V, hv, huv⟩ := mem_nhds_prod_iff.mp hw
  have hm : g '' V ∈ 𝓝 (f (p z)) := hc z ▸ hg.nhds_le _ (image_mem_map hv)
  apply mem_of_superset (inter_mem hu (hf.continuousAt hm))
  rintro a ⟨ha, b, hb, e⟩
  obtain ⟨w, rfl, rfl⟩ := hs a b e
  exact he (a := w) (huv ⟨ha, hb⟩)

/-- Covering charts pull back along any continuous map. The pullback is
specified by the topology on pairs and the universal property on points. -/
theorem covering_pullback {p : D → A} {q : D → B} {f : A → C} {g : B → C}
    (ht : IsEmbedding fun z => (p z, q z))
    (hs : ∀ a b, g b = f a → ∃ z, p z = a ∧ q z = b)
    (hc : ∀ z, g (q z) = f (p z)) (hf : Continuous f)
    (hg : IsCoveringMap g) : IsCoveringMap p := by
  classical
  intro a
  let I := g ⁻¹' {f a}
  suffices IsEvenlyCovered p a I from this.to_isEvenlyCovered_preimage
  obtain ⟨hI, V, ha, ho, _, e, he⟩ := hg (f a)
  let U := f ⁻¹' V
  have hp : Continuous p := continuous_fst.comp ht.continuous
  have hq : Continuous q := continuous_snd.comp ht.continuous
  let qb (z : p ⁻¹' U) : g ⁻¹' V := ⟨q z.val, by
    change g (q z.val) ∈ V
    rw [hc]
    exact z.property⟩
  let fv (w : U) : V := ⟨f w.val, w.property⟩
  let back (w : U × I) : B := (e.symm (fv w.1, w.2)).val
  have hb (w : U × I) : g (back w) = f w.1.val := by
    unfold back
    rw [← he, e.apply_symm_apply]
  choose r hr using fun w : U × I => hs w.1.val (back w) (hb w)
  let R (w : U × I) : p ⁻¹' U := ⟨r w, by change p (r w) ∈ U; rw [(hr w).1]; exact w.1.property⟩
  let T (z : p ⁻¹' U) : U × I := (⟨p z.val, z.property⟩, (e (qb z)).2)
  have h1 (z : p ⁻¹' U) : (fv (T z).1, (T z).2) = e (qb z) :=
    Prod.ext (Subtype.ext ((hc z.val).symm.trans (he (qb z)).symm)) rfl
  have h2 (w : U × I) : qb (R w) = e.symm (fv w.1, w.2) := Subtype.ext (hr w).2
  have hT : Continuous T :=
    ((hp.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp (e.continuous.comp ((hq.comp continuous_subtype_val).subtype_mk _)))
  have hR : Continuous R := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    apply ht.continuous_iff.mpr
    have hfv : Continuous fv := (hf.comp continuous_subtype_val).subtype_mk _
    have hback : Continuous back := continuous_subtype_val.comp
      (e.symm.continuous.comp ((hfv.comp continuous_fst).prodMk continuous_snd))
    exact ((continuous_subtype_val.comp continuous_fst).prodMk hback).congr
      fun w => Prod.ext (hr w).1.symm (hr w).2.symm
  refine ⟨hI, U, ha, ho.preimage hf, (ho.preimage hf).preimage hp,
    ⟨⟨T, R, ?_, ?_⟩, hT, hR⟩, fun _ => rfl⟩
  · intro z
    apply Subtype.ext
    apply ht.injective
    refine Prod.ext (hr (T z)).1 ?_
    exact congrArg Subtype.val ((h2 (T z)).trans
      ((congrArg e.symm (h1 z)).trans (e.symm_apply_apply _)))
  · intro w
    refine Prod.ext (Subtype.ext (hr w).1) ?_
    exact congrArg (@Prod.snd V I) ((congrArg e (h2 w)).trans (e.apply_symm_apply _))

end Pullback

variable {A : Type u} [TopologicalSpace A] [LocallyPathConnectedSpace A]
  [SemilocallySimplyConnectedSpace A]

/-- The quotient of the based-path space onto the universal cover is open. -/
theorem open_ofBasedPath (a : A) : IsOpenMap (UniversalCover.ofBasedPath a) := by
  apply open_of_comp_locally_injective (UniversalCover.continuous_ofBasedPath a)
    (UniversalCover.continuous_proj a) _ (UniversalCover.isCoveringMap a).isLocalHomeomorph.isLocallyInjective
  have h : UniversalCover.proj ∘ UniversalCover.ofBasedPath a = BasedPath.endpoint :=
    funext (UniversalCover.proj_ofBasedPath a)
  rw [h]
  exact BasedPath.isOpenMap_endpoint a

end TopComb.FundamentalOrbit
