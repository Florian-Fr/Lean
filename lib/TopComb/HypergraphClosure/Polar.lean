module

public import TopComb.HypergraphClosure.Subdivision

/-!
# Polar complex of a hypergraph

Definitions 22 and 23 and Proposition 25 of arXiv:2409.18310v2.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical

namespace TopComb.HypergraphClosure

namespace Hyp

/-- The signed edges of Definition 22. The second coordinate is true for
an unbarred vertex and false for a barred one. -/
def signedEdges (H : Hyp) : MHyp :=
  ⟨H.V × Bool, H.edges, fun e => {v | v.2 = true ↔ v.1 ∈ e.val}⟩

/-- The polar complex is the upper closure of the signed edges. -/
def polar (H : Hyp) : Simp := H.signedEdges.upper

/-- Definition 23, polar homology. -/
def polarHomology (H : Hyp) (R : Type) [Ring R] (p : ℕ) : ModuleCat R :=
  (homology R p).obj H.polar

/-- Injectivity ensures that the image of a vertex outside an edge lies
outside its image. Hence the sign-preserving map takes faces to faces. -/
theorem map_polar {H K : Hyp} (f : H.Arrow K) (hf : Function.Injective f.val)
    (σ : Finset H.polar.V) (hs : σ ∈ H.polar.faces) :
    σ.image (β := K.polar.V) (fun x => (f.val x.1,x.2)) ∈ K.polar.faces := by
  obtain ⟨hn,e,he⟩ := (MHyp.mem_upper (H := H.signedEdges)).mp hs
  refine (MHyp.mem_upper (H := K.signedEdges)).mpr ⟨hn.image _, mapEdges f e, ?_⟩
  intro v hv
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  change x.2 = true ↔ f.val x.1 ∈ e.val.image f.val
  exact (show x.2 = true ↔ x.1 ∈ e.val from he x hx).trans
    (by simp [Finset.mem_image, hf.eq_iff])

end Hyp

/-- Hypergraphs with injective morphisms. -/
structure InjHyp where
  /-- The same objects as in Definition 5. -/
  base : Hyp

/-- Morphisms of the subcategory in Proposition 25. -/
abbrev InjHyp.Arrow (H K : InjHyp) :=
  {f : H.base.Arrow K.base // Function.Injective f.val}

/-- Identity injection. -/
def InjHyp.identity (H : InjHyp) : H.Arrow H :=
  ⟨⟨id, fun _ he => by rw [Finset.image_id]; exact he⟩, Function.injective_id⟩

/-- Composition of injective morphisms. -/
def InjHyp.compose {H K L : InjHyp} (f : H.Arrow K) (g : K.Arrow L) : H.Arrow L :=
  ⟨⟨g.val.val ∘ f.val.val, fun e he => by
    rw [← Finset.image_image]
    exact g.val.property _ (f.val.property e he)⟩, g.property.comp f.property⟩

instance : Category InjHyp where
  Hom := InjHyp.Arrow
  id := InjHyp.identity
  comp := InjHyp.compose
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Inclusion of the subcategory of injective morphisms. -/
def injInclusion : InjHyp ⥤ Hyp where
  obj H := H.base
  map {H K} f := (show H.Arrow K from f).val
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **Proposition 25.** The polar complex is functorial for injections. -/
def polarFunctor : InjHyp ⥤ Simp where
  obj H := H.base.polar
  map {H K} f := by
    change H.Arrow K at f
    exact ⟨fun x => (f.val.val x.1,x.2), Hyp.map_polar f.val f.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end TopComb.HypergraphClosure
