import RandomThresholds.LocalGlobalProjectedDisk

/-! Actual simultaneous-cap maps under a simplicial vertex map,
provided that permitted boundary circles map to permitted
circles. A genuine drawing maps without changing its area. -/
namespace RandomThresholds.LocalGlobal
open TopComb AbstractSimplicialComplex Finset
noncomputable section

variable {ι κ : Type*} {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
variable {f : ι → κ} (hf : IsSimplicialVertexMap K L f)

namespace WeakDrawnCircle
variable {b : ℕ} (γ : WeakDrawnCircle K b)

def map : WeakDrawnCircle L b where
  vertex := f ∘ γ.vertex
  edge i := hf.isEdge (γ.edge i)

theorem map_word : (γ.map hf).word=γ.word.map f := by
  simp [WeakDrawnCircle.word,map,List.map_ofFn,Function.comp_def]

end WeakDrawnCircle

namespace WeakDrawnDisk
variable {b : ℕ} {γ : WeakDrawnCircle K b} (d : WeakDrawnDisk γ)

def map : WeakDrawnDisk (γ.map hf) where
  domain := d.domain
  vertexMap := f ∘ d.vertexMap
  simplicial s hs := by
    obtain ⟨t,ht,hm⟩ := d.simplicial s hs
    obtain ⟨u,hu,hu'⟩ := hf t ht
    exact ⟨u,hu,fun v hv => hu' _ (hm _ hv)⟩
  boundary_agrees i := congrArg f (d.boundary_agrees i)

theorem map_area : (d.map hf).domain.area=d.domain.area := rfl

end WeakDrawnDisk

include hf in
theorem WordDrawing.map {w : List ι} {A : ℕ} (h : WordDrawing K w A) : WordDrawing L (w.map f) A := by
  obtain ⟨b,γ,d,rfl,hd⟩ := h
  exact ⟨b,γ.map hf,d.map hf,γ.map_word hf,hd⟩

def CapIndex.map (c : CapIndex K) : CapIndex L :=
  ⟨c.b,c.circle.map hf⟩

variable {S : CapIndex K → Prop} {T : CapIndex L → Prop}
variable (h : ∀ c, S c → T (c.map hf))

def mapCapIndex (c : {c : CapIndex K // S c}) : {c : CapIndex L // T c} :=
  ⟨c.val.map hf,h c.val c.property⟩

def mapMultiCapVertex : MultiCapVertex S → MultiCapVertex T
  | Sum.inl x => Sum.inl (f x)
  | Sum.inr ⟨c,i⟩ => Sum.inr ⟨mapCapIndex hf h c,i⟩

@[simp] theorem mapMultiCapVertex_base (x : ι) : mapMultiCapVertex hf h (Sum.inl x)=Sum.inl (f x) := rfl

theorem mapMultiCapVertex_cap (c : {c : CapIndex K // S c}) (i : Fin (capDomain c.val.b).n) :
    mapMultiCapVertex hf h (multiCapMap S c i)=multiCapMap T (mapCapIndex hf h c) i := by
  cases he : capDomainLabel c.val.b i
  · simp [multiCapMap,Function.comp_apply,he,mapCapIndex,CapIndex.map,WeakDrawnCircle.map]
  · simp [multiCapMap,Function.comp_apply,he,mapMultiCapVertex,mapCapIndex,CapIndex.map]

theorem multiCap_map_simplicial_functor :
    IsSimplicialVertexMap (multiCapComplex S) (multiCapComplex T) (mapMultiCapVertex hf h) := by
  classical
  let : DecidableEq (MultiCapVertex S) := Classical.decEq _
  let : DecidableEq (MultiCapVertex T) := Classical.decEq _
  intro s hs
  obtain ⟨_,t,ht,hsub⟩ := TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mp hs
  change multiCapGenerator S t at ht
  rcases ht with ⟨u,hu,rfl⟩|⟨c,u,hu,rfl⟩
  · obtain ⟨v,hv,hm⟩ := hf u hu
    obtain ⟨z,hz,hmap⟩ := multiCap_base_simplicial T v hv
    refine ⟨z,hz,?_⟩
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (hsub hx)
    exact hmap _ (hm a ha)
  · obtain ⟨z,hz,hm⟩ := multiCap_map_simplicial T (mapCapIndex hf h c) u hu
    refine ⟨z,hz,?_⟩
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (hsub hx)
    rw [mapMultiCapVertex_cap hf h]
    exact hm _ ha

theorem capFunctor_boundary (w : List ι) :
    (w.map (Sum.inl : ι → MultiCapVertex S)).map (mapMultiCapVertex hf h) =
      (w.map f).map (Sum.inl : κ → MultiCapVertex T) := by
  simp only [List.map_map]
  rfl

end
end RandomThresholds.LocalGlobal
