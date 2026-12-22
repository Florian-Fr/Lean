module

public import TopComb.Nerve.Functorial
public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization

/-!
# Functoriality of the open-cover nerve theorem

A morphism of covers can change the underlying space and identify indices.
It acts on the nerve and on Hatcher's homotopy colimit. Both projections
commute with these actions. For good open covers the induced map on nerves
is a homotopy equivalence whenever the map of spaces is one. Two choices of
index map for the same map of spaces give homotopic maps on nerves.

Bauer, Kerber, Roll and Rolle, *A unified view on the functorial nerve theorem
and its variations*, arXiv:2203.03571: a functorial consequence of Theorem 5.9(1a, 2a) in the
good open cover case, with Hatcher's homotopy colimit in place of the blowup complex.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap
open scoped Classical ContinuousMap

universe u v

namespace TopComb.Nerve

/-- A map of spaces and a compatible choice of target member for each source member. -/
structure CoverMorphism {X Y ι κ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : ι → Set X) (V : κ → Set Y) where
  base : C(X, Y)
  index : ι → κ
  mapsTo : ∀ i, Set.MapsTo base (U i) (V (index i))

namespace CoverMorphism

section

variable {X Y Z ι κ ν : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {U : ι → Set X} {V : κ → Set Y} {W : ν → Set Z}
    (F : CoverMorphism U V) (G : CoverMorphism V W)
    (hU : ∀ i, (U i).Nonempty) (hV : ∀ i, (V i).Nonempty) (hW : ∀ i, (W i).Nonempty)

def identity (U : ι → Set X) : CoverMorphism U U :=
  ⟨ContinuousMap.id X, id, fun _ _ h => h⟩

def comp (G : CoverMorphism V W) (F : CoverMorphism U V) : CoverMorphism U W :=
  ⟨G.base.comp F.base, G.index ∘ F.index, fun i _ hi => G.mapsTo _ (F.mapsTo i hi)⟩

theorem mem_image_inter {s : Finset ι} {x : X} (hx : x ∈ ⋂ i ∈ s, U i) :
    F.base x ∈ ⋂ j ∈ s.image F.index, V j := by
  refine Set.mem_iInter₂.mpr fun j hj => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  exact F.mapsTo i (Set.mem_iInter₂.mp hx i hi)

def simplicial : SimplicialMap (nerve U hU).toPreAbstractSimplicialComplex
    (nerve V hV).toPreAbstractSimplicialComplex where
  toFun := F.index
  map_face' := by
    intro s hs
    obtain ⟨hne, x, hx⟩ := mem_nerve_iff.mp hs
    exact mem_nerve_iff.mpr ⟨hne.image _, F.base x, F.mem_image_inter hx⟩

def onNerve : C((nerve U hU).Realization, (nerve V hV).Realization) :=
  (F.simplicial hU hV).realizationMap

/-- Weights are added over each fiber, even for infinite index sets. -/
theorem onNerve_apply (x : (nerve U hU).Realization) (j : κ) :
    (F.onNerve hU hV x).val j =
      ∑ i ∈ x.val.support, if F.index i = j then x.val i else 0 := by
  rw [onNerve, SimplicialMap.realizationMap_val, Finsupp.mapDomain_apply]
  simp only [Finsupp.sum, Finsupp.single_apply]
  rfl

theorem onNerve_support (x : (nerve U hU).Realization) :
    (F.onNerve hU hV x).val.support = x.val.support.image F.index :=
  support_realizationMap (F.simplicial hU hV) x

/-- When all active indices map to a single index, their image is the vertex of total weight one. -/
theorem onNerve_eq_vertex (x : (nerve U hU).Realization) (j : κ)
    (h : ∀ i ∈ x.val.support, F.index i = j) :
    F.onNerve hU hV x = vertex (nerve V hV) j := by
  apply Subtype.ext
  ext k
  rw [onNerve_apply, vertex_val, Finsupp.single_apply]
  by_cases hj : j = k
  · subst k
    rw [ite_eq_left rfl, ← Realization.sum_eq_one _ x]
    exact Finset.sum_congr rfl fun i hi => ite_eq_left (h i hi)
  · rw [ite_eq_right hj]
    exact Finset.sum_eq_zero fun i hi => ite_eq_right (fun e => hj ((h i hi).symm.trans e))

theorem onNerve_identity :
    (identity U).onNerve hU hU = ContinuousMap.id (nerve U hU).Realization := by
  have h : (identity U).simplicial hU hU =
      SimplicialMap.id (nerve U hU).toPreAbstractSimplicialComplex :=
    DFunLike.ext _ _ fun i => by rw [SimplicialMap.id_apply]; rfl
  rw [onNerve, h, SimplicialMap.realizationMap_id]

theorem onNerve_comp :
    (G.comp F).onNerve hU hW = (G.onNerve hV hW).comp (F.onNerve hU hV) := by
  have h : (G.comp F).simplicial hU hW = (G.simplicial hV hW).comp (F.simplicial hU hV) :=
    DFunLike.ext _ _ fun i => by rw [SimplicialMap.comp_apply]; rfl
  rw [onNerve, h, SimplicialMap.realizationMap_comp]
  rfl

theorem contiguous_of_base_eq (F' : CoverMorphism U V) (h : F.base = F'.base) :
    AreContiguous (F.simplicial hU hV) (F'.simplicial hU hV) := by
  intro s hs
  obtain ⟨hne, x, hx⟩ := mem_nerve_iff.mp hs
  refine mem_nerve_iff.mpr ⟨(hne.image _).inl, F.base x, Set.mem_iInter₂.mpr fun j hj => ?_⟩
  rcases Finset.mem_union.mp hj with hj | hj
  · exact Set.mem_iInter₂.mp (F.mem_image_inter hx) j hj
  · rw [h]
    exact Set.mem_iInter₂.mp (F'.mem_image_inter hx) j hj

theorem onNerve_homotopic (F' : CoverMorphism U V) (h : F.base = F'.base) :
    (F.onNerve hU hV).Homotopic (F'.onNerve hU hV) :=
  (F.contiguous_of_base_eq hU hV F' h).homotopic_realizationMap

/-- The induced map on the homotopy colimit is continuous in the weak topology,
as can be checked on the face charts. -/
def onColimit :
    C(NerveHomotopyColimit U hU, NerveHomotopyColimit V hV) where
  toFun z := ⟨F.base z.point, F.onNerve hU hV z.coord, by
    rw [onNerve_support]
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact F.mapsTo i (z.mem_of_mem_support i hi)⟩
  continuous_toFun := by
    refine (NerveHomotopyColimit.continuous_iff_faceMap U hU).2 fun s => ?_
    let t : Face (nerve V hV) :=
      ⟨s.val.image F.index, (F.simplicial hU hV).map_face s.property⟩
    let g : ↥(⋂ i ∈ s.val, U i) × StandardSimplex s.val →
        ↥(⋂ i ∈ t.val, V i) × StandardSimplex t.val := fun z =>
      (⟨F.base z.1.val, F.mem_image_inter z.1.property⟩, StandardSimplex.map z.2 F.index)
    have hg : Continuous g :=
      ((F.base.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
        ((StandardSimplex.continuous_map F.index).comp continuous_snd)
    refine ((NerveHomotopyColimit.continuous_faceMap V hV t).comp hg).congr fun z =>
      NerveHomotopyColimit.ext rfl (Subtype.ext ?_)
    simp only [Function.comp_apply, NerveHomotopyColimit.faceMap_coord, onNerve,
      SimplicialMap.realizationMap_val, faceInclusion_val, StandardSimplex.map_val, g]
    rfl

theorem projSpace_comp :
    (NerveHomotopyColimit.projSpace V hV).comp (F.onColimit hU hV) =
      F.base.comp (NerveHomotopyColimit.projSpace U hU) := rfl

theorem projRealization_comp :
    (NerveHomotopyColimit.projRealization V hV).comp (F.onColimit hU hV) =
      (F.onNerve hU hV).comp (NerveHomotopyColimit.projRealization U hU) := rfl

theorem onColimit_identity : (identity U).onColimit hU hU =
    ContinuousMap.id (NerveHomotopyColimit U hU) := by
  refine ContinuousMap.ext fun x => NerveHomotopyColimit.ext rfl ?_
  exact DFunLike.congr_fun (onNerve_identity hU) x.coord

theorem onColimit_comp : (G.comp F).onColimit hU hW =
    (G.onColimit hV hW).comp (F.onColimit hU hV) := by
  refine ContinuousMap.ext fun x => NerveHomotopyColimit.ext rfl ?_
  exact DFunLike.congr_fun (onNerve_comp F G hU hV hW) x.coord

end

section GoodCovers

variable {X ι : Type u} {Y κ : Type v}
    [TopologicalSpace X] [ParacompactSpace X] [NormalSpace X]
    [TopologicalSpace Y] [ParacompactSpace Y] [NormalSpace Y]
    {U : ι → Set X} {V : κ → Set Y}
    (F : CoverMorphism U V) (hU : ∀ i, (U i).Nonempty) (hV : ∀ i, (V i).Nonempty)
    (hoU : ∀ i, IsOpen (U i)) (hoV : ∀ i, IsOpen (V i))
    (hcU : ⋃ i, U i = Set.univ) (hcV : ⋃ i, V i = Set.univ)
    (hgU : ∀ σ : Finset ι, σ.Nonempty → (⋂ i ∈ σ, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, U i))
    (hgV : ∀ σ : Finset κ, σ.Nonempty → (⋂ i ∈ σ, V i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, V i))

private theorem equiv_square {A B C D : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    {p : C(A, C)} {q : C(B, D)} {f : C(A, B)} {g : C(C, D)}
    (hp : ∃ e : A ≃ₕ C, e.toFun = p) (hq : ∃ e : B ≃ₕ D, e.toFun = q)
    (h : q.comp f = g.comp p) :
    (∃ e : A ≃ₕ B, e.toFun = f) ↔ (∃ e : C ≃ₕ D, e.toFun = g) := by
  constructor
  · rintro ⟨ef, hef⟩
    apply exists_homotopyEquiv_of_comp_right hp
    obtain ⟨eq, heq⟩ := hq
    refine ⟨ef.trans eq, ?_⟩
    rw [← h, ← heq, ← hef]
    rfl
  · rintro ⟨eg, heg⟩
    apply exists_homotopyEquiv_of_comp_left hq
    obtain ⟨ep, hep⟩ := hp
    refine ⟨ep.trans eg, ?_⟩
    rw [h, ← heg, ← hep]
    rfl

include hoU hoV hcU hcV hgU hgV in
/-- For a morphism of good open covers, the nerve map is a homotopy equivalence
if and only if the underlying map of spaces is a homotopy equivalence. -/
theorem onNerve_homotopyEquiv_iff :
    (∃ e : (nerve U hU).Realization ≃ₕ (nerve V hV).Realization,
      e.toFun = F.onNerve hU hV) ↔ (∃ e : X ≃ₕ Y, e.toFun = F.base) := by
  exact (equiv_square (exists_homotopyEquiv_projRealization U hU hgU)
    (exists_homotopyEquiv_projRealization V hV hgV)
    (F.projRealization_comp hU hV)).symm.trans
      (equiv_square (exists_homotopyEquiv_projSpace U hoU hU hcU)
        (exists_homotopyEquiv_projSpace V hoV hV hcV) (F.projSpace_comp hU hV))

end GoodCovers

section Refinement

variable {X ι κ : Type u} [TopologicalSpace X]
    {U : ι → Set X} {V : κ → Set X}

/-- A refinement need not be injective on indices. -/
def refinement (φ : ι → κ) (h : ∀ i, U i ⊆ V (φ i)) : CoverMorphism U V :=
  ⟨ContinuousMap.id X, φ, fun i => h i⟩

theorem refinement_homotopyEquiv [ParacompactSpace X] [NormalSpace X]
    (hU : ∀ i, (U i).Nonempty) (hV : ∀ i, (V i).Nonempty)
    (hoU : ∀ i, IsOpen (U i)) (hoV : ∀ i, IsOpen (V i))
    (hcU : ⋃ i, U i = Set.univ)
    (hgU : ∀ σ : Finset ι, σ.Nonempty → (⋂ i ∈ σ, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, U i))
    (hgV : ∀ σ : Finset κ, σ.Nonempty → (⋂ i ∈ σ, V i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, V i))
    (φ : ι → κ) (h : ∀ i, U i ⊆ V (φ i)) :
    ∃ e : (nerve U hU).Realization ≃ₕ (nerve V hV).Realization,
      e.toFun = (refinement φ h).onNerve hU hV := by
  have hcV : ⋃ i, V i = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcU.symm ▸ Set.mem_univ x : x ∈ ⋃ i, U i)
    exact Set.mem_iUnion.mpr ⟨φ i, h i hi⟩
  exact ((refinement φ h).onNerve_homotopyEquiv_iff hU hV hoU hoV hcU hcV hgU hgV).mpr
    ⟨ContinuousMap.HomotopyEquiv.refl X, rfl⟩

end Refinement

end CoverMorphism
end TopComb.Nerve
