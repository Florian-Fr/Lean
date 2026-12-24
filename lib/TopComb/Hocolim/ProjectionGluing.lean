module

public import TopComb.Hocolim.HomotopyLemma
public import TopComb.Hocolim.Projection
public import TopComb.Hocolim.ProjectionCW
public import TopComb.Nerve.TwoOutOfThree

/-!
# The gluing lemma by homotopy colimits

Let `U` be a covering of `X` and `V` a covering of `Y` with the same index set, and let `f : X → Y`
be a map with `f (U i) ⊆ V i`. The restrictions of `f` to the intersections `⋂ i ∈ S, U i` form a
map of nerve diagrams, `TopComb.nerveDiagramMap`. If they are homotopy equivalences, then the map of
homotopy colimits is a homotopy equivalence. The square of this map, of `f` and of the two
projections commutes, so `f` is a homotopy equivalence as soon as the projections are
(`TopComb.exists_homotopyEquiv_of_nerveProj`).

By the projection lemma this holds for arbitrary open coverings of paracompact Hausdorff spaces
(`TopComb.exists_homotopyEquiv_of_isOpen_iUnion`), and for arbitrary coverings of CW complexes by
subcomplexes (`TopComb.exists_homotopyEquiv_of_iUnion_subcomplex`). For open coverings `f` is the
composition of the Segal map of `X`, of the map of homotopy colimits, and of the projection to `Y`
(`TopComb.nerveProj_hocolimMap_segalMap`).

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Theorem 15.25,
  Remark 15.26.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Convexity Topology Filter TauCeti TauCeti.SetLike Set
open TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex

open scoped ContinuousMap

namespace TopComb

open GluingData ArrowPicture TrispDiagram

variable {ι X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {K : AbstractSimplicialComplex ι} {U : ι → Set X} {V : ι → Set Y} {f : C(X, Y)}

variable (K) in
/-- **The map of nerve diagrams** given by a map `f` with `f (U i) ⊆ V i`: the restrictions of `f`
to the intersections `⋂ i ∈ S, U i`. -/
def nerveDiagramMap (hf : ∀ i, MapsTo f (U i) (V i)) : nerveDiagram K U ⟶ nerveDiagram K V where
  app v := TopCat.ofHom ⟨fun x => (⟨f (subspaceDiagramVal (hA := antitone_faceInter K U) x),
      mem_faceInter.mpr fun i hi => hf i (mem_faceInter.mp (subspaceDiagramVal_mem x) i hi)⟩ :
        faceInter K V (Chain.obj v 0)),
    (f.continuous.comp continuous_subspaceDiagramVal).subtype_mk _⟩
  naturality e := by
    ext x
    refine subspaceDiagramVal_injective (hA := antitone_faceInter K V) ?_
    refine Eq.trans ?_ (subspaceDiagram_map_val (antitone_faceInter K V) e _).symm
    exact congrArg f (subspaceDiagram_map_val (antitone_faceInter K U) e x)

/-- **The projections are natural**: the square of `f`, of the map of homotopy colimits, and of the
projections commutes. -/
theorem nerveProj_hocolimMap (hf : ∀ i, MapsTo f (U i) (V i)) (z : hocolim (nerveDiagram K U)) :
    nerveProj K V (hocolimMap (nerveDiagramMap K hf) z) = f (nerveProj K U z) := by
  obtain ⟨⟨⟨n, s⟩, t, x⟩, rfl⟩ := (isQuotientMap_hocolimPoint (nerveDiagram K U)).surjective z
  refine (congrArg (nerveProj K V) (hocolimMap_hocolimPoint (nerveDiagramMap K hf) s t x)).trans ?_
  refine (subspaceProj_hocolimPoint (antitone_faceInter K V) s t _).trans ?_
  exact congrArg f (subspaceProj_hocolimPoint (antitone_faceInter K U) s t x).symm

/-- If the restrictions of `f` to the intersections `⋂ i ∈ S, U i → ⋂ i ∈ S, V i` for the faces `S`
of `K` are homotopy equivalences, then the map of the homotopy colimits of the nerve diagrams is a
homotopy equivalence. -/
theorem exists_homotopyEquiv_hocolimMap_nerveDiagramMap (hf : ∀ i, MapsTo f (U i) (V i))
    (h : ∀ S ∈ K, IsHomotopyEquivOn f (⋂ i ∈ S, U i) (⋂ i ∈ S, V i)) :
    ∃ e : hocolim (nerveDiagram K U) ≃ₕ hocolim (nerveDiagram K V),
      e.toFun = (hocolimMap (nerveDiagramMap K hf)).hom :=
  exists_homotopyEquiv_hocolimMap _ fun v => by
    obtain ⟨e, he⟩ := h _ (show Face K from Chain.obj v 0).2
    exact ⟨e, ContinuousMap.ext fun x => Subtype.ext (he x)⟩

/-- **The gluing lemma, general form.** Let the restrictions of `f` to the intersections
`⋂ i ∈ S, U i → ⋂ i ∈ S, V i` for the faces `S` of `K` be homotopy equivalences. If the projections
of the homotopy colimits of the nerve diagrams of `U` and `V` to `X` and to `Y` are homotopy
equivalences, then `f` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_of_nerveProj
    (h : ∀ S ∈ K, IsHomotopyEquivOn f (⋂ i ∈ S, U i) (⋂ i ∈ S, V i))
    (hX : ∃ e : hocolim (nerveDiagram K U) ≃ₕ X, e.toFun = nerveProj K U)
    (hY : ∃ e : hocolim (nerveDiagram K V) ≃ₕ Y, e.toFun = nerveProj K V) :
    ∃ e : X ≃ₕ Y, e.toFun = f := by
  have hf : ∀ i, MapsTo f (U i) (V i) := fun i x hx => by
    obtain ⟨e, he⟩ := h {i} (K.singleton_mem i)
    have hx' : x ∈ ⋂ j ∈ ({i} : Finset ι), U j := by simpa using hx
    have := (e ⟨x, hx'⟩).2
    rw [he] at this
    simpa using this
  obtain ⟨eF, heF⟩ := exists_homotopyEquiv_hocolimMap_nerveDiagramMap hf h
  obtain ⟨eY, heY⟩ := hY
  refine Nerve.exists_homotopyEquiv_of_comp_right hX ⟨eF.trans eY, ContinuousMap.ext fun z => ?_⟩
  refine (congrArg eY.toFun (ContinuousMap.congr_fun heF z)).trans ?_
  exact (ContinuousMap.congr_fun heY _).trans (nerveProj_hocolimMap hf z)

/-- **The map as a composition**: `f` is the composition of the Segal map of `X`, of the map of the
homotopy colimits of the nerve diagrams, and of the projection to `Y`. -/
theorem nerveProj_hocolimMap_segalMap (hf : ∀ i, MapsTo f (U i) (V i)) (φ : PartitionOfUnity ι X)
    (hU : ∀ i, IsOpen (U i)) (hφ : φ.IsSubordinate U)
    (hK : ∀ S : Finset ι, S.Nonempty → (⋂ i ∈ S, U i).Nonempty → S ∈ K) :
    ((nerveProj K V).comp (hocolimMap (nerveDiagramMap K hf)).hom).comp
      (segalMap φ hU hφ (.id X) (fun i => mapsTo_id (U i)) hK) = f :=
  ContinuousMap.ext fun x => (nerveProj_hocolimMap hf _).trans
    (congrArg f (nerveProj_segalMap φ hU hφ (.id X) (fun i => mapsTo_id (U i)) hK x))

/-- **The gluing lemma for open coverings of paracompact Hausdorff spaces.** Let `U` and `V` be open
coverings of the paracompact Hausdorff spaces `X` and `Y` with the same index set, which may be
infinite. If `f : X → Y` restricts to homotopy equivalences `⋂ i ∈ S, U i → ⋂ i ∈ S, V i` for all
nonempty finite sets `S`, then `f` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_of_isOpen_iUnion [ParacompactSpace X] [T2Space X] [ParacompactSpace Y]
    [T2Space Y] (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i)) (hX : ⋃ i, U i = univ)
    (hY : ⋃ i, V i = univ)
    (h : ∀ S : Finset ι, S.Nonempty → IsHomotopyEquivOn f (⋂ i ∈ S, U i) (⋂ i ∈ S, V i)) :
    ∃ e : X ≃ₕ Y, e.toFun = f :=
  exists_homotopyEquiv_of_nerveProj (K := ⊤)
    (fun S hS => h S ((⊤ : AbstractSimplicialComplex ι).isRelLowerSet_faces hS).1)
    (exists_homotopyEquiv_nerveProj_of_isOpen hU hX fun _ hS _ => hS)
    (exists_homotopyEquiv_nerveProj_of_isOpen hV hY fun _ hS _ => hS)

/-- The gluing lemma for locally finite open coverings of normal spaces. -/
theorem exists_homotopyEquiv_of_locallyFinite_iUnion [NormalSpace X] [NormalSpace Y]
    (hUf : LocallyFinite U) (hVf : LocallyFinite V) (hU : ∀ i, IsOpen (U i))
    (hV : ∀ i, IsOpen (V i)) (hX : ⋃ i, U i = univ) (hY : ⋃ i, V i = univ)
    (h : ∀ S : Finset ι, S.Nonempty → IsHomotopyEquivOn f (⋂ i ∈ S, U i) (⋂ i ∈ S, V i)) :
    ∃ e : X ≃ₕ Y, e.toFun = f :=
  exists_homotopyEquiv_of_nerveProj (K := ⊤)
    (fun S hS => h S ((⊤ : AbstractSimplicialComplex ι).isRelLowerSet_faces hS).1)
    (exists_homotopyEquiv_nerveProj_of_locallyFinite hUf hU hX fun _ hS _ => hS)
    (exists_homotopyEquiv_nerveProj_of_locallyFinite hVf hV hY fun _ hS _ => hS)

open Topology.RelCWComplex in
/-- **The gluing lemma for coverings of CW complexes by subcomplexes.** Let `A` and `C` be coverings
of the CW complexes `X` and `Y` by subcomplexes with the same index set. The coverings may be
infinite and need not be locally finite. If `f : X → Y` restricts to homotopy equivalences
`⋂ i ∈ S, A i → ⋂ i ∈ S, C i` for all nonempty finite sets `S`, then `f` is a homotopy equivalence.
The map need not be cellular. -/
theorem exists_homotopyEquiv_of_iUnion_subcomplex [T2Space X] [T2Space Y]
    [CWComplex (univ : Set X)] [CWComplex (univ : Set Y)] {A : ι → Subcomplex (univ : Set X)}
    {C : ι → Subcomplex (univ : Set Y)} (hX : ⋃ i, (A i : Set X) = univ)
    (hY : ⋃ i, (C i : Set Y) = univ)
    (h : ∀ S : Finset ι, S.Nonempty →
      IsHomotopyEquivOn f (⋂ i ∈ S, (A i : Set X)) (⋂ i ∈ S, (C i : Set Y))) :
    ∃ e : X ≃ₕ Y, e.toFun = f :=
  exists_homotopyEquiv_of_nerveProj (K := ⊤)
    (fun S hS => h S ((⊤ : AbstractSimplicialComplex ι).isRelLowerSet_faces hS).1)
    (exists_homotopyEquiv_nerveProj_of_iUnion_subcomplex hX fun _ hS _ => hS)
    (exists_homotopyEquiv_nerveProj_of_iUnion_subcomplex hY fun _ hS _ => hS)

end TopComb
