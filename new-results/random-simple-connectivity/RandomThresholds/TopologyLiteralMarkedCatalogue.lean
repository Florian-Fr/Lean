import RandomThresholds.TopologyMarkedAtlasCatalogue
import RandomThresholds.TopologyFlagProtectedMarks
import RandomThresholds.TopologyAtlasEuler

/-! Actual literal chart family to marked test catalogue. The marks
are selected after the exact restricted finite chart representation,
so no assumption that all rootings have the same leaf set is used. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open RandomThresholds.Pruning TriComplex
variable {B : Type} -- original test identities
variable {n0 : ℕ} [Fintype B] [DecidableEq B]
variable (test : B→Finset (Fin n0)) (T : LiteralSphereAtlas test)
noncomputable local instance literalMarkedIndex : Fintype T.Index := @Fintype.ofFinite _ T.finiteIndex
noncomputable local instance literalMarkedVertex : ∀ i,Fintype (T.Vertex i) := fun i=>@Fintype.ofFinite _ (T.finiteVertex i)
noncomputable local instance literalMarkedEdge : ∀ i,Fintype (T.Edge i) := fun i=>@Fintype.ofFinite _ (T.finiteEdge i)
noncomputable local instance literalMarkedFace : ∀ i,Fintype (T.Face i) := fun i=>@Fintype.ofFinite _ (T.finiteFace i)
noncomputable local instance literalMarkedIndexEq : DecidableEq T.Index := Classical.decEq _
noncomputable local instance literalMarkedOrder : LinearOrder (Sigma T.Vertex) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

noncomputable def literalTestSupport : Finset (Finset (Fin n0)) := univ.image test
noncomputable def literalLostTests : Finset (Finset (Fin n0)) := (Set.toFinite T.lost).toFinset.image test

theorem literalLostTests_subset : literalLostTests test T⊆literalTestSupport test := by
  intro f hf
  obtain ⟨a,_,rfl⟩ := mem_image.mp hf
  exact mem_image_of_mem _ (mem_univ _)

theorem literalLostTests_card : (literalLostTests test T).card≤Nat.card T.lost :=
  literalLost_count test T test

theorem literalSheet_test_cover :
    ∀ f∈literalTestSupport test \ literalLostTests test T,
      ∃ i g,g∈literalSheet test T i ∧ g.card=3 ∧
        g.image (fun v=>literalLabel test T (i,v))=f := by
  intro f hf
  obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_sdiff.mp hf).1
  have ha : a∉T.lost := fun h=>(mem_sdiff.mp hf).2 (mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr h))
  obtain ⟨i,f,hf⟩ := T.cover a ha
  exact ⟨i,dependentSheetFace T.cells i f,(dependentSheetFace_mem T.cells i f).1,
    (dependentSheetFace_mem T.cells i f).2,
      (dependentSheetFace_image T.cells T.lab i f).trans (T.good i f a hf)⟩

theorem literalSheet_test_aux :
    ∀ i (g : Finset (Sigma T.Vertex)), g ∈ literalSheet test T i → g.card=3 → (i,g)∉literalAux test T →
      g.image (fun v=>literalLabel test T (i,v))∈literalTestSupport test := by
  intro i g hg hc hn
  obtain ⟨a,he⟩ := literalSheet_unmarked_original test T i g hg hc hn
  exact he.symm ▸ mem_image_of_mem _ (mem_univ a)

theorem literal_marked_catalogue_leaf_budget
    (M : Finset (T.Index×Finset (Sigma T.Vertex)))
    (hOrig : ∀ p∈M,p.2∈literalSheet test T p.1 ∧ p.2.card=3)
    (G : ℕ) (hLeaves : ∀ (r : T.Index→Finset (Sigma T.Vertex)) (trees : T.Index→BlockTree (Sigma T.Vertex)),
      (∀ i,Represents (literalSheet test T i) (r i) (trees i)) →
        (allCleanLeaves trees M).card≤G) :
    let q := fun i => (literalSheet test T i).vertices.ncard
    ∃ J : T.Index→ℕ, ∃ C : ∀ i, MarkedClass (Fin (q i)) (J i),
      ∃ labels : ∀ i, Fin (q i) → Fin n0,
      ∃ erasures : ∀ i, Finset (Finset (Fin (q i))),
        (∑ i, J i) ≤ M.card+G ∧
        (∀ i, (erasures i).card≤(sheetMarks (literalAux test T) i).card) ∧
        (∀ x : Fin n0, x∈(sheetVertices (literalSheet test T)).image (literalLabel test T) ↔
            ∃ i v, labels i v=x) ∧
        literalTestSupport test = literalLostTests test T ∪
            Finset.univ.biUnion (fun i => (chartTriangles (C i) \ erasures i).image (fun f => f.image (labels i))) := by
  classical
  have hr (i : T.Index) : ∃ f∈literalSheet test T i, f.card=3 := by
    have hs := literalSheet_sphere test T i
    obtain ⟨v,hv⟩ := TopComb.Pseudomanifold.exists_singleton_mem_of_ne_bot hs.ne_bot
    obtain ⟨f,hf,_,hfc⟩ := hs.isPure.exists_coface hv
    exact ⟨f,hf,hfc⟩
  choose root hroot hrootCard using hr
  let R : T.Index→RootedSphere (Sigma T.Vertex) := fun i=>
    ⟨literalSheet test T i,root i,(by convert literalSheet_sphere test T i using 1),
      hroot i,hrootCard i⟩
  exact marked_sheet_catalogue_of_leaf_budget R (literalLabel test T) (literalAux test T) M hOrig G
    (fun trees hT=>hLeaves root trees hT) (literalTestSupport test) (literalLostTests test T)
    (literalLostTests_subset test T) (literalSheet_test_cover test T) (literalSheet_test_aux test T)

end RandomThresholds.PlanarEnumeration
