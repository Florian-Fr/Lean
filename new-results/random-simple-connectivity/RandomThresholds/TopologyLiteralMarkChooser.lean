import RandomThresholds.TopologyLiteralMarkedCatalogue
import RandomThresholds.TopologyMarkedAtlasChooser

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
noncomputable local instance literalChooseIndex : Fintype T.Index := @Fintype.ofFinite _ T.finiteIndex
noncomputable local instance literalChooseVertex : ∀ i,Fintype (T.Vertex i) := fun i=>@Fintype.ofFinite _ (T.finiteVertex i)
noncomputable local instance literalChooseEdge : ∀ i,Fintype (T.Edge i) := fun i=>@Fintype.ofFinite _ (T.finiteEdge i)
noncomputable local instance literalChooseFace : ∀ i,Fintype (T.Face i) := fun i=>@Fintype.ofFinite _ (T.finiteFace i)
noncomputable local instance literalChooseIndexEq : DecidableEq T.Index := Classical.decEq _
noncomputable local instance literalChooseOrder : LinearOrder (Sigma T.Vertex) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

theorem literal_marked_catalogue_chooser
    (D : ℕ) (hChoose : ∀ (r : T.Index→Finset (Sigma T.Vertex)) (trees : T.Index→BlockTree (Sigma T.Vertex)),
      (∀ i,Represents (literalSheet test T i) (r i) (trees i)) →
      ∃ M : Finset (T.Index×Finset (Sigma T.Vertex)),
        (∀ p∈M,p.2∈literalSheet test T p.1 ∧ p.2.card=3) ∧
        (∀ i,LeavesHit (sheetMarks M i) (trees i)) ∧ M.card≤D) :
    let q := fun i => (literalSheet test T i).vertices.ncard
    ∃ J : T.Index→ℕ, ∃ C : ∀ i, MarkedClass (Fin (q i)) (J i),
      ∃ labels : ∀ i, Fin (q i) → Fin n0,
      ∃ erasures : ∀ i, Finset (Finset (Fin (q i))),
        (∑ i, J i) ≤ D ∧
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
  exact marked_sheet_catalogue_of_mark_chooser R (literalLabel test T) (literalAux test T) D
    (fun trees hT=>hChoose root trees hT) (literalTestSupport test) (literalLostTests test T)
    (literalLostTests_subset test T) (literalSheet_test_cover test T) (literalSheet_test_aux test T)


end RandomThresholds.PlanarEnumeration
