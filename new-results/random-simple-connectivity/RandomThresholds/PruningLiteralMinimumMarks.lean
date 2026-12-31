import RandomThresholds.PruningLiteralAtlasMargin
import RandomThresholds.PruningQuotientCap
import RandomThresholds.PruningComponentMinimumMarks

/-! A literal repaired sphere atlas of a genuine active component
supplies the actual protected clean-leaf margin. The only remaining
input is exclusion of its marked atlas in the numerical mark budget.
Original labels and projected chart labels are distinct types.
-/
namespace RandomThresholds.PlanarEnumeration.QuotientClean
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex RandomThresholds.Pruning
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
theorem minimum_sphere_change_decEq {W : Type} {d d' : DecidableEq W} {C : PC W}
    (h : @IsCombinatorialSphere W d C 2) : @IsCombinatorialSphere W d' C 2 := by
  rw [Subsingleton.elim d' d]
  exact h

variable {n n0 : ℕ} {K : AbstractSimplicialComplex (Fin n)}
variable (G : SimpleGraph (Fin n0))
variable {B : Type} [DecidableEq B] [Fintype B]
variable (test : B→Finset (Fin n0)) (T : LiteralSphereAtlas test)
noncomputable local instance LiteralMinimumMarksLocalInst1 : Fintype T.Index := @Fintype.ofFinite _ T.finiteIndex
noncomputable local instance LiteralMinimumMarksLocalInst2 : ∀ i,Fintype (T.Vertex i) := fun i=>@Fintype.ofFinite _ (T.finiteVertex i)
noncomputable local instance LiteralMinimumMarksLocalInst3 : ∀ i,Fintype (T.Face i) := fun i=>@Fintype.ofFinite _ (T.finiteFace i)
noncomputable local instance LiteralMinimumMarksLocalInst4 : DecidableEq T.Index := Classical.decEq _
noncomputable local instance LiteralMinimumMarksLocalInst5 : LinearOrder (Sigma T.Vertex) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
noncomputable local instance LiteralMinimumMarksLocalInst6 : Fintype (OriginalEdge K) := Fintype.ofFinite _
noncomputable local instance LiteralMinimumMarksLocalInst7 : Fintype (OriginalTriangle K) := Fintype.ofFinite _

variable {a : Fin n} {w : List (Dart (OriginalEdge K))}
variable (N : MinimumNullState (originalTriComplex K) a w)
variable (C : Finset (OriginalTriangle K)) (hC : C⊆N.state.faces)
variable (hAdj : ∀ f ∈ C, ∀ g ∈ N.state.faces, ∀ e, (originalTriComplex K).incident e f →
    (originalTriComplex K).incident e g → g ∈ C)
variable (φ : Fin n0→Fin n) (π : B→OriginalTriangle K)
variable (hProj : ∀ a,(test a).image φ=originalTriangleTest K (π a))
variable (hOld : ∀ a,π a∈C)
variable (hCover : ∀ f∈C,∃ a,π a=f)
variable (hOrig : ∀ a,test a∈G.cliqueComplex)
variable (hCap : ∀ s : Finset (Fin n0),s∈G.cliqueComplex →
    (↑s : Set (Fin n0))⊆T.labelRange test → s.image φ∈K)

include hProj hOld hCover hOrig hCap hC hAdj in
theorem literalAtlas_component_minimum_marks :
    ∃ marks : Finset (T.Index×Finset (Sigma T.Vertex)),
      literalAux test T⊆marks ∧
      (∀ p∈marks,p.2∈literalSheet test T p.1 ∧ p.2.card=3) ∧
      (∀ i r trees,Represents (literalSheet test T i) r trees →
         LeavesHit (sheetMarks marks i) trees) ∧
      marks.card≤literalMarkedBudget test T φ+2*w.length := by
  classical
  let S := literalSheet test T
  let lab := literalProjectedLabel test T φ
  let aux := literalAux test T
  let lost := literalLost test T π
  have hS (i : T.Index) : @IsCombinatorialSphere (Sigma T.Vertex) LinearOrder.toDecidableEq (S i) 2 := by
    exact minimum_sphere_change_decEq (literalSheet_sphere test T i)
  have hcover : ∀ f∈C\lost,∃ i g,g∈S i ∧ g.card=3 ∧
      g.image (fun v=>lab (i,v))=originalTriangleTest K f := by
    intro f hf
    obtain ⟨a,rfl⟩ := hCover f (mem_sdiff.mp hf).1
    exact literalSheet_projected_cover test T φ π (originalTriangleTest K) hProj a (mem_sdiff.mp hf).2
  have haux : ∀ i f,f∈S i→f.card=3→(i,f)∉aux→
      ∃ F∈C,originalTriangleTest K F=f.image (fun v=>lab (i,v)) := by
    intro i f hf hfc hn
    obtain ⟨a,he⟩ := literalSheet_projected_unmarked test T φ π (originalTriangleTest K) hProj i f hf hfc hn
    exact ⟨π a,hOld a,he.symm⟩

  have hcap (i : T.Index) (r : Finset (Sigma T.Vertex)) (tree : BlockTree (Sigma T.Vertex))
      (htree : Represents (S i) r tree) (b : IrredBlock (Sigma T.Vertex)) (hb : LeafIn b tree)
      (hclean : ∀ f∈b.sphere,f.card=3→(i,f)∉aux)
      (_ : Set.InjOn (fun v=>lab (i,v)) b.sphere.vertices)
      (_ : ∀ e∈b.sphere,e.card=2→e.image (fun v=>lab (i,v))∈K) :
      b.root.image (fun v=>lab (i,v))∈K := by
    let lab0 := fun v => literalLabel test T (i,v)
    have hcleanOrig : ∀ f∈S i, f.card=3→f∉sheetMarks aux i→f.image lab0∈G.cliqueComplex := by
      intro f hf hfc hn
      obtain ⟨a,he⟩ := literalSheet_unmarked_original test T i f hf hfc
        (fun hm=>hn ((mem_sheetMarks _ _ _).mpr hm))
      rw [he]
      exact hOrig a
    have hc := clean_actual_lift_cap G lab0 htree hb
      (fun f hf hc hm=>hclean f hf hc ((mem_sheetMarks _ _ _).mp hm)) hcleanOrig
    have hsub : (↑(b.root.image lab0):Set (Fin n0))⊆T.labelRange test := by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      exact ⟨u,rfl⟩
    have H := hCap _ hc hsub
    rw [image_image] at H
    exact H
  obtain ⟨M,hM,hactual,hhit,hbudget⟩ := component_minimum_marked_sheet_family_lostK
    N C hC hAdj S hS lab aux (literalSheet_aux_actual test T) lost hcover haux hcap
  refine ⟨M,hM,hactual,hhit,?_⟩
  rw [sum_sheetMarks_card] at hbudget
  have hb := literalProtectedMarkBudget_le test T φ π
  change protectedMarkBudget S lab aux lost ≤ literalMarkedBudget test T φ at hb
  unfold protectedMarkBudget at hb
  omega

#print axioms literalAtlas_component_minimum_marks
end
end RandomThresholds.PlanarEnumeration.QuotientClean
