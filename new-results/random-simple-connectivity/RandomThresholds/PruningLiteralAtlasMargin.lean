import RandomThresholds.PruningLiteralAtlasAdapter
import RandomThresholds.PruningQuotientCap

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
theorem sphere_change_decEq {W : Type} {d d' : DecidableEq W} {C : PC W}
    (h : @IsCombinatorialSphere W d C 2) : @IsCombinatorialSphere W d' C 2 := by
  rw [Subsingleton.elim d' d]
  exact h

variable {n n0 : ℕ} {K : AbstractSimplicialComplex (Fin n)}
variable (G : SimpleGraph (Fin n0))
variable {B : Type} [DecidableEq B] [Fintype B]
variable (test : B→Finset (Fin n0)) (T : LiteralSphereAtlas test)
noncomputable local instance : Fintype T.Index := @Fintype.ofFinite _ T.finiteIndex
noncomputable local instance : ∀ i,Fintype (T.Vertex i) := fun i=>@Fintype.ofFinite _ (T.finiteVertex i)
noncomputable local instance : ∀ i,Fintype (T.Face i) := fun i=>@Fintype.ofFinite _ (T.finiteFace i)
noncomputable local instance : DecidableEq T.Index := Classical.decEq _
noncomputable local instance : LinearOrder (Sigma T.Vertex) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
noncomputable local instance : Fintype (OriginalEdge K) := Fintype.ofFinite _
noncomputable local instance : Fintype (OriginalTriangle K) := Fintype.ofFinite _

variable {N : ℕ} (A : ActiveConfig (originalTriComplex K) N)
variable (c : ActiveComponent (originalTriComplex K) A)
variable (φ : Fin n0→Fin n) (π : B→OriginalTriangle K)
variable (hProj : ∀ a,(test a).image φ=originalTriangleTest K (π a))
variable (hOld : ∀ a,π a∈(componentLeafState A c).faces)
variable (hCover : ∀ f∈(componentLeafState A c).faces,∃ a,π a=f)
variable (hOrig : ∀ a,test a∈G.cliqueComplex)
variable (hCap : ∀ s : Finset (Fin n0),s∈G.cliqueComplex →
    (↑s : Set (Fin n0))⊆T.labelRange test → s.image φ∈K)
variable (L R : ℕ)

def literalMarkedBudget : ℕ :=
  T.auxCount test+2*(T.vertexCount test-
    ((sheetVertices (literalSheet test T)).image (literalProjectedLabel test T φ)).card)+3*Nat.card T.lost

theorem literalProtectedMarkBudget_le :
    protectedMarkBudget (literalSheet test T) (literalProjectedLabel test T φ)
      (literalAux test T) (literalLost test T π) ≤ literalMarkedBudget test T φ := by
  unfold protectedMarkBudget literalMarkedBudget
  rw [literalSheet_vertexCount]
  exact Nat.add_le_add (Nat.add_le_add_right (literalSheet_auxCount test T) _)
    (Nat.mul_le_mul_left _ (literalLost_count test T π))

include hProj hOld hCover hOrig hCap in
theorem literalAtlas_localComponentDisks
    (hc : c∈activeComponents (originalTriComplex K) A) (hR : 0<R)
    (hExclude : ∃ (r : T.Index→Finset (Sigma T.Vertex)) (trees : T.Index→BlockTree (Sigma T.Vertex)),
      (∀ i,Represents (literalSheet test T i) (r i) (trees i)) ∧
      ∀ marks : Finset (T.Index×Finset (Sigma T.Vertex)), literalAux test T⊆marks →
        (∀ p∈marks,p.2∈literalSheet test T p.1 ∧ p.2.card=3) →
        (∀ i,LeavesHit (sheetMarks marks i) (trees i)) →
        literalMarkedBudget test T φ+(componentLeafState A c).faces.card/(L+1)+
          componentVertices (originalTriComplex K) A c/R < marks.card) :
    Nonempty (LocalComponentDisks (originalTriComplex K) A L R c) := by
  classical
  let S := literalSheet test T
  let lab := literalProjectedLabel test T φ
  let aux := literalAux test T
  let lost := literalLost test T π
  have hS (i : T.Index) : @IsCombinatorialSphere (Sigma T.Vertex) LinearOrder.toDecidableEq (S i) 2 := by
    exact sphere_change_decEq (literalSheet_sphere test T i)
  obtain ⟨root,trees,htrees,hExclude'⟩ := hExclude
  have hcover : ∀ f∈(componentLeafState A c).faces\lost,∃ i g,g∈S i ∧ g.card=3 ∧
      g.image (fun v=>lab (i,v))=originalTriangleTest K f := by
    intro f hf
    obtain ⟨a,rfl⟩ := hCover f (mem_sdiff.mp hf).1
    exact literalSheet_projected_cover test T φ π (originalTriangleTest K) hProj a (mem_sdiff.mp hf).2
  have haux : ∀ i f,f∈S i→f.card=3→(i,f)∉aux→
      ∃ F∈(componentLeafState A c).faces,originalTriangleTest K F=f.image (fun v=>lab (i,v)) := by
    intro i f hf hfc hn
    obtain ⟨a,he⟩ := literalSheet_projected_unmarked test T φ π (originalTriangleTest K) hProj i f hf hfc hn
    exact ⟨π a,hOld a,he.symm⟩
  have hcap (i : T.Index) (b : IrredBlock (Sigma T.Vertex)) (hb : LeafIn b (trees i))
      (hclean : ∀ f∈b.sphere,f.card=3→f∉sheetMarks aux i) :
      b.root.image (fun v=>lab (i,v))∈K := by
    let lab0 := fun v => literalLabel test T (i,v)
    have hcleanOrig : ∀ f∈S i, f.card=3→f∉sheetMarks aux i→f.image lab0∈G.cliqueComplex := by
      intro f hf hfc hn
      obtain ⟨a,he⟩ := literalSheet_unmarked_original test T i f hf hfc
        (fun hm=>hn ((mem_sheetMarks _ _ _).mpr hm))
      rw [he]
      exact hOrig a
    have hc := clean_actual_lift_cap G lab0 (htrees i) hb hclean hcleanOrig
    have hsub : (↑(b.root.image lab0):Set (Fin n0))⊆T.labelRange test := by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      exact ⟨u,rfl⟩
    have H := hCap _ hc hsub
    rw [image_image] at H
    exact H
  refine localComponentDisks_of_protected_exclusion A c S hS lab aux root trees htrees lost
    hcover haux (literalSheet_aux_actual test T) hcap L R hc hR ?_
  intro marks hm hactual hhit
  have hB : protectedMarkBudget S lab aux lost ≤ literalMarkedBudget test T φ :=
    literalProtectedMarkBudget_le test T φ π
  have hG := hExclude' marks hm hactual hhit
  omega

#print axioms literalAtlas_localComponentDisks
end
end RandomThresholds.PlanarEnumeration.QuotientClean
