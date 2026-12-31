import RandomThresholds.PruningQuotientLocalMargin
import RandomThresholds.PlanarEnumerationProtectedMarks

/-! The genuine chart auxiliary marks, duplicate quotient-role
labels, and lost original faces suffice for protected clean leaf
pruning. This is the precise marked-certificate count consumed by
the geometric component margin. -/
namespace RandomThresholds.PlanarEnumeration.QuotientClean
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex RandomThresholds.Pruning
noncomputable section
set_option linter.unusedSectionVars false
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [LinearOrder V]
variable {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}
noncomputable local instance : Fintype (OriginalEdge K) := Fintype.ofFinite _
noncomputable local instance : Fintype (OriginalTriangle K) := Fintype.ofFinite _
variable {N : ℕ} (A : ActiveConfig (originalTriComplex K) N)
variable (c : ActiveComponent (originalTriComplex K) A)
variable (S : I→PC V) (hS : ∀ i, (S i).IsCombinatorialSphere 2)
variable (lab : I×V→Fin n) (aux : Finset (I×Finset V))
variable (r : I→Finset V) (T : I→BlockTree V)
variable (h : ∀ i, Represents (S i) (r i) (T i))
variable (lost : Finset (OriginalTriangle K))
variable (hcover : ∀ f∈(componentLeafState A c).faces \ lost, ∃ j g, g∈S j ∧ g.card=3 ∧
        g.image (fun v => lab (j,v))=originalTriangleTest K f)
variable (haux : ∀ j f, f∈S j → f.card=3 → (j,f)∉aux →
      ∃ F∈(componentLeafState A c).faces, originalTriangleTest K F=f.image (fun v => lab (j,v)))
variable (hOrig : ∀ p∈aux,p.2∈S p.1 ∧ p.2.card=3)
variable (hcap : ∀ i b, LeafIn b (T i) →
  (∀ f∈b.sphere,f.card=3→f∉sheetMarks aux i) →
  b.root.image (fun v=>lab (i,v))∈K)
variable (L R : ℕ)

def protectedMarkBudget : ℕ :=
  aux.card+2*((sheetVertices S).card-((sheetVertices S).image lab).card)+3*lost.card

include hS h hcover haux hOrig hcap in
/-- Exact actual local supply from an excluded all-leaves-hit
certificate after repair, including the cost of lost faces. -/
theorem localComponentDisks_of_protected_exclusion
    (hc : c∈activeComponents (originalTriComplex K) A) (hR : 0<R)
    (hexclude : ∀ M' : Finset (I×Finset V), aux⊆M' →
      (∀ p∈M',p.2∈S p.1 ∧ p.2.card=3) →
      (∀ i,LeavesHit (sheetMarks M' i) (T i)) →
      protectedMarkBudget S lab aux lost+(componentLeafState A c).faces.card/(L+1)+
        componentVertices (originalTriComplex K) A c/R < M'.card) :
    Nonempty (LocalComponentDisks (originalTriComplex K) A L R c) := by
  classical
  have hhaux : ∀ i f, f∈S i → f.card=3 → (i,f)∉aux →
      (f.image (fun v=>lab (i,v))).card=3 ∧ f.image (fun v=>lab (i,v))∈K := by
    intro i f hf hfc hn
    obtain ⟨F,_,he⟩ := haux i f hf hfc hn
    rw [← he]
    exact ⟨originalTriangleTest_card _ F,originalTriangleTest_mem _ F⟩
  obtain ⟨M0,hM0,hM0Orig,roles0,hdup0,hbud0⟩ := global_clean_marks_exists K S hS aux lab hhaux hOrig
  let P := lost.biUnion (originalTriangleTest K)
  have hp : P.card≤3*lost.card := by
    have h := card_biUnion_le (s:=lost) (t:=originalTriangleTest K)
    simp only [originalTriangleTest_card,sum_const_nat (fun _ _ => rfl)] at h
    change P.card≤lost.card*3 at h
    omega
  obtain ⟨M,hM,hMOrig,hdup,hprotect,hbud⟩ := protect_sheet_labels S hS lab M0 P hM0Orig hdup0
  have hsub := hM0.trans hM
  rw [sum_sheetMarks_card] at hbud0
  have hMbud : M.card≤protectedMarkBudget S lab aux lost := by unfold protectedMarkBudget; omega
  have roles (i : I) : CleanLeafRoles K (S i) (sheetMarks M i) (fun v=>lab (i,v)) := by
    refine ⟨?_,?_⟩
    · intro v hv w hw hn he
      obtain ⟨f,hf,hrest⟩ := (roles0 i).duplicate_mark v hv w hw hn he
      exact ⟨f,(mem_sheetMarks M i f).mpr (hM ((mem_sheetMarks M0 i f).mp hf)),hrest⟩
    · intro f hf hfc hn
      exact (roles0 i).unmarked_face f hf hfc
        (fun he=>hn ((mem_sheetMarks M i f).mpr (hM ((mem_sheetMarks M0 i f).mp he))))
  have hcap' (i : I) (b : IrredBlock V) (hb : LeafIn b (T i))
      (hclean : ∀ f∈b.sphere,f.card=3→f∉sheetMarks M i) :
      b.root.image (fun v=>lab (i,v))∈K := by
    apply hcap i b hb
    intro f hf hfc hn
    exact hclean f hf hfc ((mem_sheetMarks M i f).mpr (hsub ((mem_sheetMarks aux i f).mp hn)))
  have hav (i : I) (b : IrredBlock V) (hb : LeafIn b (T i))
      (hclean : ∀ f∈b.sphere,f.card=3→f∉sheetMarks M i)
      (v : V) (hv : v∈b.sphere.vertices) (hvr : v∉b.root)
      (f : OriginalTriangle K) (hf : f∈lost) :
      lab (i,v)∉originalTriangleTest K f := by
    intro hn
    exact clean_interior_avoids_protected S i (hS i) lab M P hprotect (h i) hb hclean hv hvr
      (mem_biUnion.mpr ⟨f,hf,hn⟩)
  apply localComponentDisks_of_exclusion A c S hS lab M hdup r T h roles hcap' lost hav hcover
    (fun j f hf hfc hn=>haux j f hf hfc (fun hm=>hn (hsub hm))) L R hc hR hMOrig
  intro M' hM' hactual hhit
  have hh := hexclude M' (hsub.trans hM') hactual hhit
  omega

#print axioms localComponentDisks_of_protected_exclusion
end
end RandomThresholds.PlanarEnumeration.QuotientClean
