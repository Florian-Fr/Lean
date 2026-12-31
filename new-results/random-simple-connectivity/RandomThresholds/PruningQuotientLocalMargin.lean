import RandomThresholds.PruningLocalMargin
import RandomThresholds.PruningQuotientSmallLeafSupply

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
variable (lab : I×V→Fin n) (M : Finset (I×Finset V))
variable (hdup : ∀ iv∈duplicateVertices (sheetVertices S) lab,
        ∃ f∈sheetMarks M iv.1, f∈S iv.1 ∧ f.card=3 ∧ iv.2∈f)
variable (r : I→Finset V) (T : I→BlockTree V)
variable (h : ∀ i, Represents (S i) (r i) (T i))
variable (roles : ∀ i, CleanLeafRoles K (S i) (sheetMarks M i) (fun v=>lab (i,v)))
variable (hcap : ∀ i b, LeafIn b (T i) →
  (∀ f∈b.sphere,f.card=3→f∉sheetMarks M i) →
  b.root.image (fun v=>lab (i,v))∈K)
variable (lost : Finset (OriginalTriangle K))
variable (havoidLost : ∀ i b, LeafIn b (T i) → (∀ f∈b.sphere,f.card=3→f∉sheetMarks M i) →
  ∀ v∈b.sphere.vertices, v∉b.root → ∀ F∈lost, lab (i,v)∉originalTriangleTest K F)
variable (hcover : ∀ f∈(componentLeafState A c).faces \ lost, ∃ j g, g∈S j ∧ g.card=3 ∧
        g.image (fun v => lab (j,v))=originalTriangleTest K f)
variable (haux : ∀ j f, f∈S j → f.card=3 → (j,f)∉M →
      ∃ F∈(componentLeafState A c).faces, originalTriangleTest K F=f.image (fun v => lab (j,v)))
variable (L R : ℕ)

include hS h roles hcap hdup hcover haux havoidLost in
theorem localComponentDisks_of_exclusion (hc : c∈activeComponents (originalTriComplex K) A)
    (hR : 0<R) (hbase : ∀ p∈M,p.2∈S p.1 ∧ p.2.card=3)
    (hexclude : ∀ M' : Finset (I×Finset V), M⊆M' →
      (∀ p∈M',p.2∈S p.1 ∧ p.2.card=3) →
      (∀ i,LeavesHit (sheetMarks M' i) (T i)) →
      M.card+(componentLeafState A c).faces.card/(L+1)+
        componentVertices (originalTriComplex K) A c/R < M'.card) :
    Nonempty (LocalComponentDisks (originalTriComplex K) A L R c) := by
  classical
  let J := SmallLeafIndex M T L
  let D := smallLeafDisks A c S hS lab M hdup r T h roles hcap lost havoidLost hcover haux L hc
  have hq := enough_small_clean_leaves S hS lab M hdup r T h roles hcap
    (componentLeafState A c) haux L (componentVertices (originalTriComplex K) A c) R hR hbase hexclude
  refine ⟨⟨J,D,smallLeafDisks_contained A c S hS lab M hdup r T h roles hcap lost havoidLost hcover haux L hc,?_⟩⟩
  have hcard : Fintype.card J=(smallCleanLeaves M T L).card := Fintype.card_coe _
  rwa [hcard]

#print axioms localComponentDisks_of_exclusion
end
end RandomThresholds.PlanarEnumeration.QuotientClean
