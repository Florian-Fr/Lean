import RandomThresholds.PruningQuotientLeafAbundance
import RandomThresholds.PruningComponentMarginAssembly

/-! Every small unmarked leaf is included in the actual cap phase,
with its exact finite index cardinal. Combining the amended-mark
exclusion with this theorem supplies the genuine component margin. -/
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
variable (L : ℕ)

abbrev SmallLeafIndex := {p : I×IrredBlock V // p∈smallCleanLeaves M T L}

theorem smallLeafIndex_clean (j : SmallLeafIndex M T L) :
    LeafIn j.1.2 (T j.1.1) ∧ ∀ f∈j.1.2.sphere,f.card=3→f∉sheetMarks M j.1.1 :=
  (mem_allCleanLeaves T M _).mp (mem_filter.mp j.2).1

def smallLeafPatch (j : SmallLeafIndex M T L) :
    CleanLabelledPatchK K j.1.2.sphere (fun v => lab (j.1.1,v)) :=
  allCleanPatch S hS lab M r T h roles hcap ⟨j.1,(mem_filter.mp j.2).1⟩

theorem smallLeafPatch_size (j : SmallLeafIndex M T L) :
    (leafletDiskFaces j.1.1 lab (smallLeafPatch S hS lab M r T h roles hcap L j)).card≤L := by
  exact (allCleanDiskCard S hS lab M r T h roles hcap ⟨j.1,(mem_filter.mp j.2).1⟩).le.trans (mem_filter.mp j.2).2

def smallLeafDisks (hc : c∈activeComponents (originalTriComplex K) A) :
    IndexedCleanDisks (J:=SmallLeafIndex M T L) (originalTriComplex K) A L :=
  componentIndexedCleanDisks A c S hS lab M hdup r T h lost hcover haux
    (fun j : SmallLeafIndex M T L => j.1.1) (fun j=>j.1.2)
    (fun j=>(smallLeafIndex_clean M T L j).1)
    (fun j=>(smallLeafIndex_clean M T L j).2)
    (fun j=>havoidLost j.1.1 j.1.2 (smallLeafIndex_clean M T L j).1 (smallLeafIndex_clean M T L j).2)
    (smallLeafPatch S hS lab M r T h roles hcap L)
    Subtype.val_injective (smallLeafPatch_size S hS lab M r T h roles hcap L) hc

theorem smallLeafDisks_contained (hc : c∈activeComponents (originalTriComplex K) A)
    (j : SmallLeafIndex M T L) :
    (smallLeafDisks A c S hS lab M hdup r T h roles hcap lost havoidLost hcover haux L hc).disk j⊆
      terminalFaceLabels (originalTriComplex K) c :=
  allCleanDiskOld S hS lab M r T h roles hcap (componentLeafState A c) haux
    ⟨j.1,(mem_filter.mp j.2).1⟩

#print axioms smallLeafDisks_contained
end
end RandomThresholds.PlanarEnumeration.QuotientClean
