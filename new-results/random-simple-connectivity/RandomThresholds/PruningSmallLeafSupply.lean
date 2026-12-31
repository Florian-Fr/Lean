import RandomThresholds.PruningLeafAbundance
import RandomThresholds.PruningComponentMarginAssembly

/-! Every small unmarked leaf is included in the actual cap phase,
with its exact finite index cardinal. Combining the amended-mark
exclusion with this theorem supplies the genuine component margin. -/
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex RandomThresholds.Pruning
noncomputable section
set_option linter.unusedSectionVars false
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [LinearOrder V]
variable {n : ℕ} {G : SimpleGraph (Fin n)}
noncomputable local instance : Fintype (OriginalEdge G.cliqueComplex) := Fintype.ofFinite _
noncomputable local instance : Fintype (OriginalTriangle G.cliqueComplex) := Fintype.ofFinite _
variable {N : ℕ} (A : ActiveConfig (actualFlagTriComplex G) N)
variable (c : ActiveComponent (actualFlagTriComplex G) A)
variable (S : I→PC V) (hS : ∀ i, (S i).IsCombinatorialSphere 2)
variable (lab : I×V→Fin n) (M : Finset (I×Finset V))
variable (hdup : ∀ iv∈duplicateVertices (sheetVertices S) lab,
        ∃ f∈sheetMarks M iv.1, f∈S iv.1 ∧ f.card=3 ∧ iv.2∈f)
variable (r : I→Finset V) (T : I→BlockTree V)
variable (h : ∀ i, Represents (S i) (r i) (T i))
variable (roles : ∀ i, CleanLeafRoles G.cliqueComplex (S i) (sheetMarks M i) (fun v=>lab (i,v)))
variable (hcover : ∀ f∈(componentLeafState A c).faces, ∃ j g, g∈S j ∧ g.card=3 ∧
        g.image (fun v => lab (j,v))=originalTriangleTest G.cliqueComplex f)
variable (haux : ∀ j f, f∈S j → f.card=3 → (j,f)∉M →
      ∃ F∈(componentLeafState A c).faces, originalTriangleTest G.cliqueComplex F=f.image (fun v => lab (j,v)))
variable (L : ℕ)

abbrev SmallLeafIndex := {p : I×IrredBlock V // p∈smallCleanLeaves M T L}

theorem smallLeafIndex_clean (j : SmallLeafIndex M T L) :
    LeafIn j.1.2 (T j.1.1) ∧ ∀ f∈j.1.2.sphere,f.card=3→f∉sheetMarks M j.1.1 :=
  (mem_allCleanLeaves T M _).mp (mem_filter.mp j.2).1

def smallLeafPatch (j : SmallLeafIndex M T L) :
    CleanLabelledPatch G j.1.2.sphere (fun v => lab (j.1.1,v)) :=
  allCleanPatch S hS lab M r T h roles ⟨j.1,(mem_filter.mp j.2).1⟩

theorem smallLeafPatch_size (j : SmallLeafIndex M T L) :
    (leafletDiskFaces j.1.1 lab (smallLeafPatch S hS lab M r T h roles L j)).card≤L := by
  exact (allCleanDiskCard S hS lab M r T h roles ⟨j.1,(mem_filter.mp j.2).1⟩).le.trans (mem_filter.mp j.2).2

def smallLeafDisks (hc : c∈activeComponents (actualFlagTriComplex G) A) :
    IndexedCleanDisks (J:=SmallLeafIndex M T L) (actualFlagTriComplex G) A L :=
  componentIndexedCleanDisks A c S hS lab M hdup r T h hcover haux
    (fun j : SmallLeafIndex M T L => j.1.1) (fun j=>j.1.2)
    (fun j=>(smallLeafIndex_clean M T L j).1)
    (fun j=>(smallLeafIndex_clean M T L j).2)
    (smallLeafPatch S hS lab M r T h roles L)
    Subtype.val_injective (smallLeafPatch_size S hS lab M r T h roles L) hc

theorem smallLeafDisks_contained (hc : c∈activeComponents (actualFlagTriComplex G) A)
    (j : SmallLeafIndex M T L) :
    (smallLeafDisks A c S hS lab M hdup r T h roles hcover haux L hc).disk j⊆
      terminalFaceLabels (actualFlagTriComplex G) c :=
  allCleanDiskOld S hS lab M r T h roles (componentLeafState A c) haux
    ⟨j.1,(mem_filter.mp j.2).1⟩

#print axioms smallLeafDisks_contained
end
end RandomThresholds.PlanarEnumeration
