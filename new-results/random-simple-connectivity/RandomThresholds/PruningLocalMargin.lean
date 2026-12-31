import RandomThresholds.PruningComponentMarginAssembly
import RandomThresholds.PruningSmallLeafSupply

/-! The exact componentwise numerical alternative. No disks are
needed for a frozen-size closed component or a rich-free component.
All remaining components obtain the genuine finite small-leaf supply
from the excluded amended-mark certificate. -/
namespace RandomThresholds.Pruning
open Finset TriComplex
noncomputable section
set_option linter.unusedSectionVars false
variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F] [Nonempty E]
variable (X : TriComplex V E F) {M : ℕ} (A : ActiveConfig X M) (L r : ℕ)

structure LocalComponentDisks (c : ActiveComponent X A) where
  J : Type
  [finite : Fintype J]
  disks : IndexedCleanDisks (J:=J) X A L
  contained : ∀ j, disks.disk j⊆terminalFaceLabels X c
  margin : componentVertices X A c≤r*Fintype.card J

attribute [instance] LocalComponentDisks.finite

def emptyIndexedCleanDisks : IndexedCleanDisks (J:=Empty) X A L where
  patch j := j.elim
  faceInj j := j.elim
  edgeInj j := j.elim
  edgesOld j := j.elim
  diskOld j := j.elim
  disk j := j.elim
  disk_spec j := j.elim
  disjoint j := j.elim
  size j := j.elim
  three j := j.elim
  connected j := j.elim
  internal j := j.elim
  active j := j.elim

structure LocalMarginChoice (c : ActiveComponent X A) where
  J : Type
  [finite : Fintype J]
  disks : IndexedCleanDisks (J:=J) X A L
  contained : ∀ j, disks.disk j⊆terminalFaceLabels X c
  margin : c∉smallClosedComponents X A →
    componentVertices X A c≤r*(componentFreeEdges X A c).card ∨
    componentVertices X A c≤r*Fintype.card J
attribute [instance] LocalMarginChoice.finite

theorem localMarginChoice (c : ActiveComponent X A)
    (h : c∉smallClosedComponents X A →
        ¬componentVertices X A c≤r*(componentFreeEdges X A c).card →
        Nonempty (LocalComponentDisks X A L r c)) :
    Nonempty (LocalMarginChoice X A L r c) := by
  classical
  by_cases hs : c∈smallClosedComponents X A
  · exact ⟨⟨Empty,emptyIndexedCleanDisks X A L,(fun j=>j.elim),fun hn=>(hn hs).elim⟩⟩
  · by_cases hf : componentVertices X A c≤r*(componentFreeEdges X A c).card
    · exact ⟨⟨Empty,emptyIndexedCleanDisks X A L,(fun j=>j.elim),fun _=>Or.inl hf⟩⟩
    · obtain ⟨D⟩ := h hs hf
      exact ⟨⟨D.J,D.disks,D.contained,fun _=>Or.inr D.margin⟩⟩

theorem geometry_of_local_alternatives
    (hsp : ∀ c∈activeComponents X A, componentEdges X A c≤4*componentVertices X A c)
    (h : ∀ c∈activeComponents X A, c∉smallClosedComponents X A →
        ¬componentVertices X A c≤r*(componentFreeEdges X A c).card →
        Nonempty (LocalComponentDisks X A L r c)) :
    Nonempty (GeometricComponentMargin X A L r) := by
  classical
  let choice (c : ActiveIndex X A) : LocalMarginChoice X A L r c.1 :=
    Classical.choice (localMarginChoice X A L r c.1 (h c.1 c.2))
  let C : ComponentDiskSupply X A L r := {
    J := fun c => (choice c).J
    finite := fun c => (choice c).finite
    disks := fun c => (choice c).disks
    contained := fun c => (choice c).contained
    localSparsity := hsp
    localMargin := fun c => (choice c).margin }
  exact C.margin

#print axioms geometry_of_local_alternatives
end
end RandomThresholds.Pruning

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
variable (L R : ℕ)

include hS h roles hdup hcover haux in
theorem localComponentDisks_of_exclusion (hc : c∈activeComponents (actualFlagTriComplex G) A)
    (hR : 0<R) (hbase : ∀ p∈M,p.2∈S p.1 ∧ p.2.card=3)
    (hexclude : ∀ M' : Finset (I×Finset V), M⊆M' →
      (∀ p∈M',p.2∈S p.1 ∧ p.2.card=3) →
      (∀ i,LeavesHit (sheetMarks M' i) (T i)) →
      M.card+(componentLeafState A c).faces.card/(L+1)+
        componentVertices (actualFlagTriComplex G) A c/R < M'.card) :
    Nonempty (LocalComponentDisks (actualFlagTriComplex G) A L R c) := by
  classical
  let J := SmallLeafIndex M T L
  let D := smallLeafDisks A c S hS lab M hdup r T h roles hcover haux L hc
  have hq := enough_small_clean_leaves S hS lab M hdup r T h roles
    (componentLeafState A c) haux L (componentVertices (actualFlagTriComplex G) A c) R hR hbase hexclude
  refine ⟨⟨J,D,smallLeafDisks_contained A c S hS lab M hdup r T h roles hcover haux L hc,?_⟩⟩
  have hcard : Fintype.card J=(smallCleanLeaves M T L).card := Fintype.card_coe _
  rwa [hcard]

#print axioms localComponentDisks_of_exclusion
end
end RandomThresholds.PlanarEnumeration
