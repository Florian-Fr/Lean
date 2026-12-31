import RandomThresholds.PruningActualLeafFamily
import RandomThresholds.PruningIndexedCleanFamily
import RandomThresholds.PruningComponentMargin

/-! Build each actual component's family from its own genuine
planarized marked sheets, not a global cover of frozen faces. The
ambient internal-edge privacy follows because any old coface lies
in that same normalized component. -/
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open RandomThresholds.Pruning TriComplex
noncomputable section
set_option linter.unusedSectionVars false
variable {I V J : Type} [Fintype I] [DecidableEq I] [Fintype V] [LinearOrder V]
variable {n : ℕ} {G : SimpleGraph (Fin n)}
noncomputable local instance : Fintype (OriginalEdge G.cliqueComplex) := Fintype.ofFinite _
noncomputable local instance : Fintype (OriginalTriangle G.cliqueComplex) := Fintype.ofFinite _
variable {N L : ℕ} (A : ActiveConfig (actualFlagTriComplex G) N)
variable (c : ActiveComponent (actualFlagTriComplex G) A)

def componentLeafState : FaceState (actualFlagTriComplex G).incident where
  edges := A.state.edges
  faces := terminalFaceLabels (actualFlagTriComplex G) c
  closed f hf e he := A.state.closed f (terminalFaceLabels_subset _ c hf) e he

theorem componentLeafState_degree_eq (f : OriginalTriangle G.cliqueComplex)
    (hf : f∈terminalFaceLabels (actualFlagTriComplex G) c) (e : OriginalEdge G.cliqueComplex)
    (he : (actualFlagTriComplex G).incident e f) :
    (actualFlagTriComplex G).degreeIn (componentLeafState A c).faces e =
      (actualFlagTriComplex G).degreeIn A.state.faces e := by
  classical
  unfold TriComplex.degreeIn
  congr 1
  ext g
  simp only [mem_filter,componentLeafState]
  constructor
  · rintro ⟨hg,hig⟩
    exact ⟨terminalFaceLabels_subset _ c hg,hig⟩
  · rintro ⟨hg,hig⟩
    exact ⟨terminalFaceLabels_adjacency _ A c hf hg ⟨e,he,hig⟩,hig⟩

variable (S : I→PC V) (hS : ∀ i, (S i).IsCombinatorialSphere 2)
variable (lab : I×V→Fin n) (M : Finset (I×Finset V))
variable (hdup : ∀ iv∈duplicateVertices (sheetVertices S) lab,
        ∃ f∈sheetMarks M iv.1, f∈S iv.1 ∧ f.card=3 ∧ iv.2∈f)
variable (r : I→Finset V) (T : I→BlockTree V)
variable (h : ∀ i, Represents (S i) (r i) (T i))
variable (hcover : ∀ f∈(componentLeafState A c).faces, ∃ j g, g∈S j ∧ g.card=3 ∧
        g.image (fun v => lab (j,v))=originalTriangleTest G.cliqueComplex f)
variable (haux : ∀ j f, f∈S j → f.card=3 → (j,f)∉M →
      ∃ F∈(componentLeafState A c).faces, originalTriangleTest G.cliqueComplex F=f.image (fun v => lab (j,v)))
variable (sheet : J→I) (block : J→IrredBlock V)
variable (hleaf : ∀ j, LeafIn (block j) (T (sheet j)))
variable (hclean : ∀ j f, f∈(block j).sphere → f.card=3 → f∉sheetMarks M (sheet j))
variable (P : ∀ j, CleanLabelledPatch G (block j).sphere (fun v => lab (sheet j,v)))
variable (hinj : Function.Injective (fun j => (sheet j,block j)))
variable (hsize : ∀ j, (leafletDiskFaces (sheet j) lab (P j)).card≤L)

noncomputable def componentLeafPivot (j : J) : PatchF (block j).sphere :=
  Classical.choose (Classical.choose_spec (internal_adjacent_pair_exists (block j)))

theorem componentLeafPivot_ne (j : J) :
    componentLeafPivot block j≠leafletCap (block j) := by
  unfold componentLeafPivot
  obtain ⟨q,hei,hpq,hp,hq,hadj⟩ := Classical.choose_spec
    (Classical.choose_spec (internal_adjacent_pair_exists (block j)))
  exact fun he => hp (congrArg Subtype.val he)

def componentLeafPatch (j : J) : CappedPatch (actualFlagTriComplex G) :=
  (P j).labels.cappedPatch (actualFlagTriComplex G) (block j).sphere
    (block j).sphere_isSphere (leafletCap _) (componentLeafPivot block j)
    (componentLeafPivot_ne block j).symm

include h hleaf hclean haux in
theorem componentLeaf_disk_subset (j : J) :
    leafletDiskFaces (sheet j) lab (P j)⊆terminalFaceLabels (actualFlagTriComplex G) c :=
  leafletDiskFaces_old S (sheet j) lab M (h (sheet j)) (hleaf j) (hclean j) (P j)
    (componentLeafState A c) haux

include h hS hdup hleaf hclean hcover haux hinj hsize in
def componentIndexedCleanDisks (hc : c∈activeComponents (actualFlagTriComplex G) A) :
    IndexedCleanDisks (J:=J) (actualFlagTriComplex G) A L where
  patch := componentLeafPatch lab sheet block P
  faceInj j := (P j).face_inj
  edgeInj j := (P j).edge_inj
  edgesOld j := leaflet_old_edges S (sheet j) lab M (h (sheet j)) (hleaf j)
    (hclean j) (P j) (componentLeafState A c) haux
  diskOld j f hf := terminalFaceLabels_subset _ c
    (leaflet_old_faces S (sheet j) lab M (h (sheet j)) (hleaf j) (hclean j) (P j)
      (componentLeafState A c) haux f hf)
  disk j := leafletDiskFaces (sheet j) lab (P j)
  disk_spec j f := leafletDiskFaces_mem (sheet j) lab (P j) f
  disjoint i j hne := leafletDiskFaces_disjoint S hS lab M hdup r T h (sheet i) (sheet j)
    (block i) (block j) (hleaf i) (hleaf j) (hclean i) (P i) (P j) (fun he=>hne (hinj he))
  size := hsize
  three j := leafletDiskFaces_three lab (sheet j) (block j) (P j)
  connected j := leafletDiskFaces_connected S (sheet j) lab (h (sheet j)) (hleaf j) (P j)
  internal j f g hne e hef heg := by
    obtain ⟨u,hu,heu⟩ := (leafletDiskFaces_mem (sheet j) lab (P j) f.1).mp f.2
    obtain ⟨v,hv,hev⟩ := (leafletDiskFaces_mem (sheet j) lab (P j) g.1).mp g.2
    have huv : u≠v := fun he => hne (Subtype.ext (heu.symm.trans ((congrArg (P j).labels.face he).trans hev)))
    have hdeg := leaflet_internal_degree S (sheet j) (hS (sheet j)) lab M hdup (h (sheet j))
      (hleaf j) (hclean j) (P j) (componentLeafState A c) hcover u v hu hv huv e (heu ▸ hef) (hev ▸ heg)
    rw [componentLeafState_degree_eq A c f.1
      (componentLeaf_disk_subset A c S lab M r T h haux sheet block hleaf hclean P j f.2) e hef] at hdeg
    exact hdeg
  active j f hf := Finset.disjoint_left.mp ((activeComponents_mem _ A c).mp hc).2
    (componentLeaf_disk_subset A c S lab M r T h haux sheet block hleaf hclean P j hf)

#print axioms componentLeafState_degree_eq
#print axioms componentIndexedCleanDisks
end
end RandomThresholds.PlanarEnumeration
