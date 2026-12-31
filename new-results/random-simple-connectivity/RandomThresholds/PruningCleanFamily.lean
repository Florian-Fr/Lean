import RandomThresholds.PruningCappedOrientation
import RandomThresholds.PruningAlternativeSelector
import RandomThresholds.PruningCleanIncidence

/-! Assemble a genuine simultaneous cap phase from actual labelled
clean leaf spheres. The rational disk coefficients are derived from
their actual capped orientation theorem, not supplied as an extra
geometric assumption. -/
namespace RandomThresholds.Pruning
open Finset TriComplex SimpleGraph
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F) (S : FaceState X.incident)

/-- Raw genuine leaf labels indexed by their actual original pivot
faces, with exact old disk incidence and no rational coefficients. -/
structure CleanFamilyLabels where
  P : Finset (OldFace S)
  patch : OldFace S → CappedPatch X
  pivotLabel : ∀ i∈P, (patch i).g.face (patch i).pivot=i.1
  faceInj : ∀ i∈P, Function.Injective (patch i).g.face
  edgeInj : ∀ i∈P, Function.Injective (patch i).g.edge
  edgesOld : ∀ i∈P, ∀ e, (patch i).g.edge e∈S.edges
  diskOld : ∀ i∈P, ∀ f, f≠(patch i).cap → (patch i).g.face f∈S.faces

variable {X S}
namespace CleanFamilyLabels
variable (G : CleanFamilyLabels X S)

def disk (i : OldFace S) : Finset (OldFace S) := by
  classical
  exact univ.filter (fun j => ∃ f : (G.patch i).F', f≠(G.patch i).cap ∧ (G.patch i).g.face f=j.1)

theorem mem_disk (i j : OldFace S) :
    j∈G.disk i ↔ ∃ f : (G.patch i).F', f≠(G.patch i).cap ∧ (G.patch i).g.face f=j.1 := by
  classical
  simp [disk]

theorem pivot_mem (i : OldFace S) (hi : i∈G.P) : i∈G.disk i :=
  (G.mem_disk i i).mpr ⟨_,(G.patch i).different.symm,G.pivotLabel i hi⟩

def diskFace (i j : OldFace S) (h : j∈G.disk i) : (G.patch i).F' :=
  Classical.choose ((G.mem_disk i j).mp h)

theorem diskFace_ne (i j : OldFace S) (h : j∈G.disk i) :
    G.diskFace i j h ≠ (G.patch i).cap := (Classical.choose_spec ((G.mem_disk i j).mp h)).1

theorem diskFace_label (i j : OldFace S) (h : j∈G.disk i) :
    (G.patch i).g.face (G.diskFace i j h)=j.1 :=
  (Classical.choose_spec ((G.mem_disk i j).mp h)).2

noncomputable def orient (i : OldFace S) : (G.patch i).F'→ℚ :=
  Classical.choose ((G.patch i).oriented_boundary X)

theorem orient_nonzero (i : OldFace S) (f : (G.patch i).F') (hf : f≠(G.patch i).cap) :
    G.orient i f≠0 := (Classical.choose_spec ((G.patch i).oriented_boundary X)).1 f hf

def coefficient (i j : OldFace S) : ℚ :=
  if h : j∈G.disk i then G.orient i (G.diskFace i j h) else 0

theorem coefficient_nonzero (i j : OldFace S) (hj : j∈G.disk i) :
    G.coefficient i j≠0 := by
  simp only [coefficient,hj,dite_true]
  exact G.orient_nonzero i _ (G.diskFace_ne i j hj)

def toOld (i : OldFace S) (hi : i∈G.P) (f : (G.patch i).F') (hf : f≠(G.patch i).cap) :
    OldFace S := ⟨(G.patch i).g.face f,G.diskOld i hi f hf⟩

theorem diskFace_inverse (i : OldFace S) (hi : i∈G.P)
    (f : (G.patch i).F') (hf : f≠(G.patch i).cap) :
    G.diskFace i (G.toOld i hi f hf) ((G.mem_disk _ _).mpr ⟨f,hf,rfl⟩)=f :=
  G.faceInj i hi (G.diskFace_label i _ _)

theorem orientation_disk_boundary (i : OldFace S) (hi : i∈G.P) :
    X.faceChain (K:=ℚ) ((G.patch i).g.face (G.patch i).cap) =
      patchBoundary (fun f : OldFace S => X.faceChain (K:=ℚ) f.1) (G.disk i) (G.coefficient i) := by
  classical
  have h := (Classical.choose_spec ((G.patch i).oriented_boundary X)).2
  change X.faceChain (K:=ℚ) ((G.patch i).g.face (G.patch i).cap) =
    ∑ f∈univ.erase (G.patch i).cap, G.orient i f • X.faceChain (K:=ℚ) ((G.patch i).g.face f) at h
  rw [h,patchBoundary]
  apply sum_bij (fun f hf => G.toOld i hi f (mem_erase.mp hf).1)
  · intro f hf
    exact (G.mem_disk _ _).mpr ⟨f,(mem_erase.mp hf).1,rfl⟩
  · intro f hf g hg he
    exact G.faceInj i hi (congrArg Subtype.val he)
  · intro j hj
    obtain ⟨f,hf,he⟩ := (G.mem_disk i j).mp hj
    exact ⟨f,mem_erase.mpr ⟨hf,mem_univ _⟩,Subtype.ext he⟩
  · intro f hf
    have hmem : G.toOld i hi f (mem_erase.mp hf).1 ∈ G.disk i :=
      (G.mem_disk _ _).mpr ⟨f,(mem_erase.mp hf).1,rfl⟩
    simp only [coefficient,hmem,dite_true,G.diskFace_inverse i hi f (mem_erase.mp hf).1]
    rfl

/-- All remaining input is actual combinatorial disk data: disjoint
old disks, actual size, exclusive dual connectivity, and old degree
two on a shared internal edge. -/
structure CleanFamilyIncidence (L : ℕ) where
  disjoint : (G.P : Set (OldFace S)).PairwiseDisjoint G.disk
  diskSize : ∀ i∈G.P, (G.disk i).card ≤ L
  diskThree : ∀ i∈G.P, 3 ≤ (G.disk i).card
  connected : ∀ i∈G.P,
    (exclusiveDual (fun e (f : {f : F // f ∈ (G.disk i).image Subtype.val}) => X.incident e f.1)).Connected
  internalDegree : ∀ i∈G.P, ∀ f g : {f : F // f ∈ (G.disk i).image Subtype.val},
    f≠g → ∀ e, X.incident e f.1 → X.incident e g.1 → X.degreeIn S.faces e ≤ 2

variable {L : ℕ} (I : G.CleanFamilyIncidence L)

def capSwap : CapSwap S (X.faceChain (K:=ℚ)) where
  P := G.P
  D := G.disk
  c := G.coefficient
  cap i := (G.patch i).g.face (G.patch i).cap
  disjoint := I.disjoint
  pivot := G.pivot_mem
  nonzero i _ j hj := G.coefficient_nonzero i j hj
  nontrivial i hi := (by decide : 2≤3).trans (I.diskThree i hi)
  capBoundary := G.orientation_disk_boundary
  capEdges i hi e he := by
    obtain ⟨j,hj⟩ := he
    have h := congrArg Prod.fst ((G.patch i).g.boundary_comm (G.patch i).cap j)
    exact (h.symm.trans hj).symm ▸ G.edgesOld i hi _

def capGeometry : CapSwapGeometry X S _ (G.capSwap I) where
  patch := G.patch
  capLabel _ _ := rfl
  pivotLabel := G.pivotLabel
  facesInjective := G.faceInj
  edgesOld := G.edgesOld
  diskFaces i hi f hf := ⟨G.toOld i hi f hf,(G.mem_disk _ _).mpr ⟨f,hf,rfl⟩,rfl⟩

theorem capIncidence : CleanOldIncidence X (G.capSwap I) (G.capGeometry I) where
  facesSurj i _ j hj := (G.mem_disk i j).mp hj
  edgesInj := G.edgeInj
  internalDegree := I.internalDegree

theorem capDual : CleanDiskDualData X (G.capSwap I) :=
  (G.capIncidence I).privacy X _ _ |>.cleanDualData X _ I.connected

end CleanFamilyLabels

variable {M : ℕ} (A : ActiveConfig X M) {L : ℕ}
variable [Nonempty E]
theorem goodLeafFamily_of_labels (G : CleanFamilyLabels X A.state)
    (I : G.CleanFamilyIncidence L)
    (hne : G.P.Nonempty)
    (ha : ∀ i∈G.P, ∀ j∈G.disk i, j.1∉A.frozen.faces) :
    ∃ B : GoodLeafFamily X A L, B.C.P=G.P := by
  classical
  obtain ⟨i,hi⟩ := hne
  letI : Nonempty (OldFace A.state) := ⟨i⟩
  let C := G.capSwap I
  have hs (i : OldFace A.state) (hi : i∈G.P) : (diskSet X C i).card≤L := by
    rw [diskSet,card_image_of_injective _ Subtype.val_injective]
    exact I.diskSize i hi
  exact ⟨⟨C,G.capGeometry I,G.capDual I,inferInstance,ha,hs,I.diskThree⟩,rfl⟩

#print axioms CleanFamilyLabels.orientation_disk_boundary
#print axioms goodLeafFamily_of_labels
end
end RandomThresholds.Pruning
