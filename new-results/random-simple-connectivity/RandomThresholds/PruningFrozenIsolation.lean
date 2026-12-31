import RandomThresholds.PruningFrozenBound

/-! Frozen faces must be unions of entire actual edge-dual components.
This invariant holds when freezing closed small components, and is
preserved by free collapse and simultaneous caps on active disks.
In particular the remaining active mass always partitions into genuine
whole normalized components, not fragments of frozen ones. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex
variable {V E F : Type} [DecidableEq E] [DecidableEq F] [DecidableEq V] [Fintype E] [Fintype F]
variable (X : TriComplex V E F) {S : FaceState X.incident}
variable (P : FrozenFaces X S)

def FrozenFaces.isolated : Prop :=
  ∀ f ∈ P.faces, ∀ g ∈ S.faces, X.FaceAdj f g → g ∈ P.faces

theorem FrozenFaces.free_isolated (hiso : P.isolated X) (R : FreeStep S) :
    (P.afterFree X R).isolated X := by
  intro f hf g hg h
  exact hiso f hf g (Finset.mem_sdiff.mp hg).1 h

theorem FrozenFaces.schedule_isolated (hiso : P.isolated X) (Q : PruningSchedule S) (n : ℕ) :
    (P.afterSchedule X Q n).isolated X := by
  induction n with
  | zero =>
    have transport {S T : FaceState X.incident} (h : S = T) (P : FrozenFaces X S)
        (hi : P.isolated X) : (h ▸ P : FrozenFaces X T).isolated X := by cases h; exact hi
    exact transport Q.state_zero.symm P hiso
  | succ n ih =>
    have transport {S T : FaceState X.incident} (h : S = T) (P : FrozenFaces X S)
        (hi : P.isolated X) : (h ▸ P : FrozenFaces X T).isolated X := by cases h; exact hi
    exact transport (Q.round_reduced n) _ ((P.afterSchedule X Q n).free_isolated X ih (Q.round n))

variable (C : CapSwap S (X.faceChain (K := ℚ)))

/-- Protect entire old disks from touching frozen face labels. This is
automatic when good leaf disks come from active dual components. -/
def CapSwap.activeDisks : Prop :=
  ∀ i ∈ C.P, ∀ f ∈ C.D i, f.1 ∉ P.faces

theorem CapSwap.activeDisks_protect (h : C.activeDisks X P) :
    Disjoint P.faces C.pivotLabels := by
  apply Finset.disjoint_left.mpr
  intro f hf hg
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hg
  exact h i hi i (C.pivot i hi) hf

theorem FrozenFaces.cap_isolated (hiso : P.isolated X) (hact : C.activeDisks X P) :
    (P.afterCap X C (C.activeDisks_protect X P hact)).isolated X := by
  intro f hf g hg hadj
  change g ∈ C.newFaces at hg
  rw [C.newFaces_eq] at hg
  rcases Finset.mem_union.mp hg with hg|hg
  · exact hiso f hf g (Finset.mem_sdiff.mp hg).1 hadj
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨e,he,hcap⟩ := hadj
    obtain ⟨j,hj,hej⟩ := C.cap_edge_has_disk_face X i hi e hcap
    exact False.elim (hact i hi j hj (hiso f hf j.1 j.2 ⟨e,he,hej⟩))

variable [Nonempty E] [Nonempty (OldFace S)]
variable (hB : LinearIndependent ℚ (fun f : OldFace S => X.faceChain (K := ℚ) f.1))
variable (D : CleanDiskDualData X C)

theorem FrozenFaces.capPhase_isolated (hiso : P.isolated X) (hact : C.activeDisks X P) (n : ℕ) :
    (P.afterCapPhase X C hB D (C.activeDisks_protect X P hact) n).isolated X :=
  (P.afterCap X C (C.activeDisks_protect X P hact)).schedule_isolated X
    (P.cap_isolated X C hiso hact) (capPhaseParallel X C hB D) n

#print axioms CapSwap.activeDisks_protect
#print axioms FrozenFaces.capPhase_isolated
end RandomThresholds.Pruning
