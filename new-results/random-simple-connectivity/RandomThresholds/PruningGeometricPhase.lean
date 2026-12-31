import RandomThresholds.PruningSimplicialPatch
import RandomThresholds.PruningParallel
import RandomThresholds.PruningBudget

/-! A genuine clean-leaf phase is a finite actual history: simultaneous
cap exchange, followed by breadth-first free rounds on the original
disjoint disk face sets. Exact per-phase removal is at least twice the
number of good leaves, and depth is their maximum disk size. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex SimpleGraph
variable {V E F : Type} [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F)
variable {S : FaceState X.incident}

noncomputable def PruningSchedule.actualHistoryFrom (P : PruningSchedule S) (n k : ℕ) :
    StateHistory X (P.state n) (P.state (n+k)) k := by
  induction k generalizing n with
  | zero => exact .nil _
  | succ k ih =>
    have h := ih (n+1)
    have H : StateHistory X (P.round n).reduced (P.state (n+(k+1))) k := by
      rw [P.round_reduced]
      simpa [Nat.add_assoc,Nat.add_comm 1 k] using h
    exact .free (P.round n) H

noncomputable def PruningSchedule.actualHistory (P : PruningSchedule S) (D : ℕ) :
    StateHistory X S (P.state D) D := by
  have H := P.actualHistoryFrom X 0 D
  simpa [P.state_zero] using H

variable {B : F → E → ℚ} (C : CapSwap S B) [Nonempty E] [Nonempty (OldFace S)]
variable (K : CapSwapGeometry X S B C)
variable (hB : LinearIndependent ℚ (fun f : OldFace S => B f.1))

/-- Clean disk incidence before the cap exchange: internal edge
adjacencies form a connected exclusive dual graph. The private pivot
condition rules out later conflicts with any other old disk or cap. -/
structure CleanDiskDualData where
  connected : ∀ i ∈ C.P,
    (exclusiveDual (fun e (f : {f : F // f ∈ (C.D i).image Subtype.val}) => X.incident e f.1)).Connected
  privateEdge : ∀ i ∈ C.P, ∀ f g : {f : F // f ∈ (C.D i).image Subtype.val},
    f ≠ g → ∀ e, (∀ t, X.incident e t.1 ↔ t = f ∨ t = g) →
    ∀ t ∈ C.newState.faces, X.incident e t → t ∈ (C.D i).image Subtype.val

variable (L : CleanDiskDualData X C)

abbrev diskSet (i : OldFace S) : Finset F := (C.D i).image Subtype.val

noncomputable def diskRoot (i : OldFace S) (hi : i ∈ C.P) :
    {f : F // f ∈ diskSet X C i} :=
  ⟨i.1,Finset.mem_image.mpr ⟨i,C.pivot i hi,rfl⟩⟩

noncomputable def diskBFS (i : OldFace S) (hi : i ∈ C.P) :
    DiskSchedule (fun e (f : {f : F // f ∈ diskSet X C i}) => X.incident e f.1) :=
  scheduleOfConnectedDual _ (L.connected i hi) (diskRoot X C i hi)

include hB
theorem diskBFS_positive (i : OldFace S) (hi : i ∈ C.P)
    (f : {f : F // f ∈ diskSet X C i}) (hf : f.1 ∈ C.newState.faces) :
    0 < (diskBFS X C L i hi).depth f := by
  by_contra h
  have he : (diskBFS X C L i hi).depth f = 0 := by omega
  have H := (scheduleOfConnectedDual_depth_zero_iff _ (L.connected i hi) (diskRoot X C i hi) f).mp he
  have hlabel : f.1 = i.1 := congrArg Subtype.val H
  have hm : f.1 ∈ (diskSet X C i) ∩ C.newState.faces := Finset.mem_inter.mpr ⟨f.2,hf⟩
  rw [C.disk_remaining hB i hi] at hm
  exact (Finset.mem_erase.mp hm).1 hlabel

theorem diskBFS_private (i : OldFace S) (hi : i ∈ C.P)
    (f : {f : F // f ∈ diskSet X C i}) (hf : f.1 ∈ C.newState.faces)
    (g : F) (hg : g ∈ C.newState.faces)
    (hinc : X.incident ((diskBFS X C L i hi).pivot f) g) : g ∈ diskSet X C i := by
  let D := diskBFS X C L i hi
  have hp := diskBFS_positive X C hB L i hi f hf
  have hn : f ≠ D.parent f := by
    intro h
    have hh := D.parent_earlier f hp
    rw [← h] at hh
    exact (lt_irrefl _ hh)
  exact L.privateEdge i hi f (D.parent f) hn (D.pivot f) (D.pivot_inc f hp) g hg hinc

noncomputable def diskPhaseSchedule (i : OldFace S) (hi : i ∈ C.P) :
    PruningSchedule C.newState :=
  PruningSchedule.fromDisk C.newState (diskSet X C i) (diskBFS X C L i hi)
    (diskBFS_positive X C hB L i hi) (diskBFS_private X C hB L i hi)

theorem diskPhaseSchedule_depth (i : OldFace S) (hi : i ∈ C.P)
    (f : F) (hf : f ∈ (diskPhaseSchedule X C hB L i hi).remove) :
    (diskPhaseSchedule X C hB L i hi).depth f < (diskSet X C i).card := by
  apply PruningSchedule.fromDisk_depth_bound
  · intro g
    have h := scheduleOfConnectedDual_depth_lt_card _ (L.connected i hi) (diskRoot X C i hi) g
    rw [Nat.card_eq_fintype_card] at h
    simpa [diskBFS,diskSet] using h
  · exact hf

noncomputable def capPhaseSchedules : OldFace S → PruningSchedule C.newState := by
  classical
  intro i
  exact if hi : i ∈ C.P then diskPhaseSchedule X C hB L i hi
    else ⟨∅,fun _ => 0,fun _ => Classical.choice inferInstance,by simp,by simp,by simp,by simp⟩

theorem capPhaseSchedules_remove (i : OldFace S) (hi : i ∈ C.P) :
    (capPhaseSchedules X C hB L i).remove = diskSet X C i ∩ C.newState.faces := by
  simp only [capPhaseSchedules,hi,dite_eq_left]
  rfl

noncomputable def capPhaseParallel : PruningSchedule C.newState :=
  C.parallelPruning (capPhaseSchedules X C hB L) (capPhaseSchedules_remove X C hB L)

noncomputable def capPhaseEnd (D : ℕ) : FaceState X.incident :=
  (capPhaseParallel X C hB L).state D

noncomputable def capPhaseHistory (D : ℕ) : StateHistory X S (capPhaseEnd X C hB L D) D :=
  .swap (K.stateSwap X S B C hB) ((capPhaseParallel X C hB L).actualHistory X D)

theorem capPhase_drop (D : ℕ) (hD : ∀ i ∈ C.P, (diskSet X C i).card ≤ D)
    (hthree : ∀ i ∈ C.P, 3 ≤ (C.D i).card) :
    (capPhaseEnd X C hB L D).faces.card + 2*C.P.card ≤ S.faces.card := by
  apply C.parallelPruning_drop (capPhaseSchedules X C hB L) (capPhaseSchedules_remove X C hB L)
    hB hthree D
  intro i hi f hf
  simp only [capPhaseSchedules,hi,dite_eq_left] at hf ⊢
  exact (diskPhaseSchedule_depth X C hB L i hi f hf).trans_le (hD i hi)

#print axioms PruningSchedule.actualHistory
#print axioms capPhaseHistory
#print axioms capPhase_drop
end RandomThresholds.Pruning
