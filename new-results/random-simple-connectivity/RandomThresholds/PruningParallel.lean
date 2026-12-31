import RandomThresholds.PruningCapSwap
import RandomThresholds.PruningRounds

/-! Simultaneous composition of disjoint actual disk schedules. Their
depths, not the sum of their individual times, determine the rounds.
Combined with the actual cap exchange, each patch removes its own net
number of triangles. -/
namespace RandomThresholds.Pruning

open scoped BigOperators

variable {E F J : Type*} [DecidableEq E] [DecidableEq F] {inc : E → F → Prop}
variable {S : FaceState inc} (I : Finset J) (Q : J → PruningSchedule S)

def combinedRemove : Finset F := I.biUnion fun i => (Q i).remove

noncomputable def combinedOwner (f : F) (h : f ∈ combinedRemove I Q) : J :=
  (Finset.mem_biUnion.mp h).choose

omit [DecidableEq E] in
theorem combinedOwner_mem (f : F) (h : f ∈ combinedRemove I Q) :
    combinedOwner I Q f h ∈ I ∧ f ∈ (Q (combinedOwner I Q f h)).remove :=
  (Finset.mem_biUnion.mp h).choose_spec

omit [DecidableEq E] in
theorem combinedOwner_unique
    (hd : (I : Set J).PairwiseDisjoint fun i => (Q i).remove)
    {f : F} (h : f ∈ combinedRemove I Q) (i : J) (hi : i ∈ I)
    (hf : f ∈ (Q i).remove) : combinedOwner I Q f h = i := by
  by_contra he
  have ho := combinedOwner_mem I Q f h
  exact Finset.disjoint_left.mp (hd ho.1 hi he) ho.2 hf

/-- Parallelize all schedules using the original local depths. The
private-pivot hypothesis of each schedule is already relative to the
same actual ambient state. -/
noncomputable def PruningSchedule.combine [Nonempty E] [Nonempty J]
    (hd : (I : Set J).PairwiseDisjoint fun i => (Q i).remove) : PruningSchedule S := by
  classical
  let owner (f : F) : J := if h : f ∈ combinedRemove I Q then combinedOwner I Q f h
    else Classical.choice inferInstance
  have ho (f : F) (hf : f ∈ combinedRemove I Q) :
      owner f ∈ I ∧ f ∈ (Q (owner f)).remove := by
    simp [owner,hf,combinedOwner_mem]
  have hou (f : F) (hf : f ∈ combinedRemove I Q) (i : J) (hi : i ∈ I)
      (hfi : f ∈ (Q i).remove) : owner f = i := by
    simp only [owner,hf,dite_eq_left]
    exact combinedOwner_unique I Q hd hf i hi hfi
  exact {
    remove := combinedRemove I Q
    depth := fun f => (Q (owner f)).depth f
    pivot := fun f => (Q (owner f)).pivot f
    sub := fun f hf => (Q (owner f)).sub (ho f hf).2
    positive := fun f hf => (Q (owner f)).positive f (ho f hf).2
    incident := fun f hf => (Q (owner f)).incident f (ho f hf).2
    earlier := by
      intro f hf g hg hinc
      rcases (Q (owner f)).earlier f (ho f hf).2 g hg hinc with h|⟨hgr,hlt⟩
      · exact Or.inl h
      · right
        have hgm : g ∈ combinedRemove I Q := Finset.mem_biUnion.mpr ⟨owner f,(ho f hf).1,hgr⟩
        exact ⟨hgm,by rw [hou g hgm (owner f) (ho f hf).1 hgr]; exact hlt⟩
  }

omit [DecidableEq E] in
theorem PruningSchedule.combine_remove [Nonempty E] [Nonempty J]
    (hd : (I : Set J).PairwiseDisjoint fun i => (Q i).remove) :
    (PruningSchedule.combine I Q hd).remove = combinedRemove I Q := rfl

omit [DecidableEq E] in
/-- A uniform depth bound over individual disjoint patch schedules is a
uniform depth bound over their combined schedule. -/
theorem PruningSchedule.combine_depth [Nonempty E] [Nonempty J]
    (hd : (I : Set J).PairwiseDisjoint fun i => (Q i).remove)
    (D : ℕ) (hD : ∀ i ∈ I, ∀ f ∈ (Q i).remove, (Q i).depth f < D) :
    ∀ f ∈ (PruningSchedule.combine I Q hd).remove,
      (PruningSchedule.combine I Q hd).depth f < D := by
  classical
  intro f hf
  have hf' : f ∈ combinedRemove I Q := hf
  change (Q (if h : f ∈ combinedRemove I Q then combinedOwner I Q f h
    else Classical.choice inferInstance)).depth f < D
  rw [dite_eq_left hf']
  exact hD _ (combinedOwner_mem I Q f hf').1 f (combinedOwner_mem I Q f hf').2

/-- Exact number of net deleted faces after a bounded-depth combined round
sequence, independent of scheduling order. -/
theorem PruningSchedule.combine_drop [Nonempty E] [Nonempty J]
    (hd : (I : Set J).PairwiseDisjoint fun i => (Q i).remove)
    (D : ℕ) (hD : ∀ i ∈ I, ∀ f ∈ (Q i).remove, (Q i).depth f < D) :
    ((PruningSchedule.combine I Q hd).state D).faces.card +
      ∑ i ∈ I, (Q i).remove.card = S.faces.card := by
  have h := (PruningSchedule.combine I Q hd).state_eq_of_depth_bound D
    (PruningSchedule.combine_depth I Q hd D hD)
  rw [h.1, ← Finset.card_biUnion hd]
  exact Finset.card_sdiff_add_card_eq_card (PruningSchedule.combine I Q hd).sub

section CapPruning

variable {B : F → E → ℚ} (C : CapSwap S B)

omit [DecidableEq E] in
/-- The remaining old disks are still pairwise disjoint in the actual
ambient face set following their simultaneous cap exchange. -/
theorem CapSwap.remaining_disjoint :
    (C.P : Set (OldFace S)).PairwiseDisjoint (fun i =>
      ((C.D i).image Subtype.val) ∩ C.newState.faces) := by
  intro i hi j hj hne
  apply Finset.disjoint_left.mpr
  intro f hf hg
  obtain ⟨a,ha,haf⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hf).1
  obtain ⟨b,hb,hbf⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hg).1
  have he : a = b := Subtype.ext (haf.trans hbf.symm)
  subst b
  exact Finset.disjoint_left.mp (C.disjoint hi hj hne) ha hb

/-- Construct a combined actual pruning schedule from one valid schedule
per remaining disk. The common root-deletion and privacy conditions
for producing these schedules are given by PruningSchedule.fromDisk. -/
noncomputable def CapSwap.parallelPruning [Nonempty E] [Nonempty (OldFace S)]
    (Q : OldFace S → PruningSchedule C.newState)
    (hremove : ∀ i ∈ C.P, (Q i).remove = ((C.D i).image Subtype.val) ∩ C.newState.faces) :
    PruningSchedule C.newState :=
  PruningSchedule.combine C.P Q (by
    intro i hi j hj hne
    change Disjoint (Q i).remove (Q j).remove
    rw [hremove i hi,hremove j hj]
    exact C.remaining_disjoint hi hj hne)

/-- After one simultaneous cap exchange and bounded-depth collapse of all
remaining disk faces, at least two old triangles per disk are gone, even
though every new cap remains. This is the deterministic per-phase gain. -/
theorem CapSwap.parallelPruning_drop [Nonempty E] [Nonempty (OldFace S)]
    (Q : OldFace S → PruningSchedule C.newState)
    (hremove : ∀ i ∈ C.P, (Q i).remove = ((C.D i).image Subtype.val) ∩ C.newState.faces)
    (hB : LinearIndependent ℚ (fun f : OldFace S => B f.1))
    (hthree : ∀ i ∈ C.P, 3 ≤ (C.D i).card)
    (D : ℕ) (hD : ∀ i ∈ C.P, ∀ f ∈ (Q i).remove, (Q i).depth f < D) :
    ((C.parallelPruning Q hremove).state D).faces.card + 2*C.P.card ≤ S.faces.card := by
  have hd : (C.P : Set (OldFace S)).PairwiseDisjoint (fun i => (Q i).remove) := by
    intro i hi j hj hne
    change Disjoint (Q i).remove (Q j).remove
    rw [hremove i hi,hremove j hj]
    exact C.remaining_disjoint hi hj hne
  have hdrop := PruningSchedule.combine_drop C.P Q hd D hD
  change ((C.parallelPruning Q hremove).state D).faces.card +
    (∑ i ∈ C.P, (Q i).remove.card) = C.newState.faces.card at hdrop
  have hcard := C.newState_card hB
  have hsum : 2*C.P.card ≤ ∑ i ∈ C.P, (Q i).remove.card := by
    calc
      _ = ∑ _i ∈ C.P, (2:ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i hi => by
        rw [hremove i hi]
        exact C.disk_remaining_card hB i hi (hthree i hi)
  omega

end CapPruning

#print axioms PruningSchedule.combine
#print axioms PruningSchedule.combine_depth
#print axioms PruningSchedule.combine_drop
#print axioms CapSwap.parallelPruning_drop

end RandomThresholds.Pruning
