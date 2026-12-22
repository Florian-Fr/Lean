module

public import NeuralCodes.FaceTest
public import NeuralCodes.SeenRing
public import NeuralCodes.UniformRoute

/-!
# Testing a face in a disk

At a position of the walk there are three triangles. Two join the walk to its
private ring and one joins the ring to its center. The ring continues across
block boundaries even though the boundary walk returns to the same pole.
-/

@[expose] public section

namespace NeuralCodes.Cook

open SAT PreAbstractSimplicialComplex Finset

variable {s : ℕ} [NeZero s]

/-- The three possible triangles above one step. -/
def Sector (Q : Finset ℕ) (u v a b o : ℕ) : Prop :=
  (Q ⊆ {u, v, a} ∨ Q ⊆ {a, v, b}) ∨ Q ⊆ {a, b, o}

/-- The columns above a position, including the transition to its successor. -/
def OnStep (φ : Formula s s) (g : Gate s s) (Q : Finset ℕ) (t : Slot s) : Prop :=
  Sector Q (column (slotVertex φ g t)) (column (slotVertex φ g (after t)))
    (column (rim g t)) (column (rim g (after t))) (column (.inside g 0))

private theorem sector_iff (φ : Formula s s) (g : Gate s s) (Q : Finset ℕ) (t : Slot s) :
    let w := uniformWalk φ g
    let z := ring g (d := 8 * s + 9)
    let i := slotIndex t
    OnStep φ g Q t ↔
      (Q ⊆ (dA w z i).image column ∨ Q ⊆ (dB w z i).image column) ∨
        Q ⊆ (dC z (.inside g 0) i).image column := by
  simp only [OnStep, Sector, rim, dA, dB, dC, image_insert, image_singleton,
    ← slotIndex_after, uniformWalk_slot]

/-- A set of columns lies in a gate face exactly when one step supplies a triangle
covering it. -/
theorem covered_disk (φ : Formula s s) (g : Gate s s) (Q : Finset ℕ) :
    Covered (Routed.gDisk uniformRoute φ g) Q ↔ ∃ t, OnStep φ g Q t := by
  change Covered (disk (uniformWalk φ g) (ring g) (.inside g 0)) Q ↔ _
  constructor
  · rintro ⟨σ, hσ, hQ⟩
    obtain ⟨i, hi⟩ := mem_disk.mp hσ
    obtain ⟨t, rfl⟩ := slotIndex.surjective i
    refine ⟨t, (sector_iff φ g Q t).mpr ?_⟩
    rcases hi with (h | h) | h
    · exact Or.inl (Or.inl (hQ.trans (image_subset_image (mem_simplex.mp h).2)))
    · exact Or.inl (Or.inr (hQ.trans (image_subset_image (mem_simplex.mp h).2)))
    · exact Or.inr (hQ.trans (image_subset_image (mem_simplex.mp h).2))
  rintro ⟨t, ht⟩
  rcases (sector_iff φ g Q t).mp ht with (h | h) | h
  · exact ⟨_, dA_mem_disk (slotIndex t), h⟩
  · exact ⟨_, dB_mem_disk (slotIndex t), h⟩
  · exact ⟨_, dC_mem_disk (slotIndex t), h⟩

private theorem next_block (φ : Formula s s) (g : Gate s s) (j : Fin s) (r : Fin 8) :
    slotVertex φ g (after (.inl (j, r))) = blockVertex φ g j (r + 1) := by
  rw [after]
  split
  · rfl
  · have hr : r = Fin.last 7 := by rw [Fin.ext_iff, Fin.val_last]; omega
    subst r
    split <;> simp only [slotVertex, blockVertex_zero, endVertex_zero, Fin.last_add_one]

private theorem next_end (φ : Formula s s) (g : Gate s s) (r : Fin 9) :
    slotVertex φ g (after (.inr r)) = endVertex g (r + 1) := by
  rw [after]
  split
  · rfl
  · have hr : r = Fin.last 8 := by rw [Fin.ext_iff, Fin.val_last]; omega
    subst r
    simp only [slotVertex, blockVertex_zero, endVertex_zero, Fin.last_add_one]

variable {X : Type} {C : Ctx X} {q : X → Finset ℕ}
  {i j : (x : X) → Pos (C.word x)}

private theorem Four.sector (hq : Four C q) {u v a b o : X → ℕ}
    (hu : Seen C u) (hv : Seen C v) (ha : Seen C a) (hb : Seen C b) (ho : Seen C o) :
    Test C (fun x => Sector (q x) (u x) (v x) (a x) (b x) (o x)) :=
  ((hq.triangle hu hv ha).disj (hq.triangle ha hv hb)).disj (hq.triangle ha hb ho)

/-- The test for a clause or variable block. -/
theorem Four.block_test (hq : Four C q) (hi : At C i) (hj : At C j) (g : Kind)
    (r : Fin 8) :
    Test C (fun x => OnStep (padFormula (C.word x)) (gate g (i x)) (q x) (.inl (j x, r))) := by
  simp only [OnStep, next_block]
  exact hq.sector (hi.seen_block hj g r) (hi.seen_block hj g (r + 1))
    (hi.seen_rim_block hj g r) (hi.seen_after_block hj g r) (hi.seen_center g)

/-- The test for a step in the terminal block. -/
theorem Four.end_test (hq : Four C q) (hi : At C i) (g : Kind) (r : Fin 9) :
    Test C (fun x => OnStep (padFormula (C.word x)) (gate g (i x)) (q x) (.inr r)) := by
  simp only [OnStep, next_end]
  exact hq.sector (hi.seen_end g r) (hi.seen_end g (r + 1)) (hi.seen_rim_end g r)
    (hi.seen_after_end g r) (hi.seen_center g)

/-- Enumerate the position blocks and the fixed terminal block of a gate. -/
theorem Four.gate_test (hq : Four C q) (hi : At C i) (g : Kind) :
    Test C (fun x => Covered (Routed.gDisk uniformRoute (padFormula (C.word x))
      (gate g (i x))) (q x)) := by
  have hb : Test C (fun x => ∃ j : Pos (C.word x), ∃ r : Fin 8,
      OnStep (padFormula (C.word x)) (gate g (i x)) (q x) (.inl (j, r))) := by
    apply Test.position
    exact Test.existsFinite (fun r => hq.push.block_test hi.push (pushAt C) g r)
  have he : Test C (fun x => ∃ r : Fin 9,
      OnStep (padFormula (C.word x)) (gate g (i x)) (q x) (.inr r)) :=
    Test.existsFinite (fun r => hq.end_test hi g r)
  apply (hb.disj he).congr
  intro x
  rw [covered_disk]
  constructor
  · rintro (⟨j, r, h⟩ | ⟨r, h⟩)
    · exact ⟨.inl (j, r), h⟩
    · exact ⟨.inr r, h⟩
  rintro ⟨(⟨j, r⟩ | r), h⟩
  · exact Or.inl ⟨j, r, h⟩
  · exact Or.inr ⟨r, h⟩

end NeuralCodes.Cook
