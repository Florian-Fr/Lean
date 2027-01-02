import HananiTutteGenusThree.EmbeddingFaces
import HananiTutteGenusThree.RotationLeaf
import HananiTutteGenusThree.RotationRestrict

/-!
# Rotation states and the colour potential

Milestone M2 of the proof of `EmbeddingRotationPrinciple`. A *rotation state* on a finite set
`D` of darts is a pair of permutations: the rotation `σ` and the reversal `α`. Darts fixed by `α`
are *dead*; they are also fixed by `σ` (`RotState.WF`). The active darts form a multigraph whose
vertices are the cycles of `σ` on active darts, whose edges are the pairs `{d, α d}` and whose
faces are the cycles of `σ * α`. Its Euler characteristic is

`χ = #cycles σ + #cycles (σ * α) - #cycles α - #dead`

(`RotState.chi`; every dead dart is a fixed point of all three permutations). A *colouring* is a
map constant along `σ` and `α`, for example the component of a dart, and `ncol` is the number of
colours of active darts.

`RotState.Bound S B` says `2 · ncol κ - χ ≤ B` for every colouring `κ`. For a connected
`S`, every colouring has at most one colour, so `Bound S (2 - χ S)` holds. The main results are
that `Bound` passes to the state after deleting an edge (`RotState.Bound.delete`) and after
contracting an edge that is not a loop (`RotState.Bound.contract`). The proofs lift a colouring
of the smaller state to the larger one; when the deleted edge joins two colour classes, its two
darts lie in one face cycle by the colour walk (`sameCycle_of_colour`), and the face splits.
-/

namespace HananiTutteGenusThree.Embedding

open Equiv Equiv.Perm HananiTutteGenusThree.RotationMinor

set_option linter.unusedSectionVars false

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### Isolating two darts, pointwise -/

theorem ite_true_of {α : Sort*} {p : Prop} [Decidable p] (h : p) (x y : α) :
    (if p then x else y) = x := by simp [h]

theorem ite_false_of {α : Sort*} {p : Prop} [Decidable p] (h : ¬p) (x y : α) :
    (if p then x else y) = y := by simp [h]

/-- The value of `isolatePair p a b` at a point other than `a` and `b`: the next point of its
cycle that is not removed. -/
theorem isolatePair_apply_of_ne (p : Perm D) {a b x : D} (hxa : x ≠ a) (hxb : x ≠ b) :
    isolatePair p a b x = if p x = a then (if p a = b then p b else p a)
      else if p x = b then (if p b = a then p a else p b) else p x := by
  have h1 : p x = a → p b ≠ a := fun h h' => hxb (p.injective (h.trans h'.symm))
  have h2 : p x = b → p a ≠ b := fun h h' => hxa (p.injective (h.trans h'.symm))
  rw [isolatePair, isolate_of_ne hxb, isolate_of_ne hxa]
  by_cases hba : b = a
  · subst hba
    simp only [isolate_fixed]
    split_ifs <;> simp_all
  · rw [isolate_of_ne hba]
    split_ifs <;> simp_all

theorem isolatePair_apply_left (p : Perm D) (a b : D) : isolatePair p a b a = a := by
  by_cases hab : a = b
  · subst hab; exact isolate_fixed _ _
  · exact (isolatePair_fixed p a b hab).1

theorem isolatePair_apply_right (p : Perm D) (a b : D) : isolatePair p a b b = b :=
  isolate_fixed _ _

/-- Isolating `a` and `b` does not depend on the order. -/
theorem isolatePair_comm (p : Perm D) (a b : D) : isolatePair p a b = isolatePair p b a := by
  by_cases hab : a = b
  · subst hab; rfl
  ext x
  by_cases hxa : x = a
  · subst hxa; rw [isolatePair_apply_left, isolatePair_apply_right]
  by_cases hxb : x = b
  · subst hxb; rw [isolatePair_apply_left, isolatePair_apply_right]
  rw [isolatePair_apply_of_ne p hxa hxb, isolatePair_apply_of_ne p hxb hxa]
  split_ifs <;> simp_all

/-- A point fixed by `p` stays fixed. -/
theorem isolatePair_apply_of_fixed (p : Perm D) {a b x : D} (hxa : x ≠ a) (hxb : x ≠ b)
    (hx : p x = x) : isolatePair p a b x = x := by
  rw [isolatePair_apply_of_ne p hxa hxb]
  simp [hx, hxa, hxb]

/-! ### The reversal after removing an edge -/

theorem mul_swap_apply_of_rev (α : Perm D) {a b : D} (ha : α a = b) (hb : α b = a) (d : D) :
    (α * swap a b) d = if d = a then a else if d = b then b else α d := by
  by_cases hda : d = a
  · subst hda; simp [hb]
  by_cases hdb : d = b
  · subst hdb; simp [ha]
  simp [Perm.mul_apply, swap_apply_of_ne_of_ne hda hdb, hda, hdb]

theorem cycleCard_mul_swap_rev (α : Perm D) {a b : D} (hab : a ≠ b) (ha : α a = b) :
    cycleCard (α * swap a b) = cycleCard α + 1 :=
  cycleCard_mul_swap_of_sameCycle hab ⟨1, by simp [ha]⟩

/-! ### Rotation states -/

/-- A rotation state: rotation `σ` and reversal `α` of the darts. -/
structure RotState (D : Type) where
  σ : Perm D
  α : Perm D

namespace RotState

variable (S : RotState D)

/-- Well-formed states: `α` is an involution, and dead darts are fixed by `σ`. -/
structure WF : Prop where
  α_α : ∀ d, S.α (S.α d) = d
  σ_dead : ∀ d, S.α d = d → S.σ d = d

/-- The active darts. -/
def active : Finset D := Finset.univ.filter fun d => S.α d ≠ d

/-- The dead darts. -/
def dead : Finset D := Finset.univ.filter fun d => S.α d = d

theorem mem_active {d : D} : d ∈ S.active ↔ S.α d ≠ d := by simp [active]

theorem mem_dead {d : D} : d ∈ S.dead ↔ S.α d = d := by simp [dead]

/-- The Euler characteristic of the multigraph of active darts with the rotation `σ`. -/
noncomputable def chi : ℤ :=
  (cycleCard S.σ : ℤ) + cycleCard (S.σ * S.α) - cycleCard S.α - S.dead.card

/-- A colouring: constant along `σ` and `α`. -/
def IsColouring {C : Type} (κ : D → C) : Prop := ∀ d, κ (S.σ d) = κ d ∧ κ (S.α d) = κ d

/-- The number of colours of active darts. -/
def ncol {C : Type} [DecidableEq C] (κ : D → C) : ℕ := (S.active.image κ).card

/-- The colour potential is at most `B` for every colouring. -/
def Bound (B : ℤ) : Prop :=
  ∀ (C : Type) [DecidableEq C] (κ : D → C), S.IsColouring κ → 2 * (S.ncol κ : ℤ) - S.chi ≤ B

/-- Deleting the edge `{a, b}`. -/
def delete (a b : D) : RotState D := ⟨isolatePair S.σ a b, S.α * swap a b⟩

/-- Contracting the edge `{a, b}`: the two rotations are spliced at `a` and `b`. -/
def contract (a b : D) : RotState D := ⟨isolatePair (S.σ * swap a b) a b, S.α * swap a b⟩

variable {S}

theorem WF.active_σ (hS : S.WF) {d : D} (hd : S.α d ≠ d) : S.α (S.σ d) ≠ S.σ d := by
  intro h
  have h1 : S.σ d = d := S.σ.injective (hS.σ_dead _ h)
  exact hd (h1 ▸ h)

/-! ### Removing an edge: the reversal, dead darts and well-formedness -/

section Remove

variable {a b : D}

/-- The new reversal, pointwise. -/
theorem α_remove (hS : S.WF) (ha : S.α a = b) (d : D) :
    (S.α * swap a b) d = if d = a then a else if d = b then b else S.α d :=
  mul_swap_apply_of_rev S.α ha (by rw [← ha, hS.α_α]) d

theorem active_remove (hS : S.WF) (ha : S.α a = b) {d : D} :
    (S.α * swap a b) d ≠ d ↔ S.α d ≠ d ∧ d ≠ a ∧ d ≠ b := by
  rw [α_remove hS ha]
  split_ifs with h1 h2 <;> simp_all

theorem dead_remove (hS : S.WF) (hab : a ≠ b) (ha : S.α a = b) :
    (Finset.univ.filter fun d => (S.α * swap a b) d = d).card = S.dead.card + 2 := by
  have hb : S.α b = a := by rw [← ha, hS.α_α]
  have he : (Finset.univ.filter fun d => (S.α * swap a b) d = d) = insert a (insert b S.dead) := by
    ext d
    have := active_remove hS ha (d := d)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, mem_dead]
    tauto
  have hadead : a ∉ insert b S.dead := by
    simp only [Finset.mem_insert, mem_dead, ha]
    exact fun h => h.elim hab (Ne.symm hab)
  have hbdead : b ∉ S.dead := by simp only [mem_dead, hb]; exact hab
  rw [he, Finset.card_insert_of_notMem hadead, Finset.card_insert_of_notMem hbdead]

theorem wf_remove (hS : S.WF) (ha : S.α a = b) (σ' : Perm D) (hσa : σ' a = a) (hσb : σ' b = b)
    (hσ : ∀ d, d ≠ a → d ≠ b → S.σ d = d → σ' d = d) :
    (⟨σ', S.α * swap a b⟩ : RotState D).WF := by
  have hb : S.α b = a := by rw [← ha, hS.α_α]
  refine ⟨fun d => ?_, fun d hd => ?_⟩
  · show (S.α * swap a b) ((S.α * swap a b) d) = d
    rw [α_remove hS ha d]
    split_ifs with hda hdb
    · rw [α_remove hS ha, ite_true_of rfl, hda]
    · rw [α_remove hS ha, ite_false_of (hdb ▸ hda), ite_true_of rfl, hdb]
    · have h1 : S.α d ≠ a := fun h => hdb (by rw [← hS.α_α d, h, ha])
      have h2 : S.α d ≠ b := fun h => hda (by rw [← hS.α_α d, h, hb])
      rw [α_remove hS ha, ite_false_of h1, ite_false_of h2, hS.α_α]
  · change (S.α * swap a b) d = d at hd
    by_cases hda : d = a
    · subst hda; exact hσa
    by_cases hdb : d = b
    · subst hdb; exact hσb
    rw [α_remove hS ha, ite_false_of hda, ite_false_of hdb] at hd
    exact hσ d hda hdb (hS.σ_dead d hd)

theorem WF.delete (hS : S.WF) (ha : S.α a = b) : (S.delete a b).WF :=
  wf_remove hS ha _ (isolatePair_apply_left _ _ _) (isolatePair_apply_right _ _ _)
    (fun _ hda hdb hd => isolatePair_apply_of_fixed _ hda hdb hd)

theorem WF.contract (hS : S.WF) (ha : S.α a = b) : (S.contract a b).WF :=
  wf_remove hS ha _ (isolatePair_apply_left _ _ _) (isolatePair_apply_right _ _ _)
    (fun _ hda hdb hd => isolatePair_apply_of_fixed _ hda hdb
      (by rw [Perm.mul_apply, swap_apply_of_ne_of_ne hda hdb, hd]))

/-- The Euler characteristic after removing an edge, from the two cycle counts. -/
theorem chi_remove (hS : S.WF) (hab : a ≠ b) (ha : S.α a = b) (σ' : Perm D) :
    (⟨σ', S.α * swap a b⟩ : RotState D).chi =
      (cycleCard σ' : ℤ) + cycleCard (σ' * (S.α * swap a b)) - cycleCard S.α - 1
        - S.dead.card - 2 := by
  have h1 := cycleCard_mul_swap_rev S.α hab ha
  have h2 := dead_remove hS hab ha
  unfold chi
  simp only
  rw [h1]
  unfold dead at h2 ⊢
  rw [h2]
  push_cast
  ring

/-- The active darts after removing an edge. -/
theorem active_remove_eq (hS : S.WF) (hab : a ≠ b) (ha : S.α a = b) (σ' : Perm D) :
    S.active = insert a (insert b (⟨σ', S.α * swap a b⟩ : RotState D).active) ∧
      a ∉ (⟨σ', S.α * swap a b⟩ : RotState D).active ∧
      b ∉ (⟨σ', S.α * swap a b⟩ : RotState D).active := by
  refine ⟨?_, ?_, ?_⟩
  · ext d
    simp only [Finset.mem_insert, mem_active]
    rw [active_remove hS ha]
    by_cases hda : d = a
    · subst hda; simp [ha, Ne.symm hab]
    by_cases hdb : d = b
    · subst hdb
      have hb : S.α d = a := by rw [← ha, hS.α_α]
      simp [hb, hab]
    simp [hda, hdb]
  · rw [mem_active]; change ¬(S.α * swap a b) a ≠ a; rw [active_remove hS ha]; simp
  · rw [mem_active]; change ¬(S.α * swap a b) b ≠ b; rw [active_remove hS ha]; simp

end Remove

/-! ### Counting colours -/

/-- Merging the colour `cb` into the colour `ca` removes one colour. -/
theorem image_merge {C : Type} [DecidableEq C] (X : Finset C) {ca cb : C} (hca : ca ∈ X)
    (hne : ca ≠ cb) : (X.image fun c => if c = cb then ca else c) = X.erase cb := by
  ext y
  simp only [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨c, hc, rfl⟩
    split_ifs with h
    · exact ⟨hne, hca⟩
    · exact ⟨h, hc⟩
  · rintro ⟨hy, hyX⟩
    exact ⟨y, hyX, by simp [hy]⟩

/-- The colours of a colouring of the larger state that agrees with `μ ∘ κ'` on the active darts
`T'` of the smaller state and gives `a` and `b` the colour of an active dart `x₀`. -/
theorem ncol_eq_of {C C' : Type} [DecidableEq C] [DecidableEq C'] {a b x₀ : D}
    {T' : Finset D} (hact : S.active = insert a (insert b T')) (κ : D → C) (κ' : D → C')
    (μ : C' → C) (hx₀ : x₀ ∈ T') (hκa : κ a = κ x₀) (hκb : κ b = κ x₀)
    (hκ : ∀ x ∈ T', κ x = μ (κ' x)) : S.ncol κ = ((T'.image κ').image μ).card := by
  unfold ncol
  rw [hact, Finset.image_insert, Finset.image_insert, hκa, hκb,
    Finset.insert_eq_of_mem (Finset.mem_image_of_mem κ hx₀),
    Finset.insert_eq_of_mem (Finset.mem_image_of_mem κ hx₀), Finset.image_image]
  exact congrArg Finset.card (Finset.image_congr fun x hx => hκ x hx)

/-! ### Deleting an edge -/

section Delete

variable {a b : D}

theorem not_sameCycle_apply (σ : Perm D) (hloop : ¬σ.SameCycle a b) : σ a ≠ b :=
  fun h => hloop ⟨1, by rw [zpow_one]; exact h⟩

/-- The rotation after deleting a non-loop edge, at the other darts. -/
theorem delete_σ_apply (hloop : ¬S.σ.SameCycle a b) {x : D} (hxa : x ≠ a) (hxb : x ≠ b) :
    (S.delete a b).σ x = if S.σ x = a then S.σ a else if S.σ x = b then S.σ b else S.σ x := by
  show isolatePair S.σ a b x = _
  rw [isolatePair_apply_of_ne _ hxa hxb, ite_false_of (not_sameCycle_apply _ hloop),
    ite_false_of (not_sameCycle_apply _ fun h => hloop h.symm)]

/-- Deleting an edge with a non-leaf end `a`. -/
theorem Bound.delete_of_ne (hS : S.WF) {B : ℤ} (hB : S.Bound B) (hab : a ≠ b)
    (ha : S.α a = b) (hloop : ¬S.σ.SameCycle a b) (hsa : S.σ a ≠ a) : (S.delete a b).Bound B := by
  intro C _ κ' hκ'
  have hb : S.α b = a := by rw [← ha, hS.α_α]
  have hsab : S.σ a ≠ b := not_sameCycle_apply _ hloop
  have hsba : S.σ b ≠ a := not_sameCycle_apply _ fun h => hloop h.symm
  have hact : S.active = insert a (insert b (S.delete a b).active) :=
    (active_remove_eq hS hab ha (isolatePair S.σ a b)).1
  have hactS' : ∀ x, x ∈ (S.delete a b).active ↔ x ∈ S.active ∧ x ≠ a ∧ x ≠ b := by
    intro x
    rw [mem_active, mem_active]
    exact active_remove hS ha
  have hσa_act : S.σ a ∈ (S.delete a b).active := by
    rw [hactS', mem_active]
    exact ⟨hS.active_σ (by rw [ha]; exact Ne.symm hab), hsa, hsab⟩
  have hσ' := fun x (hxa : x ≠ a) (hxb : x ≠ b) => delete_σ_apply (S := S) hloop hxa hxb
  have hα' : ∀ x, x ≠ a → x ≠ b → (S.delete a b).α x = S.α x := by
    intro x hxa hxb
    show (S.α * swap a b) x = _
    rw [α_remove hS ha, ite_false_of hxa, ite_false_of hxb]
  have hαab : ∀ x, x ≠ a → x ≠ b → S.α x ≠ a ∧ S.α x ≠ b := fun x hxa hxb =>
    ⟨fun h => hxb (by rw [← hS.α_α x, h, ha]), fun h => hxa (by rw [← hS.α_α x, h, hb])⟩
  have hχ := chi_remove hS hab ha (isolatePair S.σ a b)
  change (S.delete a b).chi = _ at hχ
  -- the recolouring `μ` merges the colour of `σ b` into that of `σ a` (the identity if `b` is a
  -- leaf)
  obtain ⟨μ, hμ⟩ : ∃ μ : C → C, ∀ c, μ c =
      if S.σ b ≠ b ∧ c = κ' (S.σ b) then κ' (S.σ a) else c := ⟨_, fun _ => rfl⟩
  have hμa : μ (κ' (S.σ a)) = κ' (S.σ a) := by rw [hμ]; split_ifs with h <;> rfl
  obtain ⟨κ, hκ⟩ : ∃ κ : D → C, ∀ x, κ x = if x = a ∨ x = b then κ' (S.σ a) else μ (κ' x) :=
    ⟨_, fun _ => rfl⟩
  have hκa : κ a = κ' (S.σ a) := by rw [hκ, ite_true_of (Or.inl rfl)]
  have hκb : κ b = κ' (S.σ a) := by rw [hκ, ite_true_of (Or.inr rfl)]
  have hκx : ∀ x, x ≠ a → x ≠ b → κ x = μ (κ' x) := fun x hxa hxb => by
    rw [hκ, ite_false_of (by tauto)]
  have hcol : S.IsColouring κ := by
    intro d
    by_cases hda : d = a
    · subst hda
      exact ⟨by rw [hκx _ hsa hsab, hμa, hκa], by rw [ha, hκa, hκb]⟩
    by_cases hdb : d = b
    · subst hdb
      refine ⟨?_, by rw [hb, hκa, hκb]⟩
      by_cases hsb : S.σ d = d
      · rw [hsb]
      · rw [hκx _ hsba hsb, hμ, ite_true_of ⟨hsb, rfl⟩, hκb]
    obtain ⟨h1, h2⟩ := hαab d hda hdb
    refine ⟨?_, ?_⟩
    · have := (hκ' d).1
      rw [hσ' d hda hdb] at this
      rw [hκx d hda hdb]
      by_cases hsd : S.σ d = a
      · rw [ite_true_of hsd] at this
        rw [hsd, hκa, ← this, hμa]
      by_cases hsd' : S.σ d = b
      · rw [ite_false_of hsd, ite_true_of hsd'] at this
        have hsb : S.σ b ≠ b := fun h => hdb (S.σ.injective (hsd'.trans h.symm))
        rw [hsd', hκb, ← this, hμ, ite_true_of ⟨hsb, rfl⟩]
      rw [ite_false_of hsd, ite_false_of hsd'] at this
      rw [hκx _ hsd hsd', this]
    · have := (hκ' d).2
      rw [hα' d hda hdb] at this
      rw [hκx _ h1 h2, hκx d hda hdb, this]
  have hn := ncol_eq_of hact κ κ' μ hσa_act (by rw [hκa, hκx _ hsa hsab, hμa])
    (by rw [hκb, hκx _ hsa hsab, hμa]) (fun x hx => by
      rw [hactS'] at hx
      exact hκx x hx.2.1 hx.2.2)
  have hB' := hB C κ hcol
  unfold chi ncol at hB'
  unfold ncol at hn
  show 2 * ((S.delete a b).ncol κ' : ℤ) - (S.delete a b).chi ≤ B
  unfold ncol
  rw [hχ]
  by_cases hsb : S.σ b = b
  · -- `b` is a leaf: the vertex of `b` disappears and the faces are unchanged
    have hμid : μ = id := funext fun c => by rw [hμ, ite_false_of (fun h => h.1 hsb)]; rfl
    rw [hμid, Finset.image_id] at hn
    have hcounts := delete_leaf_cycle_counts S.σ S.α b a (Ne.symm hab)
      (fun h => hloop h.symm) hb ha hsb hsa
    simp only [deleteVert, removeRev, ← isolatePair_comm, swap_comm] at hcounts
    rw [hcounts.1, hcounts.2]
    push_cast at hB' ⊢
    omega
  -- both ends keep other darts
  have hno : ¬(S.σ a = b ∧ S.σ b = a) := fun h => hsab h.1
  have hv := isolatePair_cycleCard hab hsa hsb hno
  rw [hv]
  have hσb_act : S.σ b ∈ (S.delete a b).active := by
    rw [hactS', mem_active]
    exact ⟨hS.active_σ (by rw [hb]; exact hab), hsba, hsb⟩
  by_cases hc : κ' (S.σ a) = κ' (S.σ b)
  · -- the colours agree: the number of colours is unchanged, and `χ` does not decrease
    have hμid : μ = id := funext fun c => by
      rw [hμ]
      split_ifs with h
      · rw [h.2, hc]; rfl
      · rfl
    rw [hμid, Finset.image_id] at hn
    have hf : cycleCard (S.σ * S.α) + 1 ≤
        cycleCard (isolatePair S.σ a b * (S.α * swap a b)) := by
      by_cases hface : (S.σ * S.α).SameCycle a b
      · have := delete_faces_of_sameCycle S.σ S.α a b hab hloop ha hb hsa hsb hface
        simp only [deleteVert, removeRev] at this
        omega
      · have := delete_faces_of_not_sameCycle S.σ S.α a b hab hloop ha hb hsa hsb hface
        simp only [deleteVert, removeRev] at this
        omega
    push_cast at hB' ⊢
    omega
  -- the edge joins two colours: its darts lie on one face, which splits
  have hμeq : μ = fun c => if c = κ' (S.σ b) then κ' (S.σ a) else c := funext fun c => by
    rw [hμ]
    by_cases h : c = κ' (S.σ b)
    · rw [ite_true_of ⟨hsb, h⟩, ite_true_of h]
    · rw [ite_false_of (fun h' => h h'.2), ite_false_of h]
  rw [hμeq, image_merge _ (Finset.mem_image_of_mem κ' hσa_act) hc] at hn
  have hcb : κ' (S.σ b) ∈ (S.delete a b).active.image κ' := Finset.mem_image_of_mem κ' hσb_act
  rw [Finset.card_erase_of_mem hcb] at hn
  have hpos : 0 < ((S.delete a b).active.image κ').card := Finset.card_pos.2 ⟨_, hcb⟩
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀ : D → C, ∀ x, κ₀ x =
      if x = a then κ' (S.σ a) else if x = b then κ' (S.σ b) else κ' x := ⟨_, fun _ => rfl⟩
  have hσ₀ : ∀ y, y ≠ a → y ≠ b → κ₀ (S.σ y) = κ₀ y := by
    intro y hya hyb
    have := (hκ' y).1
    rw [hσ' y hya hyb] at this
    rw [hκ₀ y, ite_false_of hya, ite_false_of hyb]
    by_cases hsy : S.σ y = a
    · rw [ite_true_of hsy] at this
      rw [hsy, hκ₀ a, ite_true_of rfl, this]
    by_cases hsy' : S.σ y = b
    · rw [ite_false_of hsy, ite_true_of hsy'] at this
      rw [hsy', hκ₀ b, ite_false_of (Ne.symm hab), ite_true_of rfl, this]
    rw [ite_false_of hsy, ite_false_of hsy'] at this
    rw [hκ₀ (S.σ y), ite_false_of hsy, ite_false_of hsy', this]
  have hface : (S.σ * S.α).SameCycle a b := by
    refine sameCycle_of_colour (S.σ * S.α) κ₀ (fun x hxa hxb => ?_) ?_
    · obtain ⟨h1, h2⟩ := hαab x hxa hxb
      have := (hκ' x).2
      rw [hα' x hxa hxb] at this
      rw [Perm.mul_apply, hσ₀ _ h1 h2, hκ₀ (S.α x), ite_false_of h1, ite_false_of h2, hκ₀ x,
        ite_false_of hxa, ite_false_of hxb, this]
    · rw [Perm.mul_apply, ha, hκ₀, ite_false_of hsba, ite_false_of hsb, hκ₀ a, ite_true_of rfl]
      exact Ne.symm hc
  have hf := delete_faces_of_sameCycle S.σ S.α a b hab hloop ha hb hsa hsb hface
  simp only [deleteVert, removeRev] at hf
  rw [hf]
  push_cast at hB' ⊢
  omega

/-- Deleting an isolated edge: a component disappears. -/
theorem Bound.delete_isolated (hS : S.WF) {B : ℤ} (hB : S.Bound B) (hab : a ≠ b)
    (ha : S.α a = b) (hsa : S.σ a = a) (hsb : S.σ b = b) : (S.delete a b).Bound B := by
  intro C _ κ' hκ'
  have hb : S.α b = a := by rw [← ha, hS.α_α]
  have hact : S.active = insert a (insert b (S.delete a b).active) :=
    (active_remove_eq hS hab ha (isolatePair S.σ a b)).1
  have hactS' : ∀ x, x ∈ (S.delete a b).active ↔ x ∈ S.active ∧ x ≠ a ∧ x ≠ b := by
    intro x
    rw [mem_active, mem_active]
    exact active_remove hS ha
  have hσeq : isolatePair S.σ a b = S.σ := by
    rw [isolatePair, isolate_eq_self _ _ hsa, isolate_eq_self _ _ hsb]
  have hχ := chi_remove hS hab ha (isolatePair S.σ a b)
  change (S.delete a b).chi = _ at hχ
  rw [hσeq] at hχ
  have hf : cycleCard (S.σ * (S.α * swap a b)) = cycleCard (S.σ * S.α) + 1 := by
    rw [← mul_assoc]
    exact cycleCard_mul_swap_of_sameCycle hab ⟨1, by simp [Perm.mul_apply, ha, hsb]⟩
  let κ : D → Option C := fun x => if x = a ∨ x = b then none else some (κ' x)
  have hcol : S.IsColouring κ := by
    intro d
    by_cases hda : d = a
    · subst hda; simp [κ, hsa, ha]
    by_cases hdb : d = b
    · subst hdb; simp [κ, hsb, hb]
    have h1 : S.σ d ≠ a := fun h => hda (S.σ.injective (h.trans hsa.symm))
    have h2 : S.σ d ≠ b := fun h => hdb (S.σ.injective (h.trans hsb.symm))
    have h3 : S.α d ≠ a := fun h => hdb (by rw [← hS.α_α d, h, ha])
    have h4 : S.α d ≠ b := fun h => hda (by rw [← hS.α_α d, h, hb])
    have hσd := (hκ' d).1
    have hαd := (hκ' d).2
    change κ' (isolatePair S.σ a b d) = κ' d at hσd
    change κ' ((S.α * swap a b) d) = κ' d at hαd
    rw [hσeq] at hσd
    rw [α_remove hS ha, ite_false_of hda, ite_false_of hdb] at hαd
    simp [κ, h1, h2, h3, h4, hda, hdb, hσd, hαd]
  have hncol : S.ncol κ = (S.delete a b).ncol κ' + 1 := by
    unfold ncol
    rw [hact, Finset.image_insert, Finset.image_insert]
    have hκa : κ a = none := by simp [κ]
    have hκb : κ b = none := by simp [κ]
    have hT : (S.delete a b).active.image κ = ((S.delete a b).active.image κ').image some := by
      rw [Finset.image_image]
      refine Finset.image_congr fun x hx => ?_
      rw [Finset.mem_coe, hactS'] at hx
      simp [κ, hx.2.1, hx.2.2]
    rw [hκa, hκb, Finset.insert_idem, hT, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Option.some_injective C)]
  have hB' := hB (Option C) κ hcol
  unfold chi at hB'
  show 2 * ((S.delete a b).ncol κ' : ℤ) - (S.delete a b).chi ≤ B
  rw [hχ, hf]
  rw [hncol] at hB'
  push_cast at hB' ⊢
  omega

/-- **Deleting an edge** that is not a loop preserves `Bound`. -/
theorem Bound.delete (hS : S.WF) {B : ℤ} (hB : S.Bound B) (hab : a ≠ b) (ha : S.α a = b)
    (hloop : ¬S.σ.SameCycle a b) : (S.delete a b).Bound B := by
  by_cases hsa : S.σ a = a
  · by_cases hsb : S.σ b = b
    · exact hB.delete_isolated hS hab ha hsa hsb
    · have hb : S.α b = a := by rw [← ha, hS.α_α]
      have h := hB.delete_of_ne hS (Ne.symm hab) hb (fun h => hloop h.symm) hsb
      have he : S.delete b a = S.delete a b := by
        unfold RotState.delete
        rw [isolatePair_comm S.σ b a, swap_comm]
      rwa [he] at h
  · exact hB.delete_of_ne hS hab ha hloop hsa

end Delete

/-! ### Contracting an edge -/

section Contract

variable {a b : D}

/-- The rotation after contracting a non-loop edge, at the other darts. -/
theorem contract_σ_apply {x : D} (hxa : x ≠ a) (hxb : x ≠ b) :
    (S.contract a b).σ x = if S.σ x = a then (if S.σ b = b then S.σ a else S.σ b)
      else if S.σ x = b then (if S.σ a = a then S.σ b else S.σ a) else S.σ x := by
  show isolatePair (S.σ * swap a b) a b x = _
  rw [isolatePair_apply_of_ne _ hxa hxb]
  simp only [Perm.mul_apply, swap_apply_left, swap_apply_right, swap_apply_of_ne_of_ne hxa hxb]

/-- **Contracting an edge** that is not a loop, in a component with another edge, preserves
`Bound`: the number of colours and the Euler characteristic do not change. -/
theorem Bound.contract (hS : S.WF) {B : ℤ} (hB : S.Bound B) (hab : a ≠ b) (ha : S.α a = b)
    (hloop : ¬S.σ.SameCycle a b) (hn : ¬(S.σ a = a ∧ S.σ b = b)) :
    (S.contract a b).Bound B := by
  intro C _ κ' hκ'
  have hb : S.α b = a := by rw [← ha, hS.α_α]
  have hsab : S.σ a ≠ b := not_sameCycle_apply _ hloop
  have hsba : S.σ b ≠ a := not_sameCycle_apply _ fun h => hloop h.symm
  have hact : S.active = insert a (insert b (S.contract a b).active) :=
    (active_remove_eq hS hab ha (isolatePair (S.σ * swap a b) a b)).1
  have hactS' : ∀ x, x ∈ (S.contract a b).active ↔ x ∈ S.active ∧ x ≠ a ∧ x ≠ b := by
    intro x
    rw [mem_active, mem_active]
    exact active_remove hS ha
  have hα' : ∀ x, x ≠ a → x ≠ b → (S.contract a b).α x = S.α x := by
    intro x hxa hxb
    show (S.α * swap a b) x = _
    rw [α_remove hS ha, ite_false_of hxa, ite_false_of hxb]
  have hαab : ∀ x, x ≠ a → x ≠ b → S.α x ≠ a ∧ S.α x ≠ b := fun x hxa hxb =>
    ⟨fun h => hxb (by rw [← hS.α_α x, h, ha]), fun h => hxa (by rw [← hS.α_α x, h, hb])⟩
  have hχ := chi_remove hS hab ha (isolatePair (S.σ * swap a b) a b)
  change (S.contract a b).chi = _ at hχ
  -- the colours at the two spliced places
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁ : D → C, ∀ x, κ₁ x =
      if x = a then κ' (if S.σ b = b then S.σ a else S.σ b)
      else if x = b then κ' (if S.σ a = a then S.σ b else S.σ a) else κ' x := ⟨_, fun _ => rfl⟩
  have hσ₁ : ∀ y, y ≠ a → y ≠ b → κ₁ (S.σ y) = κ₁ y := by
    intro y hya hyb
    have := (hκ' y).1
    rw [contract_σ_apply hya hyb] at this
    rw [hκ₁ y, ite_false_of hya, ite_false_of hyb]
    by_cases hsy : S.σ y = a
    · rw [ite_true_of hsy] at this
      rw [hsy, hκ₁ a, ite_true_of rfl, this]
    by_cases hsy' : S.σ y = b
    · rw [ite_false_of hsy, ite_true_of hsy'] at this
      rw [hsy', hκ₁ b, ite_false_of (Ne.symm hab), ite_true_of rfl, this]
    rw [ite_false_of hsy, ite_false_of hsy'] at this
    rw [hκ₁ (S.σ y), ite_false_of hsy, ite_false_of hsy', this]
  have hwa : κ₁ (S.σ a) = κ₁ a := by
    by_contra h
    exact hloop (sameCycle_of_colour S.σ κ₁ (fun x hxa hxb => hσ₁ x hxa hxb) h)
  have hwb : κ₁ (S.σ b) = κ₁ b := by
    by_contra h
    exact hloop (sameCycle_of_colour S.σ κ₁ (a := b) (b := a)
      (fun x hxb hxa => hσ₁ x hxa hxb) h).symm
  -- the common colour `A` of the merged vertex, and a dart `x₀` of it
  let x₀ := if S.σ b = b then S.σ a else S.σ b
  have hx₀a : x₀ ≠ a ∧ x₀ ≠ b := by
    by_cases hsb : S.σ b = b
    · have hsa : S.σ a ≠ a := fun h => hn ⟨h, hsb⟩
      simp only [x₀, ite_true_of hsb]
      exact ⟨hsa, hsab⟩
    · simp only [x₀, ite_false_of hsb]
      exact ⟨hsba, hsb⟩
  have hκ₁a : κ₁ a = κ' x₀ := by rw [hκ₁, ite_true_of rfl]
  have hAa : S.σ a ≠ a → κ' (S.σ a) = κ' x₀ := fun hsa => by
    rw [← hκ₁a, ← hwa, hκ₁, ite_false_of hsa, ite_false_of hsab]
  have hAb : S.σ b ≠ b → κ' (S.σ b) = κ' x₀ := fun hsb => by
    have h1 : κ₁ b = κ' (S.σ b) := by rw [← hwb, hκ₁, ite_false_of hsba, ite_false_of hsb]
    rw [← h1, hκ₁, ite_false_of (Ne.symm hab), ite_true_of rfl]
    by_cases hsa : S.σ a = a
    · rw [ite_true_of hsa]
      simp only [x₀, ite_false_of hsb]
    · rw [ite_false_of hsa]
      exact hAa hsa
  obtain ⟨κ, hκ⟩ : ∃ κ : D → C, ∀ x, κ x = if x = a ∨ x = b then κ' x₀ else κ' x :=
    ⟨_, fun _ => rfl⟩
  have hκa : κ a = κ' x₀ := by rw [hκ, ite_true_of (Or.inl rfl)]
  have hκb : κ b = κ' x₀ := by rw [hκ, ite_true_of (Or.inr rfl)]
  have hκx : ∀ x, x ≠ a → x ≠ b → κ x = κ' x := fun x hxa hxb => by
    rw [hκ, ite_false_of (by tauto)]
  have hcol : S.IsColouring κ := by
    intro d
    by_cases hda : d = a
    · subst hda
      refine ⟨?_, by rw [ha, hκa, hκb]⟩
      by_cases hsa : S.σ d = d
      · rw [hsa]
      · rw [hκx _ hsa hsab, hAa hsa, hκa]
    by_cases hdb : d = b
    · subst hdb
      refine ⟨?_, by rw [hb, hκa, hκb]⟩
      by_cases hsb : S.σ d = d
      · rw [hsb]
      · rw [hκx _ hsba hsb, hAb hsb, hκb]
    obtain ⟨h1, h2⟩ := hαab d hda hdb
    refine ⟨?_, ?_⟩
    · have := (hκ' d).1
      rw [contract_σ_apply hda hdb] at this
      rw [hκx d hda hdb]
      by_cases hsd : S.σ d = a
      · rw [ite_true_of hsd] at this
        rw [hsd, hκa, ← this]
      by_cases hsd' : S.σ d = b
      · rw [ite_false_of hsd, ite_true_of hsd'] at this
        have hsb : S.σ b ≠ b := fun h => hdb (S.σ.injective (hsd'.trans h.symm))
        rw [hsd', hκb, ← this]
        by_cases hsa : S.σ a = a
        · rw [ite_true_of hsa, hAb hsb]
        · rw [ite_false_of hsa, hAa hsa]
      rw [ite_false_of hsd, ite_false_of hsd'] at this
      rw [hκx _ hsd hsd', this]
    · have := (hκ' d).2
      rw [hα' d hda hdb] at this
      rw [hκx _ h1 h2, hκx d hda hdb, this]
  have hx₀act : x₀ ∈ (S.contract a b).active := by
    rw [hactS', mem_active]
    refine ⟨?_, hx₀a⟩
    by_cases hsb : S.σ b = b
    · simp only [x₀, ite_true_of hsb]
      exact hS.active_σ (by rw [ha]; exact Ne.symm hab)
    · simp only [x₀, ite_false_of hsb]
      exact hS.active_σ (by rw [hb]; exact hab)
  have hncol := ncol_eq_of hact κ κ' id hx₀act (by rw [hκa, hκx _ hx₀a.1 hx₀a.2])
    (by rw [hκb, hκx _ hx₀a.1 hx₀a.2]) (fun x hx => by
      rw [hactS'] at hx
      exact hκx x hx.2.1 hx.2.2)
  rw [Finset.image_id] at hncol
  have hcounts := contract_cycle_counts S.σ S.α a b hab hloop ha hb hn
  simp only [contractVert, removeRev] at hcounts
  have hB' := hB C κ hcol
  unfold chi ncol at hB'
  unfold ncol at hncol
  show 2 * ((S.contract a b).ncol κ' : ℤ) - (S.contract a b).chi ≤ B
  unfold ncol
  rw [hχ, hcounts.1, hcounts.2, ← hncol]
  push_cast at hB' ⊢
  omega

end Contract

/-! ### Connected states -/

/-- If every colouring is constant on the active darts, then `Bound S (2 - χ S)`. -/
theorem bound_of_connected (hconn : ∀ (C : Type) (κ : D → C), S.IsColouring κ →
    ∀ x ∈ S.active, ∀ y ∈ S.active, κ x = κ y) : S.Bound (2 - S.chi) := by
  intro C _ κ hκ
  have hle : S.ncol κ ≤ 1 := by
    unfold ncol
    rw [Finset.card_le_one]
    intro c hc c' hc'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc'
    exact hconn C κ hκ x hx y hy
  have : (S.ncol κ : ℤ) ≤ 1 := by exact_mod_cast hle
  omega

theorem Bound.mono {B B' : ℤ} (h : S.Bound B) (hBB : B ≤ B') : S.Bound B' :=
  fun C _ κ hκ => (h C κ hκ).trans hBB

end RotState

end HananiTutteGenusThree.Embedding
