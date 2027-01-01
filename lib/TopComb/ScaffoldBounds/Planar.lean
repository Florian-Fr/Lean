module

public import TopComb.ScaffoldBounds.Axes
public import TopComb.ScaffoldBounds.Sweep

/-!
# Planar queries for intervals in two and three dimensions

Sweep once for each choice of the dropped coordinate to compute the first levels
in `raiseAxis`. To test a box, take a minimum in the dropped coordinate and compare
it to the remaining threshold. Negating the coordinates implements the dual test.
-/

@[expose] public section

open Finset

namespace TopComb.InitialScaffold.Grid

open Sweep

variable {d : ℕ} {β : Type*} (hd : 2 ≤ d ∧ d ≤ 3)

include hd in
theorem other_axes (i : Fin d) : ∃ x y : Fin d, ∀ j, j ≠ i ↔ j = x ∨ j = y := by
  let U := (univ : Finset (Fin d)).erase i
  have hu : #U + 1 = d := by
    rw [card_erase_add_one (mem_univ i), card_univ, Fintype.card_fin]
  have hs (j : Fin d) : j ∈ U ↔ j ≠ i := by simp [U]
  have h : #U = 1 ∨ #U = 2 := by omega
  rcases h with h | h
  · obtain ⟨x, hx⟩ := card_eq_one.mp h
    exact ⟨x, x, fun j => by rw [← hs, hx]; simp⟩
  · obtain ⟨x, y, -, hx⟩ := card_eq_two.mp h
    exact ⟨x, y, fun j => by rw [← hs, hx]; simp⟩

/-- A planar lower orthant after coordinate `i` is dropped. -/
noncomputable def plane (i : Fin d) (s : Point d → Fin d → ℤ)
    (b : β → Fin d → ℤ) (o : β → Option (Point d)) : Index (Point d) β :=
  let x := (other_axes hd i).choose
  let y := (other_axes hd i).choose_spec.choose
  ⟨(s · x), (s · y), (s · i), (b · x), (b · y), o⟩

theorem plane_answer (i : Fin d) (s : Point d → Fin d → ℤ)
    (b : β → Fin d → ℤ) (o : β → Option (Point d)) (M : Finset (Point d))
    (D : Finset β) {z : β} (hz : z ∈ D) :
    (table (plane hd i s b o) M D).1 z =
      best (M.filter fun a => some a ≠ o z ∧ ∀ j, j ≠ i → s a j < b z j) (s · i) := by
  rw [table_eq _ _ _ hz]
  unfold answer prefixBest plane
  congr 1
  ext a
  simp only [mem_filter]
  let x := (other_axes hd i).choose
  let y := (other_axes hd i).choose_spec.choose
  have h (j : Fin d) : j ≠ i ↔ j = x ∨ j = y := (other_axes hd i).choose_spec.choose_spec j
  constructor
  · rintro ⟨⟨hm, hx⟩, hy, ha⟩
    refine ⟨hm, ha, fun j hj => ?_⟩
    rcases (h j).mp hj with rfl | rfl
    · exact hx
    · exact hy
  · rintro ⟨hm, ha, ht⟩
    exact ⟨⟨hm, ht x ((h x).mpr (Or.inl rfl))⟩, ht y ((h y).mpr (Or.inr rfl)), ha⟩

/-- Coordinate scores for the ordinary and reversed order. -/
def signed (rev : Bool) (m : Point d) (i : Fin d) : ℤ :=
  if rev then -(m i : ℤ) else m i

/-- Use the witnesses from `d` sweeps to compute all axial candidates. -/
noncomputable def fastCandidates (M : Finset (Point d)) : Finset (Point d) × ℕ :=
  let t := fun i => table (plane hd i (signed false)
    (fun m j => (m j : ℤ) + 1) some) M M
  let G := M ×ˢ (univ : Finset (Fin d))
  (M ∪ G.image (fun e =>
    match (t e.2).1 e.1 with
    | none => e.1
    | some b => Function.update e.1 e.2 (b e.2)),
    (∑ i, (t i).2) + (#M + #G) * fee (#M + #G))

theorem fastCandidates_eq (M : Finset (Point d)) :
    (fastCandidates hd M).1 = axial M := by
  unfold fastCandidates axial
  dsimp only
  congr 1
  apply image_congr
  rintro ⟨m, i⟩ he
  have hm : m ∈ M := (mem_product.mp he).1
  dsimp only
  rw [plane_answer hd _ _ _ _ _ _ hm]
  have hp : M.filter (fun a => some a ≠ some m ∧
      ∀ j, j ≠ i → signed false a j < (m j : ℤ) + 1) = peers M m i := by
    ext a
    simp only [peers, mem_filter, ne_eq, Option.some.injEq, signed, Bool.false_eq_true,
      ite_false]
    grind
  rw [hp, raiseAxis]
  cases h : best (peers M m i) (fun a => signed false a i) with
  | none =>
    have hn : ¬ (peers M m i).Nonempty := by
      rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := best_exists (w := fun a => signed false a i) hx
      rw [h] at hy
      contradiction
    rw [dite_eq_right hn]
  | some x =>
    obtain ⟨hx, hl⟩ := best_spec h
    have hn : (peers M m i).Nonempty := ⟨x, hx⟩
    have heq : x i = (peers M m i).inf' hn (fun b => b i) := by
      apply le_antisymm _ (inf'_le _ hx)
      apply le_inf'
      intro y hy
      simpa [signed] using hl y hy
    rw [dite_eq_left hn]
    exact congrArg (Function.update m i) heq

theorem fastCandidates_cost (M : Finset (Point d)) :
    (fastCandidates hd M).2 ≤ d * (2 * (#M + #M) * fee (#M + #M)) +
      (#M + #M * d) * fee (#M + #M * d) := by
  unfold fastCandidates
  dsimp only
  rw [card_product, card_univ, Fintype.card_fin]
  apply Nat.add_le_add_right
  refine (sum_le_card_nsmul _ _ _ (fun i _ => table_cost _ _ _)).trans_eq ?_
  rw [card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]

/-- All box queries have a common orientation. A point `a` qualifies at `z`
precisely when every signed coordinate is strictly below the corresponding bound. -/
noncomputable def boxes (M : Finset (Point d)) (D : Finset β) (rev : Bool)
    (b : β → Fin d → ℤ) : (β → Option (Point d)) × ℕ :=
  let i : Fin d := ⟨0, by omega⟩
  let t := table (plane hd i (signed rev) b (fun _ => none)) M D
  (fun z => (t.1 z).filter fun a => decide (signed rev a i < b z i), t.2 + #D)

theorem boxes_cost (M : Finset (Point d)) (D : Finset β) (rev : Bool) (b : β → Fin d → ℤ) :
    (boxes hd M D rev b).2 ≤ (2 * (#M + #D)) * fee (#M + #D) + #D :=
  Nat.add_le_add_right (table_cost _ _ _) _

theorem boxes_spec (M : Finset (Point d)) (D : Finset β) (rev : Bool)
    (b : β → Fin d → ℤ) {z : β} (hz : z ∈ D) :
    (∀ a, (boxes hd M D rev b).1 z = some a → a ∈ M ∧ ∀ j, signed rev a j < b z j) ∧
    (∀ a ∈ M, (∀ j, signed rev a j < b z j) → ((boxes hd M D rev b).1 z).isSome) := by
  let i : Fin d := ⟨0, by omega⟩
  unfold boxes
  dsimp only
  rw [plane_answer hd _ _ _ _ _ _ hz]
  constructor
  · intro a ha
    obtain ⟨he, hi⟩ := Option.filter_eq_some_iff.mp ha
    obtain ⟨hm, -, h⟩ := mem_filter.mp (best_spec he).1
    refine ⟨hm, fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      exact of_decide_eq_true hi
    exact h j hj
  · intro a ha hl
    let T := M.filter (fun x => some x ≠ none ∧
      ∀ j, j ≠ i → signed rev x j < b z j)
    have hat : a ∈ T := mem_filter.mpr ⟨ha, by simp, fun j _ => hl j⟩
    obtain ⟨y, hy⟩ := best_exists (w := fun x => signed rev x i) hat
    have hly := (best_spec hy).2 a hat
    exact Option.isSome_iff_exists.mpr ⟨y,
      Option.filter_eq_some_iff.mpr ⟨hy, decide_eq_true (lt_of_le_of_lt hly (hl i))⟩⟩

end TopComb.InitialScaffold.Grid
