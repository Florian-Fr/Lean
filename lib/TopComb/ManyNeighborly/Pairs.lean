module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset

/-!
# Matchings of a path and separated subsets

A separated set contained in a union of disjoint adjacent pairs meets each
pair at most once. At equality the sums of its elements are bounded between
the sums of the left and right endpoints. The two extremizers are unique.
-/

@[expose] public section

open Finset

namespace TopComb.ManyNeighborly

variable {X Y T : Finset ℕ} {n k : ℕ}

/-- A set with no consecutive elements. -/
def Spaced (X : Finset ℕ) : Prop := ∀ i ∈ X, i + 1 ∉ X

/-- Translate one step to the right. -/
def up (X : Finset ℕ) : Finset ℕ := X.image Nat.succ

/-- The vertices covered by the dominoes starting in `X`. -/
def tile (X : Finset ℕ) := X ∪ up X

/-- Rank used to order the switches. -/
def weight (X : Finset ℕ) := ∑ x ∈ X, x

@[simp] theorem mem_up {x : ℕ} : x + 1 ∈ up X ↔ x ∈ X := by simp [up]

@[simp] theorem zero_notMem_up : 0 ∉ up X := by simp [up]

@[simp] theorem card_up : (up X).card = X.card := card_image_of_injective _ Nat.succ_injective

@[simp] theorem weight_up : weight (up X) = weight X + X.card := by
  rw [up, weight, sum_image Nat.succ_injective.injOn]
  simp [weight, Nat.succ_eq_add_one, sum_add_distrib]

theorem Spaced.shift (h : Spaced X) : Spaced (ManyNeighborly.up X) := by
  intro i hi
  cases i with
  | zero => exact (zero_notMem_up hi).elim
  | succ i => exact fun h' => h _ (mem_up.mp hi) (mem_up.mp h')

theorem Spaced.disj (h : Spaced X) : Disjoint X (up X) := by
  refine disjoint_left.mpr fun i hi hu => ?_
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
  exact h j hj hi

theorem Spaced.card_tile (h : Spaced X) : (tile X).card = 2 * X.card := by
  rw [tile, card_union_of_disjoint h.disj, card_up, Nat.two_mul]

theorem Spaced.weight_tile (h : Spaced X) : weight (tile X) = 2 * weight X + X.card := by
  unfold tile
  rw [weight, sum_union h.disj]
  change weight X + weight (up X) = _
  rw [weight_up, Nat.two_mul, add_assoc]

private def start (X : Finset ℕ) (v : ℕ) := if v ∈ X then v else v - 1

private theorem start_spec {v : ℕ} (hv : v ∈ tile X) :
    start X v ∈ X ∧ (v = start X v ∨ v = start X v + 1) := by
  by_cases h : v ∈ X
  · simp [start, h]
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ((mem_union.mp hv).resolve_left h)
  simpa [start, h] using hi

private theorem start_inj (h : Spaced Y) (hs : Y ⊆ tile X) :
    Set.InjOn (start X) ↑Y := by
  intro i hi j hj he
  have hi' := (start_spec (hs hi)).2
  have hj' := (start_spec (hs hj)).2
  rcases (show i = j ∨ i + 1 = j ∨ j + 1 = i by omega) with e|e|e
  · exact e
  · exact (h i hi (e.symm ▸ (show j ∈ Y from hj))).elim
  · exact (h j hj (e.symm ▸ (show i ∈ Y from hi))).elim

theorem Spaced.card_le (h : Spaced Y) (hs : Y ⊆ tile X) : Y.card ≤ X.card := by
  rw [← card_image_of_injOn (start_inj h hs)]
  exact card_le_card (image_subset_iff.mpr fun _ hv => (start_spec (hs hv)).1)

/-- Bounds and extremizers for separated transversals. -/
theorem Spaced.bounds (h : Spaced Y) (hs : Y ⊆ tile X) (hc : X.card = Y.card) :
    (X = Y ∨ weight X < weight Y) ∧ (up X = Y ∨ weight Y < weight (up X)) := by
  have hi := start_inj h hs
  have eq : Y.image (start X) = X :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun _ hv => (start_spec (hs hv)).1)
      (by rw [card_image_of_injOn hi, hc])
  have hw : weight X = ∑ y ∈ Y, start X y := by
    simpa only [weight, eq, id] using (sum_image (f := id) hi)
  constructor
  · rw [hw, weight]
    by_cases he : ∀ i ∈ Y, start X i = i
    · left
      exact eq.symm.trans ((image_congr he).trans image_id)
    right
    push Not at he
    obtain ⟨i,hi,hne⟩ := he
    exact sum_lt_sum (fun j hj => by have := (start_spec (hs hj)).2; omega)
      ⟨i,hi, by have := (start_spec (hs hi)).2; omega⟩
  · have hw' : weight (up X) = ∑ y ∈ Y, (start X y + 1) := by
      simp [sum_add_distrib, hw, hc]
    rw [hw', weight]
    by_cases he : ∀ i ∈ Y, Nat.succ (start X i) = i
    · left
      calc
        up X = (Y.image (start X)).image Nat.succ := by rw [eq,up]
        _ = Y.image (fun i => Nat.succ (start X i)) := image_image
        _ = Y := (image_congr he).trans image_id
    right
    push Not at he
    obtain ⟨i,hi,hne⟩ := he
    exact sum_lt_sum (fun j hj => by have := (start_spec (hs hj)).2; omega)
      ⟨i,hi, by have := (start_spec (hs hi)).2; omega⟩

end TopComb.ManyNeighborly
