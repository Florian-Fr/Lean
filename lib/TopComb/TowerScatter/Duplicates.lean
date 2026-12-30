module

public import TopComb.TowerScatter.Dictionary

/-!
# Detecting collapsed images by scanning the mapped vertex list

Step 3(b.i) of Collapse in arXiv:2505.08755. The inner scan compares
the current label to the previously read image labels. Counting only
examined comparisons gives an upper bound in the simplex cardinality,
including for a collapsed simplex.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open scoped Classical

universe u

namespace TopComb.TowerScatter

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X Y Z : Diagram P k}

universe v

namespace Events

variable {α : Type v}

/-- Test absence in a list and return the number of comparisons. -/
def fresh (a : α) : List α → Bool × ℕ
  | [] => (true,0)
  | b :: L =>
    if a = b then (false,1)
    else
      let r := fresh a L
      (r.1,r.2 + 1)

theorem fresh_iff (a : α) (L : List α) : (fresh a L).1 = true ↔ a ∉ L := by
  induction L with
  | nil => simp [fresh]
  | cons b L ih =>
    by_cases h : a = b
    · simp [fresh,h]
    simp [fresh,h,ih]

theorem fresh_bound (a : α) (L : List α) : (fresh a L).2 ≤ L.length := by
  induction L with
  | nil => simp [fresh]
  | cons b L ih =>
    rw [fresh,List.length_cons]
    split
    · exact Nat.succ_pos _
    · exact Nat.succ_le_succ ih

/-- Output, survival flag and work of one simplex check. -/
structure Result (α : Type v) where
  /-- Image labels, allowing repetition. -/
  labels : List α
  /-- True if the image has the same dimension. -/
  live : Bool
  /-- Label lookups and comparisons, output list writes and flag updates. -/
  steps : ℕ

/-- Replace each vertex by its image and test for repetitions. -/
def replace (f : α → α) : List α → Result α
  | [] => ⟨[],true,0⟩
  | a :: L =>
    let r := replace f L
    let b := f a
    let h := fresh b r.labels
    ⟨b :: r.labels,h.1 && r.live,r.steps + h.2 + 3⟩

theorem replace_labels (f : α → α) (L : List α) :
    (replace f L).labels = L.map f := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [replace,ih]

theorem replace_live (f : α → α) (L : List α) :
    (replace f L).live = true ↔ (replace f L).labels.Nodup := by
  induction L with
  | nil => simp [replace]
  | cons a L ih => simp [replace,fresh_iff,ih]

theorem replace_steps (f : α → α) (L : List α) :
    (replace f L).steps ≤ L.length^2 + 3*L.length := by
  induction L with
  | nil => simp [replace]
  | cons a L ih =>
    have h := fresh_bound (f a) (replace f L).labels
    rw [replace_labels,List.length_map] at h
    change (replace f L).steps + (fresh (f a) (replace f L).labels).2 + 3 ≤ _
    rw [List.length_cons,replace_labels]
    nlinarith only [ih,h,Nat.zero_le L.length]

theorem replace_set (f : α → α) (σ : Finset α) :
    (replace f σ.toList).labels.toFinset = σ.image f := by
  ext a
  simp [replace_labels]

theorem replace_collapsed (f : α → α) (σ : Finset α) :
    (replace f σ.toList).live = false ↔ (σ.image f).card < σ.card := by
  have h := replace_live f σ.toList
  have hc (L : List α) : L.toFinset.card = L.length ↔ L.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup (m := (⟦L⟧ : Multiset α))
  rw [← hc,replace_set] at h
  have hl : (replace f σ.toList).labels.length = σ.card := by
    rw [replace_labels,List.length_map,Finset.length_toList]
  rw [hl] at h
  rw [← Bool.not_eq_true,h]
  exact ⟨lt_of_le_of_ne Finset.card_image_le,ne_of_lt⟩

end Events

end TopComb.TowerScatter
