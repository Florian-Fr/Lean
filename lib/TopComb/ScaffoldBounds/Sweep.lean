module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Ring.Int

/-!
# Offline planar prefix minima

An update inserts one record, keyed by its second coordinate. A prefix query takes
a minimum score, optionally excluding one record. In the balanced tree cost model
both operations have a logarithmic charge. Two distinct records of least score at
each subtree suffice to support the exclusion. The choice in a tie can be fixed by
record order. Finite sets specify the contents of the two indices.

Processing queries in order of the first coordinate moves a prefix from the first
index to the second. The sweep charges for each transferred point and each query,
plus building the indices and ordering the queries.
-/

@[expose] public section

open Finset

namespace TopComb.InitialScaffold.Sweep

variable {α β : Type*} [DecidableEq α]

/-- Minimum score with an arbitrary choice among tied records. -/
noncomputable def best (s : Finset α) (w : α → ℤ) : Option α :=
  if h : s.Nonempty then some (s.exists_min_image w h).choose else none

omit [DecidableEq α] in
theorem best_spec {s : Finset α} {w : α → ℤ} {x : α} (hx : best s w = some x) :
    x ∈ s ∧ ∀ y ∈ s, w x ≤ w y := by
  unfold best at hx
  split at hx
  next h =>
    obtain rfl := Option.some.inj hx
    exact (s.exists_min_image w h).choose_spec
  next => contradiction

omit [DecidableEq α] in
theorem best_exists {s : Finset α} {w : α → ℤ} {x : α} (hx : x ∈ s) :
    ∃ y, best s w = some y := by
  rw [best, dite_eq_left (show s.Nonempty from ⟨_, hx⟩)]
  exact ⟨_, rfl⟩

/-- Queries have two strict upper bounds and one optional excluded record. -/
structure Index (α β : Type*) where
  /-- Sweep coordinate of a record. -/
  first : α → ℤ
  /-- Search coordinate of a record. -/
  second : α → ℤ
  /-- Quantity minimized in a query. -/
  score : α → ℤ
  /-- Limit on the sweep coordinate. -/
  bound₁ : β → ℤ
  /-- Limit on the search coordinate. -/
  bound₂ : β → ℤ
  /-- Optional record excluded from the query. -/
  omitOne : β → Option α

variable (I : Index α β)

/-- Search in the second index. -/
noncomputable def prefixBest (T : Finset α) (b : β) :=
  best (T.filter fun a => I.second a < I.bound₂ b ∧ some a ≠ I.omitOne b) I.score

/-- Single-query semantics for the batched procedure. -/
noncomputable def answer (M : Finset α) (b : β) :=
  prefixBest I (M.filter fun a => I.first a < I.bound₁ b) b

/-- Move a prefix of the remaining records into the index, read the answer, then
repeat. Record one operation for each insertion and each prefix query. -/
noncomputable def run (T R : Finset α) : List β → List (β × Option α) × ℕ
  | [] => ([], 0)
  | b :: L =>
    let F := R.filter fun a => I.first a < I.bound₁ b
    let t := run (T ∪ F) (R \ F) L
    ((b, prefixBest I (T ∪ F) b) :: t.1, 1 + #F + t.2)

theorem run_spec (M T R : Finset α) (L : List β)
    (hs : L.Pairwise fun a b => I.bound₁ a ≤ I.bound₁ b)
    (hu : T ∪ R = M) (ht : ∀ b ∈ L, ∀ a ∈ T, I.first a < I.bound₁ b) :
    (run I T R L).1 = L.map (fun b => (b, answer I M b)) ∧
      (run I T R L).2 ≤ L.length + #R := by
  induction L generalizing T R with
  | nil => simp [run]
  | cons b L ih =>
    let F := R.filter fun a => I.first a < I.bound₁ b
    have hf : F ⊆ R := filter_subset _ _
    have he : T ∪ F = M.filter fun a => I.first a < I.bound₁ b := by
      rw [← hu]
      ext x
      have := ht b List.mem_cons_self x
      simp only [F, mem_union, mem_filter]
      grind
    have hs' := List.pairwise_cons.mp hs
    have hu' : (T ∪ F) ∪ R \ F = M := by
      rw [← hu]
      ext x
      have : x ∈ F → x ∈ R := fun hx => hf hx
      simp only [mem_union, mem_sdiff]
      grind
    have ht' : ∀ c ∈ L, ∀ a ∈ T ∪ F, I.first a < I.bound₁ c := by
      intro c hc a ha
      have hl := (mem_filter.mp (he ▸ ha)).2
      exact hl.trans_le (hs'.1 c hc)
    obtain ⟨h₁, h₂⟩ := ih _ _ hs'.2 hu' ht'
    rw [run, List.map_cons]
    change ((b, prefixBest I (T ∪ F) b) :: (run I (T ∪ F) (R \ F) L).1 = _) ∧
      1 + #F + (run I (T ∪ F) (R \ F) L).2 ≤ _
    rw [h₁, List.length_cons]
    constructor
    · rw [he]
      rfl
    · have := card_sdiff_add_card_eq_card hf
      omega

/-- A charge for one balanced tree operation with at most `n` records. -/
def fee (n : ℕ) := 1 + Nat.clog 2 n

/-- Sort the queries and sweep. Indexing the input and sorting the queries use
one logarithmic charge per record. -/
noncomputable def batch (M : Finset α) (D : Finset β) : List (β × Option α) × ℕ :=
  let L := D.toList.mergeSort fun a b => decide (I.bound₁ a ≤ I.bound₁ b)
  let t := run I ∅ M L
  (t.1, (#M + #D + t.2) * fee (#M + #D))

/-- The sweep returns exactly the prefix minima requested, using at most twice
the number of records in logarithmic charges. -/
theorem batch_spec (M : Finset α) (D : Finset β) :
    (∀ b y, (b, y) ∈ (batch I M D).1 ↔ b ∈ D ∧ y = answer I M b) ∧
      (batch I M D).2 ≤ (2 * (#M + #D)) * fee (#M + #D) := by
  let r (a b : β) := decide (I.bound₁ a ≤ I.bound₁ b)
  let L := D.toList.mergeSort r
  have hs : L.Pairwise (fun a b => I.bound₁ a ≤ I.bound₁ b) := by
    apply List.Pairwise.imp (R := fun a b => r a b = true) (fun h => of_decide_eq_true h)
    apply List.pairwise_mergeSort
    · simp only [r, decide_eq_true_eq]
      exact fun _ _ _ => le_trans
    · simp only [r, Bool.or_eq_true, decide_eq_true_eq]
      exact fun _ _ => le_total _ _
  obtain ⟨h₁, h₂⟩ := run_spec I M ∅ M L hs (empty_union _) (by simp)
  constructor
  · intro b y
    change (b, y) ∈ (run I ∅ M L).1 ↔ _
    rw [h₁]
    simp [L, eq_comm]
  · change (#M + #D + (run I ∅ M L).2) * _ ≤ _
    have hl : L.length = #D := by simp [L]
    exact Nat.mul_le_mul_right _ (by omega)

/-- The query answers indexed by the input records. The proof of `batch_spec`
ensures that the association list is single-valued. -/
noncomputable def table (M : Finset α) (D : Finset β) : (β → Option α) × ℕ := by
  classical
  let t := batch I M D
  exact (fun b => if h : ∃ y, (b, y) ∈ t.1 then h.choose else none, t.2)

theorem table_eq (M : Finset α) (D : Finset β) {b : β} (hb : b ∈ D) :
    (table I M D).1 b = answer I M b := by
  classical
  have hs := (batch_spec I M D).1 b
  have he : ∃ y, (b, y) ∈ (batch I M D).1 := ⟨_, (hs _).mpr ⟨hb, rfl⟩⟩
  unfold table
  dsimp only
  rw [dite_eq_left he]
  exact ((hs _).mp he.choose_spec).2

theorem table_cost (M : Finset α) (D : Finset β) :
    (table I M D).2 ≤ (2 * (#M + #D)) * fee (#M + #D) :=
  (batch_spec I M D).2

end TopComb.InitialScaffold.Sweep
