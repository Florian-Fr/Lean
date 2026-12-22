module

public import NeuralCodes.Grid
public import NeuralCodes.ListModel

/-!
# List encoding of a finite grid witness

A table gives a vertex label for each grid point and time. The checker quantifies
over the finite box of tuples and tests neighborhoods only at nodes of the complex.
-/

@[expose] public section

namespace NeuralCodes.Grid

abbrev Table := List ((List ℕ × ℕ) × ℕ)

/-- The first matching entry supplies the label, with zero as the default. -/
def label (table : Table) (q : List ℕ) (t : ℕ) : ℕ := (table.lookup (q, t)).getD 0

def support (q : List ℕ) : List ℕ :=
  (List.range q.length).filter (fun i => 0 < q.getD i 0)

def IsNode (L : Rows) (m : ℕ) (q : List ℕ) : Prop :=
  m ∈ q ∧ ∃ σ ∈ L, (support q).toFinset ⊆ σ.toFinset

def Near (q r : List ℕ) : Prop :=
  ∀ i < q.length, close (q.getD i 0) (r.getD i 0)

/-- All tuples of length `n` with entries between zero and `m`. -/
def tuples : ℕ → ℕ → Rows
  | 0, _ => [[]]
  | n + 1, m => (tuples n m).flatMap fun q => (List.range (m + 1)).map (fun i => i :: q)

theorem mem_tuples {n m : ℕ} {q : List ℕ} :
    q ∈ tuples n m ↔ q.length = n ∧ ∀ i ∈ q, i ≤ m := by
  induction n generalizing q with
  | zero => cases q <;> simp [tuples]
  | succ n ih =>
    cases q with
    | nil => simp [tuples]
    | cons i q =>
      simp only [tuples, List.mem_flatMap, List.mem_map, List.mem_range,
        List.cons.injEq, List.length_cons, Nat.succ.injEq, List.forall_mem_cons, ih]
      constructor
      · rintro ⟨s, ⟨hs, ht⟩, j, hj, rfl, rfl⟩
        exact ⟨hs, Nat.le_of_lt_succ hj, ht⟩
      · rintro ⟨hq, hi, ht⟩
        exact ⟨q, ⟨hq, ht⟩, i, Nat.lt_succ_of_le hi, rfl, rfl⟩

/-- The normalized grid condition on a list of generators and a table of labels. -/
def Check (L : Rows) (n m v : ℕ) (table : Table) : Prop :=
  0 < m ∧ v < n ∧ (∃ σ ∈ L, v ∈ σ) ∧
    ∀ q ∈ tuples n m, IsNode L m q →
      label table q 0 ∈ support q ∧ label table q m = v ∧
      ∀ t ≤ m, label table q t < n ∧ ∃ σ ∈ L,
        ∀ r ∈ tuples n m, IsNode L m r → ∀ u ≤ m,
          Near q r → close t u → label table r u ∈ σ

end NeuralCodes.Grid
