module

public import NeuralCodes.Network

/-!
# Three-literal formulas as lists of natural numbers

The header specifies the number of variables. Each following triple describes one clause.
The entry for a literal is twice its variable index plus the Boolean value making it true.
The parser rejects incomplete triples and out-of-range indices.
-/

@[expose] public section

namespace NeuralCodes.SAT

/-- A formula together with its numbers of variables and clauses. -/
structure Instance where
  vars : ℕ
  clauses : ℕ
  formula : Formula vars clauses

variable {m n : ℕ}

/-- Entry of a single literal. -/
def literalIndex (x : Fin m × Bool) : ℕ := 2 * x.1.val + x.2.toNat

/-- Recover a literal from its bounded index. -/
def readLiteral (a : ℕ) (ha : a < 2 * m) : Fin m × Bool :=
  (⟨a / 2, by omega⟩, decide (a % 2 = 1))

private theorem literal_lt (x : Fin m × Bool) : literalIndex x < 2 * m := by
  obtain ⟨i, b⟩ := x
  cases b <;> simp [literalIndex]; omega

private theorem index_read (a : ℕ) (h : a < 2 * m) : literalIndex (readLiteral a h) = a := by
  by_cases he : a % 2 = 1 <;> simp [readLiteral, literalIndex, he] <;> omega

private theorem read_index (x : Fin m × Bool) (h : literalIndex x < 2 * m) :
    readLiteral (literalIndex x) h = x := by
  obtain ⟨i, b⟩ := x
  cases b <;> simp [readLiteral, literalIndex, Fin.ext_iff]; omega

/-- The three signed variable indices of each clause in order. -/
def triples (cs : List (Fin 3 → Fin m × Bool)) : List ℕ :=
  cs.flatMap fun c => [literalIndex (c 0), literalIndex (c 1), literalIndex (c 2)]

/-- The variable count followed by triples of literal indices. -/
def Instance.entries (p : Instance) : List ℕ :=
  p.vars :: triples (List.ofFn p.formula)

/-- Interpret three consecutive literal indices as a clause. -/
def readClause (a b c : ℕ) (h : a < 2 * m ∧ b < 2 * m ∧ c < 2 * m) :
    Fin 3 → Fin m × Bool :=
  fun i => if i = 0 then readLiteral a h.1 else
    if i = 1 then readLiteral b h.2.1 else readLiteral c h.2.2

/-- Parse a sequence of triples of literal indices. -/
def readTriples (m : ℕ) : List ℕ → Option (List (Fin 3 → Fin m × Bool))
  | [] => some []
  | a :: b :: c :: t =>
    if h : a < 2 * m ∧ b < 2 * m ∧ c < 2 * m then
      (readTriples m t).map (readClause a b c h :: ·)
    else none
  | _ => none

/-- Make the number of clauses explicit. -/
def fromClauses (cs : List (Fin 3 → Fin m × Bool)) : Instance :=
  ⟨m, cs.length, cs.get⟩

/-- Parse the variable count and all triples. -/
def readEntries : List ℕ → Option Instance
  | [] => none
  | m :: t => (readTriples m t).map fromClauses

private theorem read_triples (cs : List (Fin 3 → Fin m × Bool)) :
    readTriples m (triples cs) = some cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have h := And.intro (literal_lt (c 0)) (And.intro (literal_lt (c 1)) (literal_lt (c 2)))
    change readTriples m
      (literalIndex (c 0) :: literalIndex (c 1) :: literalIndex (c 2) :: triples cs) = _
    rw [readTriples, dite_eq_left h, ih, Option.map_some]
    congr 2
    funext i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      simp [readClause, read_index]

private theorem triples_read :
    ∀ {l : List ℕ} {cs : List (Fin 3 → Fin m × Bool)}, readTriples m l = some cs →
      triples cs = l
  | [], _, h => by
    simp [readTriples] at h
    rw [h]
    rfl
  | [_], _, h => by simp [readTriples] at h
  | [_, _], _, h => by simp [readTriples] at h
  | a :: b :: c :: t, _, h => by
    rw [readTriples] at h
    split at h
    · obtain ⟨cs, hc, rfl⟩ := Option.map_eq_some_iff.mp h
      have he : triples cs = t := triples_read hc
      simp [triples] at he
      simp [triples, readClause, index_read, he]
    contradiction

private theorem fromClauses_eq (φ : Formula m n) (cs : List (Fin 3 → Fin m × Bool))
    (hl : cs.length = n) (hc : ∀ i, cs.get i = φ (Fin.cast hl i)) :
    fromClauses cs = ⟨m, n, φ⟩ := by
  subst n
  exact congrArg (Instance.mk m cs.length) (funext hc)

/-- Parsing the list of a formula recovers the same formula. -/
theorem read_entries (p : Instance) : readEntries p.entries = some p := by
  obtain ⟨m, n, φ⟩ := p
  simp only [Instance.entries, readEntries, read_triples, Option.map_some]
  exact congrArg some (fromClauses_eq φ _ List.length_ofFn (List.get_ofFn φ))

/-- Every successful parse is an exact encoding. -/
theorem entries_read {l : List ℕ} {p : Instance} (h : readEntries l = some p) :
    p.entries = l := by
  cases l with
  | nil => contradiction
  | cons m l =>
    obtain ⟨cs, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Instance.entries, fromClauses, List.ofFn_get, triples_read hc]

private theorem triples_length (cs : List (Fin 3 → Fin m × Bool)) :
    (triples cs).length = 3 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp [triples] at *
    omega

private theorem triples_sum_bound (cs : List (Fin 3 → Fin m × Bool)) :
    (triples cs).sum ≤ 3 * cs.length * (2 * m) := by
  induction cs with
  | nil => simp [triples]
  | cons c cs ih =>
    have h0 := literal_lt (c 0)
    have h1 := literal_lt (c 1)
    have h2 := literal_lt (c 2)
    simp [triples, Nat.mul_succ, Nat.add_mul] at *
    omega

theorem entries_length (p : Instance) : p.entries.length = 1 + 3 * p.clauses := by
  simp [Instance.entries, triples_length, Nat.add_comm]

theorem entries_sum_lower (p : Instance) : p.vars ≤ p.entries.sum := by
  simp [Instance.entries]

theorem entries_sum_upper (p : Instance) :
    p.entries.sum ≤ p.vars + 3 * p.clauses * (2 * p.vars) := by
  simpa [Instance.entries] using triples_sum_bound (List.ofFn p.formula)

end NeuralCodes.SAT
