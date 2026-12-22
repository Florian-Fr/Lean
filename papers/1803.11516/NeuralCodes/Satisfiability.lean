module

public import NeuralCodes.Completeness
public import NeuralCodes.FastCode
public import NeuralCodes.OrderRun
public import NeuralCodes.Sound

/-!
# From three-literal satisfiability to collapsibility and local greatness

The incidence table of the constructed complex has one row for each nonempty face.
Its width and its number of rows admit separate size bounds. The reduction also gives
a code on one additional neuron, with at most five neurons in any codeword.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace NeuralCodes.SAT

variable {m n : ℕ} (φ : Formula m n)

/-- The variable complexes and the disks together collapse exactly for satisfiable formulas. -/
theorem network_iff : Collapsible (network φ) ↔ Satisfiable φ :=
  ⟨network_sound, network_complete⟩

/-- Reduction to the collapse predicate of Lemma 5.17 on complexes of dimension at most three. -/
theorem numbered_iff : PaperCollapsible (numbered φ) ↔ Satisfiable φ :=
  (numbered_collapsible φ).trans (network_iff φ)

attribute [local instance] numbered_decide

/-- Reduction to local greatness in Theorem 5.18. -/
theorem formulaCode_iff : (formulaCode φ).LocallyGreat ↔ Satisfiable φ := by
  rw [formulaCode_eq, numbered_great, network_iff]

/-- The size of a word of the cone code is at most five. -/
theorem formulaCode_sparse : (formulaCode φ).IsSparse 5 := by
  rw [formulaCode_eq]
  exact numbered_sparse φ

/-- For a nonempty set of variables the sparsity bound is attained. -/
theorem formulaCode_five (hm : 0 < m) : ∃ ρ ∈ formulaCode φ, ρ.card = 5 := by
  rw [formulaCode_eq]
  exact numbered_word_five φ hm

/-- Reconstruct the complex from the computed rows. -/
theorem complex_numberedFaces : Code.complex (numberedFaces φ) = numbered φ := by
  refine SetLike.ext fun σ => ?_
  rw [Code.mem_complex]
  constructor
  · rintro ⟨hn, τ, ht, hs⟩
    exact ((numbered φ).isRelLowerSet_faces ((mem_numberedFaces φ).mp ht)).2 hs hn
  · intro h
    exact ⟨((numbered φ).isRelLowerSet_faces h).1, σ, (mem_numberedFaces φ).mpr h, Subset.rfl⟩

open OrderCert

/-- Lexicographic order on the incidence vectors of the words. -/
def sortedRows {k : ℕ} (C : Code k) : List (Finset (Fin k)) :=
  let r := fun a b : Finset (Fin k) => vec a ≤ vec b
  letI : DecidableRel r := fun a b => inferInstanceAs (Decidable (vec a ≤ vec b))
  letI : IsTrans _ r := ⟨fun _ _ _ => le_trans⟩
  letI : Std.Antisymm r := ⟨fun a b h h' => (vec_eq a b).mp (le_antisymm h h')⟩
  letI : Std.Total r := ⟨fun a b => le_total (vec a) (vec b)⟩
  C.sort r

private theorem rows_eq {k : ℕ} (C : Code k) : (sortedRows C).toFinset = C := by
  ext σ
  simp [sortedRows]

/-- Output the incidence vectors in lexicographic order. -/
def formulaTape : Tape :=
  (sortedRows (numberedFaces φ)).flatMap incidenceRow

/-- The output is a valid face table even when there are no variables or clauses. -/
theorem formulaTape_encodes : Encodes (numberedFaces φ) (formulaTape φ) := by
  refine ⟨_, ?_, rows_eq _, rfl⟩
  intro h
  have he := rows_eq (numberedFaces φ)
  rw [h, List.toFinset_nil] at he
  apply numbered_ne_bot φ
  refine le_bot_iff.mp fun σ hs => ?_
  have ht := (mem_numberedFaces φ).mpr hs
  rw [← he] at ht
  exact (notMem_empty _ ht).elim

private theorem length_rows {k : ℕ} (L : List (Finset (Fin k))) :
    (L.flatMap incidenceRow).length = L.length * (k + 1) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp [incidenceRow, Nat.add_mul, Nat.add_comm]

theorem formulaTape_length :
    (formulaTape φ).length = (numberedFaces φ).card * ((vertices φ).card + 1) := by
  rw [formulaTape, length_rows]
  simp [sortedRows]

/-- A quadratic bound in the numbers of variables and clauses. -/
theorem formulaTape_bound :
    (formulaTape φ).length ≤ faceBound m n * (vertexBound m n + 1) := by
  rw [formulaTape_length]
  exact Nat.mul_le_mul (numberedFaces_bound φ) (Nat.add_le_add_right (vertices_bound φ) _)

/-- A yes or no instance of the incidence-table problem in Lemma 5.17. -/
theorem formulaTape_correct : collapseProblem (formulaTape φ) (Satisfiable φ) := by
  refine ⟨_, _, formulaTape_encodes φ, ?_, ?_⟩
  · unfold faceTable
    ext σ
    rw [mem_faceSet, complex_numberedFaces, mem_numberedFaces]
  change PaperCollapsible (Code.complex (numberedFaces φ)) ↔ Satisfiable φ
  rw [complex_numberedFaces, numbered_iff]

theorem formulaTape_iff : collapsibleTapes (formulaTape φ) ↔ Satisfiable φ := by
  constructor
  · exact fun h => (tableAnswer_unique h (formulaTape_correct φ)).mp trivial
  intro h
  rw [collapsibleTapes, ← propext (iff_true_intro h)]
  exact formulaTape_correct φ

/-- The free-pair verifier accepts a certificate for this table exactly when the formula
is satisfiable. Its length is bounded by the length of the constructed table. -/
theorem satisfiable_iff_certificate :
    Satisfiable φ ↔ ∃ c : ProofTape, c.length ≤ (formulaTape φ).length ∧
      verify (pack (formulaTape φ) c) = true :=
  (formulaTape_iff φ).symm.trans (collapsibleTapes_iff _)

/-- The cone machine converts the face tape to the local greatness instance. -/
theorem formulaTape_cone :
    greatnessProblem (coneTape (formulaTape φ)) (Satisfiable φ) :=
  collapseProblem_cone (formulaTape_correct φ)

end NeuralCodes.SAT
