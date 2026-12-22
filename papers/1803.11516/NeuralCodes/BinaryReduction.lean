module

public import NeuralCodes.Satisfiability
public import NeuralCodes.Triples
public import NeuralCodes.UnaryBlocks

/-!
# Three-literal satisfiability on binary inputs

Each natural number is a block of ones with a terminating zero. The first block gives the
variable count. The other blocks give the literals in clause order, three per clause.
An invalid string represents a no instance. Both transformations output a valid table for
every string. Their bounds count output symbols.
-/

@[expose] public section

namespace NeuralCodes.SAT

/-- Binary encoding of a three-literal formula. -/
def encode (p : Instance) : List Bool := blocks p.entries

/-- Decode a binary string, rejecting incomplete blocks, incomplete clauses and
out-of-range variable indices. -/
def decode (w : List Bool) : Option Instance := (unblocks w).bind readEntries

@[simp]
theorem decode_encode (p : Instance) : decode (encode p) = some p := by
  simp [decode, encode, unblocks_blocks, read_entries]

/-- The decoder accepts precisely the image of the encoding. -/
theorem decode_iff {w : List Bool} {p : Instance} : decode w = some p ↔ encode p = w := by
  constructor
  · unfold decode
    cases h : unblocks w with
    | none => simp
    | some l =>
      intro hp
      have he : readEntries l = some p := hp
      rw [encode, entries_read he, blocks_unblocks h]
  rintro rfl
  exact decode_encode _

/-- Both parameters are controlled by the word length. -/
theorem encode_lower (p : Instance) :
    p.vars + 1 + 3 * p.clauses ≤ (encode p).length := by
  rw [encode, blocks_length, entries_length]
  have := entries_sum_lower p
  omega

theorem encode_upper (p : Instance) :
    (encode p).length ≤ p.vars + 1 + 3 * p.clauses * (2 * p.vars + 1) := by
  rw [encode, blocks_length, entries_length, Nat.mul_add, Nat.mul_one]
  have := entries_sum_upper p
  omega

/-- The binary language used for the reduction. -/
def threeSAT (w : List Bool) : Prop :=
  ∃ p : Instance, encode p = w ∧ Satisfiable p.formula

@[simp]
theorem threeSAT_encode (p : Instance) : threeSAT (encode p) ↔ Satisfiable p.formula := by
  simp [threeSAT, ← decode_iff]

/-- Two opposing unit clauses written with repeated literals. -/
def contradictionInstance : Instance :=
  ⟨1, 2, fun j _ => (0, j == 0)⟩

theorem contradiction_unsat : ¬Satisfiable contradictionInstance.formula := by
  change ¬Satisfiable (m := 1) (n := 2) (fun j _ => (0, j == 0))
  rintro ⟨x, hx⟩
  obtain ⟨_, hp⟩ := hx 0
  obtain ⟨_, hn⟩ := hx 1
  exact Bool.noConfusion ((show x 0 = true from hp).symm.trans hn)

/-- Supply a fixed no instance on malformed strings. -/
def total (w : List Bool) := (decode w).getD contradictionInstance

theorem total_iff (w : List Bool) : Satisfiable (total w).formula ↔ threeSAT w := by
  cases h : decode w with
  | none =>
    have he : total w = contradictionInstance := by simp [total, h]
    rw [he]
    simp [contradiction_unsat, threeSAT, ← decode_iff, h]
  | some p =>
    have he : total w = p := by simp [total, h]
    rw [he, ← decode_iff.mp h, threeSAT_encode]

/-- The reduction to the language of all collapsible face tables. -/
def toCollapse (w : List Bool) : Tape := formulaTape (total w).formula

/-- The reduction to local greatness. -/
def toGreat (w : List Bool) : Tape := coneTape (toCollapse w)

theorem toCollapse_correct (w : List Bool) : collapseProblem (toCollapse w) (threeSAT w) := by
  rw [← total_iff]
  exact formulaTape_correct _

theorem toCollapse_iff (w : List Bool) : collapsibleTapes (toCollapse w) ↔ threeSAT w :=
  (formulaTape_iff _).trans (total_iff w)

theorem toGreat_correct (w : List Bool) : greatnessProblem (toGreat w) (threeSAT w) :=
  collapseProblem_cone (toCollapse_correct w)


/-- The output is a face table of dimension at most three for every input. -/
theorem toCollapse_dim (w : List Bool) :
    tableAnswer (fun _ C => PaperCollapsible C.complex)
      (fun n C => faceTable n C ∧ C.IsSparse 4) (toCollapse w) (threeSAT w) := by
  let φ := (total w).formula
  refine ⟨_, _, formulaTape_encodes φ, ⟨?_, ?_⟩, ?_⟩
  · unfold faceTable
    ext σ
    rw [mem_faceSet, complex_numberedFaces, mem_numberedFaces]
  · exact fun _ h => numbered_dim φ ((mem_numberedFaces φ).mp h)
  change PaperCollapsible (Code.complex (numberedFaces φ)) ↔ threeSAT w
  rw [complex_numberedFaces, numbered_iff]
  exact total_iff w

/-- The cone machine returns a five-sparse code for every input. -/
theorem toGreat_sparse (w : List Bool) :
    tableAnswer (fun _ C => C.LocallyGreat) (fun _ C => C.IsSparse 5)
      (toGreat w) (threeSAT w) := by
  let φ := (total w).formula
  let := numbered_decide φ
  have h := formulaTape_encodes φ
  rw [numberedFaces_eq] at h
  obtain ⟨C, he, -, hg, hb⟩ := coneTape_correct h
  exact ⟨_, C, he, hb 3 (fun _ => numbered_dim φ), hg.trans
    ((numbered_iff φ).trans (total_iff w))⟩

/-- Quadratic output size as a function of the binary string length. -/
def outputBound (k : ℕ) : ℕ :=
  faceBound (k + 1) (k + 2) * (vertexBound (k + 1) (k + 2) + 1)

private theorem total_bound (w : List Bool) :
    (total w).vars ≤ w.length + 1 ∧ (total w).clauses ≤ w.length + 2 := by
  unfold total
  cases h : decode w with
  | none => simp [contradictionInstance]
  | some p =>
    have hb := encode_lower p
    rw [decode_iff.mp h] at hb
    simp only [Option.getD_some]
    omega

theorem toCollapse_bound (w : List Bool) : (toCollapse w).length ≤ outputBound w.length := by
  obtain ⟨hv, hc⟩ := total_bound w
  apply (formulaTape_bound (total w).formula).trans
  unfold outputBound faceBound vertexBound
  exact Nat.mul_le_mul (by omega) (by omega)

theorem toGreat_bound (w : List Bool) : (toGreat w).length ≤ 4 * outputBound w.length :=
  (length_coneTape_le _).trans (Nat.mul_le_mul_left _ (toCollapse_bound w))

end NeuralCodes.SAT
