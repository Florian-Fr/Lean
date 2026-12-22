module

public import NeuralCodes.CollapseNP

/-!
# An executable verifier for Lemma 5.17

Quantify over the list of suffixes of the joint input and certificate word. The
polynomial time machine and the Boolean function agree on every word.
-/

@[expose] public section

namespace NeuralCodes.OrderCert

@[instance_reducible] def decideSub : (s t : List Bool) → Decidable (subBits s t)
  | [], [] => isTrue trivial
  | [], _ :: _ => isFalse id
  | _ :: _, [] => isFalse id
  | a :: s, b :: t => by
    have := decideSub s t
    rw [subBits]
    infer_instance

attribute [local instance] decideSub

local instance (p : BitPair) : Decidable (bitOK p) := by unfold bitOK; infer_instance
local instance (p q : BitPair) : Decidable (bitBefore p q) := by unfold bitBefore; infer_instance
local instance (s : Word) : Decidable (inputRow s) := by unfold inputRow; infer_instance
local instance (s : Word) : Decidable (boundary s) := by unfold boundary; infer_instance

def occurs (w : Word) (l : List Bool) : Prop :=
  ∃ s ∈ w.tails, inputRow s ∧ track false s = l

local instance (w : Word) (l : List Bool) : Decidable (occurs w l) := by
  unfold occurs
  infer_instance

def available (w : Word) : Prop :=
  ∀ s ∈ w.tails, inputRow s →
    ∃ p ∈ pairs w, track false s = p.1 ∨ track false s = p.2

private theorem available_iff (w : Word) :
    available w ↔ (∀ l, present w l → ∃ p ∈ pairs w, l = p.1 ∨ l = p.2) := by
  simp only [available, List.mem_tails]
  constructor
  · rintro h _ ⟨s, hs, hi, rfl⟩
    exact h s hs hi
  · exact fun h s hs hi => h _ ⟨s, hs, hi, rfl⟩

def tableTest (w : Word) : Prop :=
  (true ∈ track false w ∧ (∃ s ∈ w.tails, boundary s) ∧
    ∀ s ∈ w.tails, s.head? = some none →
      boundary s ∨ (true ∈ track false s ∧ (track false s).length = (track false w).length)) ∧
  (∀ s ∈ w.tails, inputRow s → (track false s).count true ≠ 1 →
    ∀ z ∈ w.tails, ∃ t ∈ w.tails, inputRow t ∧
      (track false s).set z.length false = track false t) ∧
  (∀ p ∈ pairs w, bitOK p ∧ occurs w p.1 ∧ occurs w p.2) ∧
  available w ∧ (∃ p ∈ pairs w, p.1 = p.2) ∧ (pairs w).Pairwise bitBefore

local instance (w : Word) : Decidable (tableTest w) := by
  unfold tableTest available
  infer_instance

/-- The executable test on a word with certificate. -/
def verify (w : Word) : Bool := decide (tableTest w)

theorem verify_iff (w : Word) : verify w = true ↔ acceptsTable w := by
  rw [verify, decide_eq_true_eq]
  simp only [tableTest, available_iff, List.mem_tails, occurs,
    acceptsTable, shape, closedRows, accepts, present]

/-- A polynomial time machine computes this Boolean test on all words. -/
theorem verify_polyTime :
    ∃ T : Turing.TM2ComputableInPolyTime id id (fun w => [answer (verify w)]),
      ∀ k, Finite (T.tm.Γ k) := by
  obtain ⟨f, T, ht, hf⟩ := polynomial_table_verifier
  have he : f = verify := funext fun w => Bool.eq_iff_iff.mpr ((hf w).trans (verify_iff w).symm)
  subst f
  exact ⟨T, ht⟩

/-- The executable certificate test characterizes the total collapsibility language. -/
theorem collapsibleTapes_iff (w : Tape) :
    collapsibleTapes w ↔ ∃ c : ProofTape, c.length ≤ w.length ∧ verify (pack w c) = true := by
  simp only [verify_iff]
  exact ⟨acceptsTable_complete, by rintro ⟨_, -, h⟩; exact acceptsTable_sound h⟩

end NeuralCodes.OrderCert
