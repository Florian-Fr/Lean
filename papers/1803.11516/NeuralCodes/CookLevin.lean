module

public import NeuralCodes.GridPrinter
public import NeuralCodes.TileFormula
public import NeuralCodes.Guess
public import NeuralCodes.Simulate
public import NeuralCodes.TM2Composition

/-!
# The Cook–Levin reduction to the binary language of three-literal formulas

The verifier and the reduction use Mathlib's polynomial time machines, with finiteness
required for every stack alphabet. A fixed machine determines the local constraints and
a polynomial bound on the side of the square. The printer enumerates the cells and
writes the corresponding constraints, including the variable count.
-/

@[expose] public section

namespace NeuralCodes.Cook

open Turing

/-- Polynomial time many-one reduction between languages of bit strings. -/
def Reduces (L Q : List Bool → Prop) : Prop :=
  ∃ (f : List Bool → List Bool) (M : TM2ComputableInPolyTime id id f),
    (∀ k, Finite (M.tm.Γ k)) ∧ ∀ w, Q (f w) ↔ L w

/-- Every language with a polynomial time certificate verifier reduces to the language. -/
def Hard (Q : List Bool → Prop) : Prop :=
  ∀ L, VerifierNP L → Reduces L Q

/-- For a table problem, a reduction must produce a valid table on every input. -/
def TableHard (Q : Tape → Prop → Prop) : Prop :=
  ∀ L, VerifierNP L → PolyReduces L Q

variable {L Q R : List Bool → Prop}

/-- A verifier can guess a certificate and then simulate the deterministic check. -/
theorem VerifierNP.inStackNP (h : VerifierNP L) : InStackNP L := by
  obtain ⟨f, M, p, hM, hs, hc⟩ := h
  exact checked_inStackNP (tm_checked M hM) p hs hc

/-- The transformation for a local system uses squares of side
`(c + 1) * (input length + 1) ^ (d + 1)`. -/
theorem tiles_reduction {T : Type} [Fintype T] (S : System T) (c d : ℕ) :
    Reduces (fun w => Tiles S w (span (c + 1) (d + 1) w - 1)) SAT.threeSAT := by
  obtain ⟨M, hm⟩ := grid_polyTime S (c + 1) d
  refine ⟨_, M, hm, fun w => ?_⟩
  have hp : 0 < span (c + 1) (d + 1) w :=
    Nat.mul_pos (Nat.succ_pos c) (Nat.pow_pos (Nat.succ_pos _))
  have he := grid_iff S w (span (c + 1) (d + 1) w - 1)
  rwa [Nat.sub_add_cancel hp] at he

/-- A polynomial witness bound for nondeterministic stack computations suffices. -/
theorem InStackNP.to_threeSAT (h : InStackNP L) : Reduces L SAT.threeSAT := by
  obtain ⟨T, _, S, c, d, hs⟩ := np_tiles h
  obtain ⟨f, M, hm, hf⟩ := tiles_reduction S c d
  exact ⟨f, M, hm, fun w => (hf w).trans (hs w).symm⟩

/-- Cook–Levin for the binary encoding of `SAT.Instance`. -/
theorem threeSAT_hard : Hard SAT.threeSAT :=
  fun _ h => h.inStackNP.to_threeSAT

theorem Reduces.trans (h : Reduces L Q) (g : Reduces Q R) : Reduces L R := by
  obtain ⟨f, M, hm, hf⟩ := h
  obtain ⟨g, N, hn, hg⟩ := g
  obtain ⟨P, hp⟩ := poly_comp M N hm hn
  exact ⟨_, P, hp, fun w => (hg (f w)).trans (hf w)⟩

/-- Compose a language reduction with a machine writing a valid incidence table. -/
theorem Reduces.table {P : Tape → Prop → Prop} (h : Reduces L Q) (g : PolyReduces Q P) :
    PolyReduces L P := by
  obtain ⟨f, M, hm, hf⟩ := h
  obtain ⟨g, N, hn, hg⟩ := g
  obtain ⟨U, hu⟩ := poly_comp M N hm hn
  exact ⟨_, U, hu, fun w => (propext (hf w)) ▸ hg (f w)⟩

theorem Hard.table {P : Tape → Prop → Prop} (h : Hard Q) (g : PolyReduces Q P) :
    TableHard P :=
  fun _ hL => (h _ hL).table g

end NeuralCodes.Cook
