module

public import Mathlib.Computability.TuringMachine.Computable

/-!
# Finite control for simulation of TM2 statements

A state of the simulator records the current substatement. The statements attached to
labels and all their substatements form a finite set closed under passing to a child.
The maximum nesting depth over the labels bounds the work of one TM2 transition.
-/

@[expose] public section

namespace NeuralCodes.Cook.Simulate

open Turing

attribute [local instance] FinTM2.ΛFin

/-- Number of instructions on a longest path through a statement, counting the leaf. -/
def depth {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => depth q + 1
  | .branch _ p q => max (depth p) (depth q) + 1
  | .goto _ | .halt => 1

/-- Maximum length of a path through any label of this machine. -/
def bound (M : FinTM2) : ℕ := Finset.univ.sup (fun l => depth (M.m l))

theorem le_bound (M : FinTM2) (l : M.Λ) : depth (M.m l) ≤ bound M :=
  Finset.le_sup (f := fun j => depth (M.m j)) (Finset.mem_univ l)

/-- The statement occurs inside the body of a label. -/
def Valid (M : FinTM2) (q : M.Stmt) : Prop := ∃ l, q ∈ TM2.stmts₁ (M.m l)

theorem valid_label (M : FinTM2) (l : M.Λ) : Valid M (M.m l) :=
  ⟨l, TM2.stmts₁_self⟩

theorem valid_sub {M : FinTM2} {q q' : M.Stmt} (h : Valid M q)
    (hs : q' ∈ TM2.stmts₁ q) : Valid M q' := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l, TM2.stmts₁_trans hl hs⟩

/-- Possible control locations in the simulator. -/
abbrev Code (M : FinTM2) := {q : M.Stmt // Valid M q}

noncomputable instance (M : FinTM2) : Fintype (Code M) := by
  classical
  let s := Finset.univ.biUnion fun l => TM2.stmts₁ (M.m l)
  refine Fintype.subtype s fun q => ?_
  constructor
  · intro h
    obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.mp h
    exact ⟨l, hl⟩
  · rintro ⟨l, hl⟩
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, hl⟩

/-- Represent a substatement in the finite control, using the main label as default. -/
noncomputable def code (M : FinTM2) (q : M.Stmt) : Code M := by
  classical
  exact if h : Valid M q then ⟨q, h⟩ else ⟨_, valid_label M M.main⟩

theorem val_code (M : FinTM2) {q : M.Stmt} (h : Valid M q) : (code M q).val = q := by
  simp [code, h]

end NeuralCodes.Cook.Simulate
