module

public import NeuralCodes.DigitTests
public import NeuralCodes.DigitLoop
public import NeuralCodes.FaceColumns

/-!
# Polynomial time printing of incidence tables from tests on quadruples

Four nested loops enumerate candidate faces. For each accepted quadruple a fifth loop
writes the incidence vector, testing membership by four comparisons at each column.
-/

@[expose] public section

namespace NeuralCodes.Cook

open Classical

variable {X : Type} {C : Ctx X} {c d : ℕ} {i j k l : X → ℕ}

private theorem write_bit {P : X → Prop} [DecidablePred P] (h : Test C P) :
    Write C (fun x => [some (decide (P x))]) :=
  (Write.branch h (Write.const [some true]) (Write.const [some false])).congr
    (fun x => by by_cases hp : P x <;> simp [hp])

/-- Write one incidence vector and its delimiter. -/
theorem Index.write_quadRow (hi : Index C c d i) (hj : Index C c d j)
    (hk : Index C c d k) (hl : Index C c d l) :
    Write C (fun x => quadRow (span c d (C.word x)) (i x) (j x) (k x) (l x)) := by
  let a := fun x r => some (decide (r = i x ∨ r = j x ∨ r = k x ∨ r = l x))
  have h : Write C (fun x => (List.range (span c d (C.word x))).flatMap
      (fun r => [a x r])) := by
    refine Write.range c d ?_
    intro Y D ρ e r hr
    exact write_bit ((hr.eq (hi.lift e)).disj ((hr.eq (hj.lift e)).disj
      ((hr.eq (hk.lift e)).disj (hr.eq (hl.lift e)))))
  apply (h.append (Write.const [none])).congr
  intro x
  have he := List.flatMap_singleton' ((List.range (span c d (C.word x))).map (a x))
  rw [List.flatMap_map] at he
  exact congrArg (· ++ [none]) he

/-- A test on four indices that is available in any cursor context. -/
def QuadTest (c d : ℕ) (P : List Bool → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ {X : Type} (C : Ctx X) (i j k l : X → ℕ),
    Index C c d i → Index C c d j → Index C c d k → Index C c d l →
    Test C (fun x => P (C.word x) (i x) (j x) (k x) (l x))

/-- Generate the table inside a cursor context. -/
theorem QuadTest.write {P : List Bool → ℕ → ℕ → ℕ → ℕ → Prop}
    (hp : QuadTest c d P) (C : Ctx X) :
    Write C (fun x => quadTable (span c d (C.word x)) (P (C.word x))) := by
  unfold quadTable
  refine Write.range c d ?_
  intro Y D ρ e i hi
  simp only [← e.word]
  refine Write.range c d ?_
  intro Z E σ u j hj
  simp only [← u.word]
  refine Write.range c d ?_
  intro U F τ v k hk
  simp only [← v.word]
  refine Write.range c d ?_
  intro V G π w l hl
  simp only [← w.word]
  have ha := ((hi.lift u).lift v).lift w
  have hb := (hj.lift v).lift w
  have hc := hk.lift w
  exact Write.branch (hp G _ _ _ _ ha hb hc hl) (ha.write_quadRow hb hc hl) (Write.const [])

/-- A finite-stack machine writes the table on every input of the binary language. -/
theorem quadTable_polyTime (c d : ℕ) (P : List Bool → ℕ → ℕ → ℕ → ℕ → Prop)
    (hp : QuadTest c d P) :
    ∃ M : Turing.TM2ComputableInPolyTime id id (fun w => quadTable (span c d w) (P w)),
      ∀ k, Finite (M.tm.Γ k) :=
  Write.machine (hp.write root)

end NeuralCodes.Cook
