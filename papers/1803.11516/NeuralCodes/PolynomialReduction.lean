module

public import NeuralCodes.ConeComposition
public import NeuralCodes.Incidence

/-!
# Polynomial time reductions to recognition problems

A reduction of a language of bit strings must output a valid incidence table on every input,
and preserve both yes and no answers. A complex is given by all its nonempty faces. The
table has at least one row, so the complex is nonvoid. Each machine has finitely many stacks
and a finite alphabet on each stack.

The complexity transfers are stated for all languages, without assuming a lower bound for
either problem about simplicial complexes.
-/

@[expose] public section

open Turing

namespace NeuralCodes

/-- The table is a valid instance and the answer to the question is `a`. -/
def tableAnswer (P : ∀ n, Code n → Prop) (valid : ∀ n, Code n → Prop)
    (w : Tape) (a : Prop) : Prop :=
  ∃ n C, Encodes C w ∧ valid n C ∧ (P n C ↔ a)

/-- A table has at most one answer, even with repeated rows. -/
theorem tableAnswer_unique {P valid : ∀ n, Code n → Prop} {w : Tape} {a b : Prop}
    (ha : tableAnswer P valid w a) (hb : tableAnswer P valid w b) : a ↔ b := by
  obtain ⟨m, C, hc, -, hap⟩ := ha
  obtain ⟨n, D, hd, -, hbp⟩ := hb
  have he := hc.width.symm.trans hd.width
  subst n
  obtain rfl := hc.unique hd
  exact hap.symm.trans hbp

/-- Polynomial time many-one reduction from a binary language to a problem on valid tables.
All stack alphabets, including work alphabets, are finite. -/
def PolyReduces (L : List Bool → Prop) (Q : Tape → Prop → Prop) : Prop :=
  ∃ (f : List Bool → Tape) (M : TM2ComputableInPolyTime id id f),
    (∀ k, Finite (M.tm.Γ k)) ∧ ∀ x, Q (f x) (L x)

/-- The row set is exactly the set of nonempty faces of its generated complex. -/
def faceTable (n : ℕ) (C : Code n) : Prop := faceSet C.complex = C

/-- Collapsibility of a nonvoid simplicial complex presented by all its faces. -/
def collapseProblem := tableAnswer (fun _ C => PaperCollapsible C.complex) faceTable

/-- Recognition of locally great codes. -/
def greatnessProblem := tableAnswer (fun _ C => C.LocallyGreat) (fun _ _ => True)

/-- Contractibility in dimension at most `d`. -/
def contractibilityProblem (d : ℕ) :=
  tableAnswer (fun _ C => IsContractible C.complex)
    (fun n C => faceTable n C ∧ C.IsSparse (d + 1))

/-- Local goodness at sparsity at most `k`. -/
def goodnessProblem (k : ℕ) := tableAnswer (fun _ C => C.LocallyGood) (fun _ C => C.IsSparse k)

theorem collapseProblem_cone {w : Tape} {a : Prop} (h : collapseProblem w a) :
    greatnessProblem (coneTape w) a := by
  obtain ⟨m, C, hc, hv, ha⟩ := h
  have ht : Encodes (faceSet C.complex) w := (show faceSet C.complex = C from hv).symm ▸ hc
  obtain ⟨D, hd, -, hg, -⟩ := coneTape_correct ht
  exact ⟨m + 1, D, hd, trivial, hg.trans ha⟩

theorem contractibilityProblem_cone {d : ℕ} {w : Tape} {a : Prop}
    (h : contractibilityProblem d w a) : goodnessProblem (d + 2) (coneTape w) a := by
  obtain ⟨m, C, hc, ⟨hv, hs⟩, ha⟩ := h
  have ht : Encodes (faceSet C.complex) w := (show faceSet C.complex = C from hv).symm ▸ hc
  obtain ⟨D, hd, hg, -, hb⟩ := coneTape_correct ht
  refine ⟨m + 1, D, hd, hb d ?_, hg.trans ha⟩
  intro σ hσ
  apply hs
  rw [← show faceSet C.complex = C from hv]
  exact mem_faceSet.mpr hσ

private theorem PolyReduces.cone {L : List Bool → Prop} {P Q : Tape → Prop → Prop}
    (h : PolyReduces L P) (step : ∀ {w a}, P w a → Q (coneTape w) a) :
    PolyReduces L Q := by
  obtain ⟨f, M, hM, hf⟩ := h
  exact ⟨_, postCone M, postCone_finite M hM, fun x => step (hf x)⟩

/-- **Theorem 5.18**, transfer of polynomial time reductions. Every language admitting
a polynomial time reduction to collapsibility admits one to local greatness. -/
theorem theorem_5_18_polyTime :
    {L | PolyReduces L collapseProblem} ⊆ {L | PolyReduces L greatnessProblem} :=
  fun _ h => PolyReduces.cone h collapseProblem_cone

/-- **Theorem 4.3**, transfer of polynomial time reductions with the dimension bound. -/
theorem theorem_4_3_polyTime (d : ℕ) :
    {L | PolyReduces L (contractibilityProblem d)} ⊆
      {L | PolyReduces L (goodnessProblem (d + 2))} :=
  fun _ h => PolyReduces.cone h contractibilityProblem_cone

end NeuralCodes
