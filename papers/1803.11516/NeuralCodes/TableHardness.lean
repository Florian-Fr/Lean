module

public import NeuralCodes.QueryMachine
public import NeuralCodes.PadCorrect
public import NeuralCodes.FaceReduction

/-!
# NP-hardness on bounded faces and bounded codewords

The Cook–Levin printer outputs well-formed formulas on every input string. The face
printer can therefore read clauses at their positions without first checking that
the input is an encoding. The composed machine produces a valid face table even
on negative instances. The cone machine produces a codeword table of sparsity five.
-/

@[expose] public section

namespace NeuralCodes

open PreAbstractSimplicialComplex

/-- Collapsibility on tables of complexes of dimension at most three. -/
def collapseThree : Tape → Prop → Prop :=
  tableAnswer (fun _ C => PaperCollapsible C.complex) (fun n C => faceTable n C ∧ C.IsSparse 4)

/-- Local greatness on tables of five-sparse codes. -/
def greatnessFive : Tape → Prop → Prop :=
  tableAnswer (fun _ C => C.LocallyGreat) (fun _ C => C.IsSparse 5)

namespace Cook

open SAT

/-- The positional reading of a string agrees with the formula on every encoding. -/
def positionalSAT (w : List Bool) : Prop := Satisfiable (padFormula w)

theorem positionalSAT_encode (p : SAT.Instance) :
    positionalSAT (encode p) ↔ Satisfiable p.formula :=
  pad_iff p

/-- A Cook–Levin machine always writes a well-formed encoding, regardless of acceptance. -/
theorem positionalSAT_hard : Hard positionalSAT := by
  intro L hL
  obtain ⟨T, _, R, c, d, hs⟩ := np_tiles hL.inStackNP
  obtain ⟨M, hm⟩ := grid_polyTime R (c + 1) d
  refine ⟨_, M, hm, fun w => ?_⟩
  have hp : 0 < span (c + 1) (d + 1) w :=
    Nat.mul_pos (Nat.succ_pos c) (Nat.pow_pos (Nat.succ_pos _))
  have he := grid_iff R w (span (c + 1) (d + 1) w - 1)
  rw [Nat.sub_add_cancel hp, threeSAT_encode] at he
  exact (positionalSAT_encode _).trans (he.trans (hs w).symm)

/-- The face printer gives the correct answer, with at most four vertices per row. -/
theorem faceOutput_correct (w : List Bool) :
    collapseThree (faceOutput w) (positionalSAT w) := by
  classical
  refine ⟨_, _, faceOutput_encodes w, ⟨?_, ?_⟩, ?_⟩
  · unfold faceTable
    ext σ
    rw [mem_faceSet, generated_faceSet, mem_faceSet]
  · exact fun σ h => tableComplex_dim w σ (mem_faceSet.mp h)
  change PaperCollapsible (Code.complex (faceSet (tableComplex w))) ↔ _
  rw [generated_faceSet]
  exact tableComplex_iff w

/-- The cone of the printed face table gives the correct answer at sparsity five. -/
theorem codeOutput_correct (w : List Bool) :
    greatnessFive (coneTape (faceOutput w)) (positionalSAT w) := by
  classical
  obtain ⟨C, he, -, hg, hb⟩ := coneTape_correct (faceOutput_encodes w)
  exact ⟨_, C, he, hb 3 (tableComplex_dim w), hg.trans (tableComplex_iff w)⟩

theorem positionalSAT_reduces : PolyReduces positionalSAT collapseThree := by
  obtain ⟨M, h⟩ := faceOutput_polyTime
  exact ⟨_, M, h, faceOutput_correct⟩

theorem positionalSAT_cone : PolyReduces positionalSAT greatnessFive := by
  obtain ⟨M, h⟩ := faceOutput_polyTime
  exact ⟨_, postCone M, postCone_finite M h, codeOutput_correct⟩

/-- NP-hardness for dimension at most three. -/
theorem collapseThree_hard : TableHard collapseThree :=
  positionalSAT_hard.table positionalSAT_reduces

/-- NP-hardness at sparsity five. -/
theorem greatnessFive_hard : TableHard greatnessFive :=
  positionalSAT_hard.table positionalSAT_cone

/-- In particular the source language with rejection of malformed strings reduces
to valid tables of three-dimensional or lower-dimensional complexes. -/
theorem threeSAT_to_collapse : PolyReduces SAT.threeSAT collapseProblem := by
  obtain ⟨f, M, hm, hf⟩ := collapseThree_hard _ threeSAT_inNP
  refine ⟨f, M, hm, fun w => ?_⟩
  obtain ⟨n, C, he, ⟨ht, -⟩, ha⟩ := hf w
  exact ⟨n, C, he, ht, ha⟩

end Cook

/-- **Lemma 5.17** on explicit face tables. Collapsibility belongs to NP on arbitrary
strings and is NP-hard under reductions producing valid instances. -/
theorem lemma_5_17 : InNP collapsibleTapes ∧ Cook.TableHard collapseProblem :=
  Cook.lemma_5_17_iff.mpr Cook.threeSAT_to_collapse

/-- **Theorem 5.18**. Local greatness is decidable and its recognition is NP-hard. -/
theorem theorem_5_18 :
    (∀ {n : ℕ} (C : Code n), locallyGreatDecide C = true ↔ C.LocallyGreat) ∧
      Cook.TableHard greatnessProblem :=
  ⟨fun C => locallyGreatDecide_eq_true_iff C,
    (Cook.hardness_pair_iff.mpr Cook.threeSAT_to_collapse).2⟩

end NeuralCodes
