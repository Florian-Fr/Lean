module

public import NeuralCodes.SparseCheck
public import NeuralCodes.TableHardness

/-!
# NP-completeness of collapsibility in dimension at most three

The incidence language rejects malformed tables and rows with more than four set
bits. The certificate consists of the same ordered free pairs and surviving vertex
as for general collapsibility. Its length is bounded by the input length.
-/

@[expose] public section

namespace NeuralCodes

open OrderCert Stack

namespace OrderCert

private def slot : Option Bool → Fin 3
  | none => 0
  | some false => 1
  | some true => 2

private theorem slot_injective : Function.Injective slot := by
  rintro (_ | (_ | _)) (_ | (_ | _)) <;> simp [slot]

/-- A polynomial time verifier for face tables with any fixed bound on face size. -/
theorem bounded_table_verifier (k : ℕ) :
    ∃ (f : Word → Bool) (T : Turing.TM2ComputableInPolyTime id id (fun w => [answer (f w)])),
      (∀ j, Finite (T.tm.Γ j)) ∧ ∀ w, f w = true ↔ sparseShape k w ∧ acceptsTable w := by
  classical
  obtain ⟨_, hs, es⟩ := LinkCert.test_sparseShape k
  obtain ⟨_, ha, ea⟩ := test_table
  have h := hs.conj (ha.reindex_of_le slot_injective (fun _ _ => Nat.zero_le _))
  let f := fun w => decide (sparseShape k w ∧ acceptsTable w)
  have hf : ∀ w, f w = true ↔ sparseShape k w ∧ acceptsTable w := fun _ => decide_eq_true_iff
  obtain ⟨T, ht⟩ := h.machine answer f fun w =>
    (hf w).trans (and_congr (es w) (ea w)).symm
  exact ⟨f, T, ht, hf⟩

end OrderCert

/-- The same table must pass both the sparsity check and the collapse verifier. -/
theorem collapseThree_iff (w : Tape) :
    collapseThree w True ↔ ∃ c : ProofTape, c.length ≤ w.length ∧
      sparseShape 4 (pack w c) ∧ acceptsTable (pack w c) := by
  constructor
  · rintro ⟨m, C, he, ⟨hv, hs⟩, hc⟩
    obtain ⟨c, hl, ha⟩ := acceptsTable_complete ⟨m, C, he, hv, hc⟩
    exact ⟨c, hl, (sparseShape_iff 4 w c).mpr ⟨m, C, he, hs⟩, ha⟩
  rintro ⟨c, -, hs, ha⟩
  obtain ⟨m, C, he, hv, hc⟩ := acceptsTable_sound ha
  obtain ⟨n, D, hd, hk⟩ := (sparseShape_iff 4 w c).mp hs
  have heq := he.width.symm.trans hd.width
  subst n
  obtain rfl := he.unique hd
  exact ⟨m, C, he, ⟨hv, hk⟩, hc⟩

/-- NP membership on all incidence strings, including rejection of malformed tables. -/
theorem collapseThree_inNP : InNP (fun w => collapseThree w True) := by
  obtain ⟨f, T, ht, hf⟩ := bounded_table_verifier 4
  refine ⟨Polynomial.X, f, T, ht, fun w _ ha => ha.trans ?_⟩
  simp only [Polynomial.eval_X, hf, collapseThree_iff]

/-- **Lemma 5.17** restricted to complexes of dimension at most three. -/
theorem collapseThree_complete :
    InNP (fun w => collapseThree w True) ∧ Cook.TableHard collapseThree :=
  ⟨collapseThree_inNP, Cook.collapseThree_hard⟩

end NeuralCodes
