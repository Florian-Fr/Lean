module

public import NeuralCodes.OrderCheck
public import NeuralCodes.OrderAtoms
public import NeuralCodes.StackLogic
public import NeuralCodes.StackLift
public import NeuralCodes.EraseScan
public import NeuralCodes.PolynomialReduction

/-!
# A polynomial time machine for the certificates of Lemma 5.17

The two cursors range independently over row starts. The first three tests verify membership
in both directions and the existence of a surviving vertex. The fourth compares each earlier
pair with every later pair. All the finite scans and both suffix loops are compiled to
a stack machine, including restoration of the cursors and disposal of the working stacks.
-/

@[expose] public section

namespace NeuralCodes.OrderCert

open NeuralCodes.Stack

private abbrev Two := Bool → Word

private def checkRows (x : Two) : Prop :=
  ∀ s : Word, s <:+ x false → pairRow s →
    bitOK (tracks s) ∧ present (x true) (track false s) ∧ present (x true) (track true s)

private def checkCoverage (x : Two) : Prop :=
  ∀ s : Word, s <:+ x false → inputRow s →
    ∃ t : Word, t <:+ x true ∧ pairRow t ∧
      (track false s = track false t ∨ track false s = track true t)

private def checkEnd (x : Two) : Prop :=
  ∃ s : Word, s <:+ x false ∧ pairRow s ∧ track false s = track true s

private def checkOrder (x : Two) : Prop :=
  ∀ s : Word, s <:+ x false → pairRow s →
    ∀ t : Word, t <:+ x true → pairRow t → t.length < s.length → bitBefore (tracks s) (tracks t)

private theorem spec (w : Word) :
    let x : Two := fun _ => w
    (checkRows x ∧ checkCoverage x ∧ checkEnd x ∧ checkOrder x) ↔ accepts w := by
  dsimp only
  rw [accepts, pairwise_pairs_iff]
  apply and_congr
  · constructor
    · intro h p hp
      obtain ⟨s, hs, hr, rfl⟩ := mem_pairs_iff.mp hp
      exact h s hs hr
    · intro h s hs hr
      exact h (tracks s) (mem_pairs_iff.mpr ⟨s, hs, hr, rfl⟩)
  apply and_congr
  · constructor
    · rintro h l ⟨s, hs, hi, rfl⟩
      obtain ⟨t, ht, hp, he⟩ := h s hs hi
      exact ⟨tracks t, mem_pairs_iff.mpr ⟨t, ht, hp, rfl⟩, he⟩
    · intro h s hs hi
      obtain ⟨p, hp, he⟩ := h _ ⟨s, hs, hi, rfl⟩
      obtain ⟨t, ht, hr, rfl⟩ := mem_pairs_iff.mp hp
      exact ⟨t, ht, hr, he⟩
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨s, hs, hr, he⟩
    exact ⟨tracks s, mem_pairs_iff.mpr ⟨s, hs, hr, rfl⟩, he⟩
  · rintro ⟨p, hp, he⟩
    obtain ⟨t, ht, hr, rfl⟩ := mem_pairs_iff.mp hp
    exact ⟨t, ht, hr, he⟩

private abbrev free : Bool → Prop := fun _ => False
private abbrev inner : Bool → Prop := fun i => i = true ∨ False
private abbrev outer : Bool → Prop := fun i => i = false ∨ inner i

private theorem equalTest (j k i l : Bool) :
    Tests free (fun x : Two => track i (x j) = track l (x k)) :=
  ((tests_subBits j k i l).conj (tests_subBits k j l i)).of_iff
    fun _ => subBits_antisymm _ _

private theorem bitTest : Tests free (fun x : Two => bitOK (tracks (x false))) := by
  have he := equalTest false false false true
  exact ((tests_subBits false false false true).conj he.neg).disj
    (he.conj (tests_count false false))

private theorem appears (i : Bool) :
    Tests inner (fun x : Two => present (x true) (track i (x false))) := by
  have h := (tests_inputRow true).conj (equalTest true false false i)
  exact (h.exSuffix true id).of_iff fun x => by simp [present, Function.update]

private theorem rowTest : Tests outer checkRows := by
  have hl := bitTest.mono (R' := inner) (fun _ h => h.elim)
  have hp := (tests_pairRow false).mono (R' := inner) (fun _ h => h.elim)
  have h := hp.imp (hl.conj ((appears false).conj (appears true)))
  exact (h.allSuffix false (by simp [inner])).of_iff fun x => by
    simp [checkRows, Function.update]

private theorem coverageTest : Tests outer checkCoverage := by
  have h := (tests_pairRow true).conj
    ((equalTest false true false false).disj (equalTest false true false true))
  have g := ((tests_inputRow false).mono (R' := inner) (fun _ h => h.elim)).imp (h.exSuffix true id)
  exact (g.allSuffix false (by simp [inner])).of_iff fun x => by
    simp [checkCoverage, Function.update]

private theorem endTest : Tests outer checkEnd := by
  have h := (tests_pairRow false).conj (equalTest false false false true)
  exact ((h.mono (R' := inner) (fun _ h => h.elim)).exSuffix false
    (by simp [inner])).of_iff fun x => by simp [checkEnd, Function.update]

private theorem orderTest : Tests outer checkOrder := by
  have h := (equalTest false false false true).neg.conj
    ((tests_subBits false true false false).neg.conj (tests_subBits false true false true).neg)
  have hi := ((tests_pairRow true).imp (tests_length.imp h)).allSuffix true id
  have g := ((tests_pairRow false).mono (R' := inner) (fun _ h => h.elim)).imp hi
  exact (g.allSuffix false (by simp [inner])).of_iff fun x => by
    simp [checkOrder, Function.update, bitBefore, tracks]

/-- The one-symbol output convention for the verifier. -/
def answer (b : Bool) : Letter := some (some (b, b))

/-- **Lemma 5.17**, polynomial time verification on the combined input and proof tape,
including words with malformed rows. Every work alphabet is finite. -/
theorem polynomial_verifier :
    ∃ (f : Word → Bool) (T : Turing.TM2ComputableInPolyTime id id (fun w => [answer (f w)])),
      (∀ k, Finite (T.tm.Γ k)) ∧ ∀ w, f w = true ↔ accepts w := by
  classical
  have h := rowTest.conj (coverageTest.conj (endTest.conj orderTest))
  let f := fun w => decide (accepts w)
  obtain ⟨T, ht⟩ := h.machine answer f fun w => decide_eq_true_iff.trans (spec w).symm
  exact ⟨f, T, ht, fun _ => decide_eq_true_iff⟩

private def layout (x : Two) : Prop :=
  true ∈ track false (x true) ∧
  (∃ s : Word, s <:+ x false ∧ boundary s) ∧
  ∀ s : Word, s <:+ x false → s.head? = some none →
    boundary s ∨ (true ∈ track false s ∧ (track false s).length = (track false (x true)).length)

private theorem layoutTest : Tests outer layout := by
  have hm := (tests_marker false).imp ((tests_boundary false).disj
    ((tests_active false).conj tests_width))
  have hx := (tests_boundary false).exSuffix false id
  have hy := hm.allSuffix false id
  have h := ((tests_active true).mono (R' := fun j => j = false ∨ False)
    (fun _ h => h.elim)).conj (hx.conj hy)
  apply (h.mono (R' := outer) (fun i hi => by simp [outer, inner])).of_iff
  intro x
  simp [layout, Function.update]

private abbrev Three := Option Bool → Word

private def deletions (x : Three) : Prop :=
  ∀ s : Word, s <:+ x (some false) → inputRow s → (track false s).count true ≠ 1 →
    ∀ z : Word, z <:+ x none → ∃ t : Word, t <:+ x (some true) ∧ inputRow t ∧
      (track false s).set z.length false = track false t

private theorem deletionTest : Tests (fun _ => True) deletions := by
  have hp := (tests_inputRow true).lift.mono (R' := fun _ => False) (by simp)
  have hx := (hp.conj tests_erase).exSuffix (some true) id
  have hy := hx.allSuffix none (by simp)
  let req := fun i : Option Bool => i = none ∨ i = some true ∨ False
  have hi := (tests_inputRow false).lift.mono (R' := req) (by simp)
  have hc := (tests_count false false).neg.lift.mono (R' := req) (by simp)
  have hz := (hi.imp (hc.imp hy)).allSuffix (some false) (by simp [req])
  apply (hz.mono (R' := fun _ => True) (fun _ _ => trivial)).of_iff
  intro x
  simp [deletions, Function.update]

/-- The verifier also checks row widths and downward closure. The third cursor selects
the column to be erased when checking all single-vertex deletions. -/
def acceptsTable (w : Word) : Prop := shape w ∧ closedRows w ∧ accepts w

/-- A three-cursor test for syntax, downward closure and the ordered free-pair list. -/
theorem test_table :
    ∃ P : (Option Bool → Word) → Prop, Tests (fun _ => True) P ∧
      ∀ w, P (fun _ => w) ↔ acceptsTable w := by
  have core := rowTest.conj (coverageTest.conj (endTest.conj orderTest))
  have h := (layoutTest.lift.mono (R' := fun _ => True) (fun _ _ => trivial)).conj
    (deletionTest.conj (core.lift.mono (R' := fun _ => True) (fun _ _ => trivial)))
  exact ⟨_, h, fun w => and_congr Iff.rfl (and_congr Iff.rfl (spec w))⟩

/-- Polynomial time verification with syntax checking on arbitrary input strings. -/
theorem polynomial_table_verifier :
    ∃ (f : Word → Bool) (T : Turing.TM2ComputableInPolyTime id id (fun w => [answer (f w)])),
      (∀ k, Finite (T.tm.Γ k)) ∧ ∀ w, f w = true ↔ acceptsTable w := by
  classical
  obtain ⟨_, h, he⟩ := test_table
  let f := fun w => decide (acceptsTable w)
  obtain ⟨T, ht⟩ := h.machine answer f fun w => decide_eq_true_iff.trans (he w).symm
  exact ⟨f, T, ht, fun _ => decide_eq_true_iff⟩

end NeuralCodes.OrderCert

namespace NeuralCodes

open OrderCert

/-- NP for decision problems on valid incidence tables. The input and certificate use
fixed finite alphabets. The verifier runs in polynomial time on all words, with finite
work alphabets, and reports one answer symbol. The certificate bound depends only on
the input length. -/
def TableNP (Q : Tape → Prop → Prop) : Prop :=
  ∃ (p : Polynomial ℕ) (f : Word → Bool)
    (T : Turing.TM2ComputableInPolyTime id id (fun w => [answer (f w)])),
    (∀ k, Finite (T.tm.Γ k)) ∧ ∀ w a, Q w a →
      (a ↔ ∃ c : ProofTape, c.length ≤ p.eval w.length ∧ f (pack w c) = true)

theorem length_pack (w : Tape) (c : ProofTape) :
    (pack w c).length = w.length + c.length + 2 := by
  simp [pack]
  omega

/-- **Lemma 5.17**, NP membership on incidence tables of nonvoid simplicial complexes.
The free-pair list can be supplied in at most one certificate symbol per input symbol. -/
theorem lemma_5_17_inNP : TableNP collapseProblem := by
  obtain ⟨f, T, ht, hf⟩ := polynomial_verifier
  refine ⟨Polynomial.X, f, T, ht, ?_⟩
  rintro w a ⟨m, C, he, hv, ha⟩
  have hm (σ) : σ ∈ C.complex ↔ σ ∈ C :=
    (mem_faceSet (K := C.complex)).symm.trans
      (by rw [show faceSet C.complex = C from hv])
  simp only [Polynomial.eval_X, hf]
  exact ha.symm.trans (accepts_iff_collapsible he hm).symm

end NeuralCodes
