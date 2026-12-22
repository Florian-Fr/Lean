module

public import NeuralCodes.OrderMachine
public import NeuralCodes.TableShape
public import NeuralCodes.TableClosed

/-!
# NP membership in Lemma 5.17

The language consists of incidence tapes listing all nonempty faces of a collapsible
complex. The alphabet has a delimiter and two bits. Invalid strings are outside the
language. The verifier checks table syntax and downward closure before checking the
ordered free pairs. The first witness marker separates the data from the certificate.
-/

@[expose] public section

namespace NeuralCodes

open OrderCert

/-- The input and certificate are unambiguously recoverable from their joint encoding. -/
theorem pack_injective : Function.Injective fun p : Tape × ProofTape => pack p.1 p.2 := by
  rintro ⟨w, c⟩ ⟨w', c'⟩
  change pack w c = pack w' c' → _
  have inj : Function.Injective dataSymbol := by
    rintro (_ | a) (_ | b) h <;> simp_all [dataSymbol]
  have sep (a) : dataSymbol a ≠ some none := by cases a <;> simp [dataSymbol]
  simp only [pack, List.cons.injEq, true_and, Prod.mk.injEq]
  induction w generalizing w' with
  | nil =>
    cases w' with
    | nil =>
      simp only [List.map_nil, List.nil_append, List.cons.injEq, true_and]
      exact fun h => (List.map_injective_iff.mpr (fun _ _ => Option.some.inj)) h
    | cons a w' => simp [Ne.symm (sep a)]
  | cons a w ih =>
    cases w' with
    | nil => simp [sep]
    | cons b w' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq]
      rintro ⟨hab, h⟩
      exact ⟨⟨inj hab, (ih w' h).1⟩, (ih w' h).2⟩

/-- The total language in Lemma 5.17. A malformed table is a no instance. -/
def collapsibleTapes (w : Tape) : Prop := collapseProblem w True

/-- NP for languages on the three-symbol incidence alphabet. All input words are tested. -/
def InNP (L : Tape → Prop) : Prop :=
  TableNP (fun w a => a ↔ L w)

theorem acceptsTable_sound {w : Tape} {c : ProofTape} (h : acceptsTable (pack w c)) :
    collapsibleTapes w := by
  obtain ⟨m, C, he, h0⟩ := (shape_iff w c).mp h.1
  have hv := (closedRows_iff he h0 c).mp h.2.1
  refine ⟨m, C, he, hv, iff_true_intro (sound_on_table he ?_ h.2.2)⟩
  intro σ
  exact (mem_faceSet (K := C.complex)).symm.trans
    (by rw [show faceSet C.complex = C from hv])

theorem acceptsTable_complete {w : Tape} (h : collapsibleTapes w) :
    ∃ c : ProofTape, c.length ≤ w.length ∧ acceptsTable (pack w c) := by
  obtain ⟨m, C, he, hv, hc⟩ := h
  have hf (σ) : σ ∈ C.complex ↔ σ ∈ C :=
    (mem_faceSet (K := C.complex)).symm.trans
      (by rw [show faceSet C.complex = C from hv])
  have h0 : ∅ ∉ C := fun hh => (C.complex.isRelLowerSet_faces ((hf _).mpr hh)).1.ne_empty rfl
  obtain ⟨c, hl, ha⟩ := (accepts_iff_collapsible he hf).mpr (hc.mpr trivial)
  exact ⟨c, hl, (shape_iff w c).mpr ⟨m, C, he, h0⟩, (closedRows_iff he h0 c).mpr hv, ha⟩

/-- **Lemma 5.17**, polynomial time verifier in the finite-stack model. It rejects
every erroneous certificate for a no instance, irrespective of certificate length. -/
theorem lemma_5_17_verifier :
    ∃ (f : Word → Bool) (T : Turing.TM2ComputableInPolyTime id id (fun w => [answer (f w)])),
      (∀ k, Finite (T.tm.Γ k)) ∧
      (∀ w c, f (pack w c) = true → collapsibleTapes w) ∧
      ∀ w, collapsibleTapes w → ∃ c : ProofTape, c.length ≤ w.length ∧ f (pack w c) = true := by
  obtain ⟨f, T, ht, hf⟩ := polynomial_table_verifier
  refine ⟨f, T, ht, fun _ _ h => acceptsTable_sound ((hf _).mp h), fun _ h => ?_⟩
  obtain ⟨c, hl, ha⟩ := acceptsTable_complete h
  exact ⟨c, hl, (hf _).mpr ha⟩

/-- **Lemma 5.17**, the incidence language of collapsible complexes belongs to NP. -/
theorem lemma_5_17_language_inNP : InNP collapsibleTapes := by
  obtain ⟨f, T, ht, hs, hc⟩ := lemma_5_17_verifier
  refine ⟨Polynomial.X, f, T, ht, fun w _ ha => ha.trans ?_⟩
  rw [Polynomial.eval_X]
  exact ⟨hc w, by rintro ⟨c, -, h⟩; exact hs w c h⟩

end NeuralCodes
