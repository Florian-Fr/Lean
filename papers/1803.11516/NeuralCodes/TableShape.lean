module

public import NeuralCodes.TableSyntax
public import NeuralCodes.SparseSyntax
public import NeuralCodes.OrderRows
import NeuralCodes.OrderCheck

/-!
# Shape of face and codeword tables

Every row has the width of the first. The marker between data and witness requires an
input delimiter after the final row. A face table requires a set bit in each row. A
sparse codeword table bounds the number of set bits and permits the empty word.
-/

@[expose] public section

namespace NeuralCodes.OrderCert

variable (P : List Bool → Prop)

/-- Check the rows starting at the remaining data markers, including the final delimiter. -/
private def rowsOfWidth (m : ℕ) (w : Word) : Prop :=
  (∃ s : Word, s <:+ w ∧ boundary s) ∧
    ∀ s : Word, s <:+ w → s.head? = some none →
      boundary s ∨ (P (track false s) ∧ (track false s).length = m)

private theorem rows_cons {m : ℕ} {a : Letter} {w : Word} (h : ¬ boundary (a :: w)) :
    rowsOfWidth P m (a :: w) ↔
      (a = none → P (track false (a :: w)) ∧ (track false (a :: w)).length = m) ∧
        rowsOfWidth P m w := by
  constructor
  · rintro ⟨⟨s, hs, hb⟩, hr⟩
    have hs' : s <:+ w := (List.suffix_cons_iff.mp hs).resolve_left (fun e => h (e ▸ hb))
    exact ⟨fun ha => (hr _ (List.suffix_refl _) (by simp [ha])).resolve_left h, ⟨s, hs', hb⟩,
      fun t ht => hr t (ht.trans (List.suffix_cons _ _))⟩
  · rintro ⟨ha, ⟨s, hs, hb⟩, hr⟩
    refine ⟨⟨s, hs.trans (List.suffix_cons _ _), hb⟩, fun t ht hm => ?_⟩
    rcases List.suffix_cons_iff.mp ht with rfl | ht
    · exact Or.inr (ha (Option.some.inj hm))
    · exact hr _ ht hm

private theorem skip_bits (m : ℕ) (b : List Bool) (w : Word) :
    rowsOfWidth P m ((b.map some).map dataSymbol ++ w) ↔ rowsOfWidth P m w := by
  induction b with
  | nil => rfl
  | cons x b ih =>
    rw [List.map_cons, List.map_cons, List.cons_append, rows_cons P]
    · simpa [dataSymbol] using ih
    · simp [boundary, dataSymbol]

private theorem at_end (m : ℕ) (c : ProofTape) : rowsOfWidth P m (pack [] c) := by
  change rowsOfWidth P m (none :: (none :: c).map some)
  refine ⟨⟨_, List.suffix_refl _, by simp [boundary]⟩, ?_⟩
  intro s hs h
  rcases List.suffix_cons_iff.mp hs with rfl | ht
  · exact Or.inl (by simp [boundary])
  · have hx : none ∈ s := by cases s <;> simp_all
    have := ht.subset hx
    simp at this

private theorem unterminated (m : ℕ) (a : Bool) (b : List Bool) (c : ProofTape) :
    ¬ rowsOfWidth P m (pack ((a :: b).map some) c) := by
  rw [pack, rows_cons P (by simp [boundary, dataSymbol]), skip_bits P]
  rintro ⟨-, ⟨s, hs, hb⟩, -⟩
  have hx : none ∈ s := by
    have := hb.1
    cases s <;> simp_all
  have := hs.subset hx
  simp at this

private theorem row_bits (b : List Bool) (w : Tape) (c : ProofTape) :
    track false (pack (b.map some ++ none :: w) c) = b := by
  induction b with
  | nil => rfl
  | cons x b ih =>
    change x :: track false (pack (b.map some ++ none :: w) c) = x :: b
    rw [ih]

private theorem prepend_row (b : List Bool) (w : Tape) (c : ProofTape) (m : ℕ) :
    rowsOfWidth P m (pack (b.map some ++ none :: w) c) ↔
      (P b ∧ b.length = m) ∧ rowsOfWidth P m (pack w c) := by
  have h : ¬ boundary (pack (b.map some ++ none :: w) c) := by
    cases b <;> simp [pack, boundary, dataSymbol]
  rw [pack] at h ⊢
  rw [rows_cons P h, List.map_append, List.append_assoc, skip_bits P]
  have ht := row_bits b w c
  rw [pack, List.map_append, List.append_assoc] at ht
  rw [ht, eq_self_iff_true, true_implies]
  rfl

private theorem first_row (w : Tape) :
    ∃ b : List Bool, w = b.map some ∨ ∃ t, w = b.map some ++ none :: t := by
  induction w with
  | nil => exact ⟨[], Or.inl rfl⟩
  | cons a w ih =>
    rcases a with _ | a
    · exact ⟨[], Or.inr ⟨w, rfl⟩⟩
    · obtain ⟨b, rfl | ⟨t, rfl⟩⟩ := ih
      · exact ⟨a :: b, Or.inl rfl⟩
      · exact ⟨a :: b, Or.inr ⟨t, rfl⟩⟩

private theorem incidence_as_vec {m : ℕ} (σ : Finset (Fin m)) :
    incidenceRow σ = (vec σ).map some ++ [none] := by
  rw [vec, List.map_ofFn]
  rfl

private theorem row_of_bits (b : List Bool) (m : ℕ) (hm : b.length = m) :
    ∃ σ : Finset (Fin m), vec σ = b := by
  subst m
  exact ⟨Finset.univ.filter fun i => b.get i = true, by simp [vec]⟩

private theorem decode (w : Tape) (c : ProofTape) (m : ℕ) (h : rowsOfWidth P m (pack w c)) :
    ∃ L : List (Finset (Fin m)), (∀ σ ∈ L, P (vec σ)) ∧ L.flatMap incidenceRow = w := by
  obtain ⟨b, rfl | ⟨t, rfl⟩⟩ := first_row w
  · cases b with
    | nil => exact ⟨[], by simp, rfl⟩
    | cons a b => exact False.elim (unterminated P m a b c h)
  · obtain ⟨⟨ht, hm⟩, hr⟩ := (prepend_row P b t c m).mp h
    obtain ⟨σ, he⟩ := row_of_bits b m hm
    obtain ⟨L, hL, hw⟩ := decode t c m hr
    exact ⟨σ :: L, by simpa [he, ht] using hL, by simp [incidence_as_vec, he, hw]⟩
termination_by w.length
decreasing_by
  subst_vars
  simp
  omega

private theorem emitted {m : ℕ} (L : List (Finset (Fin m))) (h : ∀ σ ∈ L, P (vec σ))
    (c : ProofTape) : rowsOfWidth P m (pack (L.flatMap incidenceRow) c) := by
  induction L with
  | nil => exact at_end P m c
  | cons σ L ih =>
    rw [List.forall_mem_cons] at h
    rw [List.flatMap_cons, incidence_as_vec, List.append_assoc, List.singleton_append,
      prepend_row]
    exact ⟨⟨h.1, by simp [vec]⟩, ih h.2⟩

/-- A nonempty table with a common width and a prescribed property of each row. -/
private theorem table_iff (w : Tape) (c : ProofTape) :
    ¬boundary (pack w c) ∧ rowsOfWidth P (track false (pack w c)).length (pack w c) ↔
      ∃ (m : ℕ) (C : Code m), Encodes C w ∧ ∀ σ ∈ C, P (vec σ) := by
  constructor
  · rintro ⟨ht, h⟩
    let m := (track false (pack w c)).length
    obtain ⟨L, hL, hw⟩ := decode P w c m h
    have hn : L ≠ [] := by
      intro he
      rw [he, List.flatMap_nil] at hw
      rw [← hw] at ht
      exact ht ⟨rfl, rfl⟩
    exact ⟨m, L.toFinset, ⟨L, hn, rfl, hw⟩, by simpa using hL⟩
  · rintro ⟨m, C, ⟨_ | ⟨σ, L⟩, hn, rfl, rfl⟩, h0⟩
    · contradiction
    have hL : ∀ τ ∈ σ :: L, P (vec τ) := by simpa using h0
    have ht : track false (pack ((σ :: L).flatMap incidenceRow) c) = vec σ := by
      rw [List.flatMap_cons, incidence_as_vec, List.append_assoc, List.singleton_append,
        row_bits]
    rw [ht, show (vec σ).length = m by simp [vec]]
    refine ⟨?_, emitted P (σ :: L) hL c⟩
    rw [List.flatMap_cons, incidence_as_vec, List.append_assoc, List.singleton_append]
    cases vec σ <;> simp [pack, boundary, dataSymbol]

/-- The shape test accepts exactly the nonempty tables of incidence rows of nonempty
faces, for every choice of certificate. -/
theorem shape_iff (w : Tape) (c : ProofTape) :
    shape (pack w c) ↔ ∃ (m : ℕ) (C : Code m), Encodes C w ∧ ∅ ∉ C := by
  have h : shape (pack w c) ↔ ¬boundary (pack w c) ∧
      rowsOfWidth (fun l => true ∈ l) (track false (pack w c)).length (pack w c) := by
    constructor
    · rintro ⟨ht, hr⟩
      refine ⟨fun hb => ?_, hr⟩
      rcases w with _ | ⟨_ | _, _⟩
      · exact List.not_mem_nil ht
      · simp [pack, boundary, dataSymbol] at hb
      · simp [pack, boundary, dataSymbol] at hb
    rintro ⟨hn, hr⟩
    exact ⟨((hr.2 _ (List.suffix_refl _) rfl).resolve_left hn).1, hr⟩
  rw [h, table_iff]
  refine exists_congr fun m => exists_congr fun C => and_congr_right fun _ => ?_
  simp only [← List.count_pos_iff, count_vec, Finset.card_pos, Finset.nonempty_iff_ne_empty]
  exact ⟨fun h h0 => h _ h0 rfl, fun h0 σ hs he => h0 (he ▸ hs)⟩

/-- This bounded-sparsity test permits empty codewords, including tables of width zero. -/
theorem sparseShape_iff (k : ℕ) (w : Tape) (c : ProofTape) :
    sparseShape k (pack w c) ↔ ∃ (m : ℕ) (C : Code m), Encodes C w ∧ C.IsSparse k := by
  simpa only [sparseShape, rowsOfWidth, Code.IsSparse, count_vec] using
    table_iff (fun l => l.count true ≤ k) w c

end NeuralCodes.OrderCert
