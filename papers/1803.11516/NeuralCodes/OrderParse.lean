module

public import NeuralCodes.OrderRows

/-!
# Correctness of the two-track encoding in Lemma 5.17

The row predicates separate the data and witness parts of the word, even for malformed
certificates. Suffix lengths recover the order of the free pairs. Conversely, any nonempty
sequence of pairs of faces can be written with at most one delimiter and one symbol per
vertex for each pair.
-/

@[expose] public section

namespace NeuralCodes.OrderCert

/-- Occurrence in the list of pairs is witnessed by a suffix starting at a marker. -/
theorem mem_pairs_iff {w : Word} {p : BitPair} :
    p ∈ pairs w ↔ ∃ s : Word, s <:+ w ∧ pairRow s ∧ tracks s = p := by
  induction w with
  | nil => simp [pairs, pairRow]
  | cons a w ih =>
    rw [pairs]
    split
    next ha =>
      rw [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨s, hs, hm, he⟩)
        · exact ⟨_, List.suffix_refl _, by simp [pairRow, ha], rfl⟩
        · exact ⟨s, hs.trans (List.suffix_cons _ _), hm, he⟩
      · rintro ⟨s, hs, hm, rfl⟩
        rcases List.suffix_cons_iff.mp hs with rfl | hs'
        · exact Or.inl rfl
        · exact Or.inr ⟨s, hs', hm, rfl⟩
    next ha =>
      rw [ih]
      refine exists_congr fun s => and_congr_left fun h => ?_
      rw [List.suffix_cons_iff, or_iff_right]
      rintro rfl
      exact ha (Option.some.inj h.1)

/-- Earlier markers have longer suffixes. This realizes every pairwise order test as
two quantifiers over suffixes. -/
theorem pairwise_pairs_iff (w : Word) (R : BitPair → BitPair → Prop) :
    (pairs w).Pairwise R ↔
      ∀ a : Word, a <:+ w → pairRow a →
        ∀ b : Word, b <:+ w → pairRow b → b.length < a.length → R (tracks a) (tracks b) := by
  induction w with
  | nil => simp [pairs, pairRow]
  | cons x w ih =>
    rw [pairs]
    constructor
    · intro h a ha hma b hb hmb hlt
      have hbw : b <:+ w := by
        rcases List.suffix_cons_iff.mp hb with rfl | h
        · exact (Nat.not_lt_of_ge ha.length_le hlt).elim
        · exact h
      rcases List.suffix_cons_iff.mp ha with rfl | haw
      · rw [ite_eq_left (show x = some none from Option.some.inj hma)] at h
        exact (List.pairwise_cons.mp h).1 _ (mem_pairs_iff.mpr ⟨b, hbw, hmb, rfl⟩)
      · have ht : (pairs w).Pairwise R := by
          split at h
          · exact (List.pairwise_cons.mp h).2
          · exact h
        exact ih.mp ht a haw hma b hbw hmb hlt
    · intro h
      have ht : (pairs w).Pairwise R := ih.mpr fun a ha hma b hb =>
        h a (ha.trans (List.suffix_cons _ _)) hma b (hb.trans (List.suffix_cons _ _))
      split
      next hx =>
        refine List.pairwise_cons.mpr ⟨?_, ht⟩
        intro p hp
        obtain ⟨b, hb, hmb, rfl⟩ := mem_pairs_iff.mp hp
        exact h _ (List.suffix_refl _) (by simp [pairRow, hx]) b
          (hb.trans (List.suffix_cons _ _)) hmb (Nat.lt_succ_of_le hb.length_le)
      next => exact ht

private def hasRow (l : List Bool) (w : Word) : Prop :=
  ∃ s : Word, s <:+ w ∧ inputRow s ∧ track false s = l

private theorem hasRow_cons (l : List Bool) (x : Letter) (t : Word) :
    hasRow l (x :: t) ↔ (inputRow (x :: t) ∧ track false (x :: t) = l) ∨ hasRow l t := by
  constructor
  · rintro ⟨s, hs, hm⟩
    rcases List.suffix_cons_iff.mp hs with rfl | hs
    · exact Or.inl hm
    · exact Or.inr ⟨s, hs, hm⟩
  · rintro (hm | ⟨s, hs, hm⟩)
    · exact ⟨_, List.suffix_refl _, hm⟩
    · exact ⟨s, hs.trans (List.suffix_cons _ _), hm⟩

private theorem hasRow_skip (l : List Bool) (c : ProofTape) (t : Word) :
    hasRow l (c.map some ++ t) ↔ hasRow l t := by
  induction c with
  | nil => rfl
  | cons x c ih => simp [hasRow_cons, inputRow, ih]

private def copyBits (b : List Bool) : ProofTape := b.map fun x => some (x, x)

private theorem copied (b : List Bool) (t : Word) :
    bits ((copyBits b).map some ++ none :: t) = b.map fun x => (x, x) := by
  induction b with
  | nil => rfl
  | cons x b ih =>
    change (x, x) :: bits ((copyBits b).map some ++ none :: t) = _
    rw [ih, List.map_cons]

variable {m : ℕ}

private theorem pack_cons (σ : Finset (Fin m)) (w : Tape) (c : ProofTape) :
    pack (incidenceRow σ ++ w) c =
      none :: ((copyBits (vec σ)).map some ++ pack w c) := by
  simp only [pack, incidenceRow, vec, copyBits, List.map_append, List.map_ofFn,
    List.append_assoc]
  rfl

private theorem inputRow_list (L : List (Finset (Fin m))) (c : ProofTape)
    (l : List Bool) (h0 : ∅ ∉ L ∨ l ≠ []) :
    hasRow l (pack (L.flatMap incidenceRow) c) ↔ ∃ σ ∈ L, vec σ = l := by
  induction L with
  | nil =>
    have hnil : ¬ hasRow l [] := by simp [hasRow, inputRow]
    have hskip : hasRow l (c.map some) ↔ hasRow l [] := by simpa using hasRow_skip l c []
    change hasRow l (none :: some none :: c.map some) ↔ _
    simp [hasRow_cons, inputRow, bits, hskip, hnil]
  | cons σ L ih =>
    have hL : ∅ ∉ L ∨ l ≠ [] := h0.imp_left fun h he => h (List.mem_cons_of_mem _ he)
    rw [List.flatMap_cons, pack_cons, hasRow_cons, hasRow_skip, ih hL]
    have hb : bits ((copyBits (vec σ)).map some ++ pack (L.flatMap incidenceRow) c) =
        (vec σ).map fun x => (x, x) := copied _ _
    by_cases hn : vec σ = []
    · have hl : l ≠ [] := by
        refine h0.resolve_left ?_
        intro h
        have hm : m = 0 := by simpa [vec] using congrArg List.length hn
        exact h (List.mem_cons.mpr (.inl (Finset.eq_empty_of_forall_notMem
          (fun i _ => by have := i.isLt; omega)).symm))
      rw [hn] at hb
      simp [inputRow, hb, hn, Ne.symm hl]
    simp [inputRow, track, hb, hn, Function.comp_def]

/-- A nonempty track is recovered even if the code contains the empty word. -/
theorem inputRow_iff_nonempty {C : Code m} {w : Tape} (h : Encodes C w)
    (c : ProofTape) (l : List Bool) (hl : l ≠ []) :
    (∃ s : Word, s <:+ pack w c ∧ inputRow s ∧ track false s = l) ↔
      ∃ σ ∈ C, vec σ = l := by
  obtain ⟨L, -, rfl, rfl⟩ := h
  simpa only [hasRow, List.mem_toFinset] using inputRow_list L c l (.inr hl)

/-- All input rows are recovered independently of the certificate. The trailing data
delimiter is followed by a witness marker, so it does not contribute an empty data row. -/
theorem inputRow_iff {C : Code m} {w : Tape} (h : Encodes C w) (h0 : ∅ ∉ C)
    (c : ProofTape) (l : List Bool) :
    (∃ s : Word, s <:+ pack w c ∧ inputRow s ∧ track false s = l) ↔
      ∃ σ ∈ C, vec σ = l := by
  obtain ⟨L, -, rfl, rfl⟩ := h
  simpa only [hasRow, List.mem_toFinset] using
    inputRow_list L c l (.inl (by simpa using h0))

private def column (p : Finset (Fin m) × Finset (Fin m)) (i : Fin m) : Bool × Bool :=
  (decide (i ∈ p.1), decide (i ∈ p.2))

private def emit (p : Finset (Fin m) × Finset (Fin m)) : ProofTape :=
  none :: (List.ofFn (column p)).map some

private theorem emit_length (L : List (Finset (Fin m) × Finset (Fin m))) :
    (L.flatMap emit).length = L.length * (m + 1) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp [emit, Nat.succ_mul, Nat.add_comm]

private theorem bits_segment (bs : List (Bool × Bool)) (t : Word) (ht : bits t = []) :
    bits ((bs.map some).map some ++ t) = bs := by
  induction bs with
  | nil => exact ht
  | cons x bs ih =>
    change x :: bits ((bs.map some).map some ++ t) = _
    rw [ih]

private theorem pairs_segment (bs : List (Bool × Bool)) (t : Word) :
    pairs ((bs.map some).map some ++ t) = pairs t := by
  induction bs with
  | nil => rfl
  | cons x bs ih =>
    change pairs (some (some x) :: ((bs.map some).map some ++ t)) = _
    simpa only [pairs, reduceCtorEq, Option.some.injEq, ite_false] using ih

private theorem emit_pairs (L : List (Finset (Fin m) × Finset (Fin m))) :
    pairs ((L.flatMap emit).map some) = L.map (fun p => (vec p.1, vec p.2)) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have ht : bits ((L.flatMap emit).map some) = [] := by cases L <;> rfl
    rw [List.flatMap_cons, List.map_append, emit, List.map_cons, List.cons_append,
      pairs, ite_eq_left rfl, pairs_segment, ih, List.map_cons]
    simp only [tracks, track, List.tail_cons, bits_segment _ _ ht]
    simp only [List.map_ofFn]
    rfl

private theorem pairs_skip_data (w : Tape) (t : Word) :
    pairs (w.map dataSymbol ++ t) = pairs t := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x <;> simp [dataSymbol, pairs, ih]

/-- Writing each pair on two parallel tracks needs one symbol per vertex and a delimiter.
The separator in `pack` supplies the first delimiter. -/
theorem exists_proofTape (w : Tape) (L : List (Finset (Fin m) × Finset (Fin m)))
    (hn : L ≠ []) :
    ∃ c : ProofTape, c.length ≤ L.length * (m + 1) ∧
      pairs (pack w c) = L.map (fun p => (vec p.1, vec p.2)) := by
  refine ⟨(L.flatMap emit).tail, ?_, ?_⟩
  · rw [List.length_tail, emit_length]
    exact Nat.sub_le _ _
  · have he : some none :: (L.flatMap emit).tail.map some = (L.flatMap emit).map some := by
      cases L with
      | nil => contradiction
      | cons => rfl
    rw [pack, pairs, ite_eq_right (by simp), he, pairs_skip_data, emit_pairs]

end NeuralCodes.OrderCert
