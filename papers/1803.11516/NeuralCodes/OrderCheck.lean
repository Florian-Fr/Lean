module

public import NeuralCodes.CollapseOrder
public import NeuralCodes.OrderParse

/-!
# Verifying ordered free pairs on incidence tapes

Each witness track must occur in the input. Check the converse inclusion, the
surviving vertex and the order of all free pairs using at most two cursors.
-/

@[expose] public section

namespace NeuralCodes.OrderCert

def bitOK (p : BitPair) : Prop :=
  (subBits p.1 p.2 ∧ p.1 ≠ p.2) ∨ (p.1 = p.2 ∧ p.1.count true = 1)

def bitBefore (p q : BitPair) : Prop :=
  p.1 ≠ p.2 ∧ ¬ subBits p.1 q.1 ∧ ¬ subBits p.1 q.2

def present (w : Word) (l : List Bool) : Prop :=
  ∃ s : Word, s <:+ w ∧ inputRow s ∧ track false s = l

def accepts (w : Word) : Prop :=
  (∀ p ∈ pairs w, bitOK p ∧ present w p.1 ∧ present w p.2) ∧
  (∀ l, present w l → ∃ p ∈ pairs w, l = p.1 ∨ l = p.2) ∧
  (∃ p ∈ pairs w, p.1 = p.2) ∧ (pairs w).Pairwise bitBefore

theorem subBits_antisymm (a b : List Bool) : subBits a b ∧ subBits b a ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [subBits]
  | cons i a ih =>
    cases b with
    | nil => simp [subBits]
    | cons j b =>
      simp only [subBits, List.cons.injEq, ← ih]
      cases i <;> cases j <;> simp

variable {m : ℕ}

private theorem subBits_ofFn (f g : Fin m → Bool) :
    subBits (List.ofFn f) (List.ofFn g) ↔ ∀ i, f i = true → g i = true := by
  induction m with
  | zero => simp [subBits]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, subBits, ih, Fin.forall_fin_succ]

theorem subBits_vec (s t : Finset (Fin m)) : subBits (vec s) (vec t) ↔ s ⊆ t := by
  simp [vec, subBits_ofFn, Finset.subset_iff]

theorem vec_eq (s t : Finset (Fin m)) : vec s = vec t ↔ s = t := by
  rw [← subBits_antisymm, subBits_vec, subBits_vec, le_antisymm_iff]

theorem count_vec (s : Finset (Fin m)) : (vec s).count true = s.card := by
  simp [vec, List.count_ofFn]

def row (p : Entry (Fin m)) : BitPair := (vec p.1, vec p.2)

theorem bitOK_row (p : Entry (Fin m)) : bitOK (row p) ↔ OK p := by
  simp only [row, bitOK, OK, subBits_vec, ne_eq, vec_eq, count_vec,
    Finset.ssubset_iff_subset_ne]

theorem bitBefore_row (p q : Entry (Fin m)) :
    bitBefore (row p) (row q) ↔ Before p q := by
  simp only [bitBefore, Before, row, subBits_vec, ne_eq, vec_eq]

variable {C : Code m} {w : Tape} {c : ProofTape}

private theorem present_vec (h : Encodes C w) (h0 : ∅ ∉ C) (s : Finset (Fin m)) :
    present (pack w c) (vec s) ↔ s ∈ C := by
  rw [present, inputRow_iff h h0]
  simp [vec_eq]

private theorem decode (h : Encodes C w) (h0 : ∅ ∉ C)
    (ha : accepts (pack w c)) : ∃ L : List (Entry (Fin m)), L.map row = pairs (pack w c) := by
  suffices aux : ∀ M : List BitPair, (∀ p ∈ M, present (pack w c) p.1 ∧ present (pack w c) p.2) →
      ∃ L : List (Entry (Fin m)), L.map row = M from aux _ fun p hp => (ha.1 p hp).2
  intro M
  induction M with
  | nil => exact fun _ => ⟨[], rfl⟩
  | cons p M ih =>
    rw [List.forall_mem_cons]
    rintro ⟨⟨h₁, h₂⟩, ht⟩
    obtain ⟨s, -, hs⟩ := (inputRow_iff h h0 c p.1).mp h₁
    obtain ⟨t, -, ht'⟩ := (inputRow_iff h h0 c p.2).mp h₂
    obtain ⟨L, rfl⟩ := ih ht
    exact ⟨(s,t) :: L, by simp [row, hs, ht']⟩

private theorem exists_map {α β : Type} {l : List α} {f : α → β} {P : β → Prop} :
    (∃ y ∈ l.map f, P y) ↔ ∃ x ∈ l, P (f x) := by simp

private theorem accepts_iff_valid (h : Encodes C w) (h0 : ∅ ∉ C)
    (L : List (Entry (Fin m))) (hp : pairs (pack w c) = L.map row) :
    accepts (pack w c) ↔ Valid C L := by
  rw [accepts, hp, List.forall_mem_map, List.pairwise_map, Valid]
  simp only [bitOK_row, bitBefore_row, exists_map]
  simp only [row, present_vec h h0, vec_eq]
  have key : (∀ l, present (pack w c) l → ∃ p ∈ L, l = vec p.1 ∨ l = vec p.2) ↔
      ∀ σ ∈ C, ∃ p ∈ L, σ = p.1 ∨ σ = p.2 := by
    constructor
    · intro H σ hσ
      simpa [vec_eq] using H (vec σ) ((present_vec h h0 _).mpr hσ)
    · intro H l hl
      obtain ⟨σ, hσ, rfl⟩ := (inputRow_iff h h0 c l).mp hl
      simpa [vec_eq] using H σ hσ
  rw [key]

theorem input_length (h : Encodes C w) : C.card * (m+1) ≤ w.length := by
  obtain ⟨L, -, rfl, rfl⟩ := h
  have he : (L.flatMap incidenceRow).length = L.length * (m+1) := by
    induction L with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul]
      simp [incidenceRow, add_comm]
  rw [he]
  exact Nat.mul_le_mul_right _ (List.toFinset_card_le L)

/-- Soundness does not require a bound on the supplied certificate. -/
theorem sound_on_table {K : PreAbstractSimplicialComplex (Fin m)}
    (h : Encodes C w) (hF : ∀ σ, σ ∈ K ↔ σ ∈ C) (ha : accepts (pack w c)) :
    PaperCollapsible K := by
  have h0 : ∅ ∉ C := fun he => (K.isRelLowerSet_faces ((hF _).mpr he)).1.ne_empty rfl
  obtain ⟨L, hL⟩ := decode h h0 ha
  exact (proposition_B_2 K).mpr ((collapsible_iff hF).mpr
    ⟨L, (accepts_iff_valid h h0 L hL.symm).mp ha⟩)

/-- **Lemma 5.17.** On explicit incidence tables, a certificate at most as long as
the input suffices. No certificate can certify a noncollapsible complex. -/
theorem accepts_iff_collapsible {K : PreAbstractSimplicialComplex (Fin m)}
    (h : Encodes C w) (hF : ∀ σ, σ ∈ K ↔ σ ∈ C) :
    (∃ c : ProofTape, c.length ≤ w.length ∧ accepts (pack w c)) ↔ PaperCollapsible K := by
  have h0 : ∅ ∉ C := fun he =>
    ((K.isRelLowerSet_faces ((hF _).mpr he)).1.ne_empty rfl)
  rw [proposition_B_2, collapsible_iff hF]
  constructor
  · rintro ⟨c, -, ha⟩
    obtain ⟨L, hL⟩ := decode h h0 ha
    exact ⟨L, (accepts_iff_valid h h0 L hL.symm).mp ha⟩
  · rintro ⟨L, hl⟩
    have hn : L ≠ [] := by
      obtain ⟨p, hp, -⟩ := hl.2.2.1
      exact List.ne_nil_of_mem hp
    obtain ⟨c, hc, he⟩ := exists_proofTape w L hn
    exact ⟨c, hc.trans ((Nat.mul_le_mul_right _ hl.length_le).trans (input_length h)),
      (accepts_iff_valid h h0 L he).mpr hl⟩

end NeuralCodes.OrderCert
