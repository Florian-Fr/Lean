module

public import ValuedNecklaces.Defs
public import ValuedNecklaces.Intervals
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Logic.Equiv.Fintype

/-!
# Universal splittings and walks of bisections

Section 4.3 and Proposition 4.12 of arXiv:2612.09956. The bisection of the beads with the first part
`A` is `side A`. A flipping sequence of fair bisections with at most `r` cuts contains, for every
valuation of the beads, a fair bisection that is envy-free up to one bead
(`IsFairFlippingSequence.exists_isEF1`). The least number `r` for which a necklace has such a
sequence is `cutNumber`, the parameter `cut(N)` of the paper.
-/

@[expose] public section

noncomputable section

open Finset TopComb.FairDivision TopComb.Necklace

namespace ValuedNecklaces

variable {n m r : ℕ} {κ : Type*} [DecidableEq κ] {b : Fin n → κ} {x y : ℕ → Fin n}

/-! ### Bisections given by the first part -/

/-- The bisection of the beads into `A` and the complement of `A`. -/
def side (A : Finset (Fin n)) : Fin n → Fin 2 := fun e => if e ∈ A then 0 else 1

@[simp] theorem bundle_side_zero (A : Finset (Fin n)) : bundle (side A) 0 = A := by
  ext e
  rw [mem_bundle, side]
  split_ifs with h <;> simp [h]

@[simp] theorem bundle_side_one (A : Finset (Fin n)) : bundle (side A) 1 = Aᶜ := by
  ext e
  rw [mem_bundle, side, mem_compl]
  split_ifs with h <;> simp [h]

theorem side_bundle_zero (p : Fin n → Fin 2) : side (bundle p 0) = p := by
  ext e
  rw [side]
  split_ifs with h
  · rw [mem_bundle.1 h]
  · have h : p e ≠ 0 := fun h' => h (mem_bundle.2 h')
    have := Fin.val_ne_of_ne h
    have := (p e).2
    simp only [Fin.val_zero, Fin.val_one] at *
    omega

theorem isFair_side_iff {A : Finset (Fin n)} :
    IsFair b (side A) ↔ ∀ c, #{e ∈ A | b e = c} = #{e ∈ Aᶜ | b e = c} := by
  refine ⟨fun h c => by simpa using h c 0 1, fun h c => ?_⟩
  simp only [Fin.forall_fin_two, bundle_side_zero, bundle_side_one]
  exact ⟨⟨trivial, h c⟩, (h c).symm, trivial⟩

/-- A fair bisection contains half of the beads of each color in its first part. -/
theorem IsFair.two_mul_card {A : Finset (Fin n)} (h : IsFair b (side A)) (c : κ) :
    2 * #{e ∈ A | b e = c} = #{e | b e = c} := by
  simpa using h.card_mul c 0

/-! ### Flipping sequences of beads -/

theorem flipSet_eq_image {X : Type*} [DecidableEq X] {m i : ℕ} (hi : i ≤ m) (x y : ℕ → X) :
    flipSet m x y i = (range m).image fun j => if j < i then y j else x j := by
  ext e
  simp only [mem_flipSet, mem_image, mem_range]
  constructor
  · rintro (⟨j, hj, h⟩ | ⟨j, hj, hjm, h⟩)
    · exact ⟨j, hj.trans_le hi, by rwa [ite_eq_left hj]⟩
    · exact ⟨j, hjm, by rwa [ite_eq_right (not_lt.2 hj)]⟩
  · rintro ⟨j, hj, h⟩
    split_ifs at h with hji
    · exact Or.inl ⟨j, hji, h⟩
    · exact Or.inr ⟨j, not_lt.1 hji, hj, h⟩

/-- The numbers of the elements of a color in the sets of a flipping sequence. -/
theorem card_filter_flipSet {X : Type*} [DecidableEq X] {m i : ℕ} {x y : ℕ → X}
    (h : IsFlipMatching m x y) (hi : i ≤ m) (P : X → Prop) [DecidablePred P] :
    #{e ∈ flipSet m x y i | P e} = #{j ∈ range m | P (if j < i then y j else x j)} := by
  rw [flipSet_eq_image hi, filter_image, card_image_of_injOn]
  intro j hj j' hj' hjj
  have hj := mem_range.1 (mem_filter.1 (mem_coe.1 hj)).1
  have hj' := mem_range.1 (mem_filter.1 (mem_coe.1 hj')).1
  dsimp only at hjj
  split_ifs at hjj
  exacts [h.right hj hj' hjj, absurd hjj.symm (h.ne _ hj' _ hj), absurd hjj (h.ne _ hj _ hj'),
    h.left hj hj' hjj]

theorem card_flipSet {X : Type*} [DecidableEq X] {m i : ℕ} {x y : ℕ → X}
    (h : IsFlipMatching m x y) (hi : i ≤ m) : #(flipSet m x y i) = m := by
  simpa using card_filter_flipSet h hi fun _ => True

/-- The second set of a bisection of a flipping sequence of all beads is the complement of the first
one. -/
theorem compl_flipSet (h : IsFlipMatching m x y) (hn : n = 2 * m) {i : ℕ} (hi : i ≤ m) :
    (flipSet m x y i)ᶜ = flipSet m y x i := by
  refine (eq_of_subset_of_card_le
    (fun e he => mem_compl.2 (disjoint_left.1 (h.disjoint hi).symm he)) ?_).symm
  rw [card_compl, card_flipSet h hi, card_flipSet h.symm hi, Fintype.card_fin]
  omega

/-- All bisections of a flipping sequence are fair if and only if the beads of each pair have the
same color (Section 4.3 of arXiv:2612.09956). -/
theorem forall_isFair_iff (h : IsFlipMatching m x y) (hn : n = 2 * m) :
    (∀ i ≤ m, IsFair b (side (flipSet m x y i))) ↔ ∀ i < m, b (x i) = b (y i) := by
  constructor
  · intro hf i hi
    obtain ⟨D, h1, h2, h3, h4⟩ := h.exists_step hi
    have h5 := (hf i hi.le).two_mul_card (b (x i))
    have h6 := (hf (i + 1) hi).two_mul_card (b (x i))
    rw [h3, filter_insert, ite_eq_left rfl, card_insert_of_notMem (by simp [h1])] at h5
    rw [h4, filter_insert] at h6
    by_contra hne
    rw [ite_eq_right (Ne.symm hne)] at h6
    omega
  · intro hb i hi
    rw [isFair_side_iff]
    intro c
    rw [compl_flipSet h hn hi, card_filter_flipSet h hi, card_filter_flipSet h.symm hi]
    congr 1
    refine filter_congr fun j hj => ?_
    have := hb j (mem_range.1 hj)
    split_ifs <;> rw [this]

/-- The elements `x 0, …, x (m - 1)`, `y 0, …, y (m - 1)` are the beads of a necklace with the
colors `b`, and they give **a flipping sequence of fair bisections with at most `r` cuts**
(Section 4.3 of arXiv:2612.09956). -/
structure IsFairFlippingSequence (b : Fin n → κ) (r m : ℕ) (x y : ℕ → Fin n) : Prop where
  /-- The elements are different. -/
  matching : IsFlipMatching m x y
  /-- Every bead belongs to one of the pairs. -/
  card : n = 2 * m
  /-- All bisections are fair. -/
  fair : ∀ i ≤ m, IsFair b (side (flipSet m x y i))
  /-- All bisections have at most `r` cuts. -/
  cuts : ∀ i ≤ m, numCuts (side (flipSet m x y i)) ≤ r

/-- **The parameter `cut(N)`** (Section 4.3 of arXiv:2612.09956): the least number `r` such that the
necklace with the colors `b` has a flipping sequence of fair bisections with at most `r` cuts. -/
def cutNumber (b : Fin n → κ) : ℕ := sInf {r | ∃ m x y, IsFairFlippingSequence b r m x y}

theorem IsFairFlippingSequence.mono {r' : ℕ} (h : IsFairFlippingSequence b r m x y) (hr : r ≤ r') :
    IsFairFlippingSequence b r' m x y :=
  ⟨h.matching, h.card, h.fair, fun i hi => (h.cuts i hi).trans hr⟩

/-- **Universality** (Section 4.3 of arXiv:2612.09956): a flipping sequence of fair bisections
with at most `r` cuts contains, for every valuation, a fair bisection that is envy-free up to one
bead. -/
theorem IsFairFlippingSequence.exists_isEF1 (h : IsFairFlippingSequence b r m x y) {v : Fin n → ℝ}
    (hv : 0 ≤ v) : ∃ i ≤ m, IsEF1 v (bundle (side (flipSet m x y i))) := by
  obtain ⟨i, hi, hEF⟩ := lemma_4_1 hv h.matching
  refine ⟨i, hi, ?_⟩
  convert hEF using 1
  funext j
  revert j
  rw [Fin.forall_fin_two]
  refine ⟨bundle_side_zero _, ?_⟩
  rw [bundle_side_one, compl_flipSet h.matching h.card hi]
  rfl

theorem numCuts_le_length {α : Type*} [DecidableEq α] (p : Fin n → α) : numCuts p ≤ n :=
  (card_le_univ _).trans_eq (Fintype.card_fin n)

/-- A nonempty necklace in which every color occurs an even number of times has a flipping sequence
of fair bisections. -/
theorem exists_isFairFlippingSequence (hn : 0 < n) (hb : ∀ c, 2 ∣ #{e | b e = c}) :
    ∃ m x y, IsFairFlippingSequence b n m x y := by
  obtain ⟨p, hp, -⟩ := exists_isFair_isEF1 two_pos b hb (fun _ => (0 : ℝ)) le_rfl
  -- a bijection between the two parts that preserves the colors
  have he : ∀ c, Nonempty ({e : bundle p 0 // b e = c} ≃ {e : bundle p 1 // b e = c}) := fun c => by
    have key : ∀ i, Fintype.card {e : bundle p i // b e = c} = #{e ∈ bundle p i | b e = c} :=
      fun i => by
        rw [Fintype.card_subtype, ← card_map (Function.Embedding.subtype _)]
        congr 1
        ext e
        simp [and_comm]
    exact ⟨Fintype.equivOfCardEq (by rw [key, key]; exact hp c 0 1)⟩
  let e : bundle p 0 ≃ bundle p 1 := Equiv.ofFiberEquiv (f := fun e => b e) (g := fun e => b e)
    fun c => (he c).some
  have hecol : ∀ a, b (e a) = b a := fun a =>
    Equiv.ofFiberEquiv_map (f := fun e : bundle p 0 => b e) (g := fun e : bundle p 1 => b e)
      (fun c => (he c).some) a
  have hcard : n = 2 * #(bundle p 0) := by
    have h1 : #(bundle p 0) = #(bundle p 1) := card_eq_of_equiv e
    have h2 : bundle p 1 = (bundle p 0)ᶜ := by
      rw [← bundle_side_one, side_bundle_zero]
    have h3 := card_compl (bundle p 0)
    have h4 := card_le_univ (bundle p 0)
    rw [Fintype.card_fin] at h3 h4
    rw [h2] at h1
    omega
  set m := #(bundle p 0)
  let f : Fin m → bundle p 0 := (bundle p 0).equivFin.symm
  have hf : Function.Injective f := (bundle p 0).equivFin.symm.injective
  let x : ℕ → Fin n := fun j => if h : j < m then f ⟨j, h⟩ else ⟨0, hn⟩
  let y : ℕ → Fin n := fun j => if h : j < m then e (f ⟨j, h⟩) else ⟨0, hn⟩
  have hx : ∀ j (h : j < m), x j = f ⟨j, h⟩ := fun j h => dite_eq_left h
  have hy : ∀ j (h : j < m), y j = e (f ⟨j, h⟩) := fun j h => dite_eq_left h
  have hmatch : IsFlipMatching m x y := by
    refine ⟨fun j hj j' hj' h => ?_, fun j hj j' hj' h => ?_, fun j hj j' hj' h => ?_⟩
    · rw [hx j hj, hx j' hj'] at h
      exact congrArg Fin.val (hf (Subtype.ext h))
    · rw [hy j hj, hy j' hj'] at h
      exact congrArg Fin.val (hf (e.injective (Subtype.ext h)))
    · rw [hx j hj, hy j' hj'] at h
      have h1 := mem_bundle.1 (f ⟨j, hj⟩).2
      have h2 := mem_bundle.1 (e (f ⟨j', hj'⟩)).2
      rw [← h, h1] at h2
      exact absurd h2 (by decide)
  refine ⟨m, x, y, hmatch, hcard, (forall_isFair_iff hmatch hcard).2 fun i hi => ?_,
    fun i _ => numCuts_le_length _⟩
  rw [hx i hi, hy i hi, hecol]

/-- The parameter `cut(N)` is attained, and it is at most `r` if and only if there is a flipping
sequence of fair bisections with at most `r` cuts. -/
theorem cutNumber_le_iff (hn : 0 < n) (hb : ∀ c, 2 ∣ #{e | b e = c}) :
    cutNumber b ≤ r ↔ ∃ m x y, IsFairFlippingSequence b r m x y := by
  refine ⟨fun h => ?_, fun h => Nat.sInf_le h⟩
  obtain ⟨m, x, y, h'⟩ := Nat.sInf_mem (s := {r | ∃ m x y, IsFairFlippingSequence b r m x y})
    ⟨n, exists_isFairFlippingSequence hn hb⟩
  exact ⟨m, x, y, h'.mono h⟩

/-! ### Walks in the flip graph -/

/-- **The flip graph** `𝒢_r(N)` (Section 4.7 of arXiv:2612.09956): its vertices are the fair
bisections with at most `r` cuts, and two bisections are adjacent if they differ by a flip of two
beads of the same color. -/
def flipGraph (b : Fin n → κ) (r : ℕ) :
    SimpleGraph {p : Fin n → Fin 2 // IsFair b p ∧ numCuts p ≤ r} where
  Adj p q := ∃ e₁ e₂, b e₁ = b e₂ ∧ p.1 e₁ ≠ p.1 e₂ ∧ q.1 = p.1 ∘ Equiv.swap e₁ e₂
  symm := ⟨by
    rintro p q ⟨e₁, e₂, hb, hne, hq⟩
    refine ⟨e₁, e₂, hb, ?_, ?_⟩
    · simpa [hq] using hne.symm
    · rw [hq]
      funext e
      simp⟩
  loopless := ⟨by
    rintro p ⟨e₁, e₂, hb, hne, hq⟩
    exact hne (by simpa using congrFun hq e₁)⟩

/-- An edge of the flip graph is a flip. -/
theorem isFlip_of_adj {p q : Fin n → Fin 2} {e₁ e₂ : Fin n} (hne : p e₁ ≠ p e₂)
    (hq : q = p ∘ Equiv.swap e₁ e₂) :
    IsFlip (bundle p 0) (bundle p 1) (bundle q 0) (bundle q 1) := by
  wlog h1 : p e₁ = 0 generalizing e₁ e₂
  · have h2 : p e₁ = 1 := by omega
    exact this hne.symm (by rw [hq, Equiv.swap_comm]) (by omega)
  have h2 : p e₂ = 1 := by omega
  have hdisj : Disjoint (bundle p 0) (bundle p 1) := disjoint_left.2 fun e h h' => by
    rw [mem_bundle] at h h'
    exact absurd (h.symm.trans h') (by decide)
  convert isFlip_of_mem hdisj (mem_bundle.2 h1) (mem_bundle.2 h2) using 1
  all_goals
    ext e
    rw [mem_bundle, hq, Function.comp_apply, mem_insert, mem_erase, mem_bundle]
    rcases eq_or_ne e e₁ with rfl | h3
    · simp [h1, h2, ne_of_apply_ne p hne]
    rcases eq_or_ne e e₂ with rfl | h4
    · simp [h1, h2, h3]
    · simp [Equiv.swap_apply_of_ne_of_ne h3 h4, h3, h4]

/-- **Proposition 4.12** of arXiv:2612.09956: if the flip graph `𝒢_r(N)` contains a walk from a
bisection `(A, B)` to `(B, A)`, then for every valuation there is a fair bisection with at most `r`
cuts that is envy-free up to one bead. -/
theorem proposition_4_12 {p q : {p : Fin n → Fin 2 // IsFair b p ∧ numCuts p ≤ r}}
    (w : (flipGraph b r).Walk p q) (h0 : bundle q.1 0 = bundle p.1 1)
    (h1 : bundle q.1 1 = bundle p.1 0) {v : Fin n → ℝ} (hv : 0 ≤ v) :
    ∃ s : Fin n → Fin 2, IsFair b s ∧ numCuts s ≤ r ∧ IsEF1 v (bundle s) := by
  obtain ⟨i, -, hi⟩ := exists_isEF1_of_walk hv (m := w.length)
    (A := fun i => bundle (w.getVert i).1 0) (B := fun i => bundle (w.getVert i).1 1)
    (fun i hi => by
      obtain ⟨e₁, e₂, -, hne, hq⟩ := w.adj_getVert_succ hi
      exact isFlip_of_adj hne hq) (by simpa using h0) (by simpa using h1)
  refine ⟨(w.getVert i).1, (w.getVert i).2.1, (w.getVert i).2.2, ?_⟩
  convert hi using 1
  funext j
  revert j
  exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩

end ValuedNecklaces
