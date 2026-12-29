module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.Rank.Finite
public import Mathlib.Data.Set.Card
public import Mathlib.Order.SymmDiff

/-! # Exchangeable sets for two disjoint bases of a matroid

Let `B₁` and `B₂` be two disjoint bases of a matroid and let `S` be a set with
`|B₁ ∩ S| < |B₂ ∩ S|`. There are an element `t ∈ B₁ \ S` and a set `X` with `t ∈ X ⊆ S ∪ {t}` such
that `B₁ ∆ X` and `B₂ ∆ X` are bases (`exists_exchangeable_set`). The set `X` is the vertex set of
a shortest closed walk through `t` in the exchange graph of the two bases.

* `isBase_sdiff_union_image`: a family of exchanges at one base can be carried out at the same time
  if its exchange matrix is triangular.
* `exists_walk_without_chords`: a shortest closed walk has no chords except for those that end at
  its starting point.

## References

* H. Akrami, S. Liu, R. Raj, L. A. Végh, *Matroids are Equitable*, arXiv:2507.12100.
-/

@[expose] public section

namespace TopComb

namespace EquitableBases

open Set
open scoped symmDiff

variable {α : Type*} {M : Matroid α}

/-- **Triangular exchanges.** Let `B` be a base, let `x i ∈ B` and `y i ∉ B` for `i < k`, and
suppose that `x i` lies in the fundamental circuit of `y i`, but not in that of `y j` for `j > i`.
Then all elements `x i` can be exchanged with the elements `y i` at the same time. This is the
second part of Theorem 2.4 of arXiv:2507.12100 (H. Akrami, S. Liu, R. Raj, L. A. Végh), quoted
there from A. Schrijver's book, with an order of the edges in place of the uniqueness of the
perfect matching. -/
theorem isBase_sdiff_union_image {B : Set α} (hB : M.IsBase B) {k : ℕ} {x y : ℕ → α}
    (hx : ∀ i < k, x i ∈ B) (hy : ∀ i < k, y i ∈ M.E \ B)
    (hxy : ∀ i < k, x i ∈ M.fundCircuit (y i) B)
    (hn : ∀ i j, i < j → j < k → x i ∉ M.fundCircuit (y j) B) :
    M.IsBase ((B \ x '' Iio k) ∪ y '' Iio k) := by
  suffices h : ∀ m ≤ k, M.IsBase ((B \ x '' Iio m) ∪ y '' Iio m) from h k le_rfl
  intro m
  induction m with
  | zero => simpa using hB
  | succ m ih =>
    intro hm
    have hm' : m < k := hm
    have ih := ih hm'.le
    set A := (B \ x '' Iio m) ∪ y '' Iio m with hA
    have hC := hB.fundCircuit_isCircuit (hy m hm').1 (hy m hm').2
    have hCA : M.fundCircuit (y m) B ⊆ insert (y m) A := by
      intro c hc
      rcases M.fundCircuit_subset_insert (y m) B hc with rfl | hcB
      · exact mem_insert _ _
      · refine mem_insert_of_mem _ (Or.inl ⟨hcB, ?_⟩)
        rintro ⟨i, hi, rfl⟩
        exact hn i m hi hm' hc
    have hyA : y m ∉ A := by
      rintro (h | ⟨i, hi, h⟩)
      · exact (hy m hm').2 h.1
      · exact hn i m hi hm' (h ▸ hxy i ((show i < m from hi).trans hm'))
    have hxA : x m ∈ A := by
      refine Or.inl ⟨hx m hm', ?_⟩
      rintro ⟨i, hi, h⟩
      exact hn i m hi hm' (h ▸ hxy m hm')
    have h1 : x m ∈ M.fundCircuit (y m) A :=
      hC.eq_fundCircuit_of_subset ih.indep hCA ▸ hxy m hm'
    rw [ih.indep.mem_fundCircuit_iff (by rw [ih.closure_eq]; exact (hy m hm').1) hyA] at h1
    convert ih.exchange_isBase_of_indep' hxA hyA h1 using 1
    have hne : ∀ i < m, y i ≠ x m := fun i hi h =>
      (hy i (hi.trans hm')).2 (h ▸ hx m hm')
    have hne' : y m ≠ x m := fun h => (hy m hm').2 (h ▸ hx m hm')
    ext c
    simp only [hA, mem_union, mem_sdiff, mem_image, mem_Iio, Nat.lt_succ_iff_lt_or_eq,
      mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (⟨h2, h3⟩ | ⟨i, hi | rfl, rfl⟩)
      · refine ⟨Or.inr (Or.inl ⟨h2, fun ⟨i, hi, h⟩ => h3 ⟨i, Or.inl hi, h⟩⟩), fun h => ?_⟩
        exact h3 ⟨m, Or.inr rfl, h.symm⟩
      · exact ⟨Or.inr (Or.inr ⟨i, hi, rfl⟩), hne i hi⟩
      · exact ⟨Or.inl rfl, hne'⟩
    · rintro ⟨rfl | ⟨h2, h3⟩ | ⟨i, hi, rfl⟩, h4⟩
      · exact Or.inr ⟨m, Or.inr rfl, rfl⟩
      · refine Or.inl ⟨h2, ?_⟩
        rintro ⟨i, hi | rfl, h⟩
        · exact h3 ⟨i, hi, h⟩
        · exact h4 h.symm
      · exact Or.inr ⟨i, Or.inl hi, rfl⟩

section Walks

/-- A closed walk of length `n` from `t` to `t` along `r` whose inner vertices lie in `S`. -/
structure IsClosedWalk (r : α → α → Prop) (S : Set α) (t : α) (n : ℕ) (f : ℕ → α) : Prop where
  pos : 0 < n
  start : f 0 = t
  finish : f n = t
  step : ∀ i < n, r (f i) (f (i + 1))
  mem : ∀ i, 0 < i → i < n → f i ∈ S

/-- A shortest closed walk through `t` has no chords `f i → f j` with `i + 1 < j`, except possibly
from its first to its last vertex. -/
theorem exists_walk_without_chords {r : α → α → Prop} {S : Set α} {t : α} {n : ℕ} {f : ℕ → α}
    (h : IsClosedWalk r S t n f) : ∃ n f, IsClosedWalk r S t n f ∧
      ∀ i j, i + 1 < j → j ≤ n → (i ≠ 0 ∨ j ≠ n) → ¬ r (f i) (f j) := by
  classical
  have hex : ∃ n, ∃ f, IsClosedWalk r S t n f := ⟨n, f, h⟩
  obtain ⟨g, hg⟩ := Nat.find_spec hex
  refine ⟨_, g, hg, fun i j hij hj hne hr => ?_⟩
  set N := Nat.find hex
  have hlt : N - (j - i - 1) < N := by lia
  refine Nat.find_min hex hlt ⟨fun k => if k ≤ i then g k else g (k + (j - i - 1)), ?_⟩
  refine ⟨by lia, ?_, ?_, ?_, ?_⟩
  · simpa using hg.start
  · rw [ite_eq_right (by lia), ← hg.finish]
    congr 1
    lia
  · intro k hk
    rcases lt_trichotomy k i with h1 | rfl | h1
    · rw [ite_eq_left h1.le, ite_eq_left (by lia)]
      exact hg.step k (by lia)
    · rw [ite_eq_left le_rfl, ite_eq_right (by lia)]
      convert hr using 2
      lia
    · rw [ite_eq_right (by lia), ite_eq_right (by lia)]
      convert hg.step (k + (j - i - 1)) (by lia) using 2
      lia
  · intro k hk0 hk
    split_ifs with h1
    · exact hg.mem k hk0 (by lia)
    · exact hg.mem _ (by lia) (by lia)

/-- A path inside `S` and two edges at `t` form a closed walk through `t`. -/
theorem exists_isClosedWalk {r : α → α → Prop} {S : Set α} {t x y : α}
    (hyx : Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ r a b) y x) (hy : y ∈ S)
    (hty : r t y) (hxt : r x t) : ∃ n f, IsClosedWalk r S t n f := by
  have h : ∃ n, ∃ f : ℕ → α, f 0 = y ∧ f n = x ∧ (∀ i < n, r (f i) (f (i + 1))) ∧
      ∀ i ≤ n, f i ∈ S := by
    clear hxt
    induction hyx with
    | refl => exact ⟨0, fun _ => y, rfl, rfl, by simp, fun _ _ => hy⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, f, h0, hn, h1, h2⟩ := ih
      refine ⟨n + 1, fun i => if i ≤ n then f i else c, by simpa using h0, by simp, ?_, ?_⟩
      · intro i hi
        dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h3 | rfl
        · rw [ite_eq_left h3.le, ite_eq_left (by lia)]
          exact h1 i h3
        · rw [ite_eq_left le_rfl, ite_eq_right (by lia), hn]
          exact hbc.2.2
      · intro i _
        dsimp only
        split_ifs with h3
        · exact h2 i h3
        · exact hbc.2.1
  obtain ⟨n, f, h0, hn, h1, h2⟩ := h
  refine ⟨n + 2, fun i => if i = 0 ∨ n + 1 < i then t else f (i - 1), by lia, by simp, by simp,
    ?_, ?_⟩
  · intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simpa [h0] using hty
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h3 | rfl
      · rw [ite_eq_right (by lia), ite_eq_right (by lia)]
        convert h1 (i - 1) (by lia) using 2
        lia
      · rw [ite_eq_right (by lia), ite_eq_left (by lia)]
        simpa [hn] using hxt
  · intro i hi0 hi
    rw [ite_eq_right (by lia)]
    exact h2 _ (by lia)

end Walks

/-- The edges of the exchange graph of two bases: `a → b` if one of the bases contains `a`, the
other one contains `b`, and `a` can be replaced by `b` in the base of `a`. -/
def ExchangeEdge (M : Matroid α) (B₁ B₂ : Set α) (a b : α) : Prop :=
  (a ∈ B₁ ∧ b ∈ B₂ ∧ a ∈ M.fundCircuit b B₁) ∨ (a ∈ B₂ ∧ b ∈ B₁ ∧ a ∈ M.fundCircuit b B₂)

/-- The condition on fundamental circuits in `ExchangeEdge` says that the exchange gives a base. -/
theorem mem_fundCircuit_iff_isBase {B : Set α} (hB : M.IsBase B) {a b : α} (ha : a ∈ B)
    (hb : b ∈ M.E \ B) : a ∈ M.fundCircuit b B ↔ M.IsBase (insert b (B \ {a})) := by
  have hab : b ≠ a := fun h => hb.2 (h ▸ ha)
  rw [hB.indep.mem_fundCircuit_iff (by rw [hB.closure_eq]; exact hb.1) hb.2,
    ← insert_sdiff_singleton_comm hab]
  exact ⟨fun h => hB.exchange_isBase_of_indep hb.2 h, fun h => h.indep⟩

/-- **Closed walks and exchangeable sets.** If the exchange graph of two disjoint bases `B₁`, `B₂`
contains a closed walk through `t ∈ B₁` whose other vertices lie in `S`, then there is a set `X`
with `t ∈ X ⊆ S ∪ {t}` such that `B₁ ∆ X` and `B₂ ∆ X` are bases. Lemma 3.2 of arXiv:2507.12100
(H. Akrami, S. Liu, R. Raj, L. A. Végh). -/
theorem exists_exchangeable_set_of_walk {B₁ B₂ : Set α} (h₁ : M.IsBase B₁) (h₂ : M.IsBase B₂)
    (hd : Disjoint B₁ B₂) {S : Set α} {t : α} (ht : t ∈ B₁) {n : ℕ} {f : ℕ → α}
    (hf : IsClosedWalk (ExchangeEdge M B₁ B₂) S t n f) :
    ∃ X, t ∈ X ∧ X ⊆ insert t S ∧ X ⊆ B₁ ∪ B₂ ∧ M.IsBase (B₁ ∆ X) ∧ M.IsBase (B₂ ∆ X) := by
  obtain ⟨n, f, hf, hc⟩ := exists_walk_without_chords hf
  have hd1 {a : α} (h : a ∈ B₁) : a ∉ B₂ := fun h' => hd.le_bot ⟨h, h'⟩
  have hd2 {a : α} (h : a ∈ B₂) : a ∉ B₁ := fun h' => hd.le_bot ⟨h', h⟩
  have hpar : ∀ i ≤ n, (Even i → f i ∈ B₁) ∧ (¬ Even i → f i ∈ B₂) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨fun _ => hf.start ▸ ht, fun h => absurd Even.zero h⟩
    | succ i ih =>
      intro hi
      have ih := ih (by lia)
      rw [Nat.even_add_one, not_not]
      rcases hf.step i (by lia) with h | h
      · exact ⟨fun hi' => absurd h.1 (hd2 (ih.2 hi')), fun _ => h.2.1⟩
      · exact ⟨fun _ => h.2.1, fun hi' => absurd h.1 (hd1 (ih.1 hi'))⟩
  have hn : Even n := by
    by_contra h
    exact hd1 (hf.finish ▸ ht) ((hpar n le_rfl).2 h)
  obtain ⟨k, hk⟩ := hn
  have hk0 : 0 < k := by have := hf.pos; lia
  have he (i : ℕ) (hi : 2 * i ≤ n) : f (2 * i) ∈ B₁ := (hpar _ hi).1 (even_two_mul i)
  have ho (i : ℕ) (hi : 2 * i + 1 ≤ n) : f (2 * i + 1) ∈ B₂ :=
    (hpar _ hi).2 (by simp)
  have edge1 {a b : α} (ha : a ∈ B₁) (hab : ExchangeEdge M B₁ B₂ a b) :
      a ∈ M.fundCircuit b B₁ := by
    rcases hab with h | h
    · exact h.2.2
    · exact absurd h.1 (hd1 ha)
  have edge2 {a b : α} (ha : a ∈ B₂) (hab : ExchangeEdge M B₁ B₂ a b) :
      a ∈ M.fundCircuit b B₂ := by
    rcases hab with h | h
    · exact absurd h.1 (hd2 ha)
    · exact h.2.2
  have hb1 := isBase_sdiff_union_image h₁ (k := k) (x := fun i => f (2 * i))
    (y := fun i => f (2 * i + 1)) (fun i hi => he i (by lia))
    (fun i hi => ⟨h₂.subset_ground (ho i (by lia)), hd2 (ho i (by lia))⟩)
    (fun i hi => edge1 (he i (by lia)) (hf.step _ (by lia)))
    (fun i j hij hj h => hc (2 * i) (2 * j + 1) (by lia) (by lia) (Or.inr (by lia))
      (Or.inl ⟨he i (by lia), ho j (by lia), h⟩))
  have hb2 := isBase_sdiff_union_image h₂ (k := k) (x := fun i => f (2 * i + 1))
    (y := fun i => f (2 * i + 2)) (fun i hi => ho i (by lia))
    (fun i hi => ⟨h₁.subset_ground (he (i + 1) (by lia)), hd1 (he (i + 1) (by lia))⟩)
    (fun i hi => edge2 (ho i (by lia)) (hf.step _ (by lia)))
    (fun i j hij hj h => hc (2 * i + 1) (2 * j + 2) (by lia) (by lia) (Or.inl (by lia))
      (Or.inr ⟨ho i (by lia), he (j + 1) (by lia), h⟩))
  have hX (a : α) : a ∈ f '' Iio n ↔ (∃ i < k, f (2 * i) = a) ∨ ∃ i < k, f (2 * i + 1) = a := by
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [mem_Iio] at hi
      rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
      · exact Or.inl ⟨j, by lia, rfl⟩
      · exact Or.inr ⟨j, by lia, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨2 * i, mem_Iio.mpr (by lia), rfl⟩
      · exact ⟨2 * i + 1, mem_Iio.mpr (by lia), rfl⟩
  have hshift (a : α) : (∃ i < k, f (2 * i + 2) = a) ↔ ∃ i < k, f (2 * i) = a := by
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_ge (i + 1) k with h | h
      · exact ⟨i + 1, h, rfl⟩
      · refine ⟨0, hk0, ?_⟩
        rw [mul_zero, hf.start, ← hf.finish]
        congr 1
        lia
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.eq_zero_or_pos i with rfl | h
      · refine ⟨k - 1, by lia, ?_⟩
        rw [mul_zero, hf.start, ← hf.finish]
        congr 1
        lia
      · exact ⟨i - 1, by lia, by congr 1; lia⟩
  refine ⟨f '' Iio n, ⟨0, hf.pos, hf.start⟩, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact Or.inl hf.start
    · exact Or.inr (hf.mem i h hi)
  · rintro _ ⟨i, hi, rfl⟩
    by_cases h : Even i
    · exact Or.inl ((hpar i (le_of_lt hi)).1 h)
    · exact Or.inr ((hpar i (le_of_lt hi)).2 h)
  · convert hb1 using 1
    ext a
    simp only [mem_symmDiff, hX, mem_union, mem_sdiff, mem_image, mem_Iio]
    constructor
    · rintro (⟨h, h'⟩ | ⟨⟨i, hi, rfl⟩ | h, h'⟩)
      · exact Or.inl ⟨h, fun h3 => h' (Or.inl h3)⟩
      · exact absurd (he i (by lia)) h'
      · exact Or.inr h
    · rintro (⟨h, h'⟩ | ⟨i, hi, rfl⟩)
      · refine Or.inl ⟨h, ?_⟩
        rintro (h3 | ⟨i, hi, rfl⟩)
        · exact h' h3
        · exact hd1 h (ho i (by lia))
      · exact Or.inr ⟨Or.inr ⟨i, hi, rfl⟩, hd2 (ho i (by lia))⟩
  · convert hb2 using 1
    ext a
    simp only [mem_symmDiff, hX, mem_union, mem_sdiff, mem_image, mem_Iio, hshift]
    constructor
    · rintro (⟨h, h'⟩ | ⟨h | ⟨i, hi, rfl⟩, h'⟩)
      · exact Or.inl ⟨h, fun h3 => h' (Or.inr h3)⟩
      · exact Or.inr h
      · exact absurd (ho i (by lia)) h'
    · rintro (⟨h, h'⟩ | ⟨i, hi, rfl⟩)
      · refine Or.inl ⟨h, ?_⟩
        rintro (⟨i, hi, rfl⟩ | h3)
        · exact hd2 h (he i (by lia))
        · exact h' h3
      · exact Or.inr ⟨Or.inl ⟨i, hi, rfl⟩, hd1 (he i (by lia))⟩

/-- An element outside a base lies in the closure of every subset of the base that contains all
elements with which it can be exchanged. Observation 2.3 of arXiv:2507.12100
(H. Akrami, S. Liu, R. Raj, L. A. Végh). -/
theorem mem_closure_of_fundCircuit_subset {B Z : Set α} (hB : M.IsBase B) {b : α}
    (hb : b ∈ M.E \ B) (hZ : ∀ a ∈ B, a ∈ M.fundCircuit b B → a ∈ Z) :
    b ∈ M.closure Z := by
  have hC := hB.fundCircuit_isCircuit hb.1 hb.2
  have h1 := hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit b B)
  refine M.closure_subset_closure (fun a ha => ?_) h1
  rcases M.fundCircuit_subset_insert b B ha.1 with h | h
  · exact absurd h ha.2
  · exact hZ a h ha.1

/-- **Exchangeable sets.** Let `B₁` and `B₂` be disjoint bases of a matroid and let `S` be a set
with `|B₁ ∩ S| < |B₂ ∩ S|`. Then there are an element `t ∈ B₁ \ S` and a set `X ⊆ B₁ ∪ B₂` with
`t ∈ X ⊆ S ∪ {t}` such that `B₁ ∆ X` and `B₂ ∆ X` are bases. Theorem 1.4 of arXiv:2507.12100
(H. Akrami, S. Liu, R. Raj, L. A. Végh). -/
theorem exists_exchangeable_set [M.RankFinite] {B₁ B₂ : Set α} (h₁ : M.IsBase B₁)
    (h₂ : M.IsBase B₂) (hd : Disjoint B₁ B₂) {S : Set α}
    (hS : (B₁ ∩ S).ncard < (B₂ ∩ S).ncard) :
    ∃ t ∈ B₁ \ S, ∃ X, t ∈ X ∧ X ⊆ insert t S ∧ X ⊆ B₁ ∪ B₂ ∧
      M.IsBase (B₁ ∆ X) ∧ M.IsBase (B₂ ∆ X) := by
  classical
  have hf1 := h₁.finite
  have hf2 := h₂.finite
  have hd1 {a : α} (h : a ∈ B₁) : a ∉ B₂ := fun h' => hd.le_bot ⟨h, h'⟩
  have hd2 {a : α} (h : a ∈ B₂) : a ∉ B₁ := fun h' => hd.le_bot ⟨h', h⟩
  let r : α → α → Prop := fun a b => a ∈ S ∧ b ∈ S ∧ ExchangeEdge M B₁ B₂ a b
  let q : α → Set α := fun a => {b | Relation.ReflTransGen r a b ∧ Relation.ReflTransGen r b a}
  have hq {a b : α} (h : q a = q b) : Relation.ReflTransGen r a b := by
    have : b ∈ q a := h ▸ ⟨.refl, .refl⟩
    exact this.1
  have hq' {a b : α} (h : Relation.ReflTransGen r a b) (h' : Relation.ReflTransGen r b a) :
      q a = q b := by
    ext c
    exact ⟨fun hc => ⟨h'.trans hc.1, hc.2.trans h⟩, fun hc => ⟨h.trans hc.1, hc.2.trans h'⟩⟩
  -- a strongly connected component of `S` with more elements of `B₂` than of `B₁`
  obtain ⟨c, hc⟩ : ∃ c : Set α,
      (B₁ ∩ {a | a ∈ S ∧ q a = c}).ncard < (B₂ ∩ {a | a ∈ S ∧ q a = c}).ncard := by
    by_contra! hcon
    refine hS.not_ge ?_
    have hfib (B : Set α) (hB : B.Finite) (J : Finset (Set α))
        (hJ : ∀ a ∈ B ∩ S, q a ∈ J) :
        (B ∩ S).ncard = ∑ c ∈ J, (B ∩ {a | a ∈ S ∧ q a = c}).ncard := by
      have hBS := hB.inter_of_left S
      rw [ncard_eq_toFinset_card _ hBS, Finset.card_eq_sum_card_fiberwise (f := q) (t := J)
        (fun a ha => hJ a (by simpa using ha))]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← ncard_coe_finset]
      congr 1
      ext a
      simp only [Finset.coe_filter, Finite.mem_toFinset, mem_ofPred_eq, mem_inter_iff]
      tauto
    let J : Finset (Set α) := ((hf1.union hf2).image q).toFinset
    rw [hfib B₁ hf1 J fun a ha => (Finite.mem_toFinset _).mpr ⟨a, Or.inl ha.1, rfl⟩,
      hfib B₂ hf2 J fun a ha => (Finite.mem_toFinset _).mpr ⟨a, Or.inr ha.1, rfl⟩]
    exact Finset.sum_le_sum fun c _ => hcon c
  set K : Set α := {a | a ∈ S ∧ q a = c} with hK
  -- an element of `B₁` outside of `K` with edges from and to `K`
  obtain ⟨t, htB, htK, htcl, y, hyB, hyK, hty⟩ : ∃ t ∈ B₁, t ∉ K ∧ t ∉ M.closure (B₂ \ K) ∧
      ∃ y ∈ B₂, y ∈ K ∧ t ∈ M.fundCircuit y B₁ := by
    by_contra! hcon
    have hKE : B₁ ∩ K ∪ B₂ \ K ⊆ M.E :=
      union_subset (inter_subset_left.trans h₁.subset_ground)
        (sdiff_subset.trans h₂.subset_ground)
    have h3 : B₂ ⊆ M.closure (B₁ ∩ K ∪ B₂ \ K) := by
      intro y hy
      by_cases hyK : y ∈ K
      · have h4 : y ∈ M.closure (B₁ ∩ K ∪ B₁ ∩ M.closure (B₂ \ K)) := by
          refine mem_closure_of_fundCircuit_subset h₁ ⟨h₂.subset_ground hy, hd2 hy⟩
            fun a ha hay => ?_
          by_cases haK : a ∈ K
          · exact Or.inl ⟨ha, haK⟩
          · refine Or.inr ⟨ha, ?_⟩
            by_contra hacl
            exact hcon a ha haK hacl y hy hyK hay
        refine M.closure_subset_closure_of_subset_closure ?_ h4
        refine union_subset (subset_union_left.trans (M.subset_closure _ hKE)) ?_
        exact inter_subset_right.trans (M.closure_subset_closure subset_union_right)
      · exact M.subset_closure _ hKE (Or.inr ⟨hy, hyK⟩)
    obtain ⟨I, hI⟩ := M.exists_isBasis (B₁ ∩ K ∪ B₂ \ K) hKE
    have hIb : M.IsBase I := by
      refine hI.indep.isBase_of_ground_subset_closure ?_
      rw [hI.closure_eq_closure, ← h₂.closure_eq]
      exact M.closure_subset_closure_of_subset_closure h3
    have h4 : B₂.ncard ≤ (B₁ ∩ K).ncard + (B₂ \ K).ncard := by
      rw [h₂.ncard_eq_ncard_of_isBase hIb]
      refine (ncard_le_ncard hI.subset ((hf1.inter_of_left _).union hf2.sdiff)).trans ?_
      exact ncard_union_le _ _
    have h5 := ncard_inter_add_ncard_sdiff_eq_ncard B₂ K hf2
    lia
  obtain ⟨x, hxB, hxK, hxt⟩ : ∃ x ∈ B₂, x ∈ K ∧ x ∈ M.fundCircuit t B₂ := by
    by_contra! hcon
    exact htcl (mem_closure_of_fundCircuit_subset h₂ ⟨h₁.subset_ground htB, hd1 htB⟩
      fun a ha hat => ⟨ha, fun haK => hcon a ha haK hat⟩)
  have hedge1 : ExchangeEdge M B₁ B₂ t y := Or.inl ⟨htB, hyB, hty⟩
  have hedge2 : ExchangeEdge M B₁ B₂ x t := Or.inr ⟨hxB, htB, hxt⟩
  have hyx : Relation.ReflTransGen r y x := hq (hyK.2.trans hxK.2.symm)
  have htS : t ∉ S := fun h => htK ⟨h, (hq' (.head ⟨h, hyK.1, hedge1⟩ hyx)
    (.single ⟨hxK.1, h, hedge2⟩)).trans hxK.2⟩
  obtain ⟨n, f, hf⟩ := exists_isClosedWalk hyx hyK.1 hedge1 hedge2
  exact ⟨t, ⟨htB, htS⟩, exists_exchangeable_set_of_walk h₁ h₂ hd htB hf⟩

end EquitableBases

end TopComb
