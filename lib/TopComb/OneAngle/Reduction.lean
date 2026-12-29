module

public import TopComb.OneAngle.Uniform
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Reducing the size of a negative clique

In a constant-inner-product subset `I`, choose a sample `S` of fixed size.
Every point outside `I` has a negative neighbor in `I`. Specifying one such neighbor
and the set of non-neighbors in `S` leaves few possibilities if that set is large.
The points left over have so many neighbors in the sample that any small clique
among them extends to a larger one.
-/

noncomputable section

namespace TopComb.OneAngle

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b : ℝ} {P I K S : Finset E} {n k : ℕ}

/-- All negative cliques in `P` have cardinality at most `k`. -/
def Limited (b : ℝ) (k : ℕ) (P : Finset E) : Prop :=
  ∀ K ⊆ P, Negative b K → K.card ≤ k

variable [DecidableEq E]

lemma Limited.reduce (h : Limited b (k + 1) P) {L : Finset E} (hl : L ⊆ P \ I)
    (hi : I ⊆ P) (ext : ∀ K ⊆ L, K.card ≤ k + 1 → ∃ i ∈ I, ∀ x ∈ K, ⟪x, i⟫ ≤ -b) :
    Limited b k L := by
  intro K s neg
  have sk : K ⊆ P := s.trans (hl.trans sdiff_subset)
  obtain ⟨i, m, f⟩ := ext K s (h K sk neg)
  have ni : i ∉ K := fun mem => (mem_sdiff.mp (hl (s mem))).2 m
  have nk : Negative b (insert i K) := by
    intro x hx y hy ne
    rcases mem_insert.mp hx with rfl | mx <;> rcases mem_insert.mp hy with rfl | my
    · exact (ne rfl).elim
    · rw [real_inner_comm]
      exact f y my
    · exact f x mx
    · exact neg x mx y my ne
  have bound := h _ (insert_subset (hi m) sk) nk
  rw [card_insert_of_notMem ni] at bound
  omega

/-- Sample points making the distinguished inner product with `x`. -/
def agrees (a : ℝ) (S : Finset E) (x : E) : Finset E := S.filter fun y => ⟪x, y⟫ = a

/-- Points with few agreements in the sample. -/
def few (a : ℝ) (n : ℕ) (P I S : Finset E) : Finset E :=
  (P \ I).filter fun x => (agrees a S x).card < n

lemma Limited.of_few (h : Limited b (k + 1) P) (c : Code a b P)
    (hi : I ⊆ P) (hs : S ⊆ I) (big : (k + 1) * n < S.card) :
    Limited b k (few a n P I S) := by
  apply h.reduce (filter_subset _ _) hi
  intro K sk hk
  have lt : (K.biUnion (agrees a S)).card < S.card := calc
    _ ≤ K.card * n := card_biUnion_le_card_mul _ _ n fun x hx =>
      (mem_filter.mp (sk hx)).2.le
    _ ≤ (k + 1) * n := Nat.mul_le_mul_right n hk
    _ < _ := big
  obtain ⟨i, mi, ni⟩ := exists_mem_notMem_of_card_lt_card lt
  refine ⟨i, hs mi, ?_⟩
  intro x hx
  obtain ⟨xp, xi⟩ := mem_sdiff.mp (mem_filter.mp (sk hx)).1
  have ne : x ≠ i := fun e => xi (e.symm ▸ hs mi)
  exact (c.pair x xp i (hi (hs mi)) ne).resolve_right fun e =>
    ni (mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mi, e⟩⟩)

/-- An exceptional group indexed by one negative neighbor and a large set of agreements. -/
def group (a : ℝ) (n : ℕ) (P I : Finset E) (i : E) (T : Finset E) : Finset E :=
  (P \ I).filter fun x => ⟪x, i⟫ ≠ a ∧ n ≤ T.card ∧ ∀ y ∈ T, ⟪x, y⟫ = a

lemma group_card (hb : 0 < b) (hb' : b ≤ 1) (hn : 32 < b ^ 2 * n)
    (ha : -b ≤ a) (c : Code a b P) (hi : I ⊆ P) (u : Uniform a I)
    {i : E} (mi : i ∈ I) {T : Finset E} (st : T ⊆ I) :
    (group a n P I i T).card ≤ n := by
  let X := group a n P I i T
  change X.card ≤ n
  by_cases h : X.Nonempty
  · obtain ⟨z, hz⟩ := h
    obtain ⟨_, he, ge, f⟩ := mem_filter.mp hz
    have ni : i ∉ T := fun m => he (f i m)
    have ct := c.mono (st.trans hi)
    have sx : X ⊆ P := (filter_subset _ _).trans sdiff_subset
    have cx := c.mono sx
    apply (separated_card hb hb' hn ha ge ct.unit cx.unit (ct.upper ha) (cx.upper ha)
      ?_ (c.unit i (hi mi)) ?_ ?_).le
    · intro x hx y hy
      rw [real_inner_comm]
      exact (mem_filter.mp hy).2.2.2 x hx
    · intro x hx
      exact u x (st hx) i mi fun e => ni (e ▸ hx)
    · intro x hx
      obtain ⟨m, e, _⟩ := mem_filter.mp hx
      have ne : x ≠ i := fun eq => (mem_sdiff.mp m).2 (eq.symm ▸ mi)
      exact (c.pair x (sx hx) i (hi mi) ne).resolve_right e
  · simp [not_nonempty_iff_eq_empty.mp h]

lemma cover_card (hb : 0 < b) (hb' : b ≤ 1) (hn : 32 < b ^ 2 * n)
    (ha : -b ≤ a) (c : Code a b P) (hi : I ⊆ P) (u : Uniform a I)
    (mx : ∀ x ∈ P, x ∉ I → ∃ i ∈ I, ⟪x, i⟫ ≠ a) (hs : S ⊆ I) :
    P.card ≤ (few a n P I S).card + I.card * (2 ^ S.card * n) + I.card := by
  let B := fun i => S.powerset.biUnion (group a n P I i)
  have bound (i : E) (mi : i ∈ I) : (B i).card ≤ 2 ^ S.card * n := by
    rw [← card_powerset]
    exact card_biUnion_le_card_mul _ _ n fun _ ht =>
      group_card hb hb' hn ha c hi u mi ((mem_powerset.mp ht).trans hs)
  have cover : P \ I ⊆ few a n P I S ∪ I.biUnion B := by
    intro x hx
    rcases lt_or_ge (agrees a S x).card n with lt | ge
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, lt⟩)
    obtain ⟨p, q⟩ := mem_sdiff.mp hx
    obtain ⟨i, mi, ne⟩ := mx x p q
    apply mem_union_right
    refine mem_biUnion.mpr ⟨i, mi, mem_biUnion.mpr ⟨agrees a S x, ?_, ?_⟩⟩
    · exact mem_powerset.mpr (filter_subset _ _)
    · exact mem_filter.mpr ⟨hx, ne, ge, fun _ hy => (mem_filter.mp hy).2⟩
  rw [← card_sdiff_add_card_eq_card hi]
  exact Nat.add_le_add_right ((card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le_card_mul I B _ bound) _))) _

end TopComb.OneAngle
