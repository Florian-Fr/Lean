module

public import TopComb.OneAngle.Reduction
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# A linear bound for spherical codes with one distinguished inner product

Induction on the largest negative clique gives a coefficient independent of the
distinguished value and of the dimension. The bound extends from finite subsets to
arbitrary sets.
-/

noncomputable section

namespace TopComb.OneAngle

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b : ℝ} {P I : Finset E} {k n : ℕ}

/-- Coefficient of the dimension, for separation parameter `n` and clique bound `k`. -/
def cost (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let m := (k + 1) * n + 1
    let c := cost n k
    max (m * c) (c + 2 * (2 ^ m * n)) + 2

/-- For a small maximal uniform set, its neighborhoods cover the remaining points. -/
lemma Limited.small [DecidableEq E] (l : Limited b (k + 1) P) (c : Code a b P) (hi : I ⊆ P)
    (mx : ∀ x ∈ P, x ∉ I → ∃ i ∈ I, ⟪x, i⟫ ≠ a)
    {t : ℕ} (ih : ∀ L : Finset E, Code a b L → Limited b k L → L.card ≤ t) :
    P.card ≤ I.card * t + I.card := by
  let N := fun i => (P \ I).filter fun x => ⟪x, i⟫ ≤ -b
  have cover : P \ I ⊆ I.biUnion N := by
    intro x hx
    obtain ⟨p, q⟩ := mem_sdiff.mp hx
    obtain ⟨i, mi, he⟩ := mx x p q
    have n : x ≠ i := fun e => q (e.symm ▸ mi)
    exact mem_biUnion.mpr ⟨i, mi, mem_filter.mpr
      ⟨hx, (c.pair x p i (hi mi) n).resolve_right he⟩⟩
  have bound (i : E) (mi : i ∈ I) : (N i).card ≤ t := by
    have s : N i ⊆ P \ I := filter_subset _ _
    apply ih _ (c.mono (s.trans sdiff_subset))
    exact l.reduce s hi fun _ sk _ => ⟨i, mi, fun _ hx => (mem_filter.mp (sk hx)).2⟩
  rw [← card_sdiff_add_card_eq_card hi]
  exact Nat.add_le_add_right ((card_le_card cover).trans (card_biUnion_le_card_mul _ _ t bound)) _

variable [Module.Finite ℝ E]

lemma Limited.linear (hb : 0 < b) (hb' : b ≤ 1) (hn : 32 < b ^ 2 * n)
    (ha : -b ≤ a) (c : Code a b P) (l : Limited b k P) :
    P.card ≤ cost n k * Module.finrank ℝ E := by
  classical
  induction k generalizing P with
  | zero =>
    by_cases h : P.Nonempty
    · obtain ⟨x, hx⟩ := h
      have := l {x} (singleton_subset_iff.mpr hx) (by simp [Negative])
      simp at this
    · simp [not_nonempty_iff_eq_empty.mp h]
  | succ k ih =>
    obtain ⟨I, hi, u, mx⟩ := maximal_uniform a P
    have d := u.card_le (c.mono hi).unit
    let m := (k + 1) * n + 1
    let r := cost n k
    let D := Module.finrank ℝ E
    rw [cost, Nat.add_mul]
    rcases lt_or_ge I.card m with lt | ge
    · apply (l.small c hi mx (fun L => ih (P := L))).trans
      apply Nat.add_le_add _ d
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right D ((Nat.mul_le_mul_right r lt.le).trans (le_max_left _ _))
    · obtain ⟨S, hs, sz⟩ := exists_subset_card_eq ge
      have big : (k + 1) * n < S.card := by rw [sz]; exact Nat.lt_succ_self _
      have lf := l.of_few c hi hs big
      have sf : few a n P I S ⊆ P := (filter_subset _ _).trans sdiff_subset
      have hf := ih (c.mono sf) lf
      apply (cover_card hb hb' hn ha c hi u mx hs).trans
      apply Nat.add_le_add _ d
      rw [sz]
      calc
        _ ≤ r * D + (2 * D) * (2 ^ m * n) :=
          Nat.add_le_add hf (Nat.mul_le_mul_right _ d)
        _ = (r + 2 * (2 ^ m * n)) * D := by ring
        _ ≤ _ := Nat.mul_le_mul_right D (le_max_right _ _)

lemma Code.linear (hb : 0 < b) (hb' : b ≤ 1) (hn : 32 < b ^ 2 * n) (c : Code a b P) :
    P.card ≤ cost n n * Module.finrank ℝ E := by
  have ca : Code (max a (-b)) b P := by
    refine ⟨c.unit, ?_⟩
    intro x hx y hy ne
    rcases c.pair x hx y hy ne with l | e
    · exact Or.inl l
    · rw [e]
      exact (le_total a (-b)).imp_right fun h => (max_eq_left h).symm
  apply Limited.linear hb hb' hn (le_max_right _ _) ca
  intro K sk neg
  exact (negative_card hb hb' hn (c.mono sk).unit neg).le

/-- A bound on all finite subcodes gives finiteness and the same bound on the set. -/
lemma of_finite_subsets {X : Type*} {S : Set X} {t : ℕ}
    (h : ∀ P : Finset X, ↑P ⊆ S → P.card ≤ t) : S.Finite ∧ S.ncard ≤ t := by
  have hf : S.Finite := by
    by_contra hi
    obtain ⟨P, hp, e⟩ := Set.Infinite.exists_subset_card_eq hi (t + 1)
    have := h P hp
    omega
  refine ⟨hf, ?_⟩
  rw [Set.ncard_eq_toFinset_card S hf]
  exact h _ hf.coe_toFinset.subset

/-- The spherical code bound in any finite-dimensional real inner product space. -/
theorem linear_bound (hb : 0 < b) (hb' : b ≤ 1) :
    ∃ c : ℕ, ∀ (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [Module.Finite ℝ F] (a : ℝ) (S : Set F), (∀ x ∈ S, ‖x‖ = 1) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ⟪x, y⟫ ≤ -b ∨ ⟪x, y⟫ = a) →
      S.Finite ∧ S.ncard ≤ c * Module.finrank ℝ F := by
  obtain ⟨n, hn⟩ := exists_nat_gt (32 / b ^ 2)
  have h : 32 < b ^ 2 * n := (div_lt_iff₀' (by positivity : 0 < b ^ 2)).mp hn
  refine ⟨cost n n, fun _ _ _ _ a S hu hp => of_finite_subsets ?_⟩
  intro P s
  have code : Code a b P :=
    ⟨fun x hx => hu x (s hx), fun x hx y hy => hp x (s hx) y (s hy)⟩
  exact code.linear hb hb' h

end TopComb.OneAngle
