module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Order.KrullDimension
public import Mathlib.Order.ModularLattice
public import TopComb.Shelling.PosetLabeling

/-!
# Finite semimodular and geometric lattices

A lattice is (upper) semimodular if `a ⊔ b` covers `b` whenever `a` covers `a ⊓ b`; this is
Mathlib's class `IsUpperModularLattice`. A finite lattice is *geometric* if it is semimodular and
atomistic (`IsAtomistic`).

* `TopComb.length_eq_of_isUpperModularLattice`: **the Jordan–Dedekind chain condition**: any two
  maximal chains of an interval of a finite semimodular lattice have the same length. Hence the
  height increases by one along covering relations (`TopComb.height_covBy`).
* `TopComb.sum_mu_sup_eq`: **Weisner's theorem**: if `⊥ < a ≤ x`, then the sum of `μ ⊥ y` over the
  elements `y ≤ x` with `y ⊔ a = x` is `0`.
* `TopComb.mu_bot_eq_neg_sum_covBy`: if `a` is an atom of a semimodular lattice and `a ≤ x`, then
  `μ ⊥ x` is minus the sum of `μ ⊥ y` over the elements `y` that are covered by `x` and do not
  lie above `a`.
* `TopComb.mu_bot_pos`: **Rota's sign theorem**: in a finite geometric lattice the number
  `(-1) ^ height x * μ ⊥ x` is positive.

## References

* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  Z. Wahrscheinlichkeitstheorie 2 (1964), 340–368.
* L. Weisner, *Abstract theory of inversion of finite series*, Trans. Amer. Math. Soc. 38 (1935),
  474–484.
-/

@[expose] public section

open Finset IncidenceAlgebra

universe u

namespace TopComb

open AcyclicCat ArrowChain CategoryTheory

/-! ### The Jordan–Dedekind chain condition -/

section Length

variable {L : Type u} [Lattice L] [IsUpperModularLattice L] [Finite L]

theorem length_eq_aux : ∀ (n : ℕ) {x z : L} (c d : ArrowChain x z), c.IsSaturated →
    d.IsSaturated → c.length = n → d.length = n := by
  intro n
  induction n with
  | zero =>
    intro x z c d _ _ hn
    cases c with
    | nil => rw [d.eq_nil]; rfl
    | cons f hf c => simp at hn
  | succ n ih =>
    intro x z c d hc hd hn
    have hxz : x ≠ z := by
      rintro rfl
      rw [c.eq_nil] at hn
      simp at hn
    obtain ⟨a, ha, c, rfl, hc'⟩ := exists_eq_covCons hc hxz
    obtain ⟨b, hb, d, rfl, hd'⟩ := exists_eq_covCons hd hxz
    have hn : c.length = n := by simpa using hn
    rw [length_covCons]
    by_cases hab : a = b
    · subst hab
      rw [ih c d hc' hd' hn]
    · have hinf : a ⊓ b = x := by
        refine (ha.eq_or_eq (le_inf ha.le hb.le) inf_le_left).resolve_right fun h => hab ?_
        have hle : a ≤ b := inf_eq_left.1 h
        exact (hb.eq_or_eq ha.le hle).resolve_left ha.ne'
      have ha' : a ⋖ a ⊔ b := covBy_sup_of_inf_covBy_right (hinf ▸ hb)
      have hb' : b ⋖ a ⊔ b := covBy_sup_of_inf_covBy_left (hinf ▸ ha)
      obtain ⟨e, he, -⟩ := exists_isSaturated (homOfLE (sup_le c.le d.le : a ⊔ b ≤ z))
      have h₁ : e.length + 1 = n := by
        rw [← length_covCons ha', ih c _ hc' ((isSaturated_covCons ha' e).2 he) hn]
      have h₂ := ih (covCons hb' e) d ((isSaturated_covCons hb' e).2 he) hd' (by
        rw [length_covCons, h₁])
      rw [h₂]

/-- **The Jordan–Dedekind chain condition** for finite semimodular lattices: any two maximal chains
of an interval have the same length. -/
theorem length_eq_of_isUpperModularLattice {x z : L} {c d : ArrowChain x z} (hc : c.IsSaturated)
    (hd : d.IsSaturated) : c.length = d.length :=
  (length_eq_aux _ c d hc hd rfl).symm

variable [OrderBot L]

/-- The height of an element of a finite semimodular lattice is the length of every maximal chain
from `⊥` to this element. -/
theorem height_eq_length {x : L} {c : ArrowChain ⊥ x} (hc : c.IsSaturated) :
    Order.height x = c.length := by
  have hex : ∀ y : L, ∃ d : ArrowChain ⊥ y, d.IsSaturated := fun y =>
    let ⟨d, hd, _⟩ := exists_isSaturated (homOfLE (bot_le : ⊥ ≤ y))
    ⟨d, hd⟩
  choose d hd using hex
  have key : ∀ {y z : L}, y ⋖ z → (d z).length = (d y).length + 1 := fun {y z} h => by
    have := length_eq_of_isUpperModularLattice (hd z) (c := d z)
      (d := d y ++ covCons h (.nil z)) (isSaturated_append.2 ⟨hd y, (isSaturated_covCons _ _).2
        trivial⟩)
    simpa using this
  have hle : ∀ {y z : L} (e : ArrowChain y z), e.IsSaturated →
      (d z).length = (d y).length + e.length := by
    intro y z e
    induction e with
    | nil => simp
    | cons f hf e ih =>
      intro h
      have h' := key ((indecomposable_iff_covBy f).1 h.1)
      rw [ih h.2, h', length_cons]
      omega
  have hmono : StrictMono fun y => (d y).length := fun y z h => by
    obtain ⟨e, he, -⟩ := exists_isSaturated (homOfLE h.le)
    have h₁ := length_eq_zero h.ne e
    have h₂ := hle e he
    change (d y).length < (d z).length
    omega
  rw [length_eq_of_isUpperModularLattice hc (hd x)]
  clear hc c
  refine le_antisymm ?_ ?_
  · exact (Order.height_le_height_apply_of_strictMono _ hmono x).trans (by simp)
  · have : ∀ {y z : L} (e : ArrowChain y z), e.IsSaturated →
        Order.height y + e.length ≤ Order.height z := by
      intro y z e
      induction e with
      | nil => simp
      | cons f hf e ih =>
        intro h
        refine le_trans ?_ (ih h.2)
        have := Order.height_add_one_le ((indecomposable_iff_covBy f).1 h.1).lt
        rw [length_cons, Nat.cast_add, Nat.cast_one, add_comm (e.length : ℕ∞), ← add_assoc]
        exact add_le_add_left this _
    simpa using this (d x) (hd x)

/-- In a finite semimodular lattice the height increases by one along covering relations. -/
theorem height_covBy {x y : L} (h : x ⋖ y) : Order.height y = Order.height x + 1 := by
  obtain ⟨c, hc, -⟩ := exists_isSaturated (homOfLE (bot_le : ⊥ ≤ x))
  rw [height_eq_length hc, height_eq_length (c := c ++ covCons h (.nil y))
    (isSaturated_append.2 ⟨hc, (isSaturated_covCons _ _).2 trivial⟩)]
  simp

end Length

/-! ### Weisner's theorem -/

section Weisner

variable {L : Type u} [Lattice L] [OrderBot L] [LocallyFiniteOrder L] [DecidableEq L]
  (k : Type*) [Ring k]

/-- **Weisner's theorem.** Let `⊥ < a ≤ x`. The sum of the values `μ ⊥ y` over the elements `y ≤ x`
with `y ⊔ a = x` is `0`. -/
theorem sum_mu_sup_eq {a : L} (ha : a ≠ ⊥) {x : L} (hx : a ≤ x) :
    ∑ y ∈ (Icc ⊥ x).filter (fun y => y ⊔ a = x), mu k ⊥ y = 0 := by
  induction hn : (Icc a x).card using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst hn
    have h₀ : ∑ y ∈ Icc ⊥ x, mu k ⊥ y = 0 := by
      rw [sum_Icc_mu_right, ite_eq_right]
      rintro rfl
      exact ha (le_bot_iff.1 hx)
    have hmaps : ∀ y ∈ Icc ⊥ x, y ⊔ a ∈ Icc a x := fun y hy =>
      mem_Icc.2 ⟨le_sup_right, sup_le (mem_Icc.1 hy).2 hx⟩
    rw [← sum_fiberwise_of_maps_to hmaps, ← add_sum_erase _ _ (right_mem_Icc.2 hx),
      sum_eq_zero (s := (Icc a x).erase x) fun z hz => ?_, add_zero] at h₀
    · exact h₀
    · obtain ⟨hzx, hz⟩ := mem_erase.1 hz
      obtain ⟨haz, hzx'⟩ := mem_Icc.1 hz
      have hlt : (Icc a z).card < (Icc a x).card := by
        refine card_lt_card ⟨Icc_subset_Icc_right hzx', fun h => hzx ?_⟩
        exact le_antisymm hzx' (mem_Icc.1 (h (right_mem_Icc.2 hx))).2
      refine Eq.trans (sum_congr (Finset.ext fun y => ?_) fun _ _ => rfl) (ih _ hlt haz rfl)
      simp only [mem_filter, mem_Icc, bot_le, true_and]
      refine and_congr_left fun h => ⟨fun _ => h ▸ le_sup_left, fun h' => h'.trans hzx'⟩

variable [IsUpperModularLattice L]

/-- **Weisner's theorem for atoms of a semimodular lattice.** Let `a` be an atom and `a ≤ x`. Then
`μ ⊥ x` is minus the sum of the values `μ ⊥ y` over the elements `y ⋖ x` that do not lie above
`a`. -/
theorem mu_bot_eq_neg_sum_covBy {a : L} (ha : IsAtom a) {x : L} (hx : a ≤ x)
    [DecidablePred fun y : L => y ⋖ x ∧ ¬ a ≤ y] :
    mu k ⊥ x = -∑ y ∈ (Icc ⊥ x).filter (fun y => y ⋖ x ∧ ¬ a ≤ y), mu k ⊥ y := by
  have h := sum_mu_sup_eq k ha.1 hx
  have hset : (Icc ⊥ x).filter (fun y => y ⊔ a = x) =
      insert x ((Icc ⊥ x).filter fun y => y ⋖ x ∧ ¬ a ≤ y) := by
    ext y
    simp only [mem_filter, mem_Icc, bot_le, true_and, mem_insert]
    constructor
    · rintro ⟨hy, rfl⟩
      by_cases hay : a ≤ y
      · exact .inl (sup_eq_left.2 hay).symm
      · refine .inr ⟨hy, covBy_sup_of_inf_covBy_right ?_, hay⟩
        rwa [(ha.not_le_iff_disjoint.1 hay).symm.eq_bot, bot_covBy_iff]
    · rintro (rfl | ⟨hy, hc, hay⟩)
      · exact ⟨le_rfl, sup_eq_left.2 hx⟩
      · refine ⟨hy, (hc.eq_or_eq le_sup_left (sup_le hy hx)).resolve_left fun h => ?_⟩
        exact hay (sup_eq_left.1 h)
  rw [hset, sum_insert (by simp)] at h
  exact eq_neg_of_add_eq_zero_left h

end Weisner

/-! ### Geometric lattices -/

section Geometric

variable {L : Type u} [Lattice L] [OrderBot L] [IsAtomistic L]

/-- In an atomistic lattice, if `¬ y ≤ x`, some atom lies below `y` and not below `x`. -/
theorem exists_isAtom_le_not_le {x y : L} (h : ¬ y ≤ x) : ∃ a, IsAtom a ∧ a ≤ y ∧ ¬ a ≤ x := by
  obtain ⟨s, hs, hs'⟩ := isLUB_atoms y
  by_contra! H
  exact h (hs.2 fun a ha => H a (hs' a ha) (hs.1 ha))

variable [IsUpperModularLattice L]

/-- In a semimodular lattice the join of an element with an atom not below it covers the element. -/
theorem covBy_sup_of_isAtom {L : Type u} [Lattice L] [OrderBot L] [IsUpperModularLattice L]
    {a x : L} (ha : IsAtom a) (hx : ¬ a ≤ x) : x ⋖ x ⊔ a := by
  refine covBy_sup_of_inf_covBy_right ?_
  rwa [(ha.not_le_iff_disjoint.1 hx).symm.eq_bot, bot_covBy_iff]

/-- In a finite geometric lattice, for every atom `a ≤ x` there is an element that is covered by `x`
and does not lie above `a`. -/
theorem exists_covBy_not_le [Finite L] {a x : L} (ha : IsAtom a) (hx : a ≤ x) :
    ∃ y, y ⋖ x ∧ ¬ a ≤ y := by
  obtain ⟨y, hy⟩ := (Set.toFinite {y : L | y ≤ x ∧ ¬ a ≤ y}).exists_maximal
    ⟨⊥, bot_le, fun h => ha.1 (le_bot_iff.1 h)⟩
  obtain ⟨⟨hyx, hay⟩, hmax⟩ := hy
  refine ⟨y, ?_, hay⟩
  have hc := covBy_sup_of_isAtom ha hay
  suffices h : x ≤ y ⊔ a from le_antisymm h (sup_le hyx hx) ▸ hc
  by_contra h
  obtain ⟨q, hq, hqx, hqy⟩ := exists_isAtom_le_not_le h
  have hq' : ¬ q ≤ y := fun h' => hqy (h'.trans le_sup_left)
  have hcq := covBy_sup_of_isAtom hq hq'
  have haq : a ≤ y ⊔ q := by
    by_contra h'
    exact hcq.lt.not_ge (hmax ⟨sup_le hyx hqx, h'⟩ hcq.le)
  have : y ⊔ a = y ⊔ q := (hcq.eq_or_eq hc.le (sup_le le_sup_left haq)).resolve_left hc.ne'
  exact hqy (this ▸ le_sup_right)

/-- **Rota's sign theorem.** In a finite geometric lattice the Möbius function `μ ⊥ x` is not zero
and has the sign `(-1) ^ n`, where `n` is the height of `x`. -/
theorem mu_bot_pos [Finite L] [LocallyFiniteOrder L] [DecidableEq L] {n : ℕ} {x : L}
    (hn : Order.height x = n) : 0 < (-1 : ℤ) ^ n * mu ℤ ⊥ x := by
  classical
  induction n generalizing x with
  | zero =>
    obtain rfl : x = ⊥ := by simpa using hn
    simp
  | succ n ih =>
    have hx : ¬ x ≤ ⊥ := fun h => by
      rw [le_bot_iff.1 h, Order.height_bot] at hn
      exact absurd hn.symm (by exact_mod_cast n.succ_ne_zero)
    obtain ⟨a, ha, hax, -⟩ := exists_isAtom_le_not_le hx
    rw [mu_bot_eq_neg_sum_covBy ℤ ha hax, pow_succ, mul_assoc, neg_one_mul, neg_neg, mul_sum]
    refine sum_pos (fun y hy => ih ?_) ?_
    · have h := height_covBy (mem_filter.1 hy).2.1
      rw [hn, Nat.cast_add, Nat.cast_one] at h
      exact (ENat.add_left_injective_of_ne_top ENat.one_ne_top h).symm
    · obtain ⟨y, hy, hay⟩ := exists_covBy_not_le ha hax
      exact ⟨y, mem_filter.2 ⟨mem_Icc.2 ⟨bot_le, hy.le⟩, hy, hay⟩⟩

/-- In a finite geometric lattice the absolute value of `μ ⊥ x` is `(-1) ^ n * μ ⊥ x`, where `n` is
the height of `x`. -/
theorem natAbs_mu_bot [Finite L] [LocallyFiniteOrder L] [DecidableEq L] {n : ℕ} {x : L}
    (hn : Order.height x = n) : ((mu ℤ ⊥ x).natAbs : ℤ) = (-1 : ℤ) ^ n * mu ℤ ⊥ x := by
  rw [Int.natCast_natAbs, ← abs_of_pos (mu_bot_pos hn), abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]

end Geometric

end TopComb
