module

public import TopComb.MassPartition.MomentCurve.Chart

/-!
# The reference map for two hyperplanes over `region₀`

For `2c = 3m > 0` and every `e`, suitably scaled intervals `κ (2l + 1, 2l + 2)` give a reference
`D₄`-map `(refF, refG)` on `(S^{c+e})²` (arXiv:1509.02959, Section 4) with

* the sign shield and no zeros on the diagonal;
* no zeros on the walls `x₀ = 0` and `x₀ = y₀` of `region₀ = {0 < x₀ < y₀}`;
* finitely many zeros in `region₀`, `C(m, m/2)/2` of them, an odd number for `m` a power of two;
* `coordMap` a local homeomorphism on these zeros.

This is `exists_ref_region₀`, with the odd count `exists_ref_region₀_odd` for `m = 2^{s+1}`.
-/

@[expose] public section

noncomputable section

open Finset
open TopComb.Dihedral TopComb.Products

namespace TopComb.MassPartition

variable {c m : ℕ}

/-- The unit intervals `(2l + 1, 2l + 2)`. -/
def unitIntervalsLo (m : ℕ) (l : Fin m) : ℝ := 2 * l + 1

/-- The right endpoints of the unit intervals. -/
def unitIntervalsHi (m : ℕ) (l : Fin m) : ℝ := 2 * l + 2

theorem intervals_unit (m : ℕ) : Intervals (unitIntervalsLo m) (unitIntervalsHi m) := by
  refine ⟨fun l => by simp only [unitIntervalsLo, unitIntervalsHi]; linarith, fun l l' h => ?_⟩
  have : (l : ℝ) + 1 ≤ l' := by exact_mod_cast Nat.succ_le_of_lt h
  simp only [unitIntervalsLo, unitIntervalsHi]
  linarith

/-- **The reference map over `region₀`.** For `2c = 3m > 0` and every `e` there are ordered
intervals in `(0, ∞)` whose reference map `(refF, refG)` is a shielded `D₄`-map without zeros on
the diagonal and on the walls of `region₀`, with `C(m, m/2)/2` zeros in `region₀`, at which
`coordMap` is a local homeomorphism. -/
theorem exists_ref_region₀ (e : ℕ) (hc : 2 * c = 3 * m) (hm : 0 < m) :
    ∃ a b : Fin m → ℝ, IsD4Map (refF c e a b) (refG c e) ∧ IsShielded (refF c e a b) ∧
      (∀ x : Pt (c + e), x 1 = x 0 → x ∉ zeroSet (refF c e a b) (refG c e)) ∧
      (∀ p : Pt (c + e), 0 ≤ (p 0 : EuclideanSpace ℝ (Fin (c + e + 1))) 0 →
        (p 0 : EuclideanSpace ℝ (Fin (c + e + 1))) 0 ≤
          (p 1 : EuclideanSpace ℝ (Fin (c + e + 1))) 0 →
        ((p 0 : EuclideanSpace ℝ (Fin (c + e + 1))) 0 = 0 ∨
          (p 0 : EuclideanSpace ℝ (Fin (c + e + 1))) 0 =
            (p 1 : EuclideanSpace ℝ (Fin (c + e + 1))) 0) →
        p ∉ zeroSet (refF c e a b) (refG c e)) ∧
      (zeroSet (refF c e a b) (refG c e) ∩ region₀ (c + e)).Finite ∧
      2 * (zeroSet (refF c e a b) (refG c e) ∩ region₀ (c + e)).ncard = m.choose (m / 2) ∧
      IsLocalHomeomorphOn (coordMap (refF c e a b) (refG c e))
        (zeroSet (refF c e a b) (refG c e) ∩ region₀ (c + e)) := by
  have hI₀ := intervals_unit m
  have ha₀ : ∀ l, 0 ≤ unitIntervalsLo m l := fun l => by
    simp only [unitIntervalsLo]; positivity
  obtain ⟨κ, hκ, hwall⟩ := exists_scale_cutVal_ne hI₀ ha₀ hc hm
  set a : Fin m → ℝ := fun l => κ * unitIntervalsLo m l
  set b : Fin m → ℝ := fun l => κ * unitIntervalsHi m l
  have hI : Intervals a b := hI₀.mul hκ
  have ha : ∀ l, 0 ≤ a l := fun l => mul_nonneg hκ.le (ha₀ l)
  refine ⟨a, b, isD4Map_ref a b hI.lt, isShielded_ref a b hI.lt,
    fun x hx => ref_not_mem_zeroSet_of_diag a b hI.lt hm hx,
    fun p h0 _ h => ref_not_mem_zeroSet_wall hI ha hc hwall p h0 h, ?_, ?_,
    (isLocalHomeomorphOn_ref hI hm hc).mono Set.inter_subset_left⟩
  · refine Set.Finite.of_finite_image (f := fun x : Pt (c + e) => midSet a b (refPoly c e (x 0)))
      (Set.toFinite _) fun x hx y hy hxy => ?_
    exact zero_eq_of_midSet_eq hI ha hc hx.1 hy.1 hxy (iff_of_true hx.2.1 hy.2.1)
      (iff_of_true (hx.2.1.trans hx.2.2) (hy.2.1.trans hy.2.2))
  · rw [ncard_zeroSet_inter_region₀ hI ha hc]
    exact two_mul_card_lowerSets ⟨c - m, by omega⟩ hwall

/-- **The odd count** for `m = 2^{s+1}`, `c = 3 · 2^s`: the reference map of
`exists_ref_region₀` has an odd number of zeros over `region₀`. -/
theorem exists_ref_region₀_odd (e s : ℕ) (hm : m = 2 ^ (s + 1)) (hc : c = 3 * 2 ^ s) :
    ∃ a b : Fin m → ℝ, IsD4Map (refF c e a b) (refG c e) ∧ IsShielded (refF c e a b) ∧
      (∀ x : Pt (c + e), x 1 = x 0 → x ∉ zeroSet (refF c e a b) (refG c e)) ∧
      (∀ p : Pt (c + e), 0 ≤ (p 0 : EuclideanSpace ℝ (Fin (c + e + 1))) 0 →
        (p 0 : EuclideanSpace ℝ (Fin (c + e + 1))) 0 ≤
          (p 1 : EuclideanSpace ℝ (Fin (c + e + 1))) 0 →
        ((p 0 : EuclideanSpace ℝ (Fin (c + e + 1))) 0 = 0 ∨
          (p 0 : EuclideanSpace ℝ (Fin (c + e + 1))) 0 =
            (p 1 : EuclideanSpace ℝ (Fin (c + e + 1))) 0) →
        p ∉ zeroSet (refF c e a b) (refG c e)) ∧
      (zeroSet (refF c e a b) (refG c e) ∩ region₀ (c + e)).Finite ∧
      Odd (zeroSet (refF c e a b) (refG c e) ∩ region₀ (c + e)).ncard ∧
      IsLocalHomeomorphOn (coordMap (refF c e a b) (refG c e))
        (zeroSet (refF c e a b) (refG c e) ∩ region₀ (c + e)) := by
  have hc' : 2 * c = 3 * m := by rw [hm, hc, pow_succ]; ring
  have hm0 : 0 < m := by rw [hm]; positivity
  obtain ⟨a, b, h1, h2, h3, h4, h5, h6, h7⟩ := exists_ref_region₀ e hc' hm0
  refine ⟨a, b, h1, h2, h3, h4, h5, ?_, h7⟩
  subst hm
  have hhalf : 2 ^ (s + 1) / 2 = 2 ^ s := by rw [pow_succ]; omega
  rw [hhalf, choose_two_pow_succ] at h6
  rw [Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h6]
  exact odd_choose_two_pow_sub_one (s + 1)
    (by have := Nat.one_le_two_pow (n := s); rw [pow_succ]; omega)

end TopComb.MassPartition
