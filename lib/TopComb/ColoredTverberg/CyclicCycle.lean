module

public import TopComb.ColoredTverberg.Cycle
public import TopComb.ColoredTverberg.SubgroupOrbit
public import TopComb.Obstruction.SubgroupDefs
public import TopComb.Prime.TargetComplex

@[expose] public section

/-!
# Cyclic divisibility of the BMZ obstruction evaluation

The signed star-face sum is constant on free subgroup orbits. A cyclic equivariant
coboundary therefore evaluates on the BMZ cycle to a multiple of `r²`, as required for
Lemma 4.3 of arXiv:1806.02484.
-/

noncomputable section

open Finset

namespace TopComb

variable {r d : ℕ}

/-- The BMZ star-face sum is divisible by the subgroup order, by cancellation of the two
orientation twists; this is the orbit count for Lemma 4.3 of arXiv:1806.02484. -/
theorem subgroup_card_dvd_bmzStarSum (G : Subgroup (Equiv.Perm (Fin r)))
    {c : Cochain r ((r - 1) * (d + 1))} (hc : IsEquivariantSubgroup G d c) :
    (Nat.card G : ℤ) ∣ ∑ τ ∈ bmzStarCells r d, bmzStarSign r d τ * c τ := by
  classical
  apply subgroup_card_dvd_sum_of_invariant G
  · intro π τ hτ
    exact mem_bmzStarCells.mpr ((isBMZStar_tupAct_iff π).mpr (mem_bmzStarCells.mp hτ))
  · intro π τ hτ hfix
    have hpi := (mem_bmzStarCells.mp hτ).1.1
    apply Subtype.ext
    exact tupAct_eq_self_imp_eq_one hpi.nonempty hpi.2.1 hfix
  · intro π τ hτ
    have hpi := (mem_bmzStarCells.mp hτ).1.1
    rw [bmzStarSign_tupAct π hpi.nonempty hpi.2.1, hc π π.property τ]
    calc
      _ = (twist d π τ * twist d π τ) * (bmzStarSign r d τ * c τ) := by ring
      _ = _ := by rw [twist_mul_self, one_mul]

/-- A subgroup-equivariant coboundary evaluates to a multiple of `r` times the subgroup order;
this is the boundary count in Lemma 4.3 of arXiv:1806.02484. -/
theorem subgroup_order_dvd_bmzEval_cobdry (G : Subgroup (Equiv.Perm (Fin r)))
    (hr : 2 ≤ r) (hd : 1 ≤ d)
    {c : Cochain r ((r - 1) * (d + 1))} (hc : IsEquivariantSubgroup G d c) :
    ((r * Nat.card G : ℕ) : ℤ) ∣
      bmzEval r d (cobdry (bmzCx r d) (fun _ => (r - 1) * (d + 1)) c) := by
  rw [bmzEval_cobdry hr hd, Nat.cast_mul]
  exact mul_dvd_mul_left (r : ℤ) (subgroup_card_dvd_bmzStarSum G hc)

/-- A cyclic equivariant coboundary evaluates to a multiple of `r²`, the cyclic obstruction
divisibility of Lemma 4.3 of arXiv:1806.02484. -/
theorem square_dvd_bmzEval_cobdry (hr : 2 ≤ r) (hd : 1 ≤ d)
    {c : Cochain r ((r - 1) * (d + 1))}
    (hc : IsEquivariantSubgroup (Subgroup.zpowers (finRotate r)) d c) :
    ((r * r : ℕ) : ℤ) ∣
      bmzEval r d (cobdry (bmzCx r d) (fun _ => (r - 1) * (d + 1)) c) := by
  simpa only [natCard_zpowers_finRotate hr] using
    subgroup_order_dvd_bmzEval_cobdry (Subgroup.zpowers (finRotate r)) hr hd hc

end TopComb
