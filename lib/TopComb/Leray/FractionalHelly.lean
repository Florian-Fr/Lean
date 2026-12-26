module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import TopComb.Leray.FaceNumbers

/-!
# The fractional Helly theorem

Among `n` convex sets in a real vector space of dimension `d` such that at least `a · C(n, d + 1)`
of the families of `d + 1` sets have a common point, at least `(1 - (1 - a)^(1 / (d + 1))) n` have a
common point (`TopComb.Leray.fractional_helly_of_convex`). The bound is due to G. Kalai and to J.
Eckhoff and is the best possible one. It implies the bound `a n / (d + 1)` of M. Katchalski and A.
Liu (`TopComb.Leray.exists_div_mul_le_ncard_of_convex`).

The theorem is a consequence of the upper bound theorem for `d`-collapsible complexes and holds for
all such complexes (`TopComb.Leray.IsCollapsible.exists_card_ge`).

## References

* M. Katchalski, A. Liu, *A problem of geometry in `Rⁿ`*, Proc. Amer. Math. Soc. 75 (1979), 284–288.
* G. Kalai, *Intersection patterns of convex sets*, Israel J. Math. 48 (1984), 161–174.
* J. Eckhoff, *An upper-bound theorem for families of convex sets*, Geom. Dedicata 19 (1985),
  217–227.
-/

@[expose] public section

noncomputable section

open Finset Module TopComb.SetChain

namespace TopComb.Leray

/-- A comparison of binomial coefficients with powers: `(q / n)^(d + 1) ≤ C(q + d, d + 1) / C(n, d +
1)`, without denominators. -/
theorem pow_mul_choose_le (q n d : ℕ) :
    q ^ (d + 1) * n.choose (d + 1) ≤ n ^ (d + 1) * (q + d).choose (d + 1) := by
  have h1 := Nat.descFactorial_le_pow n (d + 1)
  have h2 := Nat.pow_sub_le_descFactorial (q + d) (d + 1)
  rw [show q + d + 1 - (d + 1) = q by omega] at h2
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1 h2
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos (d + 1))
  calc (d + 1).factorial * (q ^ (d + 1) * n.choose (d + 1))
      = q ^ (d + 1) * ((d + 1).factorial * n.choose (d + 1)) := by ring
    _ ≤ (d + 1).factorial * (q + d).choose (d + 1) * n ^ (d + 1) := Nat.mul_le_mul h2 h1
    _ = _ := by ring

/-- **The fractional Helly property of `d`-collapsible complexes** (G. Kalai, *Intersection patterns
of convex sets* (1984); J. Eckhoff, *An upper-bound theorem for families of convex sets* (1985)).
Let `S` be a `d`-collapsible complex on `n ≥ d + 1` vertices, and let `a > 0`. If at least `a · C(n,
d + 1)` of the sets of `d + 1` vertices are faces, then `S` has a face with at least `(1 - (1 -
a)^(1 / (d + 1))) n` vertices. -/
theorem IsCollapsible.exists_card_ge {α : Type*} [Fintype α] {S : Set (Finset α)} {d : ℕ}
    (hS : IsLowerSet S) (hc : IsCollapsible d S) (hn : d + 1 ≤ Fintype.card α) {a : ℝ} (ha : 0 < a)
    (h : a * (Fintype.card α).choose (d + 1) ≤ (faces S (d + 1)).ncard) :
    ∃ s ∈ S, (1 - (1 - a) ^ (1 / (d + 1 : ℝ))) * Fintype.card α ≤ #s := by
  classical
  set n := Fintype.card α with hnα
  have hpos : 0 < (n.choose (d + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1 : 0 < (faces S (d + 1)).ncard := by
    have := (mul_pos ha hpos).trans_le h
    exact_mod_cast this
  obtain ⟨s₀, hs₀⟩ := (Set.ncard_pos (finite_faces S _)).1 h1
  -- a face with the largest number of vertices
  obtain ⟨M, hM, hmax⟩ := Set.exists_max_image S card (Set.toFinite S) ⟨s₀, hs₀.1⟩
  have hMd : d + 1 ≤ #M := hs₀.2 ▸ hmax s₀ hs₀.1
  have hMn : #M ≤ n := card_le_univ M
  refine ⟨M, hM, ?_⟩
  have h2 := hc.ncard_faces_succ_add_choose_le (r := #M - d) hS
    (fun s hs => (hmax s hs).trans (by omega)) (by omega)
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hMn
  rw [← hnα, show n - (#M - d) = q + d by omega] at h2
  have h3 : ((faces S (d + 1)).ncard : ℝ) + (q + d).choose (d + 1) ≤ n.choose (d + 1) := by
    exact_mod_cast h2
  have h4 : (q : ℝ) ^ (d + 1) * n.choose (d + 1) ≤ n ^ (d + 1) * (q + d).choose (d + 1) := by
    exact_mod_cast pow_mul_choose_le q n d
  have h5 : (q : ℝ) ^ (d + 1) ≤ (1 - a) * n ^ (d + 1) := by
    refine le_of_mul_le_mul_right (h4.trans ?_) hpos
    calc (n : ℝ) ^ (d + 1) * (q + d).choose (d + 1)
        ≤ n ^ (d + 1) * ((1 - a) * n.choose (d + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have h6 : ((q : ℝ) / n) ^ (d + 1) ≤ 1 - a := by
    rwa [div_pow, div_le_iff₀ (by positivity)]
  have h7 : (q : ℝ) / n ≤ (1 - a) ^ (1 / (d + 1 : ℝ)) := by
    have h8 := Real.rpow_le_rpow (by positivity) h6 (by positivity : (0 : ℝ) ≤ 1 / (d + 1 : ℝ))
    rwa [one_div, ← Nat.cast_succ, Real.pow_rpow_inv_natCast (by positivity) (by omega),
      Nat.cast_succ, ← one_div] at h8
  rw [div_le_iff₀ hnpos] at h7
  have h8 : (n : ℝ) = #M + q := by exact_mod_cast hq
  linarith

/-- **The fractional Helly theorem** (M. Katchalski, A. Liu, *A problem of geometry in `Rⁿ`*
(1979)), with the bound of G. Kalai, *Intersection patterns of convex sets* (1984), and J. Eckhoff,
*An upper-bound theorem for families of convex sets* (1985). Let `U i` be `n ≥ d + 1` convex sets in
a real vector space of dimension `d`, and let `a > 0`. If at least `a · C(n, d + 1)` of the families
of `d + 1` sets have a common point, then some point lies in at least `(1 - (1 - a)^(1 / (d + 1)))
n` of the sets. -/
theorem fractional_helly_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] {U : ι → Set E} (hU : ∀ i, Convex ℝ (U i))
    (hn : finrank ℝ E + 1 ≤ Fintype.card ι) {a : ℝ} (ha : 0 < a)
    (h : a * (Fintype.card ι).choose (finrank ℝ E + 1) ≤
      {s : Finset ι | #s = finrank ℝ E + 1 ∧ (⋂ i ∈ s, U i).Nonempty}.ncard) :
    ∃ x, (1 - (1 - a) ^ (1 / (finrank ℝ E + 1 : ℝ))) * Fintype.card ι ≤ {i | x ∈ U i}.ncard := by
  have hset : {s : Finset ι | #s = finrank ℝ E + 1 ∧ (⋂ i ∈ s, U i).Nonempty} =
      faces (nerveFaces U) (finrank ℝ E + 1) := by
    ext s
    exact and_comm
  rw [hset] at h
  obtain ⟨s, ⟨x, hx⟩, hs⟩ :=
    (isCollapsible_nerveFaces_of_convex hU).exists_card_ge (isLowerSet_nerveFaces U) hn ha h
  refine ⟨x, hs.trans ?_⟩
  have h1 : #s ≤ {i | x ∈ U i}.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun i hi => Set.mem_iInter₂.1 hx i hi) (Set.toFinite _)
  exact_mod_cast h1

/-- **The fractional Helly theorem**, with the bound of M. Katchalski and A. Liu, *A problem of
geometry in `Rⁿ`* (1979). Let `U i` be `n ≥ d + 1` convex sets in a real vector space of dimension
`d`, and let `a > 0`. If at least `a · C(n, d + 1)` of the families of `d + 1` sets have a common
point, then some point lies in at least `a n / (d + 1)` of the sets. -/
theorem exists_div_mul_le_ncard_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {U : ι → Set E} (hU : ∀ i, Convex ℝ (U i))
    (hn : finrank ℝ E + 1 ≤ Fintype.card ι) {a : ℝ} (ha : 0 < a)
    (h : a * (Fintype.card ι).choose (finrank ℝ E + 1) ≤
      {s : Finset ι | #s = finrank ℝ E + 1 ∧ (⋂ i ∈ s, U i).Nonempty}.ncard) :
    ∃ x, a / (finrank ℝ E + 1) * Fintype.card ι ≤ {i | x ∈ U i}.ncard := by
  obtain ⟨x, hx⟩ := fractional_helly_of_convex hU hn ha h
  refine ⟨x, le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) hx⟩
  have hpos : 0 < ((Fintype.card ι).choose (finrank ℝ E + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos hn
  have ha1 : a ≤ 1 := by
    have h1 : {s : Finset ι | #s = finrank ℝ E + 1 ∧ (⋂ i ∈ s, U i).Nonempty}.ncard ≤
        (Fintype.card ι).choose (finrank ℝ E + 1) := by
      refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
        (ncard_faces_le_choose (Set.univ : Set (Finset ι)) _)
      exact fun s hs => ⟨Set.mem_univ s, hs.1⟩
    have h2 : ({s : Finset ι | #s = finrank ℝ E + 1 ∧ (⋂ i ∈ s, U i).Nonempty}.ncard : ℝ) ≤
        (Fintype.card ι).choose (finrank ℝ E + 1) := by exact_mod_cast h1
    exact le_of_mul_le_mul_right (by linarith) hpos
  have h3 := rpow_one_add_le_one_add_mul_self (s := -a) (p := 1 / (finrank ℝ E + 1 : ℝ))
    (by linarith) (by positivity) (by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ finrank ℝ E)])
  rw [← sub_eq_add_neg] at h3
  have h4 : 1 / (finrank ℝ E + 1 : ℝ) * -a = -(a / (finrank ℝ E + 1)) := by ring
  rw [h4] at h3
  linarith

end TopComb.Leray
