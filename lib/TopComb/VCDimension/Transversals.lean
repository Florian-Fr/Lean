module

public import TopComb.VCDimension.MeasureEpsilonNets

/-!
# Transversals of families of bounded dimension

* `TopComb.VCDimension.netSize_one_div_le`: the number of points in the epsilon net theorem for
  `ε = 1 / r`, `r ≥ 2`, is at most `94 d r ln r`.
* `TopComb.VCDimension.exists_piercing_le_mul_log`: a finite family of nonempty sets of
  Vapnik–Chervonenkis dimension at most `d`, `d ≥ 1`, with the fractional transversal number `τ*`
  has a transversal of at most `94 d t ln t` points, where `t = max τ* 2`.
* `TopComb.VCDimension.exists_vcDimLE_iff_forall_epsNet`: a family has finite dimension if and only
  if for every `ε > 0` the restrictions of the family to finite sets have ε-nets of bounded size. A
  `1 / 2`-net for the family of all subsets of a finite set `A` has at least `|A| / 2` elements.

In the second statement `t` cannot be replaced by `τ*`. For the sets `X \ {x}` in a set `X` of `n`
points the dimension is `1`, the transversal number is `2` and `τ* = n / (n - 1)`, so `τ* ln τ*`
tends to `0`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Corollary 10.2.7 and Section 10.4.
-/

@[expose] public section

open Finset TopComb.AbstractConvexity TopComb.Piercing

namespace TopComb.VCDimension

variable {X ι : Type*} {𝓕 : Set (Set X)} {d : ℕ}

/-- The number of points in the epsilon net theorem for `ε = 1 / r` is at most `94 d r ln r`. -/
theorem netSize_one_div_le (hd : 1 ≤ d) {r : ℝ} (hr : 2 ≤ r) :
    (netSize d (1 / r) : ℝ) ≤ 94 * d * r * Real.log r := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hr0 : 0 < r := by linarith
  have hl2 := Real.log_two_gt_d9
  have hlr : Real.log 2 ≤ Real.log r := Real.log_le_log two_pos hr
  have h1 : Real.logb 2 (2 / (1 / r)) ≤ 2.886 * Real.log r := by
    rw [div_div_eq_mul_div, div_one, Real.logb, Real.log_mul two_ne_zero hr0.ne',
      div_le_iff₀ (Real.log_pos one_lt_two)]
    nlinarith
  have h2 : 1 ≤ d * r := by nlinarith
  have h3 : 2 * (0.69 : ℝ) ≤ d * r * Real.log r :=
    mul_le_mul (by nlinarith) (by linarith) (by norm_num) (by positivity)
  have h4 : 32 * (d / (1 / r)) * Real.logb 2 (2 / (1 / r)) ≤ 92.4 * (d * r * Real.log r) := by
    rw [div_div_eq_mul_div, div_one]
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 32 * (d * r) by positivity)
    linarith
  have h5 : 0 ≤ 32 * (d / (1 / r)) * Real.logb 2 (2 / (1 / r)) := by
    have h6 : 1 ≤ 2 / (1 / r) := by
      rw [div_div_eq_mul_div, div_one]
      linarith
    have := Real.logb_nonneg one_lt_two h6
    positivity
  have h6 := Nat.ceil_lt_add_one h5
  rw [netSize]
  linarith

/-- **Transversals of families of bounded dimension** (J. Matoušek, *Lectures on Discrete Geometry*,
Corollary 10.2.7). Let `U i` be a finite family of nonempty sets of dimension at most `d`, `d ≥ 1`,
and let `t = max τ* 2`. There are at most `94 d t ln t` points such that every `U i` contains one of
them. -/
theorem exists_piercing_le_mul_log [Finite ι] {U : ι → Set X} (hU : ∀ i, (U i).Nonempty)
    (h : VCDimLE (Set.range U) d) (hd : 1 ≤ d) :
    ∃ N : Finset X, (#N : ℝ) ≤ 94 * d * max (fractionalTransversalNumber U) 2 *
      Real.log (max (fractionalTransversalNumber U) 2) ∧ ∀ i, ∃ x ∈ N, x ∈ U i := by
  classical
  have := Fintype.ofFinite ι
  set t := max (fractionalTransversalNumber U) 2 with ht
  have ht2 : 2 ≤ t := le_max_right _ _
  have ht0 : 0 < t := by linarith
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have := Real.log_nonneg (show 1 ≤ t by linarith)
    exact ⟨∅, by simpa using by positivity, fun i => hι.elim i⟩
  obtain ⟨w, y, hw, hy, hwy⟩ := exists_isFractionalTransversal_isFractionalMatching hU
  have h1 : fractionalTransversalNumber U = mass w Set.univ := by
    refine IsLeast.csInf_eq ⟨⟨w, hw, rfl⟩, ?_⟩
    rintro _ ⟨w', hw', rfl⟩
    exact hwy.trans_le (hy.sum_le hw')
  set v := mass w Set.univ with hv
  have hv0 : 0 < v := by
    refine zero_lt_one.trans_le ((hw.2 i₀).trans ?_)
    rw [hv, mass_univ, mass]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => hw.1 x
  obtain ⟨N, -, hN, hNU⟩ := exists_epsNet_mass h (w := v⁻¹ • w)
    (smul_nonneg (inv_nonneg.2 hv0.le) hw.1)
    (by rw [mass_smul (inv_ne_zero hv0.ne'), ← hv, inv_mul_cancel₀ hv0.ne']) hd
    (ε := 1 / t) (by positivity) ((div_le_one ht0).2 (by linarith))
  refine ⟨N, (Nat.cast_le.2 hN).trans (netSize_one_div_le hd ht2), fun i => ?_⟩
  obtain ⟨x, hx, hxU⟩ := hNU (U i) ⟨i, rfl⟩ (by
    rw [mass_smul (inv_ne_zero hv0.ne'), inv_mul_eq_div]
    refine div_le_div₀ (zero_le_one.trans (hw.2 i)) (hw.2 i) hv0 ?_
    rw [← h1]
    exact le_max_left _ _)
  exact ⟨x, hx, hxU⟩

/-! ### Restrictions to finite sets -/

open scoped Classical in
/-- **Complete families have only large nets.** If the finite set `A` is shattered by `𝓕` and `N ⊆
A` meets all members of `𝓕` that contain at least half of the elements of `A`, then `N` has at least
half of the elements of `A`. -/
theorem card_le_two_mul_of_isShattered {A N : Finset X} (hA : IsShattered 𝓕 A)
    (h : ∀ S ∈ 𝓕, (1 / 2 : ℝ) * #A ≤ #{x ∈ A | x ∈ S} → ∃ x ∈ N, x ∈ S) (hN : N ⊆ A) :
    #A ≤ 2 * #N := by
  by_contra! hlt
  obtain ⟨S, hS, hSA⟩ := isShattered_iff.1 hA (A \ N) sdiff_subset
  have h1 : {x ∈ A | x ∈ S} = A \ N := by
    ext x
    rw [mem_filter]
    exact ⟨fun hx => (hSA x hx.1).1 hx.2, fun hx =>
      ⟨(mem_sdiff.1 hx).1, (hSA x (mem_sdiff.1 hx).1).2 hx⟩⟩
  obtain ⟨x, hx, hxS⟩ := h S hS (by
    rw [h1, card_sdiff_of_subset hN, Nat.cast_sub (card_le_card hN)]
    have : (2 * #N : ℝ) < #A := by exact_mod_cast hlt
    linarith)
  exact (mem_sdiff.1 ((hSA x (hN hx)).1 hxS)).2 hx

open scoped Classical in
/-- **The epsilon net theorem characterizes the families of finite dimension** (J. Matoušek,
*Lectures on Discrete Geometry*, p. 252). The dimension of `𝓕` is finite if and only if for every
`ε > 0` there is a number `s` such that for every nonempty finite set `Y` the restriction of `𝓕` to
`Y` has an ε-net with at most `s` elements in `Y`. -/
theorem exists_vcDimLE_iff_forall_epsNet :
    (∃ d, VCDimLE 𝓕 d) ↔ ∀ ε : ℝ, 0 < ε → ∃ s : ℕ, ∀ Y : Finset X, Y.Nonempty →
      ∃ N ⊆ Y, #N ≤ s ∧ ∀ S ∈ 𝓕, ε * #Y ≤ #{x ∈ Y | x ∈ S} → ∃ x ∈ N, x ∈ S := by
  constructor
  · rintro ⟨d, hd⟩ ε hε
    rcases le_or_gt ε 1 with hε1 | hε1
    · have hd' : VCDimLE (Set.range ((↑) : 𝓕 → Set X)) (max d 1) := by
        rw [Subtype.range_coe]
        exact hd.mono (le_max_left _ _)
      refine ⟨⌈8 * (max d 1 : ℕ) / ε * Real.logb 2 (8 * (max d 1 : ℕ) / ε)⌉₊, fun Y hY => ?_⟩
      obtain ⟨N, hN, hNs, h⟩ := exists_epsNet_of_not_shatters ((↑) : 𝓕 → Set X) hY
        (le_max_right d 1) (fun T _ hT => hd'.exists_filter_ne T hT) hε hε1
      exact ⟨N, hN, hNs, fun S hS hSY => h ⟨S, hS⟩ hSY⟩
    · refine ⟨0, fun Y hY => ⟨∅, empty_subset _, by simp, fun S _ hSY => ?_⟩⟩
      have h1 : (#{x ∈ Y | x ∈ S} : ℝ) ≤ #Y := Nat.cast_le.2 (card_filter_le _ _)
      have h2 : (0 : ℝ) < #Y := Nat.cast_pos.2 (card_pos.2 hY)
      nlinarith
  · intro h
    obtain ⟨s, hs⟩ := h (1 / 2) (by norm_num)
    refine ⟨2 * s, vcDimLE_iff.2 fun A hA => ?_⟩
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨N, hN, hNs, h1⟩ := hs A hne
    have := card_le_two_mul_of_isShattered hA h1 hN
    omega

end TopComb.VCDimension
