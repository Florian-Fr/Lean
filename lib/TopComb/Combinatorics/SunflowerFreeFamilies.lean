module

public import TopComb.Combinatorics.Sunflowers
public import TopComb.TensorRank.SliceRank
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Families of subsets of a finite set without a sunflower of three sets

By a theorem of E. Naslund and W. F. Sawin, a family of subsets of a set with `n` elements that
contains no sunflower of three sets has at most `3 (n + 1) ∑_{k ≤ n/3} C(n, k)` members. Hence the
largest families have at most `(3 / 2^{2/3})^{n (1 + o(1))}` members, where `3 / 2^{2/3} < 1.89`.

* `TopComb.sunflowerCapacity k`: the upper limit of `F(n)^{1/n}`, where `F(n)` is the largest size
  of a `k`-sunflower-free family of subsets of a set with `n` elements;
* `TopComb.card_le_of_sunflowerFree_of_card_eq`: a family of sets of the same size without
  `3`-sunflowers has at most `3 ∑_{k ≤ n/3} C(n, k)` members;
* `TopComb.card_le_of_sunflowerFree_three`: the bound `3 (n + 1) ∑_{k ≤ n/3} C(n, k)`;
* `TopComb.card_le_of_sunflowerFree_three'`: the bound `3 n ∑_{k ≤ n/3} C(n, k)` for `n ≥ 1`;
* `TopComb.sum_choose_third_le`: `∑_{k ≤ n/3} C(n, k) ≤ (3 / 2^{2/3})ⁿ`;
* `TopComb.sunflowerCapacity_three_le`: the capacity for `k = 3` is at most `3 / 2^{2/3}`;
* `TopComb.capsetCapacity`, `TopComb.sunflowerCapacity_three_le_sqrt`: the capacity for `k = 3` is
  at most `√(1 + C)`, where `C` is the capacity of the sets in `𝔽₃ⁿ` without arithmetic progressions
  of length three.

## Implementation notes

For subsets `x₀, x₁, x₂` of `α`, seen as `0`-`1`-vectors, the function
`T(x) = ∏ⱼ (2 - x₀ⱼ - x₁ⱼ - x₂ⱼ)` vanishes if and only if an element `j` lies in exactly two of the
sets. On a layer of a sunflower-free family it is therefore diagonal, and its slice rank is the size
of the layer. In the expansion of the product each term has a variable `xᵢ` that occurs in at most
`n/3` factors, so that the slice rank is at most `3 ∑_{k ≤ n/3} C(n, k)`.

## References

* E. Naslund, W. F. Sawin, *Upper bounds for sunflower-free sets*, Forum Math. Sigma 5 (2017) e15,
  arXiv:1606.09575.
-/

@[expose] public section

open Finset Filter Topology

namespace TopComb

/-! ### The layers -/

section Layers

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- The number of subsets with at most a third of the elements. -/
theorem card_filter_three_mul_card_le :
    #{s : Finset α | 3 * #s ≤ Fintype.card α} =
      ∑ k ∈ range (Fintype.card α / 3 + 1), (Fintype.card α).choose k := by
  rw [card_eq_sum_card_fiberwise (f := card) (t := range (Fintype.card α / 3 + 1))]
  · refine sum_congr rfl fun k hk => ?_
    rw [← card_univ (α := α), ← card_powersetCard]
    congr 1
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    have := mem_range.1 hk
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by rw [card_univ] at *; omega, h⟩
  · intro s hs
    have := (mem_filter.1 (mem_coe.1 hs)).2
    exact mem_coe.2 (mem_range.2 (by omega))

/-- The function `∏ⱼ (2 - x₀ⱼ - x₁ⱼ - x₂ⱼ)` of three subsets, seen as `0`-`1`-vectors, is a sum of
`3 ∑_{k ≤ n/3} C(n, k)` slices. -/
theorem hasSliceRankLE_sunflower :
    SliceRank.HasSliceRankLE
      (fun x : Fin 3 → Finset α => ∏ j, (2 - ∑ i, if j ∈ x i then (1 : ℚ) else 0))
      (3 * ∑ k ∈ range (Fintype.card α / 3 + 1), (Fintype.card α).choose k) := by
  have h := SliceRank.hasSliceRankLE_of_expansion (ι := Fin 3) (X := fun _ => Finset α) (K := ℚ)
    (univ : Finset (α → Option (Fin 3)))
    (T := fun x => ∏ j, (2 - ∑ i, if j ∈ x i then (1 : ℚ) else 0))
    (fun s => ∏ j, if s j = none then 2 else -1)
    (fun i s => ({j | s j = some i} : Finset α))
    (fun _ t A => ∏ j ∈ t, if j ∈ A then (1 : ℚ) else 0)
    (fun _ => {s : Finset α | 3 * #s ≤ Fintype.card α}) ?_ ?_
  · rwa [Fin.sum_const, card_filter_three_mul_card_le, smul_eq_mul] at h
  · intro x
    have h1 : ∀ j, (2 - ∑ i, if j ∈ x i then (1 : ℚ) else 0) =
        ∑ o : Option (Fin 3), (if o = none then 2 else -1) *
          ∏ i, if o = some i then (if j ∈ x i then (1 : ℚ) else 0) else 1 := by
      intro j
      rw [Fintype.sum_option]
      simp [sub_eq_add_neg, sum_ite]
    simp only [h1]
    rw [prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun s _ => ?_
    rw [prod_mul_distrib, Finset.prod_comm]
    refine congrArg _ (prod_congr rfl fun i _ => ?_)
    rw [prod_filter]
  · intro s _
    by_contra! hcon
    have h2 : ∑ i : Fin 3, #{j | s j = some i} ≤ Fintype.card α := by
      rw [← card_biUnion]
      · exact card_le_univ _
      · exact fun i _ i' _ hne => disjoint_filter.2 fun j _ h h' =>
          hne (Option.some_injective _ (h.symm.trans h'))
    simp only [mem_filter, mem_univ, true_and, not_le] at hcon
    have := hcon 0; have := hcon 1; have := hcon 2
    rw [Fin.sum_univ_three] at h2
    omega

/-- **Theorem 3 of Naslund and Sawin for the layers**: a family of sets of the same size without a
sunflower of three sets, in a set with `n` elements, has at most `3 ∑_{k ≤ n/3} C(n, k)` members
(arXiv:1606.09575, Section 2). -/
theorem card_le_of_sunflowerFree_of_card_eq {𝓕 : Finset (Finset α)} (h : SunflowerFree 3 𝓕)
    {l : ℕ} (hl : ∀ A ∈ 𝓕, #A = l) :
    #𝓕 ≤ 3 * ∑ k ∈ range (Fintype.card α / 3 + 1), (Fintype.card α).choose k := by
  have h1 := (hasSliceRankLE_sunflower (α := α)).comp fun (_ : Fin 3) (A : 𝓕) => (A : Finset α)
  rw [← Fintype.card_coe]
  refine SliceRank.card_le_of_hasSliceRankLE (fun x => ?_) h1
  have hT : ∏ j, (2 - ∑ i, if j ∈ (x i : Finset α) then (1 : ℚ) else 0) ≠ 0 ↔
      ∀ j, ¬ ((j ∈ (x 0 : Finset α) ∧ j ∈ (x 1 : Finset α) ∧ j ∉ (x 2 : Finset α)) ∨
        (j ∈ (x 0 : Finset α) ∧ j ∉ (x 1 : Finset α) ∧ j ∈ (x 2 : Finset α)) ∨
        (j ∉ (x 0 : Finset α) ∧ j ∈ (x 1 : Finset α) ∧ j ∈ (x 2 : Finset α))) := by
    simp only [ne_eq, prod_eq_zero_iff, mem_univ, true_and, not_exists]
    refine forall_congr' fun j => not_congr ?_
    rw [Fin.sum_univ_three]
    by_cases h0 : j ∈ (x 0 : Finset α) <;> by_cases h1 : j ∈ (x 1 : Finset α) <;>
      by_cases h2 : j ∈ (x 2 : Finset α) <;> simp [h0, h1, h2] <;> norm_num
  rw [hT]
  have hsub : ∀ A B : 𝓕, A ≠ B → ∃ j, j ∈ (A : Finset α) ∧ j ∉ (B : Finset α) := by
    intro A B hAB
    by_contra! hcon
    exact hAB (Subtype.ext (eq_of_subset_of_card_le (fun j => hcon j)
      (by rw [hl _ A.2, hl _ B.2])))
  constructor
  · intro hx
    have h01 : x 0 = x 1 ∨ x 0 = x 2 ∨ x 1 = x 2 := by
      by_contra! hne
      obtain ⟨j, hj⟩ := sunflowerFree_three_iff.1 h _ (x 0).2 _ (x 1).2 _ (x 2).2
        (fun h => hne.1 (Subtype.ext h)) (fun h => hne.2.1 (Subtype.ext h))
        (fun h => hne.2.2 (Subtype.ext h))
      exact hx j hj
    have h012 : x 0 = x 1 ∧ x 0 = x 2 := by
      by_contra hne
      rcases h01 with h0 | h0 | h0
      · obtain ⟨j, hj⟩ := hsub (x 0) (x 2) fun h => hne ⟨h0, h⟩
        exact hx j (Or.inl ⟨hj.1, h0 ▸ hj.1, hj.2⟩)
      · obtain ⟨j, hj⟩ := hsub (x 0) (x 1) fun h => hne ⟨h, h0⟩
        exact hx j (Or.inr (Or.inl ⟨hj.1, hj.2, h0 ▸ hj.1⟩))
      · obtain ⟨j, hj⟩ := hsub (x 1) (x 0) fun h => hne ⟨h.symm, h.symm.trans h0⟩
        exact hx j (Or.inr (Or.inr ⟨hj.2, hj.1, h0 ▸ hj.1⟩))
    have : ∀ i, x i = x 0 := fun i => by
      fin_cases i
      · rfl
      · exact h012.1.symm
      · exact h012.2.symm
    exact fun i j => (this i).trans (this j).symm
  · intro hx j
    rw [hx 1 0, hx 2 0]
    tauto

/-- **The bound of Naslund and Sawin with the factor `3 n`** (abstract of arXiv:1606.09575): for
`n ≥ 1`, a family of subsets of a set with `n` elements without a sunflower of three sets has at
most `3 n ∑_{k ≤ n/3} C(n, k)` members. For `n = 0` the family of the empty set has one member. -/
theorem card_le_of_sunflowerFree_three' [Nonempty α] {𝓕 : Finset (Finset α)}
    (h : SunflowerFree 3 𝓕) :
    #𝓕 ≤ 3 * Fintype.card α *
      ∑ k ∈ range (Fintype.card α / 3 + 1), (Fintype.card α).choose k := by
  set n := Fintype.card α with hn
  have hn0 : 0 < n := Fintype.card_pos
  set B := ∑ k ∈ range (n / 3 + 1), n.choose k with hS
  have hS1 : 1 ≤ B := by
    have := single_le_sum (f := fun k => n.choose k) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (Nat.succ_pos (n / 3)))
    simpa using this
  have h0 : #{A ∈ 𝓕 | #A = 0} ≤ 1 := by
    refine (card_le_card (t := {∅}) fun A hA => ?_).trans (card_singleton _).le
    simpa using (mem_filter.1 hA).2
  have h1 : #{A ∈ 𝓕 | #A = n} ≤ 1 := by
    refine (card_le_card (t := {univ}) fun A hA => ?_).trans (card_singleton _).le
    exact mem_singleton.2 (card_eq_iff_eq_univ A |>.1 (mem_filter.1 hA).2)
  have hsum : #𝓕 = ∑ l ∈ range (n + 1), #{A ∈ 𝓕 | #A = l} :=
    card_eq_sum_card_fiberwise fun A _ =>
      mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (card_le_univ A)))
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h2 : ∑ l ∈ range m, #{A ∈ 𝓕 | #A = l + 1} ≤ m * (3 * B) := by
    refine (sum_le_card_nsmul _ _ (3 * B) fun l _ => ?_).trans (by simp)
    exact card_le_of_sunflowerFree_of_card_eq (h.mono (filter_subset _ _))
      fun A hA => (mem_filter.1 hA).2
  rw [hsum, sum_range_succ, hm, sum_range_succ', ← hm]
  calc _ ≤ m * (3 * B) + 1 + 1 := by omega
    _ ≤ m * (3 * B) + 3 * B := by omega
    _ = 3 * n * B := by rw [hm]; ring

/-- **Theorem 3 of Naslund and Sawin** (*Upper bounds for sunflower-free sets*, arXiv:1606.09575). A
family of subsets of a set with `n` elements without a sunflower of three sets has at most
`3 (n + 1) ∑_{k ≤ n/3} C(n, k)` members. -/
theorem card_le_of_sunflowerFree_three {𝓕 : Finset (Finset α)} (h : SunflowerFree 3 𝓕) :
    #𝓕 ≤ 3 * (Fintype.card α + 1) *
      ∑ k ∈ range (Fintype.card α / 3 + 1), (Fintype.card α).choose k := by
  rcases isEmpty_or_nonempty α with hα | hα
  · have : #𝓕 ≤ 1 := (card_le_univ 𝓕).trans (by simp)
    simpa using this.trans (by norm_num)
  · refine (card_le_of_sunflowerFree_three' h).trans ?_
    gcongr
    omega

end Layers

/-! ### The exponential bound -/

/-- `∑_{k ≤ n/3} C(n, k) ≤ (3 / 2^{2/3})ⁿ`. -/
theorem sum_choose_third_le (n : ℕ) :
    ((∑ k ∈ range (n / 3 + 1), n.choose k : ℕ) : ℝ) ≤ (3 / 2 ^ (2 / 3 : ℝ)) ^ n := by
  have h2 : (0 : ℝ) < 2 := two_pos
  have hc : (3 / 2 ^ (2 / 3 : ℝ) : ℝ) = 2 ^ (1 / 3 : ℝ) * (1 / 2 + 1) := by
    rw [div_eq_iff (by positivity), mul_right_comm, ← Real.rpow_add h2]
    norm_num
  rw [hc, mul_pow, add_pow, mul_sum, Nat.cast_sum]
  refine (sum_le_sum (g := fun k : ℕ => ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ n *
    ((1 / 2) ^ k * 1 ^ (n - k) * (n.choose k : ℝ))) fun k hk => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => by positivity)
  · have hk' : 3 * k ≤ n := by have := mem_range.1 hk; omega
    have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ n * (1 / 2) ^ k := by
      rw [← Real.rpow_mul_natCast h2.le, one_div_pow, ← Real.rpow_natCast 2 k, ← div_eq_mul_one_div,
        ← Real.rpow_sub h2]
      refine Real.one_le_rpow one_le_two ?_
      have : (3 * k : ℝ) ≤ n := by exact_mod_cast hk'
      linarith
    calc (n.choose k : ℝ) ≤ ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ n * (1 / 2) ^ k * n.choose k :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) h1
      _ = _ := by rw [one_pow]; ring
  · have := mem_range.1 hk
    exact mem_range.2 (by omega)

/-- The *Erdős–Szemerédi `k`-sunflower-free capacity* `μ_k`: the upper limit of `F(n)^{1/n}`, where
`F(n)` is the largest number of members of a `k`-sunflower-free family of subsets of a set with `n`
elements. -/
noncomputable def sunflowerCapacity (k : ℕ) : ℝ :=
  limsup (fun n : ℕ => (maxSunflowerFree k n : ℝ) ^ (1 / n : ℝ)) atTop

/-- An upper limit is bounded by the limit of a larger sequence. -/
private theorem limsup_le_of_tendsto {u v : ℕ → ℝ} {L : ℝ} (hu : ∀ n, 0 ≤ u n)
    (h : ∀ᶠ n in atTop, u n ≤ v n) (hv : Tendsto v atTop (𝓝 L)) : limsup u atTop ≤ L := by
  rw [← hv.limsup_eq]
  exact limsup_le_limsup h (isCoboundedUnder_le_of_le atTop hu) hv.isBoundedUnder_le

private theorem tendsto_const_rpow_one_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => c ^ (1 / n : ℝ)) atTop (𝓝 1) := by
  have := (tendsto_const_nhds (x := c)).rpow tendsto_one_div_atTop_nhds_zero_nat (Or.inl hc.ne')
  simpa using this

/-- **Theorem 3 of Naslund and Sawin, the capacity** (*Upper bounds for sunflower-free sets*,
arXiv:1606.09575): the largest families of subsets of a set with `n` elements without a sunflower of
three sets have at most `(3 / 2^{2/3})^{n (1 + o(1))}` members. -/
theorem sunflowerCapacity_three_le : sunflowerCapacity 3 ≤ 3 / 2 ^ (2 / 3 : ℝ) := by
  set c : ℝ := 3 / 2 ^ (2 / 3 : ℝ) with hc
  have hc0 : 0 < c := by positivity
  refine limsup_le_of_tendsto (v := fun n : ℕ => (3 : ℝ) ^ (1 / n : ℝ) * (n : ℝ) ^ (1 / n : ℝ) * c)
    (fun n => by positivity) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have h1 : (maxSunflowerFree 3 n : ℝ) ≤ 3 * n * c ^ n := by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have h := maxSunflowerFree_le (n := n) fun 𝓕 h => card_le_of_sunflowerFree_three' h
      rw [Fintype.card_fin] at h
      calc (maxSunflowerFree 3 n : ℝ)
          ≤ ((3 * n * ∑ k ∈ range (n / 3 + 1), n.choose k : ℕ) : ℝ) := by exact_mod_cast h
        _ = 3 * n * ((∑ k ∈ range (n / 3 + 1), n.choose k : ℕ) : ℝ) := by push_cast; ring
        _ ≤ _ := by gcongr; exact sum_choose_third_le n
    calc (maxSunflowerFree 3 n : ℝ) ^ (1 / n : ℝ) ≤ (3 * n * c ^ n) ^ (1 / n : ℝ) := by gcongr
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num)
          (by positivity), ← Real.rpow_natCast c n, ← Real.rpow_mul hc0.le,
          mul_one_div_cancel hn', Real.rpow_one]
  · have h1 := (tendsto_const_rpow_one_div (c := 3) (by norm_num)).mul
      (tendsto_rpow_div.comp tendsto_natCast_atTop_atTop)
    simpa [Function.comp_def] using h1.mul_const c

/-! ### Sets without arithmetic progressions in `𝔽₃ⁿ` -/

/-- The largest size of a *capset*: a subset of `𝔽₃ⁿ` without an arithmetic progression of length
three. -/
noncomputable def capsetNumber (n : ℕ) : ℕ :=
  addRothNumber (univ : Finset (Fin n → ZMod 3))

/-- The *capset capacity*: the upper limit of `a(n)^{1/n}`, where `a(n)` is the largest size of a
capset in `𝔽₃ⁿ`. -/
noncomputable def capsetCapacity : ℝ :=
  limsup (fun n : ℕ => (capsetNumber n : ℝ) ^ (1 / n : ℝ)) atTop

/-- A capset in a vector space `𝔽₃ᶥ` with `|ι| = n` coordinates has at most `capsetNumber n`
elements. -/
theorem card_le_capsetNumber {ι : Type*} [Fintype ι] {A : Finset (ι → ZMod 3)}
    (hA : ThreeAPFree (A : Set (ι → ZMod 3))) {n : ℕ} (hn : Fintype.card ι = n) :
    #A ≤ capsetNumber n := by
  classical
  let e : (ι → ZMod 3) ≃+ (Fin n → ZMod 3) :=
    { Equiv.arrowCongr (Fintype.equivFinOfCardEq hn) (Equiv.refl _) with
      map_add' := fun x y => rfl }
  rw [← card_map e.toEquiv.toEmbedding]
  refine ThreeAPFree.le_addRothNumber ?_ (subset_univ _)
  rw [coe_map]
  exact ThreeAPFree.image' e e.injective.injOn hA

theorem capsetNumber_le (n : ℕ) : capsetNumber n ≤ 3 ^ n :=
  (addRothNumber_le _).trans (by simp)

/-- Products of capsets are capsets. -/
theorem capsetNumber_pow_le (m k : ℕ) : capsetNumber m ^ k ≤ capsetNumber (m * k) := by
  classical
  obtain ⟨A, -, hc, hA⟩ := addRothNumber_spec (univ : Finset (Fin m → ZMod 3))
  have h1 : ThreeAPFree (Fintype.piFinset fun _ : Fin k => A : Set (Fin k → Fin m → ZMod 3)) := by
    rw [Fintype.coe_piFinset]
    exact threeAPFree_pi fun _ => hA
  let e : (Fin k → Fin m → ZMod 3) ≃+ (Fin k × Fin m → ZMod 3) :=
    { (Equiv.curry (Fin k) (Fin m) (ZMod 3)).symm with map_add' := fun x y => rfl }
  have h2 : ThreeAPFree ((Fintype.piFinset fun _ : Fin k => A).map e.toEquiv.toEmbedding :
      Set (Fin k × Fin m → ZMod 3)) := by
    rw [coe_map]
    exact ThreeAPFree.image' e e.injective.injOn h1
  have h3 := card_le_capsetNumber h2 (n := m * k) (by simp [mul_comm])
  rwa [card_map, Fintype.card_piFinset_const, hc] at h3

/-- The sizes of capsets are bounded by the powers of the capset capacity. -/
theorem capsetNumber_le_pow (n : ℕ) : (capsetNumber n : ℝ) ≤ capsetCapacity ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using capsetNumber_le 0
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      fun n : ℕ => (capsetNumber n : ℝ) ^ (1 / n : ℝ) := by
    refine isBoundedUnder_of_eventually_le (a := 3) ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (m : ℝ) ≠ 0 := by positivity
    calc (capsetNumber m : ℝ) ^ (1 / m : ℝ) ≤ ((3 : ℝ) ^ m) ^ (1 / m : ℝ) := by
          gcongr
          exact_mod_cast capsetNumber_le m
      _ = 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hm',
          Real.rpow_one]
  have h : (capsetNumber n : ℝ) ^ (1 / n : ℝ) ≤ capsetCapacity := by
    refine le_limsup_of_frequently_le (frequently_atTop.2 fun N => ?_) hbdd
    refine ⟨n * (N + 1), by nlinarith, ?_⟩
    have h1 : ((capsetNumber n : ℝ)) ^ (N + 1) ≤ capsetNumber (n * (N + 1)) := by
      exact_mod_cast capsetNumber_pow_le n (N + 1)
    calc (capsetNumber n : ℝ) ^ (1 / n : ℝ)
        = ((capsetNumber n : ℝ) ^ (N + 1)) ^ (1 / (n * (N + 1) : ℕ) : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
          congr 1
          push_cast
          field_simp
      _ ≤ _ := by gcongr
  calc (capsetNumber n : ℝ) = ((capsetNumber n : ℝ) ^ (1 / n : ℝ)) ^ n := by
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), one_div_mul_cancel hn', Real.rpow_one]
    _ ≤ _ := by gcongr

/-- The element of `𝔽₃` that belongs to a subset, not everything, of a set with two elements. -/
private def digit (a b : Bool) : ZMod 3 := if a then 1 else if b then 2 else 0

private theorem digit_inj : ∀ a a' b b' : Bool, ¬ (a = true ∧ a' = true) →
    ¬ (b = true ∧ b' = true) → digit a a' = digit b b' →
      (a = true ↔ b = true) ∧ (a' = true ↔ b' = true) := by decide

private theorem digit_add : ∀ a a' b b' c c' : Bool, ¬ (a = true ∧ a' = true) →
    ¬ (b = true ∧ b' = true) → ¬ (c = true ∧ c' = true) →
    digit a a' + digit c c' = digit b b' + digit b b' →
      ¬ ((a = true ∧ b = true ∧ ¬ c = true) ∨ (a = true ∧ ¬ b = true ∧ c = true) ∨
        (¬ a = true ∧ b = true ∧ c = true)) ∧
      ¬ ((a' = true ∧ b' = true ∧ ¬ c' = true) ∨ (a' = true ∧ ¬ b' = true ∧ c' = true) ∨
        (¬ a' = true ∧ b' = true ∧ c' = true)) := by
  rintro (_ | _) (_ | _) (_ | _) (_ | _) (_ | _) (_ | _) <;> decide

/-- A family of subsets of a set with `2 n` elements without a sunflower of three sets has at most
`(1 + C)ⁿ` members, where `C` is the capset capacity. -/
theorem card_le_one_add_capsetCapacity_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝓕 : Finset (Finset (ι × Bool))} (h : SunflowerFree 3 𝓕) :
    (#𝓕 : ℝ) ≤ (1 + capsetCapacity) ^ Fintype.card ι := by
  let p : Finset (ι × Bool) → Finset ι := fun A => {i | (i, false) ∈ A ∧ (i, true) ∈ A}
  have key : ∀ T : Finset ι, (#{A ∈ 𝓕 | p A = T} : ℝ) ≤ capsetCapacity ^ (Fintype.card ι - #T) := by
    intro T
    let f : Finset (ι × Bool) → ({i // i ∉ T} → ZMod 3) := fun A i =>
      digit (decide ((i.1, false) ∈ A)) (decide ((i.1, true) ∈ A))
    have hp : ∀ {A}, A ∈ ({A ∈ 𝓕 | p A = T} : Finset _) →
        ∀ i, i ∈ T ↔ (i, false) ∈ A ∧ (i, true) ∈ A := by
      intro A hA i
      rw [← (mem_filter.1 hA).2]
      simp [p]
    have hinj : Set.InjOn f ({A ∈ 𝓕 | p A = T} : Finset _) := by
      intro A hA B hB hAB
      have hA := hp hA
      have hB := hp hB
      ext ⟨i, b⟩
      by_cases hi : i ∈ T
      · have h1 := (hA i).1 hi
        have h2 := (hB i).1 hi
        cases b <;> simp [h1, h2]
      · have h0 := congrFun hAB ⟨i, hi⟩
        have h1 := mt (hA i).2 hi
        have h2 := mt (hB i).2 hi
        have h3 := digit_inj _ _ _ _ (by simpa using h1) (by simpa using h2) h0
        simp only [decide_eq_true_eq] at h3
        cases b
        exacts [h3.1, h3.2]
    have hfree : ThreeAPFree (({A ∈ 𝓕 | p A = T} : Finset _).image f :
        Set ({i // i ∉ T} → ZMod 3)) := by
      intro a ha b hb c hc habc
      obtain ⟨A, hA, rfl⟩ := mem_image.1 (mem_coe.1 ha)
      obtain ⟨B, hB, rfl⟩ := mem_image.1 (mem_coe.1 hb)
      obtain ⟨C, hC, rfl⟩ := mem_image.1 (mem_coe.1 hc)
      by_contra hne
      have hAB : A ≠ B := fun h => hne (congrArg f h)
      have h3 : ∀ x y : ZMod 3, x + x = y + y → x = y := by decide
      have h4 : ∀ x y : ZMod 3, x + y = y + y → x = y := by decide
      have h5 : ∀ x y : ZMod 3, x + y = x + x → x = y := by decide
      have hAC : A ≠ C := by
        rintro rfl
        exact hne (funext fun i => h3 _ _ (congrFun habc i))
      have hBC : B ≠ C := by
        rintro rfl
        exact hne (funext fun i => h4 _ _ (congrFun habc i))
      obtain ⟨⟨i, b⟩, hi⟩ := sunflowerFree_three_iff.1 h A (mem_filter.1 hA).1 B (mem_filter.1 hB).1
        C (mem_filter.1 hC).1 hAB hAC hBC
      have hA := hp hA i
      have hB := hp hB i
      have hC := hp hC i
      by_cases hiT : i ∈ T
      · have := hA.1 hiT; have := hB.1 hiT; have := hC.1 hiT
        cases b <;> tauto
      · have h0 := congrFun habc ⟨i, hiT⟩
        have hA := mt hA.2 hiT
        have hB := mt hB.2 hiT
        have hC := mt hC.2 hiT
        have h6 := digit_add _ _ _ _ _ _ (by simpa using hA) (by simpa using hB)
          (by simpa using hC) h0
        simp only [decide_eq_true_eq] at h6
        cases b
        exacts [h6.1 hi, h6.2 hi]
    rw [← card_image_of_injOn hinj]
    refine le_trans ?_ (capsetNumber_le_pow _)
    exact_mod_cast card_le_capsetNumber hfree (by simp [Fintype.card_subtype_compl])
  calc (#𝓕 : ℝ) = ∑ T : Finset ι, (#{A ∈ 𝓕 | p A = T} : ℝ) := by
        exact_mod_cast card_eq_sum_card_fiberwise fun A _ => mem_coe.2 (mem_univ (p A))
    _ ≤ ∑ T : Finset ι, 1 ^ #T * capsetCapacity ^ (Fintype.card ι - #T) :=
        sum_le_sum fun T _ => by simpa using key T
    _ = _ := Fintype.sum_pow_mul_eq_add_pow ι _ _

/-- **Theorem 8 of Naslund and Sawin** (*Upper bounds for sunflower-free sets*, arXiv:1606.09575):
the sunflower-free capacity `μ₃` is at most `√(1 + C)`, where `C` is the capset capacity. -/
theorem sunflowerCapacity_three_le_sqrt : sunflowerCapacity 3 ≤ √(1 + capsetCapacity) := by
  set c := 1 + capsetCapacity with hc
  have hC1 : 0 ≤ capsetCapacity := by
    have := capsetNumber_le_pow 1
    rw [pow_one] at this
    exact (Nat.cast_nonneg _).trans this
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  refine limsup_le_of_tendsto (v := fun n : ℕ => √c * c ^ (1 / n : ℝ))
    (fun n => by positivity) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have h1 : (maxSunflowerFree 3 n : ℝ) ≤ c ^ (n / 2 + 1) := by
      obtain ⟨𝓕, h, h𝓕⟩ := exists_card_eq_maxSunflowerFree (k := 3) (by norm_num) n
      obtain ⟨e⟩ : Nonempty (Fin n ↪ Fin (n / 2 + 1) × Bool) :=
        Function.Embedding.nonempty_of_card_le (by simp; omega)
      have := card_le_one_add_capsetCapacity_pow (h.map e)
      rwa [card_map, h𝓕, Fintype.card_fin] at this
    calc (maxSunflowerFree 3 n : ℝ) ^ (1 / n : ℝ) ≤ (c ^ (n / 2 + 1)) ^ (1 / n : ℝ) := by gcongr
      _ = c ^ (((n / 2 : ℕ) + 1 : ℝ) * (1 / n)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]
        push_cast
        rfl
      _ ≤ c ^ (1 / 2 + 1 / n : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le hc1 ?_
        have : ((n / 2 : ℕ) : ℝ) ≤ n / 2 := Nat.cast_div_le
        rw [mul_one_div, add_div]
        refine add_le_add ?_ le_rfl
        rw [div_le_iff₀ (by positivity)]
        linarith
      _ = _ := by rw [Real.rpow_add hc0, Real.sqrt_eq_rpow]
  · simpa using (tendsto_const_rpow_one_div hc0).const_mul √c

end TopComb
