module

public import Mathlib.Topology.Algebra.Order.Floor
public import TopComb.Convex.MomentHyperplanes
public import TopComb.Leray.ColorfulFractionalHelly

/-!
# The bounds of the colorful fractional Helly theorem are optimal

Let every color class consist of `r i` copies of `ℝ^d` and of `n i - r i` hyperplanes, where all
hyperplanes together are in general position. A subfamily has a common point if and only if it
contains at most `d` hyperplanes. These families show that the bounds of the colorful fractional
Helly theorem and of its version for `k i` sets of color `i` cannot be improved.

* `TopComb.exists_convex_family_inter_nonempty_iff_card_le`: hyperplanes in general position and
  copies of `ℝ^d` with arbitrary index sets.
* `TopComb.Leray.card_colorful_sets_eq_sum`: the number of the sets with `k i` elements of color
  `i` that have at most `d` elements outside a set `R` with `r i` elements of color `i` is
  `∑ ∏ i, C(n i - r i, ℓ i) C(r i, k i - ℓ i)`, where the sum is over all `ℓ ≤ k` with
  `∑ i, ℓ i ≤ d`.
* `TopComb.Leray.exists_convex_family_of_lt_colorfulThreshold`: **for every `a < α_k(d, β)` there
  are families of convex sets such that at least the share `a` of the sets with `k i` members of
  color `i` have a common point, but for every `i` fewer than `β i n i` members of color `i` have a
  common point.**
* `TopComb.Leray.exists_convex_family_of_lt`: the number `(1 - (1 - a)^(1 / (d + 1)))` in the
  colorful fractional Helly theorem cannot be replaced by a larger one.

## References

* D. Bulavka, A. Goodarzi, M. Tancer, *Optimal bounds for the colorful fractional Helly theorem*,
  arXiv:2010.15765, Section 4.
* M. Kim, *A note on the colorful fractional Helly theorem*, Discrete Math. 340 (2017), 3167–3170.
-/

@[expose] public section

noncomputable section

open Finset Module Filter Topology

namespace TopComb

/-- Hyperplanes in general position and copies of the whole space: for a finite type `α` and a set
`H` of its elements there are convex sets `F v` in `ℝ^d` such that a subfamily has a common point if
and only if at most `d` of its members have an index in `H`. -/
theorem exists_convex_family_inter_nonempty_iff_card_le {α : Type*} [Finite α] [DecidableEq α]
    (d : ℕ) (H : Finset α) : ∃ F : α → Set (Fin d → ℝ), (∀ v, Convex ℝ (F v)) ∧
      ∀ s : Finset α, (⋂ v ∈ s, F v).Nonempty ↔ #{v ∈ s | v ∈ H} ≤ d := by
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin α
  let e : α ↪ ℝ := ⟨fun v => ((f v : ℕ) : ℝ), fun v w h =>
    f.injective (Fin.ext (Nat.cast_injective h))⟩
  refine ⟨fun v => if v ∈ H then momentHyperplane d (e v) else Set.univ, fun v => ?_, fun s => ?_⟩
  · dsimp only
    split_ifs
    exacts [convex_momentHyperplane _, convex_univ]
  · rw [← card_map e, ← momentHyperplane_inter_nonempty_iff]
    refine iff_of_eq (congrArg Set.Nonempty ?_)
    ext x
    simp only [Set.mem_iInter, Finset.mem_map, mem_filter, forall_exists_index, and_imp]
    constructor
    · rintro h _ v hv hvH rfl
      simpa only [hvH, ite_true] using h v hv
    · intro h v hv
      split_ifs with hvH
      exacts [h _ v hv hvH rfl, Set.mem_univ x]

namespace Leray

section Count

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

/-- The number of the sets with `k i` elements of color `i` that have at most `d` elements outside a
set `R`. This is the formula for `p_k(n, d, r)` in Section 4 of D. Bulavka, A. Goodarzi, M. Tancer,
*Optimal bounds for the colorful fractional Helly theorem*, arXiv:2010.15765. -/
theorem card_colorful_sets_eq_sum (d : ℕ) (c : α → κ) (R : Finset α) (k : κ → ℕ) :
    #{s ∈ setsOfType c k | #{v ∈ s | v ∉ R} ≤ d} =
      ∑ ℓ ∈ Fintype.piFinset fun i => range (k i + 1) with ∑ i, ℓ i ≤ d,
        ∏ i, (#{v | c v = i ∧ v ∉ R}).choose (ℓ i) * (#{v | c v = i ∧ v ∈ R}).choose
          (k i - ℓ i) := by
  have h1 : ∀ s : Finset α, #{v ∈ s | v ∉ R} = ∑ i, #{v ∈ s | c v = i ∧ v ∉ R} := fun s => by
    rw [card_eq_sum_card_fiberwise fun v _ => mem_coe.2 (mem_univ (c v))]
    exact sum_congr rfl fun i _ => by rw [filter_filter]; simp only [and_comm]
  have h2 : ∀ (s : Finset α) i, #{v ∈ s | c v = i ∧ v ∉ R} + #{v ∈ s | c v = i ∧ v ∈ R} =
      #{v ∈ s | c v = i} := fun s i => by
    rw [← card_filter_add_card_filter_not (s := {v ∈ s | c v = i}) (· ∈ R), filter_filter,
      filter_filter, add_comm]
  rw [card_eq_sum_card_fiberwise (t := {ℓ ∈ Fintype.piFinset fun i => range (k i + 1) |
    ∑ i, ℓ i ≤ d}) (f := fun s i => #{v ∈ s | c v = i ∧ v ∉ R}) fun s hs => ?_]
  · refine sum_congr rfl fun ℓ hℓ => ?_
    -- the sets with `ℓ i` elements of color `i` outside `R` have a type for a finer coloring
    have hℓk : ∀ i, ℓ i ≤ k i := fun i =>
      mem_range_succ_iff.1 (Fintype.mem_piFinset.1 (mem_filter.1 hℓ).1 i)
    have h3 : {s ∈ {s ∈ setsOfType c k | #{v ∈ s | v ∉ R} ≤ d} |
        (fun i => #{v ∈ s | c v = i ∧ v ∉ R}) = ℓ} =
          setsOfType (fun v => (c v, decide (v ∈ R)))
            fun p => if p.2 then k p.1 - ℓ p.1 else ℓ p.1 := by
      ext s
      simp only [mem_filter, mem_setsOfType, Prod.forall, Bool.forall_bool, Prod.mk.injEq,
        decide_eq_false_iff_not, decide_eq_true_eq, funext_iff, ite_true, Bool.false_eq_true,
        ite_false]
      constructor
      · rintro ⟨⟨h4, -⟩, h5⟩ i
        have := h2 s i
        have := h4 i
        have := h5 i
        exact ⟨h5 i, by omega⟩
      · intro h4
        refine ⟨⟨fun i => ?_, ?_⟩, fun i => (h4 i).1⟩
        · have := h2 s i
          have := h4 i
          have := hℓk i
          omega
        · rw [h1, sum_congr rfl fun i _ => (h4 i).1]
          exact (mem_filter.1 hℓ).2
    rw [h3, card_setsOfType, Fintype.prod_prod_type]
    refine prod_congr rfl fun i _ => ?_
    simp [mul_comm]
  · obtain ⟨hs1, hs2⟩ := mem_filter.1 (mem_coe.1 hs)
    refine mem_coe.2 (mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => mem_range_succ_iff.2 ?_, ?_⟩)
    · rw [← mem_setsOfType.1 hs1 i, ← h2 s i]
      exact Nat.le_add_right _ _
    · rwa [← h1]

end Count

section Limit

/-- If `u m / m` tends to `x`, then `C(u m, ℓ) / m ^ ℓ` tends to `x ^ ℓ / ℓ!`. -/
theorem tendsto_choose_div_pow {u : ℕ → ℕ} {x : ℝ}
    (hu : Tendsto (fun m : ℕ => (u m : ℝ) / m) atTop (𝓝 x)) (ℓ : ℕ) :
    Tendsto (fun m : ℕ => ((u m).choose ℓ : ℝ) / (m : ℝ) ^ ℓ) atTop
      (𝓝 (x ^ ℓ / ℓ.factorial)) := by
  have hx : 0 ≤ x := ge_of_tendsto' hu fun m => by positivity
  have h1 : ∀ ℓ : ℕ, Tendsto (fun m : ℕ => ((u m - ℓ : ℕ) : ℝ) / m) atTop (𝓝 x) := by
    intro ℓ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun m : ℕ => (u m : ℝ) / m - ℓ / m) ?_ hu
      (fun m => ?_) fun m => ?_
    · simpa using hu.sub (tendsto_const_div_atTop_nhds_zero_nat (ℓ : ℝ))
    · dsimp only
      rw [← sub_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : u m ≤ u m - ℓ + ℓ)
    · exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) (Nat.cast_nonneg m)
  have h2 : ∀ ℓ : ℕ, Tendsto (fun m : ℕ => ((u m).descFactorial ℓ : ℝ) / (m : ℝ) ^ ℓ) atTop
      (𝓝 (x ^ ℓ)) := by
    intro ℓ
    induction ℓ with
    | zero => simp
    | succ ℓ ih =>
      refine ((h1 ℓ).mul ih).congr' ?_ |>.trans (by rw [pow_succ'])
      refine Eventually.of_forall fun m => ?_
      dsimp only
      rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ', div_mul_div_comm]
  refine ((h2 ℓ).div_const _).congr fun m => ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, div_div, mul_comm ((m : ℝ) ^ ℓ),
    mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero ℓ))]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The share of the sets with `k i` elements of color `i` and at most `d` elements outside `R`,
where `R` has `u m i` of the `m` elements of color `i`, tends to `α_k(d, β)` if `u m i / m` tends to
`β i`. -/
theorem tendsto_sum_choose (d : ℕ) (k : κ → ℕ) {β : κ → ℝ} {u : ℕ → κ → ℕ}
    (hum : ∀ m i, u m i ≤ m) (hu : ∀ i, Tendsto (fun m : ℕ => (u m i : ℝ) / m) atTop (𝓝 (β i))) :
    Tendsto (fun m : ℕ => (∑ ℓ ∈ Fintype.piFinset fun i => range (k i + 1) with ∑ i, ℓ i ≤ d,
      ∏ i, ((m - u m i).choose (ℓ i) * (u m i).choose (k i - ℓ i) : ℝ)) /
        ∏ i, (m.choose (k i) : ℝ)) atTop (𝓝 (colorfulThreshold d k β)) := by
  have h1 : ∀ i, Tendsto (fun m : ℕ => ((m - u m i : ℕ) : ℝ) / m) atTop (𝓝 (1 - β i)) := by
    intro i
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub (hu i)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [Nat.cast_sub (hum m i), sub_div, div_self (Nat.cast_ne_zero.2 hm.ne')]
  have h2 : Tendsto (fun m : ℕ => (m : ℝ) / m) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [div_self (Nat.cast_ne_zero.2 hm.ne')]
  simp only [sum_div]
  refine tendsto_finsetSum _ fun ℓ hℓ => ?_
  simp only [← prod_div_distrib]
  refine tendsto_finsetProd _ fun i _ => ?_
  have hℓk : ℓ i ≤ k i := mem_range_succ_iff.1 (Fintype.mem_piFinset.1 (mem_filter.1 hℓ).1 i)
  have h3 := ((tendsto_choose_div_pow (h1 i) (ℓ i)).mul
    (tendsto_choose_div_pow (hu i) (k i - ℓ i))).div (tendsto_choose_div_pow h2 (k i))
      (by simp [Nat.factorial_ne_zero])
  have h4 : (1 - β i) ^ ℓ i / (ℓ i).factorial * (β i ^ (k i - ℓ i) / (k i - ℓ i).factorial) /
      (1 ^ k i / (k i).factorial) = (k i).choose (ℓ i) * (1 - β i) ^ ℓ i * β i ^ (k i - ℓ i) := by
    have h5 : ((k i).factorial : ℝ) =
        (k i).choose (ℓ i) * (ℓ i).factorial * (k i - ℓ i).factorial := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hℓk).symm
    have h6 : ((ℓ i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h7 : ((k i - ℓ i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [h5, one_pow]
    field_simp
  rw [h4] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  change (_ : ℝ) / _ * (_ / _) / (_ / _) = _
  rw [div_mul_div_comm, ← pow_add, Nat.add_sub_cancel' hℓk,
    div_div_div_cancel_right₀ (pow_ne_zero _ hm')]

/-- **The threshold of the `k`-colorful fractional Helly theorem is optimal.** Let `0 < β i ≤ 1` and
`a < α_k(d, β)`. There are a number `m ≥ 1` and families of `m` convex sets `U i j` in `ℝ^d` for the
colors `i` such that at least the share `a` of the sets with `k i` members of color `i`, for every
`i`, have a common point, while every subfamily of the family of color `i` with a common point has
fewer than `β i m` members. The number `m` can be chosen arbitrarily large. See Section 4 of D.
Bulavka, A. Goodarzi, M. Tancer, *Optimal bounds for the colorful fractional Helly theorem*,
arXiv:2010.15765. -/
theorem exists_convex_family_of_lt_colorfulThreshold (d : ℕ) (k : κ → ℕ) {β : κ → ℝ}
    (hβ : ∀ i, 0 < β i) (hβ' : ∀ i, β i ≤ 1) {a : ℝ} (ha : a < colorfulThreshold d k β) (m₀ : ℕ) :
    ∃ m ≥ m₀, ∃ U : (Σ _ : κ, Fin m) → Set (Fin d → ℝ), 0 < m ∧ (∀ v, Convex ℝ (U v)) ∧
      a * ∏ i, (m.choose (k i) : ℝ) ≤ {s : Finset (Σ _ : κ, Fin m) | (⋂ v ∈ s, U v).Nonempty ∧
        ∀ i, #{v ∈ s | v.1 = i} = k i}.ncard ∧
      ∀ i, ∀ s : Finset (Σ _ : κ, Fin m), (⋂ v ∈ s, U v).Nonempty → (∀ v ∈ s, v.1 = i) →
        (#s : ℝ) < β i * m := by
  -- slightly smaller numbers `t β i`
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      a < colorfulThreshold d k fun i => t * β i := by
    have h1 : Continuous fun t : ℝ => colorfulThreshold d k fun i => t * β i := by
      unfold colorfulThreshold
      fun_prop
    have h2 : ∀ᶠ t in 𝓝 (1 : ℝ), a < colorfulThreshold d k fun i => t * β i :=
      h1.continuousAt.eventually (lt_mem_nhds (by simpa using ha))
    have h3 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
    obtain ⟨t, h4, h5⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and h3).exists
    exact ⟨t, h5.1, h5.2, h4⟩
  have hum : ∀ (m : ℕ) i, ⌊t * β i * m⌋₊ ≤ m := fun m i => by
    refine Nat.floor_le_of_le ?_
    have h1 : t * β i ≤ 1 := by nlinarith [hβ i, hβ' i]
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h1 := tendsto_sum_choose d k (u := fun m i => ⌊t * β i * m⌋₊) hum fun i =>
    (tendsto_nat_floor_mul_div_atTop (R := ℝ) (mul_pos ht0 (hβ i)).le).comp
      tendsto_natCast_atTop_atTop
  have h2 : ∀ i, ∀ᶠ m : ℕ in atTop, (d : ℝ) < (1 - t) * β i * m := fun i =>
    (tendsto_natCast_atTop_atTop.const_mul_atTop
      (mul_pos (sub_pos.2 ht1) (hβ i))).eventually_gt_atTop _
  obtain ⟨m, ⟨⟨⟨hm1, hm2⟩, hm3⟩, hm4⟩, hm5⟩ := ((((h1.eventually (lt_mem_nhds ht)).and
    (eventually_all.2 h2)).and (eventually_ge_atTop m₀)).and (eventually_gt_atTop 0)).and
      (eventually_ge_atTop (∑ i, k i)) |>.exists
  -- the first `⌊t β i m⌋` sets of color `i` are copies of the space
  let R : Finset (Σ _ : κ, Fin m) := {v | (v.2 : ℕ) < ⌊t * β v.1 * m⌋₊}
  have hR : ∀ i, #{v : Σ _ : κ, Fin m | v.1 = i ∧ v ∈ R} = ⌊t * β i * m⌋₊ := by
    intro i
    have h3 : ({v : Σ _ : κ, Fin m | v.1 = i ∧ v ∈ R} : Finset (Σ _ : κ, Fin m)) =
        ({j : Fin m | (j : ℕ) < ⌊t * β i * m⌋₊} : Finset (Fin m)).map
          (Function.Embedding.sigmaMk (β := fun _ : κ => Fin m) i) := by
      ext ⟨j, y⟩
      simp only [R, mem_filter, mem_univ, true_and, Finset.mem_map,
        Function.Embedding.sigmaMk_apply]
      constructor
      · rintro ⟨h, h'⟩
        cases h
        exact ⟨y, h', rfl⟩
      · rintro ⟨x, h, h'⟩
        cases h'
        exact ⟨rfl, h⟩
    rw [h3, card_map, Fin.card_filter_val_lt, min_eq_right (hum m i)]
  have hall : ∀ i, #{v : Σ _ : κ, Fin m | v.1 = i} = m := fun i => by
    rw [card_filter_sigma_fst, Fintype.card_fin]
  have hR' : ∀ i, #{v : Σ _ : κ, Fin m | v.1 = i ∧ v ∉ R} = m - ⌊t * β i * m⌋₊ := by
    intro i
    have h3 := card_filter_add_card_filter_not
      (s := ({v | v.1 = i} : Finset (Σ _ : κ, Fin m))) (· ∈ R)
    rw [filter_filter, filter_filter, hR, hall] at h3
    omega
  obtain ⟨U, hU, hU'⟩ := exists_convex_family_inter_nonempty_iff_card_le d Rᶜ
  simp only [mem_compl] at hU'
  refine ⟨m, hm3, U, hm4, hU, ?_, fun i s hs hsi => ?_⟩
  · have h3 : {s : Finset (Σ _ : κ, Fin m) | (⋂ v ∈ s, U v).Nonempty ∧
        ∀ i, #{v ∈ s | v.1 = i} = k i}.ncard =
          #{s ∈ setsOfType Sigma.fst k | #{v ∈ s | v ∉ R} ≤ d} := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext s
      simp only [Set.mem_ofPred_eq, hU', coe_filter, mem_setsOfType]
      exact and_comm
    have h4 : (0 : ℝ) < ∏ i, (m.choose (k i) : ℝ) := prod_pos fun i _ =>
      Nat.cast_pos.2 (Nat.choose_pos ((single_le_sum (fun _ _ => Nat.zero_le _)
        (mem_univ i)).trans hm5))
    rw [h3, card_colorful_sets_eq_sum]
    simp only [hR, hR']
    rw [lt_div_iff₀ h4] at hm1
    push_cast
    exact_mod_cast hm1.le
  · have h3 := (hU' s).1 hs
    have h4 := card_filter_add_card_filter_not (s := s) (· ∈ R)
    have h5 : #{v ∈ s | v ∈ R} ≤ ⌊t * β i * m⌋₊ := by
      rw [← hR i]
      exact card_le_card fun v hv => mem_filter.2 ⟨mem_univ v, hsi v (mem_filter.1 hv).1,
        (mem_filter.1 hv).2⟩
    have h6 : (⌊t * β i * m⌋₊ : ℝ) ≤ t * β i * m :=
      Nat.floor_le (mul_nonneg (mul_pos ht0 (hβ i)).le (Nat.cast_nonneg m))
    have h7 : (#s : ℝ) ≤ ⌊t * β i * m⌋₊ + d := by exact_mod_cast (by omega)
    have := hm2 i
    linarith

/-- **The bound of the colorful fractional Helly theorem is optimal.** Let `0 ≤ a ≤ 1` and `1 - (1 -
a)^(1 / (d + 1)) < b ≤ 1`. There are `d + 1` families of `m` convex sets in `ℝ^d`, where `m` can be
chosen arbitrarily large, such that at least `a m ^ (d + 1)` of the tuples with one set from every
family have a common point, while every point lies in fewer than `b m` sets of every family. See the
introduction of D. Bulavka, A. Goodarzi, M. Tancer, *Optimal bounds for the colorful fractional
Helly theorem*, arXiv:2010.15765, and M. Kim, *A note on the colorful fractional Helly theorem*,
Discrete Math. 340 (2017). -/
theorem exists_convex_family_of_lt (d : ℕ) {a b : ℝ} (ha' : a ≤ 1)
    (hb : 1 - (1 - a) ^ (1 / (d + 1 : ℝ)) < b) (hb0 : 0 < b) (hb' : b ≤ 1) (m₀ : ℕ) :
    ∃ m ≥ m₀, ∃ U : Fin (d + 1) → Fin m → Set (Fin d → ℝ), 0 < m ∧ (∀ i j, Convex ℝ (U i j)) ∧
      a * (m : ℝ) ^ (d + 1) ≤ {x : Fin (d + 1) → Fin m | (⋂ i, U i (x i)).Nonempty}.ncard ∧
      ∀ i x, ({j | x ∈ U i j}.ncard : ℝ) < b * m := by
  have h1 : a < colorfulThreshold d (fun _ : Fin (d + 1) => 1) fun _ => b := by
    rw [colorfulThreshold_one (Fintype.card_fin _), prod_const, card_univ, Fintype.card_fin]
    have h2 : (1 - b) ^ (d + 1) < 1 - a := by
      have h3 : ((1 - a) ^ (1 / (d + 1 : ℝ))) ^ (d + 1) = 1 - a := by
        rw [one_div, ← Nat.cast_succ]
        exact Real.rpow_inv_natCast_pow (sub_nonneg.2 ha') (Nat.succ_ne_zero d)
      rw [← h3]
      exact pow_lt_pow_left₀ (by linarith) (sub_nonneg.2 hb') (Nat.succ_ne_zero d)
    linarith
  obtain ⟨m, hm, U, hm0, hU, hf, hs⟩ := exists_convex_family_of_lt_colorfulThreshold d
    (fun _ : Fin (d + 1) => 1) (fun _ => hb0) (fun _ => hb') h1 m₀
  refine ⟨m, hm, fun i j => U ⟨i, j⟩, hm0, fun i j => hU _, ?_, fun i x => ?_⟩
  · rw [← ncard_rainbow_eq fun i j => U ⟨i, j⟩]
    have h2 : a * (m : ℝ) ^ (d + 1) ≤ {s : Finset (Σ _ : Fin (d + 1), Fin m) |
        (⋂ v ∈ s, U v).Nonempty ∧ ∀ i, #{v ∈ s | v.1 = i} = 1}.ncard := by simpa using hf
    exact h2
  · have h2 := hs i (({j | x ∈ U ⟨i, j⟩} : Set (Fin m)).toFinite.toFinset.map
      (Function.Embedding.sigmaMk (β := fun _ : Fin (d + 1) => Fin m) i)) ⟨x, by simp⟩ (by simp)
    rwa [card_map, ← Set.ncard_eq_toFinset_card] at h2

end Limit

end Leray

end TopComb
