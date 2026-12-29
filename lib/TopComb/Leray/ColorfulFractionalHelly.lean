module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TopComb.Combinatorics.SamplingWithRepetition
public import TopComb.Leray.CollapseSaturation
public import TopComb.Leray.ColorfulTuples

/-!
# The optimal colorful fractional Helly theorem

Let `F₁, …, F_{d+1}` be finite nonempty families of convex sets in a space of dimension `d`, of
sizes `n₁, …, n_{d+1}`. If at least `a n₁ ⋯ n_{d+1}` of the tuples with one set from every family
have a common point, then some family `F i` has at least `(1 - (1 - a)^(1 / (d + 1))) n i` members
with a common point (`TopComb.Leray.colorful_fractional_helly_of_convex`). This bound was
conjectured by M. Kim and proved by D. Bulavka, A. Goodarzi and M. Tancer. It follows from a bound
for the number of the tuples with a common point
(`TopComb.Leray.ncard_colorful_tuples_add_prod_le_of_convex`).

The theorem holds for `d`-collapsible complexes with colored vertices
(`TopComb.Leray.IsCollapsible.exists_colorful_card_ge`), and there is a version for the faces with
`k i` vertices of color `i`. For it let

`α_k(d, β) = ∑ ∏ i, C(k i, ℓ i) (1 - β i)^(ℓ i) (β i)^(k i - ℓ i)`,

where the sum is over all `ℓ ≤ k` with `∑ i, ℓ i ≤ d` (`TopComb.Leray.colorfulThreshold`). This is
the probability that among independent events, `k i` of probability `β i` for every `i`, at most `d`
do not occur (`TopComb.Leray.colorfulThreshold_eq_sum`).

* `TopComb.Leray.IsCollapsible.ncard_colorful_faces_le_colorfulThreshold`: if a face with vertices
  of color `i` only has at most `r i` of the `n i` vertices of color `i`, then the share of the
  faces among the sets with `k i` vertices of color `i` is at most `α_k(d, r / n)`.
* `TopComb.Leray.IsCollapsible.exists_card_ge_of_colorfulThreshold_le`: **if at least the share
  `α_k(d, β)` of the sets with `k i` vertices of color `i` are faces, where `∑ i, k i ≥ d + 1`, then
  for some color `i` there is a face with at least `β i n i` vertices, all of color `i`.**
* `TopComb.Leray.IsCollapsible.exists_card_gt_of_colorfulThreshold_lt`: the version with strict
  inequalities.

The bounds are optimal, see `TopComb.Leray.ColorfulFractionalHellySharp`.

## References

* D. Bulavka, A. Goodarzi, M. Tancer, *Optimal bounds for the colorful fractional Helly theorem*,
  arXiv:2010.15765.
* M. Kim, *A note on the colorful fractional Helly theorem*, Discrete Math. 340 (2017), 3167–3170.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace TopComb.Leray

/-! ### The threshold -/

section Threshold

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The number `α_k(d, β) = ∑ ∏ i, C(k i, ℓ i) (1 - β i)^(ℓ i) (β i)^(k i - ℓ i)`, where the sum is
over all `ℓ ≤ k` with `∑ i, ℓ i ≤ d`. -/
def colorfulThreshold (d : ℕ) (k : κ → ℕ) (β : κ → ℝ) : ℝ :=
  ∑ ℓ ∈ Fintype.piFinset fun i => range (k i + 1) with ∑ i, ℓ i ≤ d,
    ∏ i, (k i).choose (ℓ i) * (1 - β i) ^ ℓ i * β i ^ (k i - ℓ i)

/-- The probability that among independent events with the probabilities `b j` at most `d` do not
occur. -/
def failureProb {J : Type*} [Fintype J] [DecidableEq J] (d : ℕ) (b : J → ℝ) : ℝ :=
  ∑ A : Finset J with #A ≤ d, ∏ j, if j ∈ A then 1 - b j else b j

/-- The threshold `α_k(d, β)` is the probability that among independent events, `k i` of probability
`β i` for every `i`, at most `d` do not occur. -/
theorem colorfulThreshold_eq_sum {J : Type*} [Fintype J] [DecidableEq J] (d : ℕ) {k : κ → ℕ}
    (β : κ → ℝ) {a : J → κ} (ha : ∀ i, #{j | a j = i} = k i) :
    colorfulThreshold d k β = failureProb d fun j => β (a j) := by
  have h1 : ∀ A : Finset J, #A = ∑ i, #{j ∈ A | a j = i} := fun A =>
    card_eq_sum_card_fiberwise fun j _ => mem_coe.2 (mem_univ (a j))
  have h2 : ∀ (A : Finset J) i, #{j | a j = i ∧ j ∉ A} = k i - #{j ∈ A | a j = i} := by
    intro A i
    have h3 := card_filter_add_card_filter_not (s := ({j | a j = i} : Finset J)) (· ∈ A)
    rw [filter_filter, filter_filter, ha i] at h3
    have h4 : #{j | a j = i ∧ j ∈ A} = #{j ∈ A | a j = i} := by
      congr 1
      ext j
      simp [and_comm]
    omega
  have h3 : ∀ A : Finset J, (∏ j, if j ∈ A then 1 - β (a j) else β (a j)) =
      ∏ i, ((1 - β i) ^ #{j ∈ A | a j = i} * β i ^ (k i - #{j ∈ A | a j = i})) := by
    intro A
    rw [← prod_fiberwise_of_maps_to (s := univ) (t := univ) (g := a) fun j _ => mem_univ _]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_filter_mul_prod_filter_not ({j | a j = i} : Finset J) (· ∈ A), filter_filter,
      filter_filter, ← h2 A i]
    congr 1
    · rw [prod_congr rfl fun j hj => (ite_eq_left (mem_filter.1 hj).2.2).trans (by
        rw [(mem_filter.1 hj).2.1]), prod_const]
      congr 2
      ext j
      simp [and_comm]
    · rw [prod_congr rfl fun j hj => (ite_eq_right (mem_filter.1 hj).2.2).trans (by
        rw [(mem_filter.1 hj).2.1]), prod_const]
  have h4 : ∀ A ∈ ({A : Finset J | #A ≤ d} : Finset (Finset J)), (fun i => #{j ∈ A | a j = i}) ∈
      ({ℓ ∈ Fintype.piFinset fun i => range (k i + 1) | ∑ i, ℓ i ≤ d} : Finset (κ → ℕ)) := by
    intro A hA
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => mem_range_succ_iff.2 ?_, ?_⟩
    · rw [← ha i]
      exact card_le_card (filter_subset_filter _ (subset_univ A))
    · rw [← h1]
      exact (mem_filter.1 hA).2
  rw [failureProb, ← sum_fiberwise_of_maps_to h4, colorfulThreshold]
  refine sum_congr rfl fun ℓ hℓ => ?_
  have h5 : ({A ∈ ({A : Finset J | #A ≤ d} : Finset (Finset J)) |
      (fun i => #{j ∈ A | a j = i}) = ℓ} : Finset (Finset J)) = setsOfType a ℓ := by
    ext A
    rw [mem_filter, mem_filter, mem_setsOfType, funext_iff]
    refine ⟨fun h => h.2, fun h => ⟨⟨mem_univ A, ?_⟩, h⟩⟩
    rw [h1 A, sum_congr rfl fun i _ => h i]
    exact (mem_filter.1 hℓ).2
  rw [h5, sum_congr rfl fun A hA => (h3 A).trans (prod_congr rfl fun i _ => by
    rw [mem_setsOfType.1 hA i]), sum_const, card_setsOfType, nsmul_eq_mul, Nat.cast_prod,
    ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by rw [ha i, mul_assoc]

section Prob

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The change of one of the probabilities. -/
theorem failureProb_update_sub (d : ℕ) (b : J → ℝ) (j : J) (x y : ℝ) :
    failureProb d (Function.update b j x) - failureProb d (Function.update b j y) =
      (x - y) * ∑ A ∈ powersetCard d (univ.erase j), ∏ i ∈ univ.erase j,
        if i ∈ A then 1 - b i else b i := by
  -- the sets are paired by exchanging the membership of `j`
  let P : Finset J → ℝ := fun A => ∏ i ∈ univ.erase j, if i ∈ A then 1 - b i else b i
  have h1 : ∀ (z : ℝ) (A : Finset J), (∏ i, if i ∈ A then 1 - Function.update b j z i else
      Function.update b j z i) = (if j ∈ A then 1 - z else z) * P A := by
    intro z A
    rw [← mul_prod_erase univ _ (mem_univ j), Function.update_self]
    congr 1
    exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.1 hi).1]
  have h2 : ∀ z : ℝ, failureProb d (Function.update b j z) =
      z * ∑ A ∈ (univ.erase j).powerset with #A ≤ d, P A +
        (1 - z) * ∑ A ∈ (univ.erase j).powerset with #A < d, P A := by
    intro z
    rw [failureProb, sum_congr rfl fun A _ => h1 z A,
      ← sum_filter_not_add_sum_filter _ (j ∈ ·), mul_sum, mul_sum]
    congr 1
    · refine sum_congr ?_ fun A hA => ?_
      · ext A
        simp only [mem_filter, mem_univ, true_and, mem_powerset, subset_erase, subset_univ]
        exact and_comm
      · rw [ite_eq_right (by
          have := (mem_filter.1 hA).1
          exact fun h => (mem_erase.1 (mem_powerset.1 this h)).1 rfl)]
    · symm
      refine sum_nbij' (insert j) (erase · j) (fun A hA => ?_) (fun A hA => ?_) (fun A hA => ?_)
        (fun A hA => ?_) fun A hA => ?_
      · have hj : j ∉ A := fun h => (mem_erase.1 (mem_powerset.1 (mem_filter.1 hA).1 h)).1 rfl
        have := (mem_filter.1 hA).2
        simp only [mem_filter, mem_univ, true_and, mem_insert_self, and_true]
        rw [card_insert_of_notMem hj]
        omega
      · simp only [mem_filter, mem_univ, true_and] at hA
        have := card_erase_add_one hA.2
        exact mem_filter.2 ⟨mem_powerset.2 (erase_subset_erase j (subset_univ A)), by omega⟩
      · exact erase_insert fun h => (mem_erase.1 (mem_powerset.1 (mem_filter.1 hA).1 h)).1 rfl
      · exact insert_erase (mem_filter.1 hA).2
      · rw [ite_eq_left (mem_insert_self j A)]
        congr 1
        refine prod_congr rfl fun i hi => ?_
        simp only [mem_insert, (mem_erase.1 hi).1, false_or]
  have h3 : ∑ A ∈ (univ.erase j).powerset with #A ≤ d, P A =
      ∑ A ∈ (univ.erase j).powerset with #A < d, P A +
        ∑ A ∈ powersetCard d (univ.erase j), P A := by
    rw [← sum_union]
    · refine sum_congr ?_ fun _ _ => rfl
      ext A
      simp only [mem_filter, mem_union, mem_powersetCard, mem_powerset, le_iff_lt_or_eq]
      tauto
    · refine disjoint_left.2 fun A h h' => ?_
      exact absurd (mem_powersetCard.1 h').2 (mem_filter.1 h).2.ne
  rw [h2, h2, h3]
  ring

theorem failureProb_update_le (d : ℕ) {b : J → ℝ} (hb : ∀ j, 0 ≤ b j) (hb' : ∀ j, b j ≤ 1) (j : J)
    {x y : ℝ} (h : x ≤ y) :
    failureProb d (Function.update b j x) ≤ failureProb d (Function.update b j y) := by
  rw [← sub_nonneg, failureProb_update_sub]
  refine mul_nonneg (sub_nonneg.2 h) (sum_nonneg fun A _ => prod_nonneg fun i _ => ?_)
  split_ifs
  exacts [sub_nonneg.2 (hb' i), hb i]

/-- The probability that at most `d` events do not occur is monotone in the probabilities of the
events. -/
theorem failureProb_mono (d : ℕ) {b b' : J → ℝ} (hb : ∀ j, 0 ≤ b j) (hb' : ∀ j, b' j ≤ 1)
    (h : ∀ j, b j ≤ b' j) : failureProb d b ≤ failureProb d b' := by
  suffices h1 : ∀ T : Finset J, failureProb d b ≤
      failureProb d fun j => if j ∈ T then b' j else b j by
    simpa using h1 univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    refine ih.trans ?_
    set u : J → ℝ := fun j => if j ∈ T then b' j else b j with hu
    have h2 : (fun i => if i ∈ insert j T then b' i else b i) = Function.update u j (b' j) := by
      funext i
      by_cases hi : i = j
      · subst hi
        simp
      · simp [hu, hi]
    have h3 : u j = b j := ite_eq_right hj
    rw [h2]
    conv_lhs => rw [← Function.update_eq_self j u]
    refine failureProb_update_le d (fun i => ?_) (fun i => ?_) j (h3.trans_le (h j))
    · by_cases hi : i ∈ T
      · simpa only [hu, hi, ite_true] using (hb i).trans (h i)
      · simpa only [hu, hi, ite_false] using hb i
    · by_cases hi : i ∈ T
      · simpa only [hu, hi, ite_true] using hb' i
      · simpa only [hu, hi, ite_false] using (h i).trans (hb' i)

/-- Strict monotonicity for more than `d` events. -/
theorem failureProb_lt (d : ℕ) {b b' : J → ℝ} (hb : ∀ j, 0 ≤ b j) (hb' : ∀ j, b' j ≤ 1)
    (h : ∀ j, b j < b' j) (hJ : d + 1 ≤ Fintype.card J) : failureProb d b < failureProb d b' := by
  obtain ⟨B, -, hB⟩ := exists_subset_card_eq (s := (univ : Finset J)) (n := d + 1)
    (by rwa [card_univ])
  obtain ⟨j, hj⟩ := card_pos.1 (hB.trans_gt (Nat.succ_pos d))
  -- the events outside `B` are changed first, then the event `j`, and then the rest
  let u : J → ℝ := fun i => if i ∈ B then b i else b' i
  have hu : ∀ i, 0 ≤ u i ∧ u i ≤ b' i ∧ b i ≤ u i := fun i => by
    by_cases hi : i ∈ B
    · simpa only [u, hi, ite_true] using ⟨hb i, (h i).le, le_rfl⟩
    · simpa only [u, hi, ite_false] using ⟨(hb i).trans (h i).le, le_rfl, (h i).le⟩
  have hj' : u j = b j := ite_eq_left hj
  refine (failureProb_mono d hb (fun i => (hu i).2.1.trans (hb' i)) fun i => (hu i).2.2).trans_lt
    (lt_of_lt_of_le (b := failureProb d (Function.update u j (b' j))) ?_
      (failureProb_mono d (fun i => ?_) hb' fun i => ?_))
  · conv_lhs => rw [← Function.update_eq_self j u]
    rw [← sub_pos, failureProb_update_sub, hj']
    refine mul_pos (sub_pos.2 (h j)) (sum_pos' (fun A _ => prod_nonneg fun i _ => ?_)
      ⟨B.erase j, mem_powersetCard.2 ⟨erase_subset_erase j (subset_univ B), ?_⟩,
        prod_pos fun i hi => ?_⟩)
    · split_ifs
      exacts [sub_nonneg.2 ((hu i).2.1.trans (hb' i)), (hu i).1]
    · rw [card_erase_of_mem hj, hB, Nat.add_sub_cancel]
    · have hij := (mem_erase.1 hi).1
      by_cases hiB : i ∈ B
      · rw [ite_eq_left (mem_erase.2 ⟨hij, hiB⟩)]
        simp only [u, hiB, ite_true]
        exact sub_pos.2 ((h i).trans_le (hb' i))
      · rw [ite_eq_right fun h => hiB (mem_of_mem_erase h)]
        simp only [u, hiB, ite_false]
        exact (hb i).trans_lt (h i)
  · by_cases hi : i = j
    · subst hi
      rw [Function.update_self]
      exact (hb i).trans (h i).le
    · rw [Function.update_of_ne hi]
      exact (hu i).1
  · by_cases hi : i = j
    · subst hi
      rw [Function.update_self]
    · rw [Function.update_of_ne hi]
      exact (hu i).2.1

end Prob

theorem card_filter_sigma_fst {ι : κ → Type*} [∀ i, Fintype (ι i)] (i : κ) :
    #{p : Σ i, ι i | p.1 = i} = Fintype.card (ι i) := by
  have h : ({p : Σ i, ι i | p.1 = i} : Finset (Σ i, ι i)) =
      univ.map (Function.Embedding.sigmaMk i) := by
    ext ⟨j, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.sigmaMk_apply]
    constructor
    · rintro rfl
      exact ⟨y, rfl⟩
    · rintro ⟨x, hx⟩
      exact (congrArg Sigma.fst hx).symm
  rw [h, card_map, card_univ]

/-- Positions with `k i` positions of color `i`. -/
theorem exists_fin_coloring (k : κ → ℕ) : ∃ a : Fin (∑ i, k i) → κ, ∀ i, #{j | a j = i} = k i := by
  have h1 : Fintype.card (Σ i, Fin (k i)) = ∑ i, k i := by simp
  let e : (Σ i, Fin (k i)) ≃ Fin (∑ i, k i) := Fintype.equivFinOfCardEq h1
  refine ⟨fun j => (e.symm j).1, fun i => ?_⟩
  rw [card_equiv e.symm (t := {p | p.1 = i}) (by simp), card_filter_sigma_fst, Fintype.card_fin]

theorem colorfulThreshold_mono (d : ℕ) (k : κ → ℕ) {β β' : κ → ℝ} (hβ : ∀ i, 0 ≤ β i)
    (hβ' : ∀ i, β' i ≤ 1) (h : ∀ i, β i ≤ β' i) :
    colorfulThreshold d k β ≤ colorfulThreshold d k β' := by
  obtain ⟨a, ha⟩ := exists_fin_coloring k
  rw [colorfulThreshold_eq_sum d β ha, colorfulThreshold_eq_sum d β' ha]
  exact failureProb_mono d (fun j => hβ (a j)) (fun j => hβ' (a j)) fun j => h (a j)

theorem colorfulThreshold_lt {d : ℕ} {k : κ → ℕ} (hk : d + 1 ≤ ∑ i, k i) {β β' : κ → ℝ}
    (hβ : ∀ i, 0 ≤ β i) (hβ' : ∀ i, β' i ≤ 1) (h : ∀ i, β i < β' i) :
    colorfulThreshold d k β < colorfulThreshold d k β' := by
  obtain ⟨a, ha⟩ := exists_fin_coloring k
  rw [colorfulThreshold_eq_sum d β ha, colorfulThreshold_eq_sum d β' ha]
  exact failureProb_lt d (fun j => hβ (a j)) (fun j => hβ' (a j)) (fun j => h (a j)) (by simpa)

/-- For one vertex of each of `d + 1` colors the threshold is `1 - ∏ i, (1 - β i)`. -/
theorem colorfulThreshold_one {d : ℕ} (hκ : Fintype.card κ = d + 1) (β : κ → ℝ) :
    colorfulThreshold d (fun _ => 1) β = 1 - ∏ i, (1 - β i) := by
  rw [colorfulThreshold_eq_sum d β (a := id) (by simp [filter_eq'])]
  have h1 : ∑ A : Finset κ, ∏ j, (if j ∈ A then 1 - β j else β j) = 1 := by
    have h2 := Finset.prod_add (fun j => 1 - β j) β univ
    rw [powerset_univ, prod_eq_one fun j _ => sub_add_cancel 1 (β j)] at h2
    refine Eq.trans ?_ h2.symm
    refine sum_congr rfl fun A _ => ?_
    rw [prod_ite]
    congr 2 <;> ext j <;> simp
  rw [failureProb, eq_sub_iff_add_eq]
  refine Eq.trans ?_ h1
  rw [← sum_filter_add_sum_filter_not univ (fun A : Finset κ => #A ≤ d)]
  congr 1
  have h3 : ({A : Finset κ | ¬ #A ≤ d} : Finset (Finset κ)) = {univ} := by
    ext A
    rw [mem_filter, mem_singleton, ← card_eq_iff_eq_univ, hκ]
    have := card_le_univ A
    simp only [mem_univ, true_and]
    omega
  rw [h3, sum_singleton]
  exact prod_congr rfl fun j _ => (ite_eq_left (mem_univ j)).symm

end Threshold

/-! ### Collapsible complexes -/

section Collapsible

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

omit [Fintype κ] in
/-- The number of the tuples with the colors `a j` that have at most `d` entries outside `R`. -/
theorem card_tuples_eq {J : Type*} [Fintype J] [DecidableEq J] (d : ℕ) (c : α → κ) (R : Finset α)
    (a : J → κ) (hn : ∀ j, 0 < #{v | c v = a j}) :
    (#{x : J → α | (∀ j, c (x j) = a j) ∧ #{j | x j ∉ R} ≤ d} : ℝ) =
      failureProb d (fun j => (#{v ∈ R | c v = a j} : ℝ) / #{v | c v = a j}) *
        ∏ j, (#{v | c v = a j} : ℝ) := by
  have h1 : ∀ x ∈ ({x : J → α | (∀ j, c (x j) = a j) ∧ #{j | x j ∉ R} ≤ d} : Finset (J → α)),
      ({j | x j ∉ R} : Finset J) ∈ ({A : Finset J | #A ≤ d} : Finset (Finset J)) := fun x hx =>
    mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.2⟩
  rw [card_eq_sum_card_fiberwise h1, Nat.cast_sum, failureProb, sum_mul]
  refine sum_congr rfl fun A hA => ?_
  have h2 : ({x ∈ ({x : J → α | (∀ j, c (x j) = a j) ∧ #{j | x j ∉ R} ≤ d} : Finset (J → α)) |
      ({j | x j ∉ R} : Finset J) = A} : Finset (J → α)) =
        Fintype.piFinset fun j => {v | c v = a j ∧ (v ∉ R ↔ j ∈ A)} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨h3, -⟩, rfl⟩ j
      simp [h3 j]
    · intro h3
      have h4 : ({j | x j ∉ R} : Finset J) = A := by
        ext j
        simpa using (h3 j).2
      exact ⟨⟨fun j => (h3 j).1, h4 ▸ (mem_filter.1 hA).2⟩, h4⟩
  rw [h2, Fintype.card_piFinset, Nat.cast_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  have h3 : (#{v | c v = a j} : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hn j).ne'
  have h4 : #{v ∈ R | c v = a j} + #{v | c v = a j ∧ v ∉ R} = #{v | c v = a j} := by
    rw [← card_filter_add_card_filter_not (s := ({v | c v = a j} : Finset α)) (· ∈ R),
      filter_filter, filter_filter]
    congr 2
    ext v
    simp [and_comm]
  by_cases hj : j ∈ A
  · simp only [hj, iff_true, ite_true]
    rw [sub_mul, div_mul_cancel₀ _ h3, one_mul, ← h4]
    push_cast
    ring
  · simp only [hj, iff_false, not_not, ite_false]
    rw [div_mul_cancel₀ _ h3]
    congr 2
    ext v
    simp [and_comm]

/-- **The share of the colorful faces.** Let `S` be a `d`-collapsible complex with a coloring `c` of
its vertices, with `n i` vertices of color `i`. If every face whose vertices all have the color `i`
has at most `r i ≤ n i` vertices, then at most the share `α_k(d, r / n)` of the sets with `k i`
vertices of color `i`, for every `i`, are faces. This is the inequality between the densities in
Section 4 of D. Bulavka, A. Goodarzi, M. Tancer, *Optimal bounds for the colorful fractional Helly
theorem*, arXiv:2010.15765. -/
theorem IsCollapsible.ncard_colorful_faces_le_colorfulThreshold {d : ℕ} {S : Set (Finset α)}
    (hS : IsLowerSet S) (h : IsCollapsible d S) (c : α → κ) {r : κ → ℕ}
    (hrn : ∀ i, r i ≤ #{v | c v = i}) (hr : ∀ s ∈ S, ∀ i, (∀ v ∈ s, c v = i) → #s ≤ r i)
    (k : κ → ℕ) :
    ({s | s ∈ S ∧ ∀ i, #{v ∈ s | c v = i} = k i}.ncard : ℝ) ≤
      colorfulThreshold d k (fun i => (r i : ℝ) / #{v | c v = i}) *
        ∏ i, ((#{v | c v = i}).choose (k i) : ℝ) := by
  have : DecidablePred (· ∈ S) := Classical.decPred _
  have h0 : {s | s ∈ S ∧ ∀ i, #{v ∈ s | c v = i} = k i}.ncard = #{s ∈ setsOfType c k | s ∈ S} := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext s
    simp [mem_setsOfType, and_comm]
  rw [h0, ← Nat.cast_prod, ← card_setsOfType]
  -- without a set with `k i` vertices of color `i` both sides are zero
  rcases (setsOfType c k).eq_empty_or_nonempty with he | ⟨s₀, hs₀⟩
  · rw [he]
    simp
  have hk : ∀ i, k i ≤ #{v | c v = i} := fun i => by
    rw [← mem_setsOfType.1 hs₀ i]
    exact card_le_card (filter_subset_filter _ (subset_univ s₀))
  -- a set `R` with `r i` vertices of color `i`
  obtain ⟨R, hR⟩ : ∃ R : Finset α, ∀ i, #{v ∈ R | c v = i} = r i := by
    have h1 : ∀ i, ∃ t ⊆ ({v | c v = i} : Finset α), #t = r i := fun i =>
      exists_subset_card_eq (hrn i)
    choose t ht htr using h1
    refine ⟨univ.biUnion t, fun i => ?_⟩
    rw [← htr i]
    congr 1
    ext v
    simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩
      rwa [(mem_filter.1 (ht j hj)).2]
    · exact fun hv => ⟨⟨i, hv⟩, (mem_filter.1 (ht i hv)).2⟩
  obtain ⟨a, ha⟩ := exists_fin_coloring k
  have hn : ∀ j, 0 < #{v | c v = a j} := fun j => by
    refine lt_of_lt_of_le ?_ (hk (a j))
    rw [← ha (a j)]
    exact card_pos.2 ⟨j, mem_filter.2 ⟨mem_univ j, rfl⟩⟩
  -- sets are replaced by tuples
  have h2 : (∏ j, #{v | c v = a j}) * #{s ∈ setsOfType c k | s ∈ S} ≤
      #(setsOfType c k) * #{x : Fin (∑ i, k i) → α | (∀ j, c (x j) = a j) ∧ univ.image x ∈ S} := by
    have h3 := sum_setsOfType_mul_le c a (F := fun s => if s ∈ S then 1 else 0) fun s t hst => by
      by_cases ht : t ∈ S
      · simp [ht, hS hst ht]
      · simp only [ht, ite_false]
        split_ifs <;> simp
    rw [funext ha, sum_boole, sum_boole, filter_filter] at h3
    exact_mod_cast h3
  have h3 := h.card_tuples_le hS c (R := R) (fun s hs i hi => by
    rw [hR i]
    exact hr s hs i hi) a
  have h4 := card_tuples_eq d c R a hn
  simp only [hR] at h4
  rw [← colorfulThreshold_eq_sum d (fun i => (r i : ℝ) / #{v | c v = i}) ha] at h4
  have h6 : (#{x : Fin (∑ i, k i) → α | (∀ j, c (x j) = a j) ∧ univ.image x ∈ S} : ℝ) ≤
      colorfulThreshold d k (fun i => (r i : ℝ) / #{v | c v = i}) *
        ∏ j, (#{v | c v = a j} : ℝ) := by
    rw [← h4]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 h3)
    congr!
  have h5 : (0 : ℝ) < ∏ j, (#{v | c v = a j} : ℝ) := prod_pos fun j _ => Nat.cast_pos.2 (hn j)
  refine le_of_mul_le_mul_left ?_ h5
  calc (∏ j, (#{v | c v = a j} : ℝ)) * #{s ∈ setsOfType c k | s ∈ S} ≤
        #(setsOfType c k) *
          #{x : Fin (∑ i, k i) → α | (∀ j, c (x j) = a j) ∧ univ.image x ∈ S} := by
        exact_mod_cast h2
    _ ≤ #(setsOfType c k) * (colorfulThreshold d k (fun i => (r i : ℝ) / #{v | c v = i}) *
          ∏ j, (#{v | c v = a j} : ℝ)) := mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg _)
    _ = _ := by ring

omit [DecidableEq α] [Fintype κ] in
/-- The largest number of vertices of a face whose vertices all have the color `i`. -/
theorem exists_card_max (S : Set (Finset α)) (c : α → κ) (hne : ∅ ∈ S) : ∃ r : κ → ℕ,
    (∀ i, r i ≤ #{v | c v = i}) ∧ (∀ s ∈ S, ∀ i, (∀ v ∈ s, c v = i) → #s ≤ r i) ∧
      ∀ i, ∃ s ∈ S, (∀ v ∈ s, c v = i) ∧ #s = r i := by
  have h1 : ∀ i, ∃ s ∈ {s | s ∈ S ∧ ∀ v ∈ s, c v = i}, ∀ t ∈ {s | s ∈ S ∧ ∀ v ∈ s, c v = i},
      #t ≤ #s := fun i => Set.exists_max_image _ card (Set.toFinite _) ⟨∅, hne, by simp⟩
  choose s hs hmax using h1
  exact ⟨fun i => #(s i),
    fun i => card_le_card fun v hv => mem_filter.2 ⟨mem_univ v, (hs i).2 v hv⟩,
    fun t ht i hi => hmax i t ⟨ht, hi⟩, fun i => ⟨s i, (hs i).1, (hs i).2, rfl⟩⟩

/-- **The optimal `k`-colorful fractional Helly theorem for `d`-collapsible complexes.** Let `S` be
a `d`-collapsible complex whose vertices are colored by `c`, with `n i` vertices of color `i`. Let
`k i ≤ n i` be numbers with `∑ i, k i ≥ d + 1`, and let `0 < β i ≤ 1`. If at least `α_k(d, β) · ∏ i,
C(n i, k i)` of the sets with `k i` vertices of color `i`, for every `i`, are faces, then for some
color `i` there is a face with at least `β i n i` vertices, all of color `i`. This is Theorem 12 of
D. Bulavka, A. Goodarzi, M. Tancer, *Optimal bounds for the colorful fractional Helly theorem*,
arXiv:2010.15765. -/
theorem IsCollapsible.exists_card_ge_of_colorfulThreshold_le {d : ℕ} {S : Set (Finset α)}
    (hS : IsLowerSet S) (h : IsCollapsible d S) (c : α → κ) {k : κ → ℕ} (hk : d + 1 ≤ ∑ i, k i)
    (hkn : ∀ i, k i ≤ #{v | c v = i}) {β : κ → ℝ} (hβ : ∀ i, 0 < β i) (hβ' : ∀ i, β i ≤ 1)
    (hf : colorfulThreshold d k β * ∏ i, ((#{v | c v = i}).choose (k i) : ℝ) ≤
      {s | s ∈ S ∧ ∀ i, #{v ∈ s | c v = i} = k i}.ncard) :
    ∃ i, ∃ s ∈ S, (∀ v ∈ s, c v = i) ∧ β i * #{v | c v = i} ≤ #s := by
  have hpos : (0 : ℝ) < ∏ i, ((#{v | c v = i}).choose (k i) : ℝ) :=
    prod_pos fun i _ => Nat.cast_pos.2 (Nat.choose_pos (hkn i))
  by_contra hcon
  push Not at hcon
  -- the threshold is positive
  have h0 : 0 < colorfulThreshold d k β := by
    refine lt_of_le_of_lt ?_ (colorfulThreshold_lt hk (β := fun _ => 0) (fun _ => le_rfl) hβ' hβ)
    refine sum_nonneg fun ℓ _ => prod_nonneg fun i _ => ?_
    simp only [sub_zero, one_pow, mul_one]
    positivity
  have hne : ∅ ∈ S := by
    have h1 : 0 < {s | s ∈ S ∧ ∀ i, #{v ∈ s | c v = i} = k i}.ncard := by
      exact_mod_cast (mul_pos h0 hpos).trans_le hf
    obtain ⟨s, hs⟩ := (Set.ncard_pos (Set.toFinite _)).1 h1
    exact hS (empty_subset s) hs.1
  obtain ⟨r, hrn, hr, hr'⟩ := exists_card_max S c hne
  have h1 : ∀ i, (r i : ℝ) / #{v | c v = i} < β i := by
    intro i
    obtain ⟨s, hs, hsi, hsr⟩ := hr' i
    have h2 := hcon i s hs hsi
    rw [hsr] at h2
    have h3 : (0 : ℝ) < #{v | c v = i} := by
      by_contra h4
      have h5 : (#{v | c v = i} : ℝ) = 0 := le_antisymm (not_lt.1 h4) (Nat.cast_nonneg _)
      rw [h5, mul_zero] at h2
      exact absurd h2 (not_lt.2 (Nat.cast_nonneg _))
    rwa [div_lt_iff₀ h3]
  have h2 := h.ncard_colorful_faces_le_colorfulThreshold hS c hrn hr k
  have h3 := colorfulThreshold_lt hk (fun i => by positivity) hβ' h1
  exact absurd (hf.trans h2) (not_le.2 (mul_lt_mul_of_pos_right h3 hpos))

/-- **The version with strict inequalities.** If more than `α_k(d, β) · ∏ i, C(n i, k i)` of the
sets with `k i` vertices of color `i` are faces of a `d`-collapsible complex, then for some color
`i` there is a face with more than `β i n i` vertices, all of color `i`. This is Proposition 14 of
D. Bulavka, A. Goodarzi, M. Tancer, *Optimal bounds for the colorful fractional Helly theorem*,
arXiv:2010.15765. -/
theorem IsCollapsible.exists_card_gt_of_colorfulThreshold_lt {d : ℕ} {S : Set (Finset α)}
    (hS : IsLowerSet S) (h : IsCollapsible d S) (c : α → κ) {k : κ → ℕ} {β : κ → ℝ}
    (hβ : ∀ i, 0 ≤ β i) (hβ' : ∀ i, β i ≤ 1)
    (hf : colorfulThreshold d k β * ∏ i, ((#{v | c v = i}).choose (k i) : ℝ) <
      {s | s ∈ S ∧ ∀ i, #{v ∈ s | c v = i} = k i}.ncard) :
    ∃ i, ∃ s ∈ S, (∀ v ∈ s, c v = i) ∧ β i * #{v | c v = i} < #s := by
  by_contra hcon
  push Not at hcon
  have hne : ∅ ∈ S := by
    have h0 : 0 ≤ colorfulThreshold d k β := sum_nonneg fun ℓ _ => prod_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.2 (hβ' i)) _))
        (pow_nonneg (hβ i) _)
    have h1 : 0 < {s | s ∈ S ∧ ∀ i, #{v ∈ s | c v = i} = k i}.ncard := by
      exact_mod_cast (mul_nonneg h0 (prod_nonneg fun i _ => Nat.cast_nonneg _)).trans_lt hf
    obtain ⟨s, hs⟩ := (Set.ncard_pos (Set.toFinite _)).1 h1
    exact hS (empty_subset s) hs.1
  obtain ⟨r, hrn, hr, hr'⟩ := exists_card_max S c hne
  have h1 : ∀ i, (r i : ℝ) / #{v | c v = i} ≤ β i := by
    intro i
    obtain ⟨s, hs, hsi, hsr⟩ := hr' i
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (hβ i) ?_
    rw [← hsr]
    exact hcon i s hs hsi
  have h2 := h.ncard_colorful_faces_le_colorfulThreshold hS c hrn hr k
  have h3 := colorfulThreshold_mono d k (fun i => by positivity) hβ' h1
  exact absurd (hf.trans_le h2) (not_lt.2 (mul_le_mul_of_nonneg_right h3
    (prod_nonneg fun i _ => Nat.cast_nonneg _)))

/-- **The optimal colorful fractional Helly theorem for `d`-collapsible complexes.** Let `S` be a
`d`-collapsible complex whose vertices have `d + 1` colors, with `n i > 0` vertices of color `i`,
and let `0 < a ≤ 1`. If at least `a · ∏ i, n i` of the sets with one vertex of every color are
faces, then for some color `i` there is a face with at least `(1 - (1 - a)^(1 / (d + 1))) n i`
vertices, all of color `i`. This is Theorem 7 of D. Bulavka, A. Goodarzi, M. Tancer, *Optimal bounds
for the colorful fractional Helly theorem*, arXiv:2010.15765. -/
theorem IsCollapsible.exists_colorful_card_ge {d : ℕ} {S : Set (Finset α)}
    (hS : IsLowerSet S) (h : IsCollapsible d S) (hκ : Fintype.card κ = d + 1) (c : α → κ)
    (hn : ∀ i, 0 < #{v | c v = i}) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hf : a * ∏ i, (#{v | c v = i} : ℝ) ≤
      {s | s ∈ S ∧ ∀ i, #{v ∈ s | c v = i} = 1}.ncard) :
    ∃ i, ∃ s ∈ S, (∀ v ∈ s, c v = i) ∧
      (1 - (1 - a) ^ (1 / (d + 1 : ℝ))) * #{v | c v = i} ≤ #s := by
  have h1 : (0 : ℝ) < 1 / (d + 1 : ℝ) := by positivity
  have h2 : ((1 - a) ^ (1 / (d + 1 : ℝ))) ^ (d + 1) = 1 - a := by
    rw [one_div, ← Nat.cast_succ]
    exact Real.rpow_inv_natCast_pow (sub_nonneg.2 ha') (Nat.succ_ne_zero d)
  refine h.exists_card_ge_of_colorfulThreshold_le hS c (k := fun _ => 1)
    (β := fun _ => 1 - (1 - a) ^ (1 / (d + 1 : ℝ))) (by simp [hκ]) hn (fun _ => ?_) (fun _ => ?_) ?_
  · exact sub_pos.2 (Real.rpow_lt_one (sub_nonneg.2 ha') (by linarith) h1)
  · exact sub_le_self 1 (Real.rpow_nonneg (sub_nonneg.2 ha') _)
  · rw [colorfulThreshold_one hκ]
    simp only [sub_sub_cancel, prod_const, card_univ, hκ, h2, Nat.choose_one_right]
    exact hf

end Collapsible

/-! ### Convex sets -/

section Convex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {ι : κ → Type*} [∀ i, Fintype (ι i)]

omit [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [∀ i, Fintype (ι i)] in
/-- The rainbow sets of members of the families `ι i` are the graphs of the choices of one member of
every family. -/
theorem ncard_rainbow_eq (U : ∀ i, ι i → Set E) :
    {s : Finset (Σ i, ι i) | s ∈ nerveFaces (fun p : Σ i, ι i => U p.1 p.2) ∧
      ∀ i, #{p ∈ s | p.1 = i} = 1}.ncard = {x : ∀ i, ι i | (⋂ i, U i (x i)).Nonempty}.ncard := by
  classical
  let g : (∀ i, ι i) → Finset (Σ i, ι i) := fun x => univ.map ⟨fun i => ⟨i, x i⟩, fun i j h =>
    congrArg Sigma.fst h⟩
  have hg : ∀ x i y, (⟨i, y⟩ : Σ i, ι i) ∈ g x ↔ y = x i := by
    intro x i y
    simp only [g, mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      cases hj
      rfl
    · rintro rfl
      exact ⟨i, rfl⟩
  have hinj : Function.Injective g := fun x y hxy => funext fun i =>
    (hg y i (x i)).1 (hxy ▸ (hg x i (x i)).2 rfl)
  have hnerve : ∀ x, g x ∈ nerveFaces (fun p : Σ i, ι i => U p.1 p.2) ↔
      (⋂ i, U i (x i)).Nonempty := by
    intro x
    refine iff_of_eq (congrArg Set.Nonempty ?_)
    ext y
    simp only [Set.mem_iInter]
    exact ⟨fun h i => h ⟨i, x i⟩ ((hg x i _).2 rfl), fun h p hp => by
      rw [(hg x p.1 p.2).1 hp]
      exact h p.1⟩
  rw [← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext s
  constructor
  · rintro ⟨hs, h1⟩
    have h2 : ∀ i, ∃ y : ι i, (⟨i, y⟩ : Σ i, ι i) ∈ s := by
      intro i
      obtain ⟨⟨j, y⟩, hp⟩ := card_pos.1 ((h1 i).symm ▸ Nat.one_pos)
      obtain ⟨hp', hj⟩ := mem_filter.1 hp
      cases hj
      exact ⟨y, hp'⟩
    choose x hx using h2
    have h3 : g x = s := by
      ext ⟨i, y⟩
      rw [hg]
      constructor
      · rintro rfl
        exact hx i
      · intro hp
        have h4 := card_le_one.1 (h1 i).le _ (mem_filter.2 ⟨hp, rfl⟩) _
          (mem_filter.2 ⟨hx i, rfl⟩)
        exact eq_of_heq (Sigma.mk.inj h4).2
    exact ⟨x, (hnerve x).1 (h3 ▸ hs), h3⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(hnerve x).2 hx, fun i => card_eq_one.2 ⟨⟨i, x i⟩, ?_⟩⟩
    ext ⟨j, y⟩
    rw [mem_filter, hg, mem_singleton]
    constructor
    · rintro ⟨rfl, rfl⟩
      rfl
    · intro h
      cases h
      exact ⟨rfl, rfl⟩

omit [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype κ] [DecidableEq κ] in
/-- A face of the nerve whose vertices all have the color `i` has at most as many vertices as there
are sets of color `i` that contain a common point of the face. -/
theorem card_le_ncard_of_mem_iInter {U : ∀ i, ι i → Set E} {s : Finset (Σ i, ι i)} {x : E}
    (hx : x ∈ ⋂ p ∈ s, U p.1 p.2) {i : κ} (hs : ∀ p ∈ s, p.1 = i) :
    #s ≤ {j | x ∈ U i j}.ncard := by
  have h2 : (s : Set (Σ i, ι i)) ⊆ Sigma.mk i '' {j | x ∈ U i j} := by
    rintro ⟨j, y⟩ hy
    obtain rfl : j = i := hs _ hy
    exact ⟨y, Set.mem_iInter₂.1 hx ⟨j, y⟩ hy, rfl⟩
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard h2 (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))

omit [DecidableEq κ] in
/-- **The optimal colorful fractional Helly theorem.** Let `U i`, for `d + 1` indices `i`, be finite
nonempty families of `n i` convex sets in a real vector space of dimension `d`, and let `0 < a ≤ 1`.
If at least `a · ∏ i, n i` of the tuples with one set from every family have a common point, then
for some `i` there is a point that lies in at least `(1 - (1 - a)^(1 / (d + 1))) n i` of the sets of
the family `U i`. The bound was conjectured by M. Kim. This is Theorem 5 of D. Bulavka, A. Goodarzi,
M. Tancer, *Optimal bounds for the colorful fractional Helly theorem*, arXiv:2010.15765. -/
theorem colorful_fractional_helly_of_convex {U : ∀ i, ι i → Set E} [∀ i, Nonempty (ι i)]
    (hU : ∀ i j, Convex ℝ (U i j)) (hκ : Fintype.card κ = finrank ℝ E + 1) {a : ℝ} (ha : 0 < a)
    (ha' : a ≤ 1) (hf : a * ∏ i, (Fintype.card (ι i) : ℝ) ≤
      {x : ∀ i, ι i | (⋂ i, U i (x i)).Nonempty}.ncard) :
    ∃ i x, (1 - (1 - a) ^ (1 / (finrank ℝ E + 1 : ℝ))) * Fintype.card (ι i) ≤
      {j | x ∈ U i j}.ncard := by
  obtain ⟨_⟩ : Nonempty (DecidableEq κ) := ⟨Classical.decEq κ⟩
  have : DecidableEq (Σ i, ι i) := Classical.decEq _
  have h1 : {s : Finset (Σ i, ι i) | s ∈ nerveFaces (fun p : Σ i, ι i => U p.1 p.2) ∧
      ∀ i, #{p ∈ s | p.1 = i} = 1}.ncard = _ := ncard_rainbow_eq U
  obtain ⟨i, s, ⟨x, hx⟩, hsi, hs⟩ := (isCollapsible_nerveFaces_of_convex
    (U := fun p : Σ i, ι i => U p.1 p.2) fun p => hU p.1 p.2).exists_colorful_card_ge
    (isLowerSet_nerveFaces _) hκ Sigma.fst (fun i => by
      rw [card_filter_sigma_fst]
      exact Fintype.card_pos) ha ha' (by simpa only [h1, card_filter_sigma_fst] using hf)
  rw [card_filter_sigma_fst] at hs
  exact ⟨i, x, hs.trans (Nat.cast_le.2 (card_le_ncard_of_mem_iInter hx hsi))⟩

omit [DecidableEq κ] in
/-- **The refined conjecture of Kim.** Let `U i`, for `d + 1` indices `i`, be families of `n i`
convex sets in a real vector space of dimension `d` such that no `r i + 1` sets of the family `U i`
have a common point. Then at most `∏ i, n i - ∏ i, (n i - r i)` of the tuples with one set from
every family have a common point. This is Conjecture 8 of D. Bulavka, A. Goodarzi, M. Tancer,
*Optimal bounds for the colorful fractional Helly theorem*, arXiv:2010.15765, which is proved there;
it was stated by M. Kim, *A note on the colorful fractional Helly theorem*, Discrete Math. 340
(2017). -/
theorem ncard_colorful_tuples_add_prod_le_of_convex {U : ∀ i, ι i → Set E}
    (hU : ∀ i j, Convex ℝ (U i j)) (hκ : Fintype.card κ = finrank ℝ E + 1) {r : κ → ℕ}
    (hr : ∀ i, ∀ s : Finset (ι i), (⋂ j ∈ s, U i j).Nonempty → #s ≤ r i) :
    {x : ∀ i, ι i | (⋂ i, U i (x i)).Nonempty}.ncard + ∏ i, (Fintype.card (ι i) - r i) ≤
      ∏ i, Fintype.card (ι i) := by
  obtain ⟨_⟩ : Nonempty (DecidableEq κ) := ⟨Classical.decEq κ⟩
  have : DecidableEq (Σ i, ι i) := Classical.decEq _
  have h1 := (isCollapsible_nerveFaces_of_convex (U := fun p : Σ i, ι i => U p.1 p.2) fun p =>
    hU p.1 p.2).ncard_rainbow_faces_add_prod_le (isLowerSet_nerveFaces _) hκ Sigma.fst
      (n := fun i => Fintype.card (ι i)) (r := r) (fun i => by
        rw [← card_filter_sigma_fst, ← Set.ncard_coe_finset, coe_filter]
        simp) fun s hs i hi => by
      obtain ⟨x, hx⟩ := hs
      refine (card_le_ncard_of_mem_iInter hx hi).trans ?_
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      exact hr i _ ⟨x, by simp⟩
  rwa [ncard_rainbow_eq U] at h1

end Convex

end TopComb.Leray
