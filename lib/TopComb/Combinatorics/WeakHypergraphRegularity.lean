module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The weak regularity lemma for partite hypergraphs

A `k`-partite hypergraph whose edges contain exactly one vertex of each class `V i` is given by the
finite set `H` of its edges, which are tuples `h` with `h i ∈ V i`.

## Main definitions

* `TopComb.PartiteHypergraph.edgesOn H Y`: the edges with all vertices in the sets `Y i ⊆ V i`.
* `TopComb.PartiteHypergraph.density H Y`: the number of these edges divided by `∏ i, |Y i|`.

## Main results

* `TopComb.PartiteHypergraph.sum_density_div_card`: **the density is preserved on average** by the
  passage to subsets of given sizes `r i ≥ 1` of the sets `Y i`;
  `TopComb.PartiteHypergraph.sum_density_update_div_choose` is the form for one of the sets.
* `TopComb.PartiteHypergraph.exists_regular_subsets`: **the weak regularity lemma**. Let `X i` be
  sets of `n` vertices with density at least `β > 0`, and let `0 < ε ≤ 1/2`. Then there are subsets
  `Y i ⊆ X i` of the same size `s ≥ β ^ (1 / ε ^ k) n`, again with density at least `β`, such that
  some edge has all vertices in the sets `Z i`, for all `Z i ⊆ Y i` with `|Z i| ≥ ε s`.

The sets `Y i` maximize the product of the density and `s ^ δ`, where `δ = ε ^ k`. Let `Z i ⊆ Y i`
be sets with `t s` elements, `ε ≤ t`. The edges on the sets `Y i` that are not edges on the sets
`Z i` are divided into `k` classes by the first `i` with a vertex outside of `Z i`. The maximality
and the averages bound the number of edges in each class. For `t ≤ 1/2` it remains to verify that
`(1 - t) ^ (1 - δ) + t ^ (1 - δ) - t ^ (k - δ) < 1`. By the inequality of Bernoulli the first two
terms are together at most `1 + δ`, and `t ^ (k - δ) > t ^ k ≥ δ`. For `t > 1/2` one may assume that
`t s = (s + 1) / 2`. Then the condition is `(1 - t ^ k) (1 - t) ^ (-δ) < 1`. No lower bound for `n`
is needed.

## References

* J. Pach, *A Tverberg-type result on multicolored simplices*, Comput. Geom. 10 (1998), 71–76.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Theorem 9.4.1.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.PartiteHypergraph

/-! ### Edges and density -/

section Density

variable {ι : Type*} [Fintype ι] {V : ι → Type*}

open scoped Classical in
/-- The edges of the partite hypergraph `H` with all vertices in the sets `Y i`. -/
def edgesOn (H : Finset (∀ i, V i)) (Y : ∀ i, Finset (V i)) : Finset (∀ i, V i) :=
  {h ∈ H | ∀ i, h i ∈ Y i}

/-- The density of the partite hypergraph `H` on the sets `Y i`: the number of edges divided by the
product of the numbers `|Y i|`. It is `0` if one of the sets is empty. -/
def density (H : Finset (∀ i, V i)) (Y : ∀ i, Finset (V i)) : ℝ :=
  #(edgesOn H Y) / ∏ i, (#(Y i) : ℝ)

variable {H : Finset (∀ i, V i)} {Y Z : ∀ i, Finset (V i)}

@[simp]
theorem mem_edgesOn {h : ∀ i, V i} : h ∈ edgesOn H Y ↔ h ∈ H ∧ ∀ i, h i ∈ Y i := by
  classical
  simp [edgesOn]

theorem edgesOn_mono (h : ∀ i, Y i ⊆ Z i) : edgesOn H Y ⊆ edgesOn H Z := fun _ hx =>
  mem_edgesOn.2 ⟨(mem_edgesOn.1 hx).1, fun i => h i ((mem_edgesOn.1 hx).2 i)⟩

/-- On the full classes all edges are counted. -/
theorem edgesOn_univ [∀ i, Fintype (V i)] : edgesOn H (fun _ => univ) = H := by
  ext
  simp

theorem density_nonneg : 0 ≤ density H Y :=
  div_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ => Nat.cast_nonneg _)

theorem density_le_one : density H Y ≤ 1 := by
  classical
  refine div_le_one_of_le₀ ?_ (prod_nonneg fun _ _ => Nat.cast_nonneg _)
  have h : edgesOn H Y ⊆ Fintype.piFinset Y := fun x hx =>
    Fintype.mem_piFinset.2 (mem_edgesOn.1 hx).2
  exact_mod_cast (card_le_card h).trans_eq (Fintype.card_piFinset Y)

theorem card_edgesOn_eq (hY : ∀ i, 0 < #(Y i)) :
    (#(edgesOn H Y) : ℝ) = (∏ i, (#(Y i) : ℝ)) * density H Y :=
  (mul_div_cancel₀ _ (prod_pos fun i _ => Nat.cast_pos.2 (hY i)).ne').symm

/-- An element of a set of `n` elements belongs to `C(n - 1, r - 1)` of the subsets of `r ≥ 1`
elements. -/
private theorem card_filter_mem_powersetCard {α : Type*} [DecidableEq α] {s : Finset α} {a : α}
    (ha : a ∈ s) {r : ℕ} (hr : 1 ≤ r) :
    #{R ∈ powersetCard r s | a ∈ R} = (#s - 1).choose (r - 1) := by
  have h1 := card_filter_powersetCard_subset {a} s r (singleton_subset_iff.2 ha) (by simpa)
  simpa using h1

/-- The number of edges on all choices of subsets `R i ⊆ Y i` with `r i ≥ 1` elements: each edge on
the sets `Y i` is counted `∏ i, C(|Y i| - 1, r i - 1)` times. -/
theorem sum_card_edgesOn [DecidableEq ι] {r : ι → ℕ} (hr : ∀ i, 1 ≤ r i) :
    ∑ R ∈ Fintype.piFinset fun i => powersetCard (r i) (Y i), #(edgesOn H R) =
      (∏ i, (#(Y i) - 1).choose (r i - 1)) * #(edgesOn H Y) := by
  classical
  have h1 : ∀ R ∈ Fintype.piFinset fun i => powersetCard (r i) (Y i),
      #(edgesOn H R) = ∑ h ∈ edgesOn H Y, if ∀ i, h i ∈ R i then 1 else 0 := by
    intro R hR
    rw [← card_filter]
    congr 1
    ext h
    simp only [mem_edgesOn, mem_filter]
    refine ⟨fun hh => ⟨⟨hh.1, fun i => ?_⟩, hh.2⟩, fun hh => ⟨hh.1.1, hh.2⟩⟩
    exact (mem_powersetCard.1 (Fintype.mem_piFinset.1 hR i)).1 (hh.2 i)
  rw [sum_congr rfl h1, sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun h hh => ?_
  rw [← card_filter]
  have h2 : (Fintype.piFinset fun i => powersetCard (r i) (Y i)).filter
      (fun R => ∀ i, h i ∈ R i) =
      Fintype.piFinset fun i => {R ∈ powersetCard (r i) (Y i) | h i ∈ R} := by
    ext R
    simp only [mem_filter, Fintype.mem_piFinset, forall_and]
  rw [h2, Fintype.card_piFinset]
  exact prod_congr rfl fun i _ => card_filter_mem_powersetCard ((mem_edgesOn.1 hh).2 i) (hr i)

/-- **The density is preserved on average**: for `1 ≤ r i ≤ |Y i|` the mean of the densities on all
choices of subsets `R i ⊆ Y i` with `r i` elements is the density on the sets `Y i`. -/
theorem sum_density_div_card [DecidableEq ι] {r : ι → ℕ} (hr : ∀ i, 1 ≤ r i)
    (hrY : ∀ i, r i ≤ #(Y i)) :
    (∑ R ∈ Fintype.piFinset fun i => powersetCard (r i) (Y i), density H R) /
      #(Fintype.piFinset fun i => powersetCard (r i) (Y i)) = density H Y := by
  have h1 : ∀ R ∈ Fintype.piFinset fun i => powersetCard (r i) (Y i),
      density H R = #(edgesOn H R) / ∏ i, (r i : ℝ) := by
    intro R hR
    rw [density]
    congr 1
    exact prod_congr rfl fun i _ => by
      rw [(mem_powersetCard.1 (Fintype.mem_piFinset.1 hR i)).2]
  rw [sum_congr rfl h1, ← sum_div, ← Nat.cast_sum, sum_card_edgesOn hr, Fintype.card_piFinset,
    density]
  simp only [card_powersetCard]
  have h2 : (∏ i, (#(Y i) : ℝ)) * ∏ i, ((#(Y i) - 1).choose (r i - 1) : ℝ) =
      (∏ i, ((#(Y i)).choose (r i) : ℝ)) * ∏ i, (r i : ℝ) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (hr i)
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' ((hr i).trans (hrY i))
    rw [ha, hb, Nat.add_sub_cancel, Nat.add_sub_cancel]
    exact_mod_cast Nat.add_one_mul_choose_eq b a
  have h3 : (∏ i, (r i : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (by have := hr i; omega)
  have h4 : (∏ i, ((#(Y i)).choose (r i) : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.choose_pos (hrY i)).ne'
  have h5 : (∏ i, (#(Y i) : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (by have := hr i; have := hrY i; omega)
  push_cast
  rw [div_div, div_eq_div_iff (mul_ne_zero h3 h4) h5]
  linear_combination (#(edgesOn H Y) : ℝ) * h2

/-- **The density is preserved on average**, for subsets of one of the sets: the mean of the
densities after the replacement of `Y i` by a subset of `r` elements, `1 ≤ r ≤ |Y i|`, is the
density on the sets `Y i`. -/
theorem sum_density_update_div_choose [DecidableEq ι] (i : ι) {r : ℕ} (hr : 1 ≤ r)
    (hrY : r ≤ #(Y i)) :
    (∑ R ∈ powersetCard r (Y i), density H (Function.update Y i R)) / (#(Y i)).choose r =
      density H Y := by
  classical
  by_cases h0 : ∃ j, #(Y j) = 0
  · -- an empty set
    obtain ⟨j, hj⟩ := h0
    have hji : j ≠ i := by
      rintro rfl
      omega
    have h1 : density H Y = 0 := by
      rw [density, prod_eq_zero (mem_univ j) (by rw [hj, Nat.cast_zero]), div_zero]
    rw [h1, sum_eq_zero, zero_div]
    intro R _
    rw [density, prod_eq_zero (mem_univ j)
      (by rw [Function.update_of_ne hji, hj, Nat.cast_zero]), div_zero]
  push Not at h0
  have h1 := sum_density_div_card (H := H) (Y := Y) (r := Function.update (fun j => #(Y j)) i r)
    (fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simpa using hr
      · rw [Function.update_of_ne hj]
        exact Nat.one_le_iff_ne_zero.2 (h0 j))
    fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simpa using hrY
      · rw [Function.update_of_ne hj]
  have h2 : (Fintype.piFinset fun j =>
      powersetCard (Function.update (fun j => #(Y j)) i r j) (Y j)) =
      (powersetCard r (Y i)).map ⟨Function.update Y i, Function.update_injective Y i⟩ := by
    ext R
    simp only [Fintype.mem_piFinset, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hR
      refine ⟨R i, by simpa using hR i, funext fun j => ?_⟩
      rcases eq_or_ne j i with rfl | hj
      · simp
      · have h3 := hR j
        rw [Function.update_of_ne hj, powersetCard_self, mem_singleton] at h3
        rw [Function.update_of_ne hj, h3]
    · rintro ⟨S, hS, rfl⟩ j
      rcases eq_or_ne j i with rfl | hj
      · simpa using hS
      · simp [Function.update_of_ne hj]
  rw [h2, sum_map, card_map, card_powersetCard] at h1
  exact h1

/-- If the density is at most `c` on all choices of subsets with `r i` elements, `1 ≤ r i ≤ |Y i|`,
then it is at most `c` on the sets `Y i`. -/
theorem density_le_of_forall_subsets {r : ι → ℕ} (hr : ∀ i, 1 ≤ r i) (hrY : ∀ i, r i ≤ #(Y i))
    {c : ℝ} (h : ∀ R : ∀ i, Finset (V i), (∀ i, R i ⊆ Y i) → (∀ i, #(R i) = r i) →
      density H R ≤ c) : density H Y ≤ c := by
  classical
  rw [← sum_density_div_card hr hrY]
  have hpos : 0 < #(Fintype.piFinset fun i => powersetCard (r i) (Y i)) := by
    rw [Fintype.card_piFinset]
    exact prod_pos fun i _ => by
      rw [card_powersetCard]
      exact Nat.choose_pos (hrY i)
  rw [div_le_iff₀ (Nat.cast_pos.2 hpos), mul_comm, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun R hR => ?_
  have hR' := fun i => mem_powersetCard.1 (Fintype.mem_piFinset.1 hR i)
  exact h R (fun i => (hR' i).1) fun i => (hR' i).2

end Density

/-! ### The edges outside of the subsets -/

section Classes

variable {k : ℕ}

/-- The difference of two products as a sum over the first factor in which they differ. -/
private theorem prod_eq_sub_sum (f g : Fin k → ℝ) : ∏ i, g i = ∏ i, f i -
    ∑ i, ∏ j, if j < i then g j else if j = i then f j - g j else f j := by
  have h1 := prod_sub_ordered univ f fun i => f i - g i
  simp only [sub_sub_cancel] at h1
  rw [h1]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase univ _ (mem_univ i), ite_eq_right (lt_irrefl i), ite_eq_left rfl, mul_assoc]
  congr 1
  have h2 : (univ : Finset (Fin k)).erase i =
      univ.filter (· < i) ∪ univ.filter (i < ·) := by
    ext j
    simp [lt_or_lt_iff_ne]
  rw [h2, prod_union (disjoint_filter.2 fun j _ h h' => (h.trans h').false)]
  congr 1
  · exact prod_congr rfl fun j hj => by rw [ite_eq_left (mem_filter.1 hj).2]
  · exact prod_congr rfl fun j hj => by
      have hj' := (mem_filter.1 hj).2
      rw [ite_eq_right hj'.le.not_gt, ite_eq_right hj'.ne']

variable {V : Fin k → Type*}

open scoped Classical in
/-- The sets that contain the edges on `Y` whose first vertex outside of `Z` is in the class `i`. -/
private def firstOutside (Y Z : ∀ j, Finset (V j)) (i j : Fin k) : Finset (V j) :=
  if j < i then Z j else if j = i then Y j \ Z j else Y j

private theorem card_firstOutside {Y Z : ∀ j, Finset (V j)} (hZ : ∀ j, Z j ⊆ Y j) (i j : Fin k) :
    (#(firstOutside Y Z i j) : ℝ) =
      if j < i then (#(Z j) : ℝ) else if j = i then (#(Y j) : ℝ) - #(Z j) else #(Y j) := by
  classical
  unfold firstOutside
  split_ifs
  · rfl
  · rw [card_sdiff_of_subset (hZ j), Nat.cast_sub (card_le_card (hZ j))]
  · rfl

private theorem card_edgesOn_eq_sub_sum (H : Finset (∀ i, V i)) {Y Z : ∀ i, Finset (V i)}
    (hZ : ∀ i, Z i ⊆ Y i) : (#(edgesOn H Z) : ℝ) =
      #(edgesOn H Y) - ∑ i, (#(edgesOn H (firstOutside Y Z i)) : ℝ) := by
  classical
  have h1 : ∀ W : ∀ i, Finset (V i),
      (#(edgesOn H W) : ℝ) = ∑ h ∈ H, ∏ i, if h i ∈ W i then 1 else 0 := by
    intro W
    rw [edgesOn, card_filter]
    push_cast
    refine sum_congr rfl fun h _ => ?_
    rw [prod_ite_zero]
    simp
  simp only [h1]
  rw [sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun h _ => ?_
  rw [prod_eq_sub_sum (fun i => if h i ∈ Y i then (1 : ℝ) else 0)]
  congr 1
  refine sum_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  unfold firstOutside
  split_ifs <;> simp_all
  exact absurd (hZ _ ‹_›) ‹_›

end Classes

/-! ### Two inequalities -/

private theorem mul_rpow_inv_le {x δ : ℝ} (hx : 0 < x) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    x * (1 / x) ^ δ ≤ x + δ * (1 - x) := by
  have h2 : (1 + (1 / x - 1)) ^ δ ≤ 1 + δ * (1 / x - 1) :=
    rpow_one_add_le_one_add_mul_self (by linarith [div_pos one_pos hx]) h0 h1
  rw [add_sub_cancel] at h2
  calc x * (1 / x) ^ δ ≤ x * (1 + δ * (1 / x - 1)) := by gcongr
    _ = _ := by field_simp

private theorem add_lt_one {t δ : ℝ} {k : ℕ} (ht0 : 0 < t) (ht1 : t < 1) (hδ : 0 < δ)
    (hδt : δ ≤ t ^ k) : (1 - t) * (1 / (1 - t)) ^ δ + (t - t ^ k) * (1 / t) ^ δ < 1 := by
  have hδ1 : δ ≤ 1 := hδt.trans (pow_le_one₀ ht0.le ht1.le)
  have h1 := mul_rpow_inv_le (sub_pos.2 ht1) hδ.le hδ1
  have h2 := mul_rpow_inv_le ht0 hδ.le hδ1
  have h3 : 1 < (1 / t) ^ δ := Real.one_lt_rpow (by rwa [one_lt_div ht0]) hδ
  have h4 : t ^ k < t ^ k * (1 / t) ^ δ := lt_mul_of_one_lt_right (pow_pos ht0 k) h3
  linarith

private theorem mul_lt_one {r s k : ℕ} {δ : ℝ} (hrs : r < s) (hr : 2 * r = s + 1) (hk : k ≠ 0)
    (hδ : 0 < δ) (hδk : δ ≤ (1 / 2 : ℝ) ^ k) :
    (1 - (r / s : ℝ) ^ k) * (1 / (1 - r / s : ℝ)) ^ δ < 1 := by
  have hs : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hrs' : (r : ℝ) < s := by exact_mod_cast hrs
  have hr' : (r : ℝ) = (s + 1) / 2 := by
    have : (2 : ℝ) * r = s + 1 := by exact_mod_cast hr
    linarith
  set x : ℝ := 1 / (1 - r / s) with hx
  have hx1 : x = 2 * s / (s - 1) := by
    have : (s : ℝ) - 1 ≠ 0 := by linarith
    rw [hx, hr']
    field_simp
    rw [show (s : ℝ) * 2 - (s + 1) = s - 1 by ring]
    field_simp
  have hx0 : 1 < x := by
    rw [hx1, lt_div_iff₀ (by linarith)]
    linarith
  have hlog : 0 < Real.log x := Real.log_pos hx0
  -- the logarithm
  have key : δ * Real.log x ≤ (r / s : ℝ) ^ k := by
    by_cases h3 : s = 3
    · have h4 : r = 2 := by omega
      have h5 : x = 3 := by rw [hx1, h3]; norm_num
      have h6 : Real.log x ≤ 4 / 3 := by
        rw [h5, Real.log_le_iff_le_exp (by norm_num)]
        have h7 : (3 : ℝ) ^ 3 ≤ Real.exp (4 / 3) ^ 3 := by
          rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (4 / 3) = (4 : ℕ) * 1 by norm_num,
            Real.exp_nat_mul]
          calc (3 : ℝ) ^ 3 ≤ 2.7182818283 ^ 4 := by norm_num
            _ ≤ _ := by gcongr; exact Real.exp_one_gt_d9.le
        exact le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_pos _).le h7
      calc δ * Real.log x ≤ (1 / 2 : ℝ) ^ k * (4 / 3) := by gcongr
        _ ≤ (1 / 2 : ℝ) ^ k * (4 / 3) ^ k := by
          gcongr
          exact le_self_pow₀ (by norm_num) hk
        _ = (r / s : ℝ) ^ k := by rw [← mul_pow, h3, h4]; norm_num
    · have h4 : (5 : ℝ) ≤ s := by exact_mod_cast (by omega : 5 ≤ s)
      have h6 : Real.log x ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by linarith)]
        refine le_trans ?_ Real.exp_one_gt_d9.le
        rw [hx1, div_le_iff₀ (by linarith)]
        linarith
      calc δ * Real.log x ≤ (1 / 2 : ℝ) ^ k * 1 := by gcongr
        _ ≤ (r / s : ℝ) ^ k := by
          rw [mul_one]
          refine pow_le_pow_left₀ (by norm_num) ?_ k
          rw [hr', div_le_div_iff₀ (by norm_num) hs]
          linarith
  have h1 : -(r / s : ℝ) ^ k + 1 < Real.exp (-(δ * Real.log x)) :=
    (by linarith : _ ≤ -(δ * Real.log x) + 1).trans_lt
      (Real.add_one_lt_exp (neg_ne_zero.2 (mul_pos hδ hlog).ne'))
  rw [Real.rpow_def_of_pos (by linarith), mul_comm (Real.log x)]
  calc _ < Real.exp (-(δ * Real.log x)) * Real.exp (δ * Real.log x) := by
        gcongr
        linarith
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-! ### The weak regularity lemma -/

variable {k : ℕ} {V : Fin k → Type*}

/-- Sets `Y i` on which the density times a power of the size is a maximum have an edge on every
choice of subsets of `r` elements, where `r` is at most half of `|Y i|`, rounded up. -/
private theorem edgesOn_nonempty_of_max {H : Finset (∀ i, V i)} {Y Z : ∀ i, Finset (V i)}
    {r s : ℕ} {δ : ℝ} (hk : k ≠ 0) (hr0 : 0 < r) (hr : 2 * r ≤ s + 1) (hδ0 : 0 < δ)
    (hδ : δ ≤ (r / s : ℝ) ^ k) (hδ2 : δ ≤ (1 / 2 : ℝ) ^ k) (hY : ∀ i, #(Y i) = s)
    (hpos : 0 < density H Y)
    (hmax : ∀ m : ℕ, 0 < m → ∀ R : ∀ i, Finset (V i), (∀ i, R i ⊆ Y i) → (∀ i, #(R i) = m) →
      density H R ≤ density H Y * (s / m : ℝ) ^ δ)
    (hZ : ∀ i, Z i ⊆ Y i) (hZr : ∀ i, #(Z i) = r) : (edgesOn H Z).Nonempty := by
  classical
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have hrs : r ≤ s := by rw [← hY 0, ← hZr 0]; exact card_le_card (hZ 0)
  have hs0 : 0 < s := hr0.trans_le hrs
  rcases hrs.eq_or_lt with rfl | hrs
  · -- the case `Z = Y`
    rw [funext fun i => eq_of_subset_of_card_le (hZ i) (by rw [hY, hZr])]
    rw [← card_pos, ← Nat.cast_pos (α := ℝ), card_edgesOn_eq fun i => by rw [hY]; exact hs0]
    exact mul_pos (prod_pos fun i _ => by rw [hY]; exact_mod_cast hs0) hpos
  have hs : (0 : ℝ) < s := by exact_mod_cast hs0
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hrs' : (r : ℝ) < s := by exact_mod_cast hrs
  set A := firstOutside Y Z with hA
  set T : Fin (l + 1) → ℝ := fun i => ∏ j, (#(A i j) : ℝ) with hT
  have hT0 : ∀ i, 0 ≤ T i := fun i => prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hAcard : ∀ i j, #(A i j) = if j < i then r else if j = i then s - r else s := by
    intro i j
    have h1 := card_firstOutside hZ i j
    rw [hY, hZr, ← Nat.cast_sub hrs.le] at h1
    exact_mod_cast h1
  have hsum : ∑ i, T i = (s : ℝ) ^ (l + 1) - r ^ (l + 1) := by
    have h1 := prod_eq_sub_sum (fun i => (#(Y i) : ℝ)) fun i => (#(Z i) : ℝ)
    simp only [← card_firstOutside hZ] at h1
    simp only [hY, hZr, prod_const, card_univ, Fintype.card_fin] at h1
    simp only [hT, hA]
    linarith
  have hTzero : T 0 = (s - r) * (s : ℝ) ^ l := by
    simp only [hT, hAcard]
    rw [Fin.prod_univ_succ]
    simp [Fin.succ_ne_zero, Nat.cast_sub hrs.le]
  -- the density on the sets of a class
  have hAY : ∀ i j, A i j ⊆ Y j := fun i j => by
    simp only [hA, firstOutside]
    split_ifs
    exacts [hZ j, sdiff_subset, Subset.rfl]
  have hbound : ∀ i (m : ℕ), 0 < m → (∀ j, m ≤ #(A i j)) →
      (#(edgesOn H (A i)) : ℝ) ≤ T i * (density H Y * (s / m : ℝ) ^ δ) := by
    intro i m hm hmA
    rw [card_edgesOn_eq fun j => hm.trans_le (hmA j)]
    refine mul_le_mul_of_nonneg_left ?_ (hT0 i)
    exact density_le_of_forall_subsets (r := fun _ => m) (fun _ => hm) hmA fun R hR hRm =>
      hmax m hm R (fun j => (hR j).trans (hAY i j)) hRm
  have hYcard : (#(edgesOn H Y) : ℝ) = (s : ℝ) ^ (l + 1) * density H Y := by
    rw [card_edgesOn_eq fun i => by rw [hY]; exact hs0]
    simp [hY]
  have hsub : ((s - r : ℕ) : ℝ) = s - r := Nat.cast_sub hrs.le
  have hfrac : (s / (s - r : ℕ) : ℝ) = 1 / (1 - r / s) := by
    rw [hsub]
    field_simp
  have hfrac' : (s / r : ℝ) = 1 / (r / s) := by rw [one_div_div]
  rw [← card_pos, ← Nat.cast_pos (α := ℝ), card_edgesOn_eq_sub_sum H hZ, sub_pos, hYcard]
  rcases (by omega : 2 * r ≤ s ∨ 2 * r = s + 1) with h2 | h2
  · -- at most half of the points
    calc ∑ i, (#(edgesOn H (A i)) : ℝ)
        = #(edgesOn H (A 0)) + ∑ i : Fin l, (#(edgesOn H (A i.succ)) : ℝ) := Fin.sum_univ_succ _
      _ ≤ T 0 * (density H Y * (s / (s - r : ℕ) : ℝ) ^ δ) +
          ∑ i : Fin l, T i.succ * (density H Y * (s / r : ℝ) ^ δ) := by
        refine add_le_add (hbound 0 (s - r) (by omega) fun j => ?_)
          (sum_le_sum fun i _ => hbound _ r hr0 fun j => ?_)
        · rw [hAcard]
          split_ifs <;> simp_all
        · rw [hAcard]
          split_ifs <;> omega
      _ = (s : ℝ) ^ (l + 1) * density H Y * ((1 - r / s) * (1 / (1 - r / s : ℝ)) ^ δ +
          (r / s - (r / s : ℝ) ^ (l + 1)) * (1 / (r / s : ℝ)) ^ δ) := by
        have h3 : ∑ i : Fin l, T i.succ = (s : ℝ) ^ (l + 1) - r ^ (l + 1) - T 0 := by
          rw [← hsum, Fin.sum_univ_succ]
          ring
        have h4 : ((s : ℝ) - r) * (s : ℝ) ^ l = (s : ℝ) ^ (l + 1) * (1 - r / s) := by
          field_simp
          ring
        have h5 : (r : ℝ) ^ (l + 1) = (s : ℝ) ^ (l + 1) * (r / s : ℝ) ^ (l + 1) := by
          rw [← mul_pow, mul_div_cancel₀ _ hs.ne']
        rw [← sum_mul, h3, hTzero, hfrac, hfrac', h4, h5]
        ring
      _ < (s : ℝ) ^ (l + 1) * density H Y * 1 := by
        refine mul_lt_mul_of_pos_left ?_ (by positivity)
        exact add_lt_one (by positivity) (by rwa [div_lt_one hs]) hδ0 hδ
      _ = _ := mul_one _
  · -- one more than half of the points
    calc ∑ i, (#(edgesOn H (A i)) : ℝ)
      _ ≤ ∑ i, T i * (density H Y * (s / (s - r : ℕ) : ℝ) ^ δ) := by
        refine sum_le_sum fun i _ => hbound i (s - r) (by omega) fun j => ?_
        rw [hAcard]
        split_ifs <;> omega
      _ = (s : ℝ) ^ (l + 1) * density H Y *
          ((1 - (r / s : ℝ) ^ (l + 1)) * (1 / (1 - r / s : ℝ)) ^ δ) := by
        have h5 : (r : ℝ) ^ (l + 1) = (s : ℝ) ^ (l + 1) * (r / s : ℝ) ^ (l + 1) := by
          rw [← mul_pow, mul_div_cancel₀ _ hs.ne']
        rw [← sum_mul, hsum, hfrac, h5]
        ring
      _ < (s : ℝ) ^ (l + 1) * density H Y * 1 := by
        refine mul_lt_mul_of_pos_left ?_ (by positivity)
        exact mul_lt_one hrs h2 hk hδ0 hδ2
      _ = _ := mul_one _

/-- **The weak regularity lemma for partite hypergraphs.** Let `H` be a hypergraph with `k` classes
such that every edge contains one vertex of each class, and let `X i` be sets of `n` vertices of the
classes on which the density of `H` is at least `β > 0`. Let `0 < ε ≤ 1/2`. Then there are subsets
`Y i ⊆ X i` of the same size `s ≥ β ^ (1 / ε ^ k) n` on which the density is at least `β`, such that
for all `Z i ⊆ Y i` with `|Z i| ≥ ε s` some edge of `H` has all vertices in the sets `Z i`. -/
theorem exists_regular_subsets (H : Finset (∀ i, V i)) {X : ∀ i, Finset (V i)} {n : ℕ}
    (hX : ∀ i, #(X i) = n) {β ε : ℝ} (hβ : 0 < β) (hd : β ≤ density H X) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) :
    ∃ (Y : ∀ i, Finset (V i)) (s : ℕ), (∀ i, Y i ⊆ X i) ∧ (∀ i, #(Y i) = s) ∧
      β ^ (1 / ε ^ k) * n ≤ s ∧ β ≤ density H Y ∧
        ∀ Z : ∀ i, Finset (V i), (∀ i, Z i ⊆ Y i) → (∀ i, ε * s ≤ #(Z i)) →
          (edgesOn H Z).Nonempty := by
  classical
  have hβ1 : β ≤ 1 := hd.trans density_le_one
  set δ : ℝ := ε ^ k with hδ
  have hδ0 : 0 < δ := pow_pos hε k
  have hfull : β ^ (1 / δ) * n ≤ n := mul_le_of_le_one_left (Nat.cast_nonneg n)
    (Real.rpow_le_one hβ.le hβ1 (by positivity))
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- no classes
    refine ⟨X, n, fun i => i.elim0, fun i => i.elim0, hfull, hd, fun Z _ _ => ?_⟩
    rw [Subsingleton.elim Z X, nonempty_iff_ne_empty]
    intro h
    rw [density, h, card_empty, Nat.cast_zero, zero_div] at hd
    linarith
  have i₀ : Fin k := ⟨0, hk⟩
  have hn : 0 < n := by
    by_contra h
    have h1 : density H X = 0 := by
      rw [density, prod_eq_zero (mem_univ i₀) (by rw [hX]; simp; omega), div_zero]
    linarith
  -- the maximum
  let S : Finset (∀ i, Finset (V i)) :=
    {Y ∈ Fintype.piFinset fun i => (X i).powerset | ∃ s, 0 < s ∧ ∀ i, #(Y i) = s}
  have hS : ∀ {Y}, Y ∈ S ↔ (∀ i, Y i ⊆ X i) ∧ ∃ s, 0 < s ∧ ∀ i, #(Y i) = s := by simp [S]
  obtain ⟨Y, hYS, hmax⟩ := S.exists_max_image (fun Y => density H Y * (#(Y i₀) : ℝ) ^ δ)
    ⟨X, hS.2 ⟨fun _ => Subset.rfl, n, hn, hX⟩⟩
  obtain ⟨hYX, s, hs, hY⟩ := hS.1 hYS
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : (s : ℝ) ≤ n := by
    rw [← hY i₀, ← hX i₀]
    exact_mod_cast card_le_card (hYX i₀)
  have hXY : density H X * (n : ℝ) ^ δ ≤ density H Y * (s : ℝ) ^ δ := by
    have := hmax X (hS.2 ⟨fun _ => Subset.rfl, n, hn, hX⟩)
    rwa [hX, hY] at this
  have hdY : β ≤ density H Y := hd.trans <| by
    refine le_of_mul_le_mul_right (hXY.trans ?_) (Real.rpow_pos_of_pos hn' δ)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs'.le hsn hδ0.le) density_nonneg
  refine ⟨Y, s, hYX, hY, ?_, hdY, fun Z hZ hZs => ?_⟩
  · have h1 : β * (n : ℝ) ^ δ ≤ (s : ℝ) ^ δ := by
      calc β * (n : ℝ) ^ δ ≤ density H X * (n : ℝ) ^ δ := by gcongr
        _ ≤ density H Y * (s : ℝ) ^ δ := hXY
        _ ≤ 1 * (s : ℝ) ^ δ := by
          gcongr
          exact density_le_one
        _ = _ := one_mul _
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / δ)
    rwa [Real.mul_rpow hβ.le (by positivity), ← Real.rpow_mul hn'.le, ← Real.rpow_mul hs'.le,
      mul_one_div_cancel hδ0.ne', Real.rpow_one, Real.rpow_one] at h2
  · -- subsets of size `⌈ε s⌉`
    set r := ⌈ε * s⌉₊ with hr
    have hr0 : 0 < r := Nat.ceil_pos.2 (by positivity)
    have hεr : ε ≤ r / s := by
      rw [le_div_iff₀ hs']
      exact Nat.le_ceil _
    have h2 : 2 * r ≤ s + 1 := by
      have h3 : (r : ℝ) < ε * s + 1 := Nat.ceil_lt_add_one (by positivity)
      have h4 : (2 * r : ℝ) < s + 2 := by nlinarith
      have h5 : 2 * r < s + 2 := by exact_mod_cast h4
      omega
    choose Z' hZ' hZr using fun i => exists_subset_card_eq (Nat.ceil_le.2 (hZs i))
    refine (edgesOn_nonempty_of_max hk.ne' hr0 h2 hδ0 (pow_le_pow_left₀ hε.le hεr k)
      (pow_le_pow_left₀ hε.le hε2 k) hY (hβ.trans_le hdY) (fun m hm R hR hRm => ?_)
      (fun i => (hZ' i).trans (hZ i)) hZr).mono (edgesOn_mono hZ')
    have h3 := hmax R (hS.2 ⟨fun i => (hR i).trans (hYX i), m, hm, hRm⟩)
    rw [hRm, hY] at h3
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [Real.div_rpow hs'.le hm'.le, mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hm' δ)]
    exact h3

end TopComb.PartiteHypergraph
