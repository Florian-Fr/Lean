module

public import Mathlib.Data.Nat.Choose.Vandermonde
public import TopComb.Convex.MomentHyperplanes
public import TopComb.Leray.FaceNumbers

/-!
# Extremal families for the upper bound theorem for convex sets

Let `U i` be `n` convex sets in a real vector space of dimension `d` such that no point belongs to
more than `r` of them, where `d ≤ r ≤ n`. The number of subfamilies of `m` sets with a common point
is largest for `n - r + d` hyperplanes in general position and `r - d` copies of the whole space.

* `TopComb.Leray.card_filter_card_inter_le_eq`: the number of `m`-element subsets of a finite set
  that have at most `d` elements in a given subset.
* `TopComb.Leray.sum_choose_mul_choose_eq`: the sum in
  `TopComb.Leray.ncard_faces_nerveFaces_le_of_convex` is such a number.
* `TopComb.Leray.ncard_inter_nonempty_le_of_convex`: **the upper bound theorem for families of
  convex sets**: at most `∑ j ≤ min d m, C(r - d, m - j) C(n - r + d, j)` of the subfamilies of `m`
  sets have a common point.
* `TopComb.Leray.ncard_inter_nonempty_add_choose_le_of_convex`: for `m = d + 1` the bound is
  `C(n, d + 1) - C(n - r + d, d + 1)`.
* `TopComb.Leray.IsExtremalFamily`: the families of `n - r + d` sets of which any `d`, but no `d +
  1` have a common point, together with `r - d` copies of the whole space.
  `TopComb.Leray.IsExtremalFamily.ncard_inter_nonempty_eq`: **these families attain the bounds for
  all `m`**.
* `TopComb.Leray.isExtremalFamily_momentHyperplane`: examples with hyperplanes.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 8.1.
* G. Kalai, *Intersection patterns of convex sets*, Israel J. Math. 48 (1984), 161–174.
* J. Eckhoff, *An upper-bound theorem for families of convex sets*, Geom. Dedicata 19 (1985),
  217–227.
-/

@[expose] public section

open Finset Module

namespace TopComb.Leray

variable {ι : Type*} [Fintype ι]

/-! ### Subsets with few elements in a given set -/

/-- The number of `m`-element subsets of a finite set that have at most `d` elements in the subset
`B`. -/
theorem card_filter_card_inter_le_eq [DecidableEq ι] (B : Finset ι) (d m : ℕ) :
    #{s : Finset ι | #s = m ∧ #(s ∩ B) ≤ d} =
      ∑ j ∈ range (min d m + 1), (Fintype.card ι - #B).choose (m - j) * (#B).choose j := by
  have h1 : ∀ s ∈ ({s : Finset ι | #s = m ∧ #(s ∩ B) ≤ d} : Finset (Finset ι)),
      #(s ∩ B) ∈ range (min d m + 1) := fun s hs => by
    have h2 := (mem_filter.1 hs).2
    have h3 := card_le_card (inter_subset_left : s ∩ B ⊆ s)
    rw [mem_range]
    omega
  rw [card_eq_sum_card_fiberwise h1]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [← card_compl, ← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_nbij' (fun s => (s \ B, s ∩ B)) (fun p => p.1 ∪ p.2) (fun s hs => ?_)
    (fun p hp => ?_) (fun s _ => sdiff_union_inter s B) fun p hp => ?_
  · simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs
    have h2 := card_sdiff_add_card_inter s B
    refine mem_coe.2 (mem_product.2 ⟨mem_powersetCard.2 ⟨fun x hx => ?_, ?_⟩,
      mem_powersetCard.2 ⟨inter_subset_right, hs.2⟩⟩)
    · exact mem_compl.2 (mem_sdiff.1 hx).2
    · change #(s \ B) = m - j
      omega
  all_goals
    obtain ⟨hp1, hp2⟩ := mem_product.1 (mem_coe.1 hp)
    rw [mem_powersetCard] at hp1 hp2
    have h1 : Disjoint p.1 B := disjoint_left.2 fun x hx => mem_compl.1 (hp1.1 hx)
    have h3 : (p.1 ∪ p.2) ∩ B = p.2 := by
      rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 h1, empty_union,
        inter_eq_left.2 hp2.1]
  · simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    rw [h3, card_union_of_disjoint (h1.mono_right hp2.1)]
    omega
  · refine Prod.ext ?_ h3
    change (p.1 ∪ p.2) \ B = p.1
    rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint h1, sdiff_eq_empty_iff_subset.2 hp2.1,
      union_empty]

/-- If `m ≤ d`, then the sum of the products of binomial coefficients is `C(n, m)`. -/
theorem sum_range_min_choose_mul_choose {a b d m : ℕ} (hm : m ≤ d) :
    ∑ j ∈ range (min d m + 1), a.choose (m - j) * b.choose j = (a + b).choose m := by
  rw [min_eq_right hm, Nat.add_comm a b, Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ
    fun i j => b.choose i * a.choose j]
  exact sum_congr rfl fun j _ => mul_comm _ _

/-- Two forms of the number of subsets with `d + 1 + e` elements of a set with `r + b` elements that
have at most `d` elements in a given subset with `b` elements. -/
theorem sum_choose_mul_choose_eq (d e r b : ℕ) :
    ∑ j ∈ range r, j.choose e * (r + b - 1 - j).choose d =
      ∑ j ∈ range (d + 1), r.choose (d + 1 + e - j) * b.choose j := by
  induction r generalizing b with
  | zero =>
    rw [range_zero, sum_empty, eq_comm]
    refine sum_eq_zero fun j hj => ?_
    rw [mem_range] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  | succ r ih =>
    have h1 : ∀ j ∈ range (d + 1), (r + 1).choose (d + 1 + e - j) * b.choose j =
        r.choose (d + e - j) * b.choose j + r.choose (d + 1 + e - j) * b.choose j := by
      intro j hj
      rw [mem_range] at hj
      rw [show d + 1 + e - j = d + e - j + 1 by omega, Nat.choose_succ_succ, add_mul]
    have h2 : ∑ j ∈ range (d + 1), r.choose (d + 1 + e - j) * (b + 1).choose j =
        ∑ j ∈ range d, r.choose (d + e - j) * b.choose j +
          ∑ j ∈ range (d + 1), r.choose (d + 1 + e - j) * b.choose j := by
      rw [sum_range_succ', sum_range_succ' (fun j => r.choose (d + 1 + e - j) * b.choose j),
        ← add_assoc, ← sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun j _ => ?_
        rw [show d + 1 + e - (j + 1) = d + e - j by omega, Nat.choose_succ_succ, mul_add]
      · simp
    rw [sum_range_succ, show ∑ j ∈ range r, j.choose e * (r + 1 + b - 1 - j).choose d =
        ∑ j ∈ range r, j.choose e * (r + (b + 1) - 1 - j).choose d from sum_congr rfl fun j _ => by
      rw [show r + 1 + b - 1 - j = r + (b + 1) - 1 - j by omega], ih, h2, sum_congr rfl h1,
      sum_add_distrib, sum_range_succ (fun j => r.choose (d + e - j) * b.choose j),
      show r + 1 + b - 1 - r = b by omega, Nat.add_sub_cancel_left]
    ring

/-! ### The upper bound theorem -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {U : ι → Set E} {r : ℕ}

/-- **The upper bound theorem for families of convex sets** (G. Kalai, J. Eckhoff). Let `U i` be `n`
convex sets in a real vector space of dimension `d` such that no point belongs to more than `r` of
them, where `d ≤ r ≤ n`. Then at most `∑ j ≤ min d m, C(r - d, m - j) C(n - r + d, j)` of the
subfamilies of `m` sets have a common point. For `m ≤ d` this is the number `C(n, m)` of all
subfamilies of `m` sets. -/
theorem ncard_inter_nonempty_le_of_convex (hU : ∀ i, Convex ℝ (U i)) (hd : finrank ℝ E ≤ r)
    (hrn : r ≤ Fintype.card ι) (hr : ∀ x, {i | x ∈ U i}.ncard ≤ r) (m : ℕ) :
    {s : Finset ι | #s = m ∧ (⋂ i ∈ s, U i).Nonempty}.ncard ≤
      ∑ j ∈ range (min (finrank ℝ E) m + 1), (r - finrank ℝ E).choose (m - j) *
        (Fintype.card ι - r + finrank ℝ E).choose j := by
  set d := finrank ℝ E with hdef
  rcases le_or_gt m d with hm | hm
  · rw [sum_range_min_choose_mul_choose hm,
      show r - d + (Fintype.card ι - r + d) = Fintype.card ι by omega, ← card_univ,
      ← card_powersetCard, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun s hs => mem_coe.2 (mem_powersetCard.2 ⟨subset_univ s, hs.1⟩))
      (Finset.finite_toSet _)
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hm)
    refine (ncard_faces_nerveFaces_le_of_convex hU (r := r - d)
      (fun x => (hr x).trans_eq (by omega)) e).trans_eq ?_
    rw [min_eq_left (by omega), ← hdef, ← sum_choose_mul_choose_eq]
    refine sum_congr rfl fun j _ => ?_
    rw [show r - d + (Fintype.card ι - r + d) = Fintype.card ι by omega]

/-- **The upper bound theorem for families of convex sets**, for subfamilies of `d + 1` sets: at
least `C(n - r + d, d + 1)` of them have no common point. -/
theorem ncard_inter_nonempty_add_choose_le_of_convex (hU : ∀ i, Convex ℝ (U i))
    (hd : finrank ℝ E ≤ r) (hrn : r ≤ Fintype.card ι) (hr : ∀ x, {i | x ∈ U i}.ncard ≤ r) :
    {s : Finset ι | #s = finrank ℝ E + 1 ∧ (⋂ i ∈ s, U i).Nonempty}.ncard +
        (Fintype.card ι - r + finrank ℝ E).choose (finrank ℝ E + 1) ≤
      (Fintype.card ι).choose (finrank ℝ E + 1) := by
  refine (Nat.add_le_add_right (ncard_inter_nonempty_le_of_convex hU hd hrn hr _) _).trans_eq ?_
  have h1 := sum_range_min_choose_mul_choose (a := r - finrank ℝ E)
    (b := Fintype.card ι - r + finrank ℝ E) (le_refl (finrank ℝ E + 1))
  rw [show r - finrank ℝ E + (Fintype.card ι - r + finrank ℝ E) = Fintype.card ι by omega,
    min_self, sum_range_succ, Nat.sub_self, Nat.choose_zero_right, one_mul] at h1
  rw [min_eq_left (by omega), h1]

/-! ### The extremal families -/

omit [Fintype ι] in
/-- A family of sets `U i` in which the sets with `i ∉ B` are copies of the whole space, while
finitely many of the sets with `i ∈ B` have a common point if and only if there are at most `d` of
them, as for hyperplanes in general position in a space of dimension `d`. -/
def IsExtremalFamily {X : Type*} (d : ℕ) (B : Finset ι) (U : ι → Set X) : Prop :=
  (∀ i ∉ B, U i = Set.univ) ∧ ∀ s ⊆ B, (⋂ i ∈ s, U i).Nonempty ↔ #s ≤ d

omit [Fintype ι] in
theorem IsExtremalFamily.inter_nonempty_iff [DecidableEq ι] {X : Type*} {d : ℕ} {B : Finset ι}
    {U : ι → Set X} (h : IsExtremalFamily d B U) (s : Finset ι) :
    (⋂ i ∈ s, U i).Nonempty ↔ #(s ∩ B) ≤ d := by
  rw [← h.2 _ inter_subset_right]
  refine iff_of_eq (congrArg Set.Nonempty ?_)
  ext x
  simp only [Set.mem_iInter, mem_inter, and_imp]
  refine ⟨fun hx i hi _ => hx i hi, fun hx i hi => ?_⟩
  by_cases hB : i ∈ B
  · exact hx i hi hB
  · rw [h.1 i hB]
    exact Set.mem_univ x

/-- In an extremal family with `|B| = n - r + d` no point belongs to more than `r` of the sets, and
some point belongs to `r` of them. -/
theorem IsExtremalFamily.isGreatest_ncard {X : Type*} {d : ℕ} {B : Finset ι} {U : ι → Set X}
    (h : IsExtremalFamily d B U) (hd : d ≤ r) (hrn : r ≤ Fintype.card ι)
    (hB : #B = Fintype.card ι - r + d) : IsGreatest (Set.range fun x => {i | x ∈ U i}.ncard) r := by
  classical
  have h0 : ∀ x, {i | x ∈ U i}.ncard = #{i | x ∈ U i} := fun x => by
    rw [← Set.ncard_coe_finset]
    simp
  have hle : ∀ x, {i | x ∈ U i}.ncard ≤ r := fun x => by
    have h1 := (h.inter_nonempty_iff ({i | x ∈ U i} : Finset ι)).1 ⟨x, by simp⟩
    have h2 : #(({i | x ∈ U i} : Finset ι) \ B) ≤ #Bᶜ :=
      card_le_card fun i hi => mem_compl.2 (mem_sdiff.1 hi).2
    rw [card_compl] at h2
    have h3 := card_sdiff_add_card_inter ({i | x ∈ U i} : Finset ι) B
    rw [h0]
    omega
  refine ⟨?_, ?_⟩
  · obtain ⟨T, hT, hTd⟩ := exists_subset_card_eq (show d ≤ #B by omega)
    obtain ⟨x, hx⟩ := (h.2 T hT).2 hTd.le
    refine ⟨x, le_antisymm (hle x) ?_⟩
    change r ≤ {i | x ∈ U i}.ncard
    have h1 : T ∪ Bᶜ ⊆ ({i | x ∈ U i} : Finset ι) := fun i hi => by
      refine mem_filter.2 ⟨mem_univ i, ?_⟩
      rcases mem_union.1 hi with h2 | h2
      · exact Set.mem_iInter₂.1 hx i h2
      · rw [h.1 i (mem_compl.1 h2)]
        exact Set.mem_univ x
    rw [h0]
    refine le_trans ?_ (card_le_card h1)
    rw [card_union_of_disjoint (disjoint_left.2 fun i hi hi' => mem_compl.1 hi' (hT hi)),
      card_compl]
    omega
  · rintro _ ⟨x, rfl⟩
    exact hle x

/-- **The extremal families attain the upper bound** for the subfamilies of `m` sets, for every
`m`. -/
theorem IsExtremalFamily.ncard_inter_nonempty_eq {X : Type*} {d : ℕ} {B : Finset ι}
    {U : ι → Set X} (h : IsExtremalFamily d B U) (hd : d ≤ r) (hrn : r ≤ Fintype.card ι)
    (hB : #B = Fintype.card ι - r + d) (m : ℕ) :
    {s : Finset ι | #s = m ∧ (⋂ i ∈ s, U i).Nonempty}.ncard =
      ∑ j ∈ range (min d m + 1), (r - d).choose (m - j) *
        (Fintype.card ι - r + d).choose j := by
  classical
  have h1 : {s : Finset ι | #s = m ∧ (⋂ i ∈ s, U i).Nonempty} =
      (({s | #s = m ∧ #(s ∩ B) ≤ d} : Finset (Finset ι)) : Set (Finset ι)) := by
    ext s
    simp [h.inter_nonempty_iff]
  rw [h1, Set.ncard_coe_finset, card_filter_card_inter_le_eq, hB]
  refine sum_congr rfl fun j _ => ?_
  rw [show Fintype.card ι - (Fintype.card ι - r + d) = r - d by omega]

/-- **The extremal families attain the upper bound** for the subfamilies of `d + 1` sets. -/
theorem IsExtremalFamily.ncard_inter_nonempty_add_choose_eq {X : Type*} {d : ℕ} {B : Finset ι}
    {U : ι → Set X} (h : IsExtremalFamily d B U) (hd : d ≤ r) (hrn : r ≤ Fintype.card ι)
    (hB : #B = Fintype.card ι - r + d) :
    {s : Finset ι | #s = d + 1 ∧ (⋂ i ∈ s, U i).Nonempty}.ncard +
        (Fintype.card ι - r + d).choose (d + 1) = (Fintype.card ι).choose (d + 1) := by
  have h1 := sum_range_min_choose_mul_choose (a := r - d) (b := Fintype.card ι - r + d)
    (le_refl (d + 1))
  rw [show r - d + (Fintype.card ι - r + d) = Fintype.card ι by omega,
    min_self, sum_range_succ, Nat.sub_self, Nat.choose_zero_right, one_mul] at h1
  rw [h.ncard_inter_nonempty_eq hd hrn hB, min_eq_left (by omega), h1]

omit [Fintype ι] in
/-- Hyperplanes in general position and copies of `ℝ^d` are an extremal family of convex sets. -/
theorem isExtremalFamily_momentHyperplane (d : ℕ) (B : Finset ι) {t : ι → ℝ}
    (ht : Function.Injective t) [DecidablePred (· ∈ B)] :
    IsExtremalFamily d B (fun i => if i ∈ B then momentHyperplane d (t i) else Set.univ) := by
  refine ⟨fun i hi => ite_eq_right hi, fun s hs => ?_⟩
  rw [← card_map ⟨t, ht⟩, ← momentHyperplane_inter_nonempty_iff]
  refine iff_of_eq (congrArg Set.Nonempty ?_)
  ext x
  simp only [Set.mem_iInter, mem_map, Function.Embedding.coeFn_mk, forall_exists_index, and_imp]
  constructor
  · rintro h _ i hi rfl
    have h1 := h i hi
    rwa [ite_eq_left (hs hi)] at h1
  · intro h i hi
    rw [ite_eq_left (hs hi)]
    exact h _ i hi rfl

end TopComb.Leray
