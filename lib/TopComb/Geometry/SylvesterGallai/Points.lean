module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import TopComb.Geometry.SylvesterGallai.Linear

/-!
# Fractional Sylvester–Gallai theorems

Let `V` be a finite set of points in an affine space over a field of characteristic zero. If for
every point `v` of `V` there are at least `δ |V|` other points `u` of `V` such that the line through
`v` and `u` contains a third point of `V`, then the dimension of `V` is bounded in terms of `δ`.
B. Barak, Z. Dvir, A. Wigderson and A. Yehudayoff prove the bound `13/δ²` (*Fractional
Sylvester–Gallai theorems*, Proc. Natl. Acad. Sci. USA 110 (2013), 19213–19219; the theorem numbers
below are those of *Rank bounds for design matrices with applications to combinatorial geometry and
locally correctable codes*, arXiv:1009.4375). This file deduces it from the linear bound `13/δ` of
Z. Dvir, S. Saraf and A. Wigderson
(`PaperLib.Configuration.dvir_saraf_wigderson_linear_sg_finrank_le`), and proves the following
variants.

* If `V` has many collinear triples and no pair of points lies in many of them, then a large subset
  of `V` has small dimension (Theorem 4.8).
* If the points have two colors and for every point `v` there are at least `δ m` other points `u` of
  the same color, `m` the number of all points of this color, such that the line through `v` and `u`
  contains a point of the other color, then the dimension is less than `39/δ²` (Theorem 6.2, a
  quantitative version of the Motzkin–Rabin theorem, with a bound of order `1/δ⁴`).
* If the points have `k` colors and no line through two of the points is monochromatic, then the
  dimension is less than `65 · 3^(k-1)` (Theorem 6.4 for `k = 3`, with an unspecified constant).

The dimension of a set of points is the dimension of its affine span, `finrank K (vectorSpan K V)`.

## Main definitions and results

* `TopComb.thirdPointPartners K V G v`: the points `u ≠ v` of `V` for which the line through `v` and
  `u` contains a point of `G` other than `u` and `v`.
* `TopComb.finrank_vectorSpan_add_one_le`: the bound `13/δ - 1`, with `|V| - 1` in place of `|V|`.
* `TopComb.finrank_vectorSpan_lt_of_le_card_partners`: the bound `13/δ²`.
* `TopComb.exists_subset_finrank_vectorSpan_le_of_collinear_triples`: the average case.
* `TopComb.finrank_vectorSpan_union_add_one_le`: points of two colors.
* `TopComb.finrank_vectorSpan_add_one_le_of_coloring`: points of several colors.
* `TopComb.finrank_vectorSpan_le_of_three_colors`: points of three colors.
-/

@[expose] public section

open Finset Module Submodule

namespace TopComb

open SylvesterGallai

universe u v w

section Affine

variable {K : Type u} [Field K] {E : Type v} [AddCommGroup E] [Module K E] {P : Type w}
  [AddTorsor E P]

open scoped Classical in
variable (K) in
/-- The points `u ≠ v` of `V` for which the line through `v` and `u` contains a point of `G` other
than `u` and `v`. -/
noncomputable def thirdPointPartners (V G : Finset P) (v : P) : Finset P :=
  {u ∈ V | u ≠ v ∧ ∃ w ∈ G, w ≠ v ∧ w ≠ u ∧ w ∈ line[K, v, u]}

theorem mem_thirdPointPartners {V G : Finset P} {u v : P} :
    u ∈ thirdPointPartners K V G v ↔
      u ∈ V ∧ u ≠ v ∧ ∃ w ∈ G, w ≠ v ∧ w ≠ u ∧ w ∈ line[K, v, u] := by
  classical
  simp [thirdPointPartners]

private theorem card_thirdPointPartners_le [DecidableEq (K × E)] (o : P) (A B : Finset P) (v : P) :
    #(thirdPointPartners K A B v) ≤
      #(linPartners K (A.image (lift K o : P → K × E)) (B.image (lift K o)) (lift K o v)) := by
  refine card_le_card_of_injOn (lift K o) (fun u hu ↦ ?_) (lift_injective o).injOn
  obtain ⟨huA, huv, w, hw, h1, h2, h3⟩ := mem_thirdPointPartners.1 hu
  exact mem_linPartners.2 ⟨mem_image_of_mem _ huA, (lift_injective o).ne huv, _,
    mem_image_of_mem _ hw, isThird_lift h1 h2 h3⟩

variable [CharZero K]

/-- **Fractional Sylvester–Gallai theorem**, with a linear bound. Let `V` be a finite set of points
in an affine space over a field of characteristic zero, and let `0 < δ ≤ 1`. If for every `v ∈ V`
there are at least `δ (|V| - 1)` points `u ∈ V`, `u ≠ v`, such that the line through `v` and `u`
contains a third point of `V`, then the dimension of `V` is at most `13/δ - 1`. This is the affine
form of a theorem of Z. Dvir, S. Saraf and A. Wigderson, *Improved rank bounds for design matrices
and a new proof of Kelly's theorem*, Forum Math. Sigma 2 (2014), e4, Theorem 1.9. -/
theorem finrank_vectorSpan_add_one_le {V : Finset P} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (h : ∀ v ∈ V, δ * (#V - 1) ≤ #(thirdPointPartners K V V v)) :
    (finrank K (vectorSpan K (V : Set P)) : ℝ) + 1 ≤ 13 / δ := by
  classical
  rcases V.eq_empty_or_nonempty with rfl | ⟨o, ho⟩
  · have : 13 ≤ 13 / δ := (le_div_iff₀ hδ0).2 (by linarith)
    rw [coe_empty, vectorSpan_empty, finrank_bot, Nat.cast_zero]
    linarith
  · have h1 := finrank_span_le_div (pairwiseIndep_image_lift (K := K) o V) hδ0 hδ1 fun x hx ↦ by
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      rw [card_image_of_injective _ (lift_injective o)]
      exact (h v hv).trans (Nat.cast_le.2 (card_thirdPointPartners_le o V V v))
    refine le_trans ?_ h1
    exact_mod_cast finrank_vectorSpan_add_one_le_finrank_span ho

omit [CharZero K] in
private theorem finrank_vectorSpan_add_one_le_card {V : Finset P} (hV : V.Nonempty) :
    finrank K (vectorSpan K (V : Set P)) + 1 ≤ #V := by
  classical
  obtain ⟨o, ho⟩ := hV
  refine (finrank_vectorSpan_add_one_le_finrank_span ho).trans ((finrank_span_finset_le _).trans ?_)
  exact card_image_le

/-- **Fractional Sylvester–Gallai theorem** (B. Barak, Z. Dvir, A. Wigderson and A. Yehudayoff,
arXiv:1009.4375, Theorem 4.3). Let `V` be a finite set of points in an affine space over a field of
characteristic zero, and let `0 < δ ≤ 1`. If for every `v ∈ V` the lines through `v` that contain at
least three points of `V` cover at least `δ |V|` points of `V`, including `v`, then the dimension of
`V` is less than `13/δ²`. -/
theorem finrank_vectorSpan_lt_of_le_card_partners {V : Finset P} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (h : ∀ v ∈ V, δ * #V ≤ #(thirdPointPartners K V V v) + 1) :
    (finrank K (vectorSpan K (V : Set P)) : ℝ) < 13 / δ ^ 2 := by
  rcases V.eq_empty_or_nonempty with rfl | hV
  · rw [coe_empty, vectorSpan_empty, finrank_bot, Nat.cast_zero]
    positivity
  have hcard : (finrank K (vectorSpan K (V : Set P)) : ℝ) + 1 ≤ #V := by
    exact_mod_cast finrank_vectorSpan_add_one_le_card (K := K) hV
  have hV1 : (1 : ℝ) ≤ #V := by exact_mod_cast hV.card_pos
  rw [lt_div_iff₀ (by positivity)]
  by_cases h0 : ∃ v ∈ V, #(thirdPointPartners K V V v) = 0
  · obtain ⟨v, hv, h1⟩ := h0
    have h2 := h v hv
    rw [h1, Nat.cast_zero, zero_add] at h2
    nlinarith
  push Not at h0
  have h1 (v) (hv : v ∈ V) : (1 : ℝ) ≤ #(thirdPointPartners K V V v) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (h0 v hv)
  rcases le_total δ (1 / 2) with hδ | hδ
  · have h2 := finrank_vectorSpan_add_one_le (K := K) (V := V) (half_pos hδ0) (by linarith)
      fun v hv ↦ by nlinarith [h v hv, h1 v hv]
    rw [le_div_iff₀ (half_pos hδ0)] at h2
    nlinarith
  · rcases le_total (finrank K (vectorSpan K (V : Set P)) : ℝ) 12 with h3 | h3
    · nlinarith
    have h4 : (13 : ℝ) ≤ #V := by linarith
    have h5 : 0 < (13 * δ - 1) / 12 := by linarith
    have h2 := finrank_vectorSpan_add_one_le (K := K) (V := V) h5 (by linarith)
      fun v hv ↦ by nlinarith [h v hv]
    rw [le_div_iff₀ h5] at h2
    have h6 : (finrank K (vectorSpan K (V : Set P)) : ℝ) * (13 * δ - 1) ≤ 157 - 13 * δ := by
      linarith
    have h7 : 0 < 13 * (13 * δ - 1) - δ ^ 2 * (157 - 13 * δ) := by
      have : 13 * (13 * δ - 1) - δ ^ 2 * (157 - 13 * δ) =
        (1 - δ) * (144 * δ - 13 * δ ^ 2 - 25) + 12 := by ring
      rw [this]
      have : 0 ≤ (1 - δ) * (144 * δ - 13 * δ ^ 2 - 25) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith
    have h8 := mul_le_mul_of_nonneg_left h6 (sq_nonneg δ)
    refine lt_of_mul_lt_mul_right (a := 13 * δ - 1) ?_ (by linarith)
    linarith

/-- **Points of two colors**, a quantitative version of the Motzkin–Rabin theorem (B. Barak,
Z. Dvir, A. Wigderson and A. Yehudayoff, arXiv:1009.4375, Theorem 6.2). Let `A` and `B` be disjoint
finite sets of points in an affine space over a field of characteristic zero, and let `0 < δ ≤ 1`.
Suppose that for every point `v` of one of the sets there are at least `δ (m - 1)` other points `u`
of the same set, `m` the number of its points, such that the line through `v` and `u` contains a
point of the other set. Then the dimension of `A ∪ B` is at most `39/δ² - 1`. -/
theorem finrank_vectorSpan_union_add_one_le [DecidableEq P] {A B : Finset P} (hd : Disjoint A B)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ v ∈ A, δ * (#A - 1) ≤ #(thirdPointPartners K A B v))
    (hB : ∀ v ∈ B, δ * (#B - 1) ≤ #(thirdPointPartners K B A v)) :
    (finrank K (vectorSpan K ((A ∪ B : Finset P) : Set P)) : ℝ) + 1 ≤ 39 / δ ^ 2 := by
  classical
  wlog hcard : #A ≤ #B generalizing A B
  · rw [union_comm]
    exact this hd.symm hB hA (le_of_not_ge hcard)
  rcases (A ∪ B).eq_empty_or_nonempty with h0 | ⟨o, ho⟩
  · rw [h0, coe_empty, vectorSpan_empty, finrank_bot, Nat.cast_zero, le_div_iff₀ (by positivity)]
    nlinarith
  have hinj : Function.Injective (lift K o : P → K × E) := lift_injective o
  have h1 := finrank_span_union_le_of_two (K := K) (A := A.image (lift K o : P → K × E))
    (B := B.image (lift K o)) (by
      rw [← image_union]
      exact pairwiseIndep_image_lift o _) ((disjoint_image hinj).2 hd) (by
      rwa [card_image_of_injective _ hinj, card_image_of_injective _ hinj]) hδ0 hδ1
    (fun x hx ↦ by
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      rw [card_image_of_injective _ hinj]
      exact (hA v hv).trans (Nat.cast_le.2 (card_thirdPointPartners_le o A B v)))
    fun x hx ↦ by
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      rw [card_image_of_injective _ hinj]
      exact (hB v hv).trans (Nat.cast_le.2 (card_thirdPointPartners_le o B A v))
  refine le_trans ?_ h1
  rw [← image_union]
  exact_mod_cast finrank_vectorSpan_add_one_le_finrank_span ho

/-- **Points of several colors.** Let the points of a finite set `V` in an affine space over a field
of characteristic zero have `k ≥ 1` colors. If the line through any two points of the same color
contains a third point of `V`, then the dimension of `V` is at most `65 · 3^(k-1) - 1`. -/
theorem finrank_vectorSpan_add_one_le_of_coloring {ι : Type*} [Fintype ι] [Nonempty ι]
    {V : Finset P} (color : P → ι) (h : ∀ v ∈ V, ∀ u ∈ V, v ≠ u → color v = color u →
      ∃ w ∈ V, w ≠ v ∧ w ≠ u ∧ w ∈ line[K, v, u]) :
    finrank K (vectorSpan K (V : Set P)) + 1 ≤ 65 * 3 ^ (Fintype.card ι - 1) := by
  classical
  rcases V.eq_empty_or_nonempty with rfl | ⟨o, ho⟩
  · rw [coe_empty, vectorSpan_empty, finrank_bot]
    have : 0 < 3 ^ (Fintype.card ι - 1) := by positivity
    omega
  let A (i : ι) : Finset (K × E) := {v ∈ V | color v = i}.image (lift K o)
  have hA : (univ : Finset ι).biUnion A = V.image (lift K o) := by
    ext x
    simp [A, and_assoc]
  have h1 := finrank_span_biUnion_le (K := K) univ A (hA ▸ pairwiseIndep_image_lift o V) fun i _ x
    hx y hy hxy ↦ by
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hy
      rw [mem_filter] at hv hu
      obtain ⟨w, hw, h1, h2, h3⟩ := h v hv.1 u hu.1 (fun h ↦ hxy (h ▸ rfl)) (hv.2.trans hu.2.symm)
      exact ⟨_, hA ▸ mem_image_of_mem _ hw, isThird_lift h1 h2 h3⟩
  rw [hA, card_univ] at h1
  have h2 := finrank_vectorSpan_add_one_le_finrank_span (K := K) ho
  have h3 : 3 ^ Fintype.card ι = 3 ^ (Fintype.card ι - 1) * 3 := by
    rw [← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
  omega

/-- **Points of three colors** (B. Barak, Z. Dvir, A. Wigderson and A. Yehudayoff, arXiv:1009.4375,
Theorem 6.4). If the points of a finite set `V` in an affine space over a field of characteristic
zero have three colors and every line through two of them contains points of different colors, then
the dimension of `V` is bounded by a constant. -/
theorem finrank_vectorSpan_le_of_three_colors {V : Finset P} (color : P → Fin 3)
    (h : ∀ v ∈ V, ∀ u ∈ V, v ≠ u → ∃ w₁ ∈ V, ∃ w₂ ∈ V, w₁ ∈ line[K, v, u] ∧ w₂ ∈ line[K, v, u] ∧
      color w₁ ≠ color w₂) :
    finrank K (vectorSpan K (V : Set P)) ≤ 584 := by
  have h1 := finrank_vectorSpan_add_one_le_of_coloring (K := K) color fun v hv u hu hvu hc ↦ by
    obtain ⟨w₁, hw₁, w₂, hw₂, h1, h2, h3⟩ := h v hv u hu hvu
    by_cases h4 : color w₁ = color v
    · exact ⟨w₂, hw₂, fun h ↦ h3 (h ▸ h4), fun h ↦ h3 (by rw [h4, h, hc]), h2⟩
    · exact ⟨w₁, hw₁, fun h ↦ h4 (h ▸ rfl), fun h ↦ h4 (by rw [h, hc]), h1⟩
  rw [Fintype.card_fin] at h1
  omega

/-- Let `T` be a finite set of subsets of `V`. There is a subset `M` of `V` such that every `v ∈ M`
lies in at least `d` members of `T` that are contained in `M`, while at most `d |V \ M|` members of
`T` are not contained in `M`. -/
private theorem exists_subset_forall_le_degree {P : Type w} [DecidableEq P] {V : Finset P}
    {T : Finset (Finset P)} {d : ℝ} (hT : ∀ t ∈ T, t ⊆ V) :
    ∃ M ⊆ V, (#T : ℝ) - d * #V ≤ #{t ∈ T | t ⊆ M} - d * #M ∧
      ∀ v ∈ M, d ≤ #{t ∈ T | t ⊆ M ∧ v ∈ t} := by
  have hne : {M ∈ V.powerset | (#T : ℝ) - d * #V ≤ #{t ∈ T | t ⊆ M} - d * #M}.Nonempty :=
    ⟨V, mem_filter.2 ⟨mem_powerset_self V, by rw [filter_true_of_mem hT]⟩⟩
  obtain ⟨M, hM, hmin⟩ := exists_min_image _ card hne
  rw [mem_filter, mem_powerset] at hM
  refine ⟨M, hM.1, hM.2, fun v hv ↦ ?_⟩
  by_contra! h
  refine (card_erase_lt_of_mem hv).not_ge (hmin (M.erase v) (mem_filter.2
    ⟨mem_powerset.2 ((erase_subset v M).trans hM.1), hM.2.trans ?_⟩))
  have h1 : {t ∈ T | t ⊆ M} ⊆ {t ∈ T | t ⊆ M.erase v} ∪ {t ∈ T | t ⊆ M ∧ v ∈ t} := fun t ht ↦ by
    rw [mem_filter] at ht
    by_cases hvt : v ∈ t
    · exact mem_union_right _ (mem_filter.2 ⟨ht.1, ht.2, hvt⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨ht.1, subset_erase.2 ⟨ht.2, hvt⟩⟩)
  have h2 : (#{t ∈ T | t ⊆ M} : ℝ) ≤ #{t ∈ T | t ⊆ M.erase v} + #{t ∈ T | t ⊆ M ∧ v ∈ t} := by
    exact_mod_cast (card_le_card h1).trans (card_union_le _ _)
  have h3 : (#(M.erase v) : ℝ) + 1 = #M := by exact_mod_cast card_erase_add_one hv
  rw [← h3]
  linarith

/-- **Average case** (B. Barak, Z. Dvir, A. Wigderson and A. Yehudayoff, arXiv:1009.4375, Theorem
4.8). Let `V` be a finite set of points in an affine space over a field of characteristic zero, and
let `T` be a set of collinear triples in `V` such that `|T| ≥ α |V|²` and any two points lie in at
most `c` of the triples. Then there is a subset `V'` of `V` with at least `α |V| / c` points and
with dimension at most `13 c / α`. -/
theorem exists_subset_finrank_vectorSpan_le_of_collinear_triples [DecidableEq P] {V : Finset P}
    {T : Finset (Finset P)} (hT : ∀ t ∈ T, t ⊆ V ∧ #t = 3 ∧ Collinear K (t : Set P)) {α : ℝ}
    (hα : 0 < α) (hTcard : α * #V ^ 2 ≤ #T) {c : ℕ}
    (hc : ∀ v ∈ V, ∀ u ∈ V, v ≠ u → #{t ∈ T | v ∈ t ∧ u ∈ t} ≤ c) :
    ∃ V' ⊆ V, α * #V / c ≤ #V' ∧ (finrank K (vectorSpan K (V' : Set P)) : ℝ) ≤ 13 * c / α := by
  classical
  rcases V.eq_empty_or_nonempty with rfl | hV
  · refine ⟨∅, subset_rfl, by simp, ?_⟩
    rw [coe_empty, vectorSpan_empty, finrank_bot, Nat.cast_zero]
    positivity
  have hV0 : (0 : ℝ) < #V := by exact_mod_cast hV.card_pos
  obtain ⟨M, hMV, hM, hdeg⟩ := exists_subset_forall_le_degree (d := α * #V / 2)
    fun t ht ↦ (hT t ht).1
  have hMcard : (#M : ℝ) ≤ #V := by exact_mod_cast card_le_card hMV
  -- double counting of the triples that contain a given point
  have hcount (v) (hv : v ∈ M) :
      2 * #{t ∈ T | t ⊆ M ∧ v ∈ t} ≤ c * #(thirdPointPartners K M M v) := by
    have h1 : ∑ t ∈ T with t ⊆ M ∧ v ∈ t, #{u ∈ thirdPointPartners K M M v | u ∈ t} =
        2 * #{t ∈ T | t ⊆ M ∧ v ∈ t} := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun t ht ↦ ?_
      obtain ⟨htT, htM, hvt⟩ := mem_filter.1 ht
      obtain ⟨-, ht3, htc⟩ := hT t htT
      have h2 : {u ∈ thirdPointPartners K M M v | u ∈ t} = t.erase v := by
        ext u
        rw [mem_filter, mem_thirdPointPartners, mem_erase]
        refine ⟨fun h ↦ ⟨h.1.2.1, h.2⟩, fun ⟨huv, hut⟩ ↦ ⟨⟨htM hut, huv, ?_⟩, hut⟩⟩
        have h3 : 0 < #((t.erase v).erase u) := by
          rw [card_erase_of_mem (mem_erase.2 ⟨huv, hut⟩), card_erase_of_mem hvt, ht3]
          norm_num
        obtain ⟨w, hw⟩ := card_pos.1 h3
        obtain ⟨hwu, hw⟩ := mem_erase.1 hw
        obtain ⟨hwv, hwt⟩ := mem_erase.1 hw
        exact ⟨w, htM hwt, hwv, hwu, htc.mem_affineSpan_of_mem_of_ne hvt hut hwt huv.symm⟩
      rw [h2, card_erase_of_mem hvt, ht3]
    rw [← h1]
    refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun t u ↦ u ∈ t)).trans_le ?_
    rw [mul_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun u hu ↦ ?_
    obtain ⟨huM, huv, -⟩ := mem_thirdPointPartners.1 hu
    refine le_trans (card_le_card fun t ht ↦ ?_) (hc v (hMV hv) u (hMV huM) huv.symm)
    obtain ⟨ht, hut⟩ := (mem_bipartiteBelow _).1 ht
    obtain ⟨htT, -, hvt⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨htT, hvt, hut⟩
  have hpart (v) (hv : v ∈ M) : α * #V ≤ c * #(thirdPointPartners K M M v) := by
    have h1 : (2 * #{t ∈ T | t ⊆ M ∧ v ∈ t} : ℝ) ≤ c * #(thirdPointPartners K M M v) := by
      exact_mod_cast hcount v hv
    linarith [hdeg v hv]
  have hle (v) (hv : v ∈ M) : #(thirdPointPartners K M M v) + 1 ≤ #M := by
    refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun u hu ↦ (mem_thirdPointPartners.1 hu).1,
      fun h ↦ ?_⟩)
    rw [← h] at hv
    exact (mem_thirdPointPartners.1 hv).2.1 rfl
  have hMne : M.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h] at hM
    have h1 : #{t ∈ T | t ⊆ ∅} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro t ht h
      have h2 := (hT t ht).2.1
      rw [subset_empty.1 h, card_empty] at h2
      omega
    rw [h1, card_empty] at hM
    push_cast at hM
    nlinarith [mul_pos hα (pow_pos hV0 2)]
  obtain ⟨v, hv⟩ := hMne
  have hle' (v) (hv : v ∈ M) : (#(thirdPointPartners K M M v) : ℝ) + 1 ≤ #M := by
    exact_mod_cast hle v hv
  have hc0 : (0 : ℝ) < c := by
    refine lt_of_le_of_ne (Nat.cast_nonneg c) fun h ↦ ?_
    have := hpart v hv
    rw [← h, zero_mul] at this
    nlinarith
  refine ⟨M, hMV, ?_, ?_⟩
  · rw [div_le_iff₀ hc0]
    nlinarith [hpart v hv, hle' v hv]
  · have h1 := finrank_vectorSpan_add_one_le (K := K) (V := M) (div_pos hα hc0) (by
      rw [div_le_one hc0]
      nlinarith [hpart v hv, hle' v hv]) fun u hu ↦ by
        rw [div_mul_eq_mul_div, div_le_iff₀ hc0]
        nlinarith [hpart u hu]
    rw [div_div_eq_mul_div] at h1
    linarith

end Affine

end TopComb
