module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import TopComb.Geometry.SylvesterGallai.Linear

/-!
# Fractional Sylvester–Gallai theorems for flats

Let `V` be a finite set of points in an affine space over a field of characteristic zero. This file
proves two theorems of B. Barak, Z. Dvir, A. Wigderson and A. Yehudayoff in which the lines through
two points of the fractional Sylvester–Gallai theorem are replaced by flats that are spanned by
`k + 1` points (*Fractional Sylvester–Gallai theorems*, Proc. Natl. Acad. Sci. USA 110 (2013),
19213–19219; *Rank bounds for design matrices with applications to combinatorial geometry and
locally correctable codes*, arXiv:1009.4375, Theorems 5.3 and 5.4). They generalize a theorem of
S. Hansen.

Write `⟨v₁, …, v_k⟩` for the affine span of the points `v₁, …, v_k`.

* Suppose that for all affinely independent `v₁, …, v_k ∈ V` there are at least `δ |V|` points
  `u ∈ V` such that `u ∈ ⟨v₁, …, v_k⟩`, or `⟨v₁, …, v_k, u⟩` contains a point `w ≠ u` of `V` outside
  `⟨v₁, …, v_k⟩`. Then the dimension of `V` is less than `27 k / δ`.
* Suppose that for all affinely independent `v₁, …, v_k ∈ V` there are at least `δ |V|` points
  `u ∈ V` such that `u ∈ ⟨v₁, …, v_k⟩`, or `⟨v₁, …, v_k, u⟩` contains a point of `V` different from
  `v₁, …, v_k, u`. Then the dimension of `V` is less than `28^k / δ`.

The bounds in arXiv:1009.4375 are `O((k/δ)²)` and `2^(C^k)/δ²`. The bounds of this file use the same
reductions, together with the linear bound of Z. Dvir, S. Saraf and A. Wigderson for lines.

## Main results

* `TopComb.finrank_vectorSpan_add_one_le_of_flats`: the first theorem.
* `TopComb.finrank_vectorSpan_add_one_le_of_elementary_flats`: the second theorem.
-/

@[expose] public section

open Finset Module Submodule

namespace TopComb

open SylvesterGallai

universe u v w

/-! ### Vectors -/

section Linear

variable {K : Type u} [Field K]

section

variable {E : Type v} [AddCommGroup E] [Module K E]

private theorem mem_span_iff_mkQ_mem {W S : Submodule K E} (h : W ≤ S) {x : E} :
    W.mkQ x ∈ S.map W.mkQ ↔ x ∈ S := by
  rw [← Submodule.mem_comap, comap_map_mkQ, sup_eq_right.2 h]

private theorem span_range_eq_of_smul {ι : Type*} {x y : ι → E} (a : ι → K) (ha : ∀ i, a i ≠ 0)
    (h : ∀ i, x i = a i • y i) : span K (Set.range x) = span K (Set.range y) := by
  refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    rw [h i]
    exact smul_mem _ _ (subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    rw [← inv_smul_smul₀ (ha i) (y i), ← h i]
    exact smul_mem _ _ (subset_span ⟨i, rfl⟩)

open scoped Classical in
variable (K) in
/-- The vectors `u ∈ F` that lie in the span of the vectors `v i`, or for which the span of `u` and
the `v i` contains a vector `w ≠ u` of `F` outside of the span of the `v i`. -/
private noncomputable def flatPartners (F : Finset E) {k : ℕ} (v : Fin k → E) : Finset E :=
  {u ∈ F | u ∈ span K (Set.range v) ∨
    ∃ w ∈ F, w ≠ u ∧ w ∉ span K (Set.range v) ∧ w ∈ span K (insert u (Set.range v))}

private theorem mem_flatPartners {F : Finset E} {k : ℕ} {v : Fin k → E} {u : E} :
    u ∈ flatPartners K F v ↔ u ∈ F ∧ (u ∈ span K (Set.range v) ∨
      ∃ w ∈ F, w ≠ u ∧ w ∉ span K (Set.range v) ∧ w ∈ span K (insert u (Set.range v))) := by
  classical
  simp [flatPartners]

end

/-- If the span of `F` does not have dimension at most `26/ε`, then `|F| > 2/ε`, and some vector of
`F` has fewer than `ε (|F| - 1) / 2` partners. -/
private theorem le_or_exists_card_linPartners_lt [CharZero K] {E : Type v} [AddCommGroup E]
    [Module K E] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {F : Finset E} (hF : PairwiseIndep K F) :
    (finrank K (span K (F : Set E)) : ℝ) ≤ 26 / ε ∨
      2 < ε * #F ∧ ∃ x ∈ F, #(linPartners K F F x) < ε / 2 * (#F - 1) := by
  by_cases hsmall : ε * #F ≤ 2
  · have h1 : (finrank K (span K (F : Set E)) : ℝ) ≤ #F := by
      exact_mod_cast finrank_span_finset_le F
    exact .inl (h1.trans ((le_div_iff₀ hε0).2 (by linarith)))
  push Not at hsmall
  by_cases hSG : ∀ x ∈ F, ε / 2 * (#F - 1) ≤ #(linPartners K F F x)
  · have h1 := finrank_span_le_div hF (half_pos hε0) (by linarith) hSG
    have h2 : 13 / (ε / 2) = 26 / ε := by field_simp; norm_num
    exact .inl (h1.trans_eq h2)
  · push Not at hSG
    exact .inr ⟨hsmall, hSG⟩

private theorem finrank_span_add_le_of_flats [CharZero K] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (k : ℕ) : ∀ {E : Type v} [AddCommGroup E] [Module K E] (F : Finset E), PairwiseIndep K F →
      (∀ v : Fin (k + 1) → E, (∀ i, v i ∈ F) → LinearIndependent K v →
        (k + 1) * ε * #F ≤ #(flatPartners K F v)) →
      (finrank K (span K (F : Set E)) : ℝ) ≤ 26 / ε + k := by
  classical
  induction k with
  | zero =>
    intro E _ _ F hF h
    rw [Nat.cast_zero, add_zero]
    refine (le_or_exists_card_linPartners_lt hε0 hε1 hF).resolve_right ?_
    rintro ⟨hsmall, x, hx, hxF⟩
    have h1 := h (fun _ ↦ x) (fun _ ↦ hx) (by
      have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      exact (linearIndependent_subsingleton_index_iff _).2 fun _ ↦ hF.1 x hx)
    have h2 : flatPartners K F (fun _ : Fin (0 + 1) ↦ x) ⊆ insert x (linPartners K F F x) := by
      intro u hu
      obtain ⟨huF, hu⟩ := mem_flatPartners.1 hu
      rw [mem_insert, or_iff_not_imp_left]
      intro hux
      rw [Set.range_const] at hu
      rcases hu with hu | ⟨w, hw, hwu, hwx, hw'⟩
      · obtain ⟨c, hc⟩ := mem_span_singleton.1 hu
        exact absurd hc.symm (hF.2 u huF x hx hux c)
      · refine mem_linPartners.2 ⟨huF, hux, w, hw, fun h ↦ hwx (h ▸ mem_span_singleton_self w),
          hwu, ?_⟩
        rwa [Set.pair_comm]
    have h3 : (#(flatPartners K F (fun _ : Fin (0 + 1) ↦ x)) : ℝ) ≤ #(linPartners K F F x) + 1 := by
      exact_mod_cast (card_le_card h2).trans (card_insert_le _ _)
    push_cast at h1
    linarith
  | succ k ih =>
    intro E _ _ F hF h
    rcases le_or_exists_card_linPartners_lt hε0 hε1 hF with h1 | ⟨hsmall, x₀, hx₀, hx₀F⟩
    · have : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _
      linarith
    -- the image in the quotient by the line through `x₀`
    obtain ⟨W, hW⟩ : ∃ W, W = K ∙ x₀ := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ := exists_representatives K (E ⧸ W)
    have hne {x : E} (hx : x ∈ F) (hxx : x ≠ x₀) : W.mkQ x ≠ 0 := fun h ↦ by
      rw [mkQ_apply, Submodule.Quotient.mk_eq_zero, hW, mem_span_singleton] at h
      obtain ⟨a, ha⟩ := h
      exact hF.2 x hx x₀ hx₀ hxx a ha.symm
    obtain ⟨F', hF'⟩ : ∃ F', F' = (F.erase x₀).image fun x ↦ r (W.mkQ x) := ⟨_, rfl⟩
    have hmem {x : E} (hx : x ∈ F) (hxx : x ≠ x₀) : r (W.mkQ x) ∈ F' :=
      hF' ▸ mem_image.2 ⟨x, mem_erase.2 ⟨hxx, hx⟩, rfl⟩
    have hF'mem {b : E ⧸ W} (hb : b ∈ F') : ∃ x ∈ F, x ≠ x₀ ∧ r (W.mkQ x) = b := by
      rw [hF'] at hb
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
      exact ⟨x, (mem_erase.1 hx).2, (mem_erase.1 hx).1, rfl⟩
    have hcard : #F' ≤ #F := hF' ▸ card_image_le.trans (card_le_card (erase_subset _ _))
    -- the image determines `x`, unless `x` is a partner of `x₀`
    have hinj {x y : E} (hx : x ∈ F) (hxx : x ≠ x₀) (hy : y ∈ F) (hyx : y ≠ x₀) (hxy : x ≠ y)
        (h : r (W.mkQ x) = r (W.mkQ y)) : y ∈ linPartners K F F x₀ := by
      obtain ⟨a, ha0, ha⟩ := (hr _ (hne hx hxx)).1
      obtain ⟨b, hb0, hb⟩ := (hr _ (hne hy hyx)).1
      refine mem_linPartners.2 ⟨hy, hyx, x, hx, hxx, hxy, ?_⟩
      have h1 : W.mkQ (a • x - b • y) = 0 := by
        rw [map_sub, map_smul, map_smul, ← ha, ← hb, h, sub_self]
      rw [mkQ_apply, Submodule.Quotient.mk_eq_zero, hW, mem_span_singleton] at h1
      obtain ⟨c, hc⟩ := h1
      refine mem_span_pair.2 ⟨a⁻¹ * c, a⁻¹ * b, ?_⟩
      rw [mul_smul, mul_smul, ← smul_add, hc, sub_add_cancel, inv_smul_smul₀ ha0]
    have hspan : span K (F' : Set (E ⧸ W)) = (span K (F : Set E)).map W.mkQ := by
      rw [Submodule.map_span]
      refine le_antisymm (span_le.2 fun b hb ↦ ?_) (span_le.2 ?_)
      · obtain ⟨x, hx, hxx, rfl⟩ := hF'mem hb
        obtain ⟨a, -, ha⟩ := (hr _ (hne hx hxx)).1
        rw [ha]
        exact smul_mem _ _ (subset_span ⟨x, hx, rfl⟩)
      · rintro _ ⟨x, hx, rfl⟩
        rcases eq_or_ne x x₀ with rfl | hxx
        · rw [mkQ_apply, (Submodule.Quotient.mk_eq_zero W).2 (hW ▸ mem_span_singleton_self x)]
          exact zero_mem _
        · obtain ⟨a, ha0, ha⟩ := (hr _ (hne hx hxx)).1
          rw [← inv_smul_smul₀ ha0 (W.mkQ x), ← ha]
          exact smul_mem _ _ (subset_span (hmem hx hxx))
    have hind : PairwiseIndep K F' := by
      refine ⟨fun b hb ↦ ?_, fun b hb b' hb' hbb c hc ↦ ?_⟩
      · obtain ⟨x, hx, hxx, rfl⟩ := hF'mem hb
        obtain ⟨a, ha0, ha⟩ := (hr _ (hne hx hxx)).1
        rw [ha]
        exact smul_ne_zero ha0 (hne hx hxx)
      · obtain ⟨x, hx, hxx, rfl⟩ := hF'mem hb
        obtain ⟨x', hx', hxx', rfl⟩ := hF'mem hb'
        exact hbb ((hr _ (hne hx hxx)).2 _ (hne hx' hxx') c hc)
    have hbound := ih F' hind fun v' hv' hli ↦ by
      choose x hx hxx hxv using fun i ↦ hF'mem (hv' i)
      choose a ha0 ha using fun i ↦ (hr _ (hne (hx i) (hxx i))).1
      have hxa (i) : v' i = a i • W.mkQ (x i) := (hxv i).symm.trans (ha i)
      have hli1 : LinearIndependent K fun i ↦ W.mkQ (x i) := by
        convert hli.units_smul fun i ↦ (Units.mk0 (a i) (ha0 i))⁻¹ using 1
        ext i
        simp only [Pi.smul_apply', Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, hxa,
          inv_smul_smul₀ (ha0 i)]
      have hv : LinearIndependent K (Fin.cons x₀ x : Fin (k + 1 + 1) → E) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        rw [Fin.sum_univ_succ] at hg
        simp only [Fin.cons_zero, Fin.cons_succ] at hg
        have hx₀W : W.mkQ x₀ = 0 :=
          (Submodule.Quotient.mk_eq_zero W).2 (hW ▸ mem_span_singleton_self x₀)
        have h1 : ∑ i, g (Fin.succ i) • W.mkQ (x i) = 0 := by
          have h2 := congrArg W.mkQ hg
          rw [map_add, map_smul, hx₀W, smul_zero, zero_add, map_sum, map_zero] at h2
          simpa only [map_smul] using h2
        have h2 := Fintype.linearIndependent_iff.1 hli1 _ h1
        rw [sum_eq_zero fun i _ ↦ by rw [h2 i, zero_smul], add_zero] at hg
        exact Fin.cases ((smul_eq_zero.1 hg).resolve_right (hF.1 x₀ hx₀)) h2
      have hvF (i) : (Fin.cons x₀ x : Fin (k + 1 + 1) → E) i ∈ F := by
        refine Fin.cases hx₀ (fun i ↦ ?_) i
        rw [Fin.cons_succ]
        exact hx i
      have h1 := h _ hvF hv
      obtain ⟨S, hS⟩ : ∃ S, S = span K (Set.range (Fin.cons x₀ x : Fin (k + 1 + 1) → E)) :=
        ⟨_, rfl⟩
      have hrange : Set.range (Fin.cons x₀ x : Fin (k + 1 + 1) → E) = insert x₀ (Set.range x) :=
        Fin.range_cons _ _
      have hWS : W ≤ S := by
        rw [hW, hS, span_singleton_le_iff_mem, hrange]
        exact subset_span (Set.mem_insert _ _)
      have hmapx : span K (Set.range v') = S.map W.mkQ := by
        rw [span_range_eq_of_smul a ha0 hxa, hS, hrange, Submodule.map_span, Set.image_insert_eq,
          span_insert_eq_span, ← Set.range_comp]
        · rfl
        · rw [mkQ_apply, (Submodule.Quotient.mk_eq_zero W).2 (hW ▸ mem_span_singleton_self x₀)]
          exact zero_mem _
      -- the partners of the points `x₀, x i` that are not partners of `x₀` have different images
      have h2 : #(flatPartners K F (Fin.cons x₀ x : Fin (k + 1 + 1) → E) \
          insert x₀ (linPartners K F F x₀)) ≤ #(flatPartners K F' v') := by
        refine card_le_card_of_injOn (fun u ↦ r (W.mkQ u)) (fun u hu ↦ ?_) fun u hu u' hu' huu ↦ ?_
        · obtain ⟨hu, hu0⟩ := mem_sdiff.1 (mem_coe.1 hu)
          rw [mem_insert, not_or] at hu0
          obtain ⟨huF, hu⟩ := mem_flatPartners.1 hu
          obtain ⟨b, hb0, hb⟩ := (hr _ (hne huF hu0.1)).1
          refine mem_coe.2 (mem_flatPartners.2 ⟨hmem huF hu0.1, hu.imp (fun hu ↦ ?_) ?_⟩)
          · rw [hmapx]
            simp only [hb]
            exact smul_mem _ _ ((mem_span_iff_mkQ_mem hWS).2 (hS ▸ hu))
          · rintro ⟨w, hwF, hwu, hwS, hw⟩
            have hw0 : w ≠ x₀ := by
              rintro rfl
              exact hwS (hrange ▸ subset_span (Set.mem_insert _ _))
            obtain ⟨c, hc0, hc⟩ := (hr _ (hne hwF hw0)).1
            refine ⟨_, hmem hwF hw0, fun h ↦ ?_, fun h ↦ hwS ?_, ?_⟩
            · exact hu0.2 (hinj hwF hw0 huF hu0.1 hwu h)
            · rw [hmapx, hc, smul_mem_iff _ hc0, mem_span_iff_mkQ_mem hWS] at h
              exact hS ▸ h
            · rw [hc]
              refine smul_mem _ _ ?_
              rw [mem_span_insert] at hw ⊢
              obtain ⟨d, z, hz, rfl⟩ := hw
              refine ⟨d * b⁻¹, W.mkQ z, ?_, ?_⟩
              · rw [hmapx]
                exact (mem_span_iff_mkQ_mem hWS).2 (hS ▸ hz)
              · simp only [hb]
                rw [smul_smul, inv_mul_cancel_right₀ hb0, map_add, map_smul]
        · obtain ⟨hu, hu0⟩ := mem_sdiff.1 (mem_coe.1 hu)
          obtain ⟨hu', hu0'⟩ := mem_sdiff.1 (mem_coe.1 hu')
          rw [mem_insert, not_or] at hu0 hu0'
          by_contra hne'
          exact hu0'.2 (hinj (mem_flatPartners.1 hu).1 hu0.1 (mem_flatPartners.1 hu').1 hu0'.1 hne'
            huu)
      have h3 := card_le_card_sdiff_add_card
        (s := flatPartners K F (Fin.cons x₀ x : Fin (k + 1 + 1) → E))
        (t := insert x₀ (linPartners K F F x₀))
      have h4 := card_insert_le x₀ (linPartners K F F x₀)
      have h5 : (#(flatPartners K F (Fin.cons x₀ x : Fin (k + 1 + 1) → E)) : ℝ) ≤
          #(flatPartners K F' v') + (#(linPartners K F F x₀) + 1) := by
        exact_mod_cast h3.trans (by omega)
      have h6 : (#F' : ℝ) ≤ #F := by exact_mod_cast hcard
      have h7 : (k + 1) * ε * #F' ≤ (k + 1) * ε * #F := by gcongr
      push_cast at h1
      nlinarith
    have : FiniteDimensional K (span K (F : Set E)) := .span_of_finite K F.finite_toSet
    have hWle : W ≤ span K (F : Set E) := by
      rw [hW, span_singleton_le_iff_mem]
      exact subset_span hx₀
    have hW1 : finrank K W = 1 := by rw [hW, finrank_span_singleton (hF.1 x₀ hx₀)]
    rw [finrank_add_finrank_map_mkQ hWle, ← hspan, hW1]
    push_cast
    linarith

private theorem finrank_span_le_of_flats [CharZero K] {E : Type v} [AddCommGroup E] [Module K E]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {k : ℕ} (hk : k ≠ 0) {F : Finset E}
    (hF : PairwiseIndep K F) (h : ∀ v : Fin k → E, (∀ i, v i ∈ F) → LinearIndependent K v →
      δ * #F ≤ #(flatPartners K F v)) :
    (finrank K (span K (F : Set E)) : ℝ) ≤ 27 * k / δ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hj : (0 : ℝ) < j + 1 := by positivity
  have h1 := finrank_span_add_le_of_flats (K := K) (ε := δ / (j + 1)) (by positivity)
    ((div_le_one hj).2 (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])) j F hF
    fun v hv hli ↦ by
      rw [mul_div_cancel₀ _ hj.ne']
      exact h v hv hli
  refine h1.trans ?_
  have h2 : (j : ℝ) ≤ j / δ := (le_div_iff₀ hδ0).2 (mul_le_of_le_one_right (Nat.cast_nonneg j) hδ1)
  have h3 : 0 < 1 / δ := by positivity
  rw [div_div_eq_mul_div, Nat.cast_succ,
    show 27 * ((j : ℝ) + 1) / δ = 26 * (j + 1) / δ + (j / δ + 1 / δ) by ring]
  linarith

open scoped Classical in
variable (K) in
/-- The vectors `u ∈ F` that lie in the span of the vectors `v i`, or for which the span of `u` and
the `v i` contains a further vector `w` of `F`. -/
private noncomputable def elementaryPartners {E : Type v} [AddCommGroup E] [Module K E]
    (F : Finset E) {k : ℕ} (v : Fin k → E) : Finset E :=
  {u ∈ F | u ∈ span K (Set.range v) ∨
    ∃ w ∈ F, w ≠ u ∧ w ∉ Set.range v ∧ w ∈ span K (insert u (Set.range v))}

private theorem mem_elementaryPartners {E : Type v} [AddCommGroup E] [Module K E] {F : Finset E}
    {k : ℕ} {v : Fin k → E} {u : E} :
    u ∈ elementaryPartners K F v ↔ u ∈ F ∧ (u ∈ span K (Set.range v) ∨
      ∃ w ∈ F, w ≠ u ∧ w ∉ Set.range v ∧ w ∈ span K (insert u (Set.range v))) := by
  classical
  simp [elementaryPartners]

private theorem finrank_span_le_of_elementary_flats [CharZero K] {E : Type v} [AddCommGroup E]
    [Module K E] (k : ℕ) : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ F : Finset E, PairwiseIndep K F →
      (∀ v : Fin (k + 1) → E, (∀ i, v i ∈ F) → LinearIndependent K v →
        δ * #F ≤ #(elementaryPartners K F v)) →
      (finrank K (span K (F : Set E)) : ℝ) ≤ (28 ^ (k + 1) - 1) / δ := by
  classical
  induction k with
  | zero =>
    intro δ hδ0 hδ1 F hF h
    have h1 := finrank_span_le_of_flats hδ0 hδ1 one_ne_zero hF fun v hv hli ↦ by
      refine (h v hv hli).trans (Nat.cast_le.2 (card_le_card fun u hu ↦ ?_))
      obtain ⟨huF, hu⟩ := mem_elementaryPartners.1 hu
      refine mem_flatPartners.2 ⟨huF, hu.imp id ?_⟩
      rintro ⟨w, hw, hwu, hwv, hw'⟩
      refine ⟨w, hw, hwu, fun h ↦ ?_, hw'⟩
      have hr : Set.range v = {v 0} := Set.range_unique
      rw [hr] at h hwv
      obtain ⟨c, hc⟩ := mem_span_singleton.1 h
      exact hF.2 w hw _ (hv 0) hwv c hc.symm
    norm_num at h1 ⊢
    exact h1
  | succ k ih =>
    intro δ hδ0 hδ1 F hF h
    by_contra! hlt
    obtain ⟨m, hm⟩ : ∃ m, m = 28 ^ (k + 1) := ⟨_, rfl⟩
    have hm0 : m ≠ 0 := by rw [hm]; positivity
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
    have hm' : (28 : ℝ) ^ (k + 1) = m := by rw [hm]; push_cast; rfl
    -- independent vectors whose span is met by few of the spans with one further vector
    have h1 : ¬ ∀ v : Fin m → E, (∀ i, v i ∈ F) → LinearIndependent K v →
        δ * #F ≤ #(flatPartners K F v) := fun h2 ↦ by
      refine (finrank_span_le_of_flats hδ0 hδ1 hm0 hF h2).not_gt (lt_of_le_of_lt ?_ hlt)
      rw [pow_succ, hm']
      gcongr
      linarith
    push Not at h1
    obtain ⟨v, hv, hli, hvF⟩ := h1
    obtain ⟨S, hS⟩ : ∃ S, S = span K (Set.range v) := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G, G = {x ∈ F | x ∈ S} := ⟨_, rfl⟩
    have hGF : G ⊆ F := hG ▸ filter_subset _ _
    have hGmem {x : E} : x ∈ G ↔ x ∈ F ∧ x ∈ S := by rw [hG, mem_filter]
    have hGspan : span K (G : Set E) = S := by
      refine le_antisymm (span_le.2 fun x hx ↦ (hGmem.1 hx).2) ?_
      rw [hS, span_le]
      rintro _ ⟨i, rfl⟩
      exact subset_span (hGmem.2 ⟨hv i, hS ▸ subset_span ⟨i, rfl⟩⟩)
    -- an elementary flat inside of this span
    have h2 : ¬ ∀ v : Fin (k + 1) → E, (∀ i, v i ∈ G) → LinearIndependent K v →
        (1 : ℝ) * #G ≤ #(elementaryPartners K G v) := fun h3 ↦ by
      have h4 := ih one_pos le_rfl G (hF.mono hGF) h3
      rw [hGspan, hS, finrank_span_eq_card hli, Fintype.card_fin, hm', div_one] at h4
      linarith
    push Not at h2
    obtain ⟨v', hv', hli', hv'G⟩ := h2
    rw [one_mul, Nat.cast_lt] at hv'G
    obtain ⟨u', hu'G, hu'⟩ := exists_mem_notMem_of_card_lt_card hv'G
    rw [mem_elementaryPartners, not_and, not_or] at hu'
    obtain ⟨hu'1, hu'2⟩ := hu' hu'G
    push Not at hu'2
    have hrange : Set.range (Fin.cons u' v' : Fin (k + 1 + 1) → E) = insert u' (Set.range v') :=
      Fin.range_cons _ _
    have hsub : span K (Set.range (Fin.cons u' v' : Fin (k + 1 + 1) → E)) ≤ S := by
      rw [span_le, hrange, Set.insert_subset_iff]
      refine ⟨(hGmem.1 hu'G).2, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact (hGmem.1 (hv' i)).2
    refine hvF.not_ge ((h (Fin.cons u' v') (fun i ↦ ?_) ?_).trans
      (Nat.cast_le.2 (card_le_card fun u hu ↦ ?_)))
    · refine Fin.cases (hGF hu'G) (fun i ↦ ?_) i
      rw [Fin.cons_succ]
      exact hGF (hv' i)
    · exact linearIndependent_finCons.2 ⟨hli', hu'1⟩
    · obtain ⟨huF, hu⟩ := mem_elementaryPartners.1 hu
      refine mem_flatPartners.2 ⟨huF, or_iff_not_imp_left.2 fun huS ↦ ?_⟩
      rw [← hS] at huS ⊢
      obtain ⟨w, hwF, hwu, hwv, hw⟩ := hu.resolve_left fun h ↦ huS (hsub h)
      refine ⟨w, hwF, hwu, fun hwS ↦ hwv ?_, ?_⟩
      · obtain ⟨c, z, hz, rfl⟩ := mem_span_insert.1 hw
        have hc : c = 0 := by
          by_contra hc
          have h3 := sub_mem hwS (hsub hz)
          rw [add_sub_cancel_right] at h3
          exact huS ((smul_mem_iff _ hc).1 h3)
        rw [hc, zero_smul, zero_add] at hwF hwS ⊢
        rw [hrange]
        by_contra h3
        rw [Set.mem_insert_iff, not_or] at h3
        exact hu'2 z (hGmem.2 ⟨hwF, hwS⟩) h3.1 h3.2 (hrange ▸ hz)
      · obtain ⟨c, z, hz, rfl⟩ := mem_span_insert.1 hw
        exact mem_span_insert.2 ⟨c, z, hS ▸ hsub hz, rfl⟩

end Linear

/-! ### Points -/

section Affine

variable {K : Type u} [Field K] {E : Type v} [AddCommGroup E] [Module K E] {P : Type w}
  [AddTorsor E P]

private theorem lift_mem_span_iff {o q : P} {S : Set P} (hS : S.Nonempty) :
    (lift K o q : K × E) ∈ span K (lift K o '' S) ↔ q ∈ affineSpan K S := by
  obtain ⟨s, hs⟩ := hS
  have hsS := mem_affineSpan K hs
  constructor
  · intro h
    let L : Submodule K (K × E) := (affineSpan K S).direction.comap
      (LinearMap.snd K K E - (LinearMap.fst K K E).smulRight (s -ᵥ o))
    have hL {p : P} : (lift K o p : K × E) ∈ L ↔ p -ᵥ s ∈ (affineSpan K S).direction := by
      simp [L, lift]
    have h1 : span K (lift K o '' S) ≤ L := by
      rw [span_le]
      rintro _ ⟨p, hp, rfl⟩
      exact hL.2 (AffineSubspace.vsub_mem_direction (mem_affineSpan K hp) hsS)
    exact (AffineSubspace.vsub_right_mem_direction_iff_mem hsS q).1 (hL.1 (h1 h))
  · intro h
    refine affineSpan_induction (p := fun q ↦ (lift K o q : K × E) ∈ span K (lift K o '' S)) h
      (fun p hp ↦ subset_span ⟨p, hp, rfl⟩) fun c p q r hp hq hr ↦ ?_
    have h1 : (lift K o (c • (p -ᵥ q) +ᵥ r) : K × E) =
        c • (lift K o p - lift K o q) + lift K o r := by
      refine Prod.ext (by simp [lift]) ?_
      simp only [lift, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, vsub_sub_vsub_cancel_right,
        vadd_vsub_assoc]
    rw [h1]
    exact add_mem (smul_mem _ _ (sub_mem hp hq)) hr

private theorem affineIndependent_of_lift {ι : Type*} {o : P} {p : ι → P}
    (h : LinearIndependent K fun i ↦ (lift K o (p i) : K × E)) : AffineIndependent K p := by
  refine (affineIndependent_def K p).2 fun s w hw hs i hi ↦ ?_
  rw [weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw o,
    weightedVSubOfPoint_apply] at hs
  refine linearIndependent_iff'.1 h s w (Prod.ext ?_ ?_) i hi
  · simpa [lift, Prod.fst_sum] using hw
  · simpa [lift, Prod.snd_sum] using hs

open scoped Classical in
variable (K) in
/-- The points `u ∈ V` that lie in the flat `⟨v₁, …, v_k⟩`, or for which `⟨v₁, …, v_k, u⟩` contains
a point `w ≠ u` of `V` outside of `⟨v₁, …, v_k⟩`. -/
noncomputable def flatPointPartners (V : Finset P) {k : ℕ} (v : Fin k → P) : Finset P :=
  {u ∈ V | u ∈ affineSpan K (Set.range v) ∨ ∃ w ∈ V, w ≠ u ∧ w ∉ affineSpan K (Set.range v) ∧
    w ∈ affineSpan K (insert u (Set.range v))}

theorem mem_flatPointPartners {V : Finset P} {k : ℕ} {v : Fin k → P} {u : P} :
    u ∈ flatPointPartners K V v ↔ u ∈ V ∧ (u ∈ affineSpan K (Set.range v) ∨ ∃ w ∈ V, w ≠ u ∧
      w ∉ affineSpan K (Set.range v) ∧ w ∈ affineSpan K (insert u (Set.range v))) := by
  classical
  simp [flatPointPartners]

open scoped Classical in
variable (K) in
/-- The points `u ∈ V` that lie in the flat `⟨v₁, …, v_k⟩`, or for which `⟨v₁, …, v_k, u⟩` contains
a point of `V` different from `v₁, …, v_k, u`. -/
noncomputable def elementaryPointPartners (V : Finset P) {k : ℕ} (v : Fin k → P) : Finset P :=
  {u ∈ V | u ∈ affineSpan K (Set.range v) ∨
    ∃ w ∈ V, w ≠ u ∧ w ∉ Set.range v ∧ w ∈ affineSpan K (insert u (Set.range v))}

theorem mem_elementaryPointPartners {V : Finset P} {k : ℕ} {v : Fin k → P} {u : P} :
    u ∈ elementaryPointPartners K V v ↔ u ∈ V ∧ (u ∈ affineSpan K (Set.range v) ∨
      ∃ w ∈ V, w ≠ u ∧ w ∉ Set.range v ∧ w ∈ affineSpan K (insert u (Set.range v))) := by
  classical
  simp [elementaryPointPartners]

variable [CharZero K]

/-- **Fractional Sylvester–Gallai theorem for flats** (B. Barak, Z. Dvir, A. Wigderson and
A. Yehudayoff, arXiv:1009.4375, Theorem 5.3). Let `V` be a finite set of points in an affine space
over a field of characteristic zero, let `0 < δ ≤ 1` and `k ≥ 1`. Suppose that for all affinely
independent `v₁, …, v_k ∈ V` there are at least `δ |V|` points `u ∈ V` such that
`u ∈ ⟨v₁, …, v_k⟩`, or the flat `⟨v₁, …, v_k, u⟩` contains a point `w ≠ u` of `V` outside of
`⟨v₁, …, v_k⟩`. Then the dimension of `V` is at most `27 k / δ - 1`. -/
theorem finrank_vectorSpan_add_one_le_of_flats {V : Finset P} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {k : ℕ} (hk : k ≠ 0) (h : ∀ v : Fin k → P, (∀ i, v i ∈ V) → AffineIndependent K v →
      δ * #V ≤ #(flatPointPartners K V v)) :
    (finrank K (vectorSpan K (V : Set P)) : ℝ) + 1 ≤ 27 * k / δ := by
  classical
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
  rcases V.eq_empty_or_nonempty with rfl | ⟨o, ho⟩
  · rw [coe_empty, vectorSpan_empty, finrank_bot, Nat.cast_zero, le_div_iff₀ hδ0]
    linarith
  have : NeZero k := ⟨hk⟩
  have h1 := finrank_span_le_of_flats hδ0 hδ1 hk (pairwiseIndep_image_lift (K := K) o V)
    fun x hx hli ↦ by
      choose v hv hvx using fun i ↦ mem_image.1 (hx i)
      obtain rfl : (fun i ↦ (lift K o (v i) : K × E)) = x := funext hvx
      rw [card_image_of_injective _ (lift_injective o)]
      refine (h v hv (affineIndependent_of_lift hli)).trans (Nat.cast_le.2 ?_)
      refine card_le_card_of_injOn (lift K o) (fun u hu ↦ ?_) (lift_injective o).injOn
      obtain ⟨huV, hu⟩ := mem_flatPointPartners.1 (mem_coe.1 hu)
      have hr : Set.range (fun i ↦ (lift K o (v i) : K × E)) = lift K o '' Set.range v :=
        Set.range_comp (lift K o) v
      refine mem_coe.2 (mem_flatPartners.2 ⟨mem_image_of_mem _ huV, ?_⟩)
      rw [hr, ← Set.image_insert_eq]
      refine hu.imp (lift_mem_span_iff (Set.range_nonempty v)).2 ?_
      rintro ⟨w, hw, hwu, h2, h3⟩
      exact ⟨_, mem_image_of_mem _ hw, (lift_injective o).ne hwu,
        fun h ↦ h2 ((lift_mem_span_iff (Set.range_nonempty v)).1 h),
        (lift_mem_span_iff (Set.insert_nonempty _ _)).2 h3⟩
  refine le_trans ?_ h1
  exact_mod_cast finrank_vectorSpan_add_one_le_finrank_span ho

/-- **Fractional Sylvester–Gallai theorem for elementary flats** (B. Barak, Z. Dvir, A. Wigderson
and A. Yehudayoff, arXiv:1009.4375, Theorem 5.4). Let `V` be a finite set of points in an affine
space over a field of characteristic zero, let `0 < δ ≤ 1` and `k ≥ 1`. Suppose that for all
affinely independent `v₁, …, v_k ∈ V` there are at least `δ |V|` points `u ∈ V` such that
`u ∈ ⟨v₁, …, v_k⟩`, or the flat `⟨v₁, …, v_k, u⟩` is not elementary: it contains a point of `V`
different from `v₁, …, v_k, u`. Then the dimension of `V` is at most `28^k / δ - 1`. -/
theorem finrank_vectorSpan_add_one_le_of_elementary_flats {V : Finset P} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) {k : ℕ} (hk : k ≠ 0) (h : ∀ v : Fin k → P, (∀ i, v i ∈ V) →
      AffineIndependent K v → δ * #V ≤ #(elementaryPointPartners K V v)) :
    (finrank K (vectorSpan K (V : Set P)) : ℝ) + 1 ≤ 28 ^ k / δ := by
  classical
  rcases V.eq_empty_or_nonempty with rfl | ⟨o, ho⟩
  · rw [coe_empty, vectorSpan_empty, finrank_bot, Nat.cast_zero, le_div_iff₀ hδ0]
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 28) (n := k)]
  have : NeZero k := ⟨hk⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have h1 := finrank_span_le_of_elementary_flats j hδ0 hδ1 _ (pairwiseIndep_image_lift (K := K) o V)
    fun x hx hli ↦ by
      choose v hv hvx using fun i ↦ mem_image.1 (hx i)
      obtain rfl : (fun i ↦ (lift K o (v i) : K × E)) = x := funext hvx
      rw [card_image_of_injective _ (lift_injective o)]
      refine (h v hv (affineIndependent_of_lift hli)).trans (Nat.cast_le.2 ?_)
      refine card_le_card_of_injOn (lift K o) (fun u hu ↦ ?_) (lift_injective o).injOn
      obtain ⟨huV, hu⟩ := mem_elementaryPointPartners.1 (mem_coe.1 hu)
      have hr : Set.range (fun i ↦ (lift K o (v i) : K × E)) = lift K o '' Set.range v :=
        Set.range_comp (lift K o) v
      refine mem_coe.2 (mem_elementaryPartners.2 ⟨mem_image_of_mem _ huV, ?_⟩)
      rw [hr, ← Set.image_insert_eq]
      refine hu.imp (lift_mem_span_iff (Set.range_nonempty v)).2 ?_
      rintro ⟨w, hw, hwu, h2, h3⟩
      exact ⟨_, mem_image_of_mem _ hw, (lift_injective o).ne hwu,
        fun h ↦ h2 ((lift_injective o).mem_set_image.1 h),
        (lift_mem_span_iff (Set.insert_nonempty _ _)).2 h3⟩
  have h2 : ((28 : ℝ) ^ (j + 1) - 1) / δ ≤ 28 ^ (j + 1) / δ := by gcongr; linarith
  refine le_trans ?_ (h1.trans h2)
  exact_mod_cast finrank_vectorSpan_add_one_le_finrank_span ho

end Affine

end TopComb
