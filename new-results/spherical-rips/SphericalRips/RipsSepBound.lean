import SphericalRips.RipsGap
import SphericalRips.RipsSepBall

/-!
# Separation of stressed points (Mémoli–Wang, Lemma 5.2, in every dimension)

Manuscript, §`sec:stationary`: the separation bound (MW4) is Mémoli–Wang, arXiv:2609.33009v2,
Lemma 5.2 (`lem:subcritical-held-separation`), which the manuscript uses on `S²`; Lemma 5.2 also
gives the finiteness (MW3) through a cardinality bound. This module proves Lemma 5.2 for
positively stressed sets (`IsStressedSet`, the stressed supports of stationary configurations)
on `S^m ⊂ ℝ^{m+1}`, every `m ≥ 1`.

Write `α` for the pair bound (diameter `D = arccos (-α)`) and let `b ≥ D` with `b < ζ_{m-1}`,
i.e. `β = -cos b` with `α ≤ β < 1/m`.

* `IsStressedSet.alpha_pos`: `D > π/2`, i.e. `α > 0` (Lemma 5.2, first claim; no bound needed).
* `IsStressedSet.inner_le`: distinct points satisfy `⟪y, y'⟫ ≤ 2mα²/(1 - (m-1)α) - 1`.
* `IsStressedSet.separation`: the same with `β` in place of `α` (eq. `stress-support-separation`
  in cosine form).
* `IsStressedSet.separation_angle`: the angular form `d(y, y') ≥ δ(m, b) > 0` of Lemma 5.2, with
  `δ(m, b) = arccos (2m cos² b / (1 + (m-1) cos b) - 1)` (`sepAngle`).
* `exists_card_le`: the cardinality bound: `|S| ≤ N₀(m, b)`.
* `stressedSupport_separation`, `stressedSupport_card_le`: the same for the stressed support of
  a stationary configuration (any labels, repeated labels allowed), as stated by Mémoli–Wang.

The proof follows Mémoli–Wang: at `y ∈ S` the vectors `uz = z + α y` towards the stressed
neighbours `z` average to `0`; combinations of at most `m` of them have squared norm at least
`R = (1 + α)(1/m - α)` (Cauchy–Schwarz); hence (`exists_inner_le_neg_sqrt`, module
`RipsSepBall`) for the tangent direction `v` of `y'` some `uz` has `⟪uz, v⟫ ≤ -√R`, and the pair
bound `⟪y', z⟫ ≥ -α` gives the estimate. The normalization `uz / sin D` of the paper is not used.
-/

noncomputable section

open Finset Module Real
open scoped RealInnerProductSpace

namespace SphericalRips

section Gram

variable {M : ℕ}

theorem norm_sum_smul_sq {ι : Type*} [Fintype ι] (q : ι → ℝ) (u : ι → Eu M) :
    ‖∑ i, q i • u i‖ ^ 2 = ∑ i, ∑ j, q i * q j * ⟪u i, u j⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [real_inner_comm (u i) (u j)]; ring

/-- The Gram entries of the stressed directions at `y`. -/
theorem inner_dir {y z z' : Eu M} {α : ℝ} (hy : ‖y‖ = 1) (hz : ⟪y, z⟫ = -α)
    (hz' : ⟪y, z'⟫ = -α) : ⟪z + α • y, z' + α • y⟫ = ⟪z, z'⟫ - α ^ 2 := by
  have hyy : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have hzy : ⟪z, y⟫ = -α := by rw [real_inner_comm]; exact hz
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hyy,
    hzy, hz']
  ring

/-- **Gram lower bound** (Mémoli–Wang, eq. `held-direction-gram`): for nonnegative weights `q` on
a set `N` of unit vectors at inner product `-α` with `y` and pairwise at least `-α`,
`‖∑ q_z (z + α y)‖² ≥ (-α - α²)(∑ q)² + (1 + α) ∑ q²`. -/
theorem gram_lower {N : Finset (Eu M)} {α : ℝ} {y : Eu M} (hy : ‖y‖ = 1)
    (hunit : ∀ z ∈ N, ‖z‖ = 1) (hpair : ∀ z ∈ N, ∀ z' ∈ N, z ≠ z' → -α ≤ ⟪z, z'⟫)
    (ht : ∀ z ∈ N, ⟪y, z⟫ = -α) (q : N → ℝ) (hq0 : ∀ i, 0 ≤ q i) :
    (-α - α ^ 2) * (∑ i, q i) ^ 2 + (1 + α) * ∑ i, q i ^ 2 ≤
      ‖∑ i, q i • ((i : Eu M) + α • y)‖ ^ 2 := by
  classical
  rw [norm_sum_smul_sq]
  have e1 : (∑ i, q i) ^ 2 = ∑ i, ∑ j, q i * q j := by rw [sq, sum_mul_sum]
  have e2 : ∑ i, q i ^ 2 = ∑ i : N, ∑ j : N, if i = j then q i * q j else 0 := by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_ite_eq]; simp [sq]
  rw [e1, e2, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hqq : 0 ≤ q i * q j := mul_nonneg (hq0 i) (hq0 j)
  rw [inner_dir hy (ht i i.2) (ht j j.2)]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [real_inner_self_eq_norm_sq, hunit i i.2]
    nlinarith
  · simp only [hij, ↓reduceIte]
    have := hpair i i.2 j j.2 (fun e => hij (Subtype.ext e))
    nlinarith

/-- **Small-face bound** (Mémoli–Wang, eq. `stress-small-face-bound`): a convex combination of at
most `k` of the directions has squared norm at least `-α - α² + (1 + α)/k`. -/
theorem small_face {N : Finset (Eu M)} {α : ℝ} (hα : -1 < α) {y : Eu M} (hy : ‖y‖ = 1)
    (hunit : ∀ z ∈ N, ‖z‖ = 1) (hpair : ∀ z ∈ N, ∀ z' ∈ N, z ≠ z' → -α ≤ ⟪z, z'⟫)
    (ht : ∀ z ∈ N, ⟪y, z⟫ = -α) (q : N → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    {k : ℕ} (hk : #(univ.filter fun i => q i ≠ 0) ≤ k) :
    -α - α ^ 2 + (1 + α) / k ≤ ‖∑ i, q i • ((i : Eu M) + α • y)‖ ^ 2 := by
  classical
  have h := gram_lower hy hunit hpair ht q hq0
  rw [hq1] at h
  set s := univ.filter fun i : N => q i ≠ 0
  have hs1 : ∑ i ∈ s, q i = 1 := by
    rw [← hq1, sum_filter_ne_zero]
  have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := q)
  rw [hs1] at hcs
  have hs2 : ∑ i ∈ s, q i ^ 2 ≤ ∑ i, q i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _
  have hk0 : (1 : ℝ) ≤ k := by
    have : 0 < #s := by
      by_contra h0; push Not at h0
      rw [Nat.le_zero, card_eq_zero] at h0; rw [h0, sum_empty] at hs1; norm_num at hs1
    exact_mod_cast (show 1 ≤ k by omega)
  have hkq : 1 ≤ (k : ℝ) * ∑ i, q i ^ 2 := by
    have : (#s : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [sum_nonneg fun i (_ : i ∈ s) => sq_nonneg (q i)]
  have : (1 + α) / k ≤ (1 + α) * ∑ i, q i ^ 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  nlinarith

end Gram

/-! ## Lemma 5.2 for positively stressed sets -/

section Separation

variable {M : ℕ}

/-- The pair bound of a positively stressed set exceeds `-1` (a tight pair exists). -/
theorem IsStressedSet.neg_one_lt {S : Finset (Eu M)} {α : ℝ} (hS : IsStressedSet S α) :
    -1 < α := by
  obtain ⟨⟨v, hv⟩, hunit, -, W, -, hWt, -, hWdeg, -⟩ := hS
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero (hWdeg v hv).ne'
  obtain ⟨huS, hvu, htu⟩ := hWt v u hu
  have h := norm_sub_sq_real v u
  rw [hunit v hv, hunit u huS, htu] at h
  have : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvu)
  nlinarith

/-- The pair bound of a positively stressed set is at most `1`. -/
theorem IsStressedSet.le_one {S : Finset (Eu M)} {α : ℝ} (hS : IsStressedSet S α) : α ≤ 1 := by
  obtain ⟨⟨v, hv⟩, hunit, -, W, -, hWt, -, hWdeg, -⟩ := hS
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero (hWdeg v hv).ne'
  obtain ⟨huS, -, htu⟩ := hWt v u hu
  have h := abs_real_inner_le_norm v u
  rw [hunit v hv, hunit u huS, htu] at h
  have := neg_abs_le (-α)
  linarith

/-- The stressed neighbours of `y` average to `0` in the directions `z + α y`. -/
theorem IsStressedSet.dir_balance {S : Finset (Eu M)} {α : ℝ} {W : Eu M → Eu M → ℝ}
    (hWeq : ∀ v ∈ S, ∑ u ∈ S, W v u • u = (-α * ∑ u ∈ S, W v u) • v)
    {y : Eu M} (hy : y ∈ S) :
    ∑ i : (S.filter fun z => W y z ≠ 0), W y i • ((i : Eu M) + α • y) = 0 ∧
      ∑ i : (S.filter fun z => W y z ≠ 0), W y i = ∑ u ∈ S, W y u := by
  classical
  have hsum : ∀ (E : Type) [AddCommMonoid E] (F : Eu M → E), (∀ z, W y z = 0 → F z = 0) →
      ∑ i : (S.filter fun z => W y z ≠ 0), F i = ∑ u ∈ S, F u := by
    intro E _ F hF
    rw [sum_coe_sort (S.filter fun z => W y z ≠ 0) F, sum_filter]
    refine sum_congr rfl fun z _ => ?_
    split_ifs with h
    · rfl
    · exact (hF z (not_not.mp h)).symm
  have h2 := hsum ℝ (fun z => W y z) fun z h => h
  refine ⟨?_, h2⟩
  rw [hsum (Eu M) (fun z => W y z • (z + α • y)) fun z h => by rw [h, zero_smul]]
  have e : ∑ u ∈ S, W y u • (u + α • y) =
      ∑ u ∈ S, W y u • u + (α * ∑ u ∈ S, W y u) • y := by
    rw [mul_sum, sum_smul, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [smul_add, smul_smul, mul_comm]
  rw [e, hWeq y hy, ← add_smul, show -α * ∑ u ∈ S, W y u + α * ∑ u ∈ S, W y u = 0 by ring,
    zero_smul]

/-- **Lemma 5.2, first claim** (Mémoli–Wang): a positively stressed set has `D > π/2`, i.e. its
pair bound is positive. -/
theorem IsStressedSet.alpha_pos {S : Finset (Eu M)} {α : ℝ} (hS : IsStressedSet S α) :
    0 < α := by
  have hα1 := hS.neg_one_lt
  obtain ⟨⟨y, hy⟩, hunit, hpair, W, hW0, hWt, hWeq, hWdeg, -⟩ := hS
  set N := S.filter fun z => W y z ≠ 0
  obtain ⟨hbal, hdeg⟩ := IsStressedSet.dir_balance hWeq hy
  have hNS : ∀ z ∈ N, z ∈ S := fun z hz => (mem_filter.mp hz).1
  have hNt : ∀ z ∈ N, ⟪y, z⟫ = -α := fun z hz => (hWt y z (mem_filter.mp hz).2).2.2
  have h := gram_lower (hunit y hy) (fun z hz => hunit z (hNS z hz))
    (fun z hz z' hz' => hpair z (hNS z hz) z' (hNS z' hz')) hNt (fun i => W y i)
    (fun i => hW0 y i)
  rw [hbal, norm_zero, hdeg] at h
  have hd := hWdeg y hy
  by_contra hα
  push Not at hα
  obtain ⟨i, hi⟩ : ∃ i : N, W y i ≠ 0 := by
    obtain ⟨u, hu, hWu⟩ := exists_ne_zero_of_sum_ne_zero hd.ne'
    exact ⟨⟨u, mem_filter.mpr ⟨hu, hWu⟩⟩, hWu⟩
  have hsq : 0 < ∑ i : N, W y i ^ 2 :=
    lt_of_lt_of_le (pow_pos (lt_of_le_of_ne (hW0 y i) (Ne.symm hi)) 2)
      (single_le_sum (f := fun i : N => W y i ^ 2) (fun j _ => sq_nonneg _) (mem_univ i))
  have h1 : 0 ≤ (-α - α ^ 2) * (∑ u ∈ S, W y u) ^ 2 :=
    mul_nonneg (by nlinarith) (sq_nonneg _)
  nlinarith

/-- **Lemma 5.2, separation** (Mémoli–Wang, arXiv:2609.33009v2, eq. `stress-support-separation`,
at `b = D`): in a positively stressed set of `S^m ⊂ ℝ^{m+1}` (`m ≥ 1`) with pair bound `-α`,
`α m < 1` (diameter below `ζ_{m-1}`), distinct points satisfy
`⟪y, y'⟫ ≤ 2mα²/(1 - (m-1)α) - 1`. -/
theorem IsStressedSet.inner_le {m : ℕ} (hm : 1 ≤ m) {S : Finset (Eu (m + 1))} {α : ℝ}
    (hS : IsStressedSet S α) (hαm : α * m < 1) {y y' : Eu (m + 1)} (hy : y ∈ S)
    (hy' : y' ∈ S) (hne : y ≠ y') :
    ⟪y, y'⟫ ≤ 2 * m * α ^ 2 / (1 - ((m : ℝ) - 1) * α) - 1 := by
  have hα0 := hS.alpha_pos
  have hα1 := hS.neg_one_lt
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨-, hunit, hpair, W, hW0, hWt, hWeq, hWdeg, -⟩ := hS
  set N := S.filter fun z => W y z ≠ 0 with hN
  obtain ⟨hbal, hdeg⟩ := IsStressedSet.dir_balance hWeq hy
  have hNS : ∀ z ∈ N, z ∈ S := fun z hz => (mem_filter.mp hz).1
  have hNt : ∀ z ∈ N, ⟪y, z⟫ = -α := fun z hz => (hWt y z (mem_filter.mp hz).2).2.2
  have hyu : ‖y‖ = 1 := hunit y hy
  have hy'u : ‖y'‖ = 1 := hunit y' hy'
  set h := ∑ u ∈ S, W y u
  have hh : 0 < h := hWdeg y hy
  -- the probability vector on the stressed neighbours
  let u : N → Eu (m + 1) := fun i => (i : Eu (m + 1)) + α • y
  let p : N → ℝ := fun i => W y i / h
  have hp0 : ∀ i, 0 ≤ p i := fun i => div_nonneg (hW0 y i) hh.le
  have hp1 : ∑ i, p i = 1 := by
    have : ∑ i, p i = (∑ i : N, W y i) / h := by simp only [p, sum_div]
    rw [this, hdeg]; exact div_self hh.ne'
  have hpu : ∑ i, p i • u i = 0 := by
    have : ∑ i, p i • u i = h⁻¹ • ∑ i : N, W y i • ((i : Eu (m + 1)) + α • y) := by
      simp only [p, u, div_eq_inv_mul, mul_smul, smul_sum]
    rw [this, hbal, smul_zero]
  -- the tangent direction of `y'` at `y`
  set e := ⟪y, y'⟫ with he
  have he1 : e < 1 := by
    have h2 := norm_sub_sq_real y y'
    rw [hyu, hy'u] at h2
    have : 0 < ‖y - y'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    nlinarith
  have he2 : -α ≤ e := hpair y hy y' hy' hne
  set wv := y' - e • y with hwv
  have hyy : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hyu, one_pow]
  have hywv : ⟪y, wv⟫ = 0 := by
    rw [hwv, inner_sub_right, real_inner_smul_right, hyy, ← he]; ring
  have hwv2 : ‖wv‖ ^ 2 = 1 - e ^ 2 := by
    have hyy' : ⟪y', y⟫ = e := by rw [he, real_inner_comm]
    have hy'y' : ⟪y', y'⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy'u, one_pow]
    rw [← real_inner_self_eq_norm_sq, hwv]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hyy,
      hy'y', hyy', ← he]
    ring
  have hwvpos : 0 < ‖wv‖ := by
    by_contra h0
    push Not at h0
    have := le_antisymm h0 (norm_nonneg _)
    rw [this] at hwv2
    have h1 : 0 < 1 + e := by nlinarith
    nlinarith [mul_pos (sub_pos.mpr he1) h1]
  set v := ‖wv‖⁻¹ • wv with hvdef
  have hv1 : ‖v‖ = 1 := by
    rw [hvdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwvpos.ne']
  have hyv : ⟪y, v⟫ = 0 := by rw [hvdef, real_inner_smul_right, hywv, mul_zero]
  -- the complement `W'` of `ℝ v` in the tangent space at `y`
  let K₂ : Submodule ℝ (Eu (m + 1)) := (ℝ ∙ y)ᗮ
  let W' : Submodule ℝ (Eu (m + 1)) := (ℝ ∙ v)ᗮ ⊓ K₂
  have hK : (ℝ ∙ v) ≤ K₂ :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hyv)
  have hfin : finrank ℝ W' + 1 = m := by
    have h1 := Submodule.finrank_add_inf_finrank_orthogonal hK
    have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ y)
    rw [finrank_span_singleton (norm_pos_iff.mp (by rw [hv1]; exact one_pos))] at h1
    rw [finrank_span_singleton (norm_pos_iff.mp (by rw [hyu]; exact one_pos)),
      finrank_euclideanSpace_fin] at h2
    change 1 + finrank ℝ W' = finrank ℝ K₂ at h1
    change 1 + finrank ℝ K₂ = m + 1 at h2
    omega
  have hW' : ∀ i, u i - ⟪u i, v⟫ • v ∈ W' := by
    intro i
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hv1, real_inner_comm]; ring
    · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        real_inner_smul_right, hyv, inner_add_right, real_inner_smul_right, hyy,
        hNt i i.2]; ring
  -- the small-face bound with `k = m`
  set R := -α - α ^ 2 + (1 + α) / m with hR
  have hsmall : ∀ q : N → ℝ, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → (∀ i, q i ≠ 0 → p i ≠ 0) →
      #(univ.filter fun i => q i ≠ 0) ≤ finrank ℝ W' + 1 → R ≤ ‖∑ i, q i • u i‖ ^ 2 := by
    intro q hq0 hq1 _ hk
    rw [hfin] at hk
    exact small_face hα1 hyu (fun z hz => hunit z (hNS z hz))
      (fun z hz z' hz' => hpair z (hNS z hz) z' (hNS z' hz')) hNt q hq0 hq1 hk
  obtain ⟨i, -, hi⟩ := exists_inner_le_neg_sqrt u p hp0 hp1 hpu W' hv1 hW' le_rfl hsmall
  -- the pair bound at `(y', z)`
  set z : Eu (m + 1) := i.1 with hzdef
  have hz : z ∈ S := hNS z i.2
  have hyz : ⟪y, z⟫ = -α := hNt z i.2
  have hy'z : -α ≤ ⟪y', z⟫ := by
    by_cases h' : y' = z
    · rw [← h', real_inner_self_eq_norm_sq, hy'u]; linarith
    · exact hpair y' hy' z hz h'
  have hsplit : ⟪y', z⟫ = e * (-α) + ‖wv‖ * ⟪u i, v⟫ := by
    have hy' : y' = e • y + wv := by rw [hwv]; abel
    have hwz : ⟪wv, z⟫ = ‖wv‖ * ⟪u i, v⟫ := by
      have : wv = ‖wv‖ • v := by
        rw [hvdef, smul_smul, mul_inv_cancel₀ hwvpos.ne', one_smul]
      change ⟪wv, z⟫ = ‖wv‖ * ⟪z + α • y, v⟫
      rw [inner_add_left, real_inner_smul_left, hyv, mul_zero, add_zero]
      conv_lhs => rw [this]
      rw [real_inner_smul_left, real_inner_comm z v]
    rw [hy', inner_add_left, real_inner_smul_left, hyz, hwz]
  have hR0 : 0 ≤ R := by
    rw [hR, show -α - α ^ 2 + (1 + α) / m = (1 + α) * (1 - α * m) / m by field_simp; ring]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hsq := Real.sq_sqrt hR0
  have h5 : ‖wv‖ * ⟪u i, v⟫ ≤ ‖wv‖ * (-√R) := mul_le_mul_of_nonneg_left hi (norm_nonneg _)
  have hkey : ‖wv‖ * √R ≤ α - e * α := by
    rw [hsplit] at hy'z
    have : ‖wv‖ * (-√R) = -(‖wv‖ * √R) := by ring
    linarith
  have h0 : 0 ≤ ‖wv‖ * √R := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hkey2 : (1 - e ^ 2) * R ≤ α ^ 2 * (1 - e) ^ 2 := by
    have := mul_le_mul hkey hkey h0 (h0.trans hkey)
    have hA : (‖wv‖ * √R) * (‖wv‖ * √R) = (1 - e ^ 2) * R := by
      rw [show (‖wv‖ * √R) * (‖wv‖ * √R) = ‖wv‖ ^ 2 * √R ^ 2 by ring, hwv2, hsq]
    have hB : (α - e * α) * (α - e * α) = α ^ 2 * (1 - e) ^ 2 := by ring
    linarith
  have hkey3 : (1 + e) * R ≤ α ^ 2 * (1 - e) := by
    have h1e : 0 < 1 - e := by linarith
    have : (1 - e) * ((1 + e) * R) ≤ (1 - e) * (α ^ 2 * (1 - e)) := by
      have e1 : (1 - e) * ((1 + e) * R) = (1 - e ^ 2) * R := by ring
      have e2 : (1 - e) * (α ^ 2 * (1 - e)) = α ^ 2 * (1 - e) ^ 2 := by ring
      rw [e1, e2]; exact hkey2
    exact le_of_mul_le_mul_left this h1e
  have hden : 0 < 1 - ((m : ℝ) - 1) * α := by nlinarith
  rw [le_sub_iff_add_le, le_div_iff₀ hden]
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have h6 : m * ((1 + e) * R) ≤ m * (α ^ 2 * (1 - e)) :=
    mul_le_mul_of_nonneg_left hkey3 (by positivity)
  have h7 : 1 - ((m : ℝ) - 1) * α = R * m + m * α ^ 2 := by rw [hR]; field_simp; ring
  have h8 : (e + 1) * (1 - ((m : ℝ) - 1) * α) = m * ((1 + e) * R) + m * (1 + e) * α ^ 2 := by
    rw [h7]; ring
  rw [h8]
  linarith

/-- **Lemma 5.2, separation, with a bound `b`** (cosine form): if `α ≤ β` and `β m < 1`
(`D ≤ b < ζ_{m-1}` with `β = -cos b`), then `D > π/2` and distinct points satisfy
`⟪y, y'⟫ ≤ 2mβ²/(1 - (m-1)β) - 1`. -/
theorem IsStressedSet.separation {m : ℕ} (hm : 1 ≤ m) {S : Finset (Eu (m + 1))} {α β : ℝ}
    (hS : IsStressedSet S α) (hαβ : α ≤ β) (hβ : β * m < 1) :
    0 < α ∧ ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' →
      ⟪y, y'⟫ ≤ 2 * m * β ^ 2 / (1 - ((m : ℝ) - 1) * β) - 1 := by
  have hα0 := hS.alpha_pos
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨hα0, fun y hy y' hy' hne => ?_⟩
  have hαm : α * m < 1 := by nlinarith
  refine (hS.inner_le hm hαm hy hy' hne).trans ?_
  have hdα : 0 < 1 - ((m : ℝ) - 1) * α := by nlinarith
  have hdβ : 0 < 1 - ((m : ℝ) - 1) * β := by nlinarith
  rw [sub_le_sub_iff_right, div_le_div_iff₀ hdα hdβ]
  have key : 2 * m * β ^ 2 * (1 - ((m : ℝ) - 1) * α) - 2 * m * α ^ 2 * (1 - ((m : ℝ) - 1) * β)
      = 2 * m * ((β - α) * ((β + α) - ((m : ℝ) - 1) * α * β)) := by ring
  have h2 : 0 ≤ (β + α) - ((m : ℝ) - 1) * α * β := by
    have : 0 ≤ α * (1 - ((m : ℝ) - 1) * β) := mul_nonneg hα0.le hdβ.le
    nlinarith
  have h3 : 0 ≤ 2 * m * ((β - α) * ((β + α) - ((m : ℝ) - 1) * α * β)) :=
    mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hαβ) h2)
  linarith

/-- The separation bound is below `1` exactly in the range `0 < β < 1/m`. -/
theorem sepBound_lt_one {m : ℕ} {β : ℝ} (hβ0 : 0 < β) (hβ : β * m < 1) :
    2 * m * β ^ 2 / (1 - ((m : ℝ) - 1) * β) - 1 < 1 := by
  have hden : 0 < 1 - ((m : ℝ) - 1) * β := by nlinarith
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hden]
  nlinarith

end Separation

/-! ## The angular form -/

/-- The separation angle `δ(m, b) = arccos (2m cos² b / (1 + (m-1) cos b) - 1)` of Mémoli–Wang,
Lemma 5.2. -/
def sepAngle (m : ℕ) (b : ℝ) : ℝ :=
  arccos (2 * m * cos b ^ 2 / (1 + ((m : ℝ) - 1) * cos b) - 1)

/-- `b < ζ_{m-1}` in cosine form. -/
theorem neg_cos_mul_lt_of_lt_zeta {m : ℕ} (hm : 1 ≤ m) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : b < zeta (m - 1)) : -cos b * m < 1 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcast : (((m - 1 : ℕ) : ℝ) + 1) = m := by
    rw [Nat.cast_sub hm]; push_cast; ring
  have hz : zeta (m - 1) = arccos (-1 / (m : ℝ)) := by rw [zeta, hcast]
  have hzπ : zeta (m - 1) ≤ π := arccos_le_pi _
  have hc := cos_lt_cos_of_nonneg_of_le_pi hb0 hzπ hb
  rw [hz, cos_arccos] at hc
  · rw [div_lt_iff₀ (by linarith)] at hc; linarith
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith

/-- **Lemma 5.2 of Mémoli–Wang** (angular form, for positively stressed sets): for `m ≥ 1` and
`D = arccos (-α) ≤ b < ζ_{m-1}`, `D > π/2`, the separation angle `δ(m, b)` is positive, and
distinct points satisfy `⟪y, y'⟫ ≤ 2m cos² b / (1 + (m-1) cos b) - 1`, i.e.
`d(y, y') = arccos ⟪y, y'⟫ ≥ δ(m, b)`. -/
theorem IsStressedSet.separation_angle {m : ℕ} (hm : 1 ≤ m) {S : Finset (Eu (m + 1))}
    {α b : ℝ} (hS : IsStressedSet S α) (hb : arccos (-α) ≤ b) (hbz : b < zeta (m - 1)) :
    π / 2 < arccos (-α) ∧ 0 < sepAngle m b ∧ ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' →
      ⟪y, y'⟫ ≤ 2 * m * cos b ^ 2 / (1 + ((m : ℝ) - 1) * cos b) - 1 ∧
        sepAngle m b ≤ arccos ⟪y, y'⟫ := by
  have hα0 := hS.alpha_pos
  have hα1 := hS.le_one
  have hb0 : 0 ≤ b := (arccos_nonneg _).trans hb
  have hβ := neg_cos_mul_lt_of_lt_zeta hm hb0 hbz
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hαle : α ≤ -cos b := by
    have hbπ : b ≤ π := hbz.le.trans (arccos_le_pi _)
    have := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) hbπ hb
    have hα1' : α ≤ 1 := hS.le_one
    rw [cos_arccos (by linarith) (by linarith)] at this
    linarith
  obtain ⟨-, hsep⟩ := hS.separation hm hαle hβ
  have hform : ∀ t : ℝ, 2 * m * (-t) ^ 2 / (1 - ((m : ℝ) - 1) * -t) - 1 =
      2 * m * t ^ 2 / (1 + ((m : ℝ) - 1) * t) - 1 := fun t => by ring_nf
  refine ⟨?_, ?_, fun y hy y' hy' hne => ?_⟩
  · rw [show π / 2 = arccos 0 by rw [arccos_zero]]
    exact arccos_lt_arccos (by linarith) (by linarith) (by linarith)
  · rw [sepAngle, arccos_pos, ← hform]
    exact sepBound_lt_one (by linarith) hβ
  · have h := hsep y hy y' hy' hne
    rw [hform] at h
    exact ⟨h, arccos_le_arccos h⟩

/-! ## The cardinality bound -/

/-- **Lemma 5.2, cardinality bound** (cosine form): for `m ≥ 1` and `β m < 1` there is `N₀` with
`|S| ≤ N₀` for every positively stressed set `S` of `S^m` with pair bound `-α`, `α ≤ β`. -/
theorem exists_card_le {m : ℕ} (hm : 1 ≤ m) {β : ℝ} (hβ : β * m < 1) :
    ∃ N₀ : ℕ, ∀ (S : Finset (Eu (m + 1))) (α : ℝ), α ≤ β → IsStressedSet S α → S.card ≤ N₀ := by
  classical
  by_cases hβ0 : 0 < β
  swap
  · exact ⟨0, fun S α hαβ hS => absurd (hS.alpha_pos.trans_le hαβ) hβ0⟩
  set c := 2 * m * β ^ 2 / (1 - ((m : ℝ) - 1) * β) - 1
  have hc : c < 1 := sepBound_lt_one hβ0 hβ
  set δ := √(2 - 2 * c)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨t, -, htf, hcov⟩ := finite_cover_balls_of_compact
    (isCompact_sphere (0 : Eu (m + 1)) 1) (half_pos hδ)
  refine ⟨htf.toFinset.card, fun S α hαβ hS => ?_⟩
  have hsep := (hS.separation hm hαβ hβ).2
  have hunit := hS.2.1
  have hex : ∀ y ∈ S, ∃ x ∈ t, y ∈ Metric.ball x (δ / 2) := by
    intro y hy
    have : y ∈ Metric.sphere (0 : Eu (m + 1)) 1 := by
      rw [mem_sphere_zero_iff_norm]; exact hunit y hy
    simpa using hcov this
  let f : Eu (m + 1) → Eu (m + 1) := fun y =>
    if h : ∃ x ∈ t, y ∈ Metric.ball x (δ / 2) then h.choose else 0
  have hf : ∀ y ∈ S, f y ∈ t ∧ dist y (f y) < δ / 2 := by
    intro y hy
    have h := hex y hy
    simp only [f, h, dite_true]
    exact ⟨h.choose_spec.1, h.choose_spec.2⟩
  refine card_le_card_of_injOn f (fun y hy => ?_) (fun y hy y' hy' hyy' => ?_)
  · exact htf.mem_toFinset.mpr (hf y hy).1
  · by_contra hne
    have h1 := (hf y hy).2
    have h2 := (hf y' hy').2
    rw [hyy'] at h1
    have hd : dist y y' < δ := by
      calc dist y y' ≤ dist y (f y') + dist (f y') y' := dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := by rw [dist_comm (f y') y']; exact add_lt_add h1 h2
        _ = δ := by ring
    have hin := hsep y hy y' hy' hne
    have hn := norm_sub_sq_real y y'
    rw [hunit y hy, hunit y' hy'] at hn
    rw [dist_eq_norm] at hd
    have hδ2 : δ ^ 2 = 2 - 2 * c := Real.sq_sqrt (by linarith)
    have : ‖y - y'‖ ^ 2 < δ ^ 2 := by
      have := norm_nonneg (y - y'); nlinarith
    nlinarith

/-- **Lemma 5.2, cardinality bound** (angular form): for `m ≥ 1` and `b < ζ_{m-1}` there is
`N₀(m, b)` bounding the size of every positively stressed set of `S^m` of diameter at most `b`. -/
theorem exists_card_le_angle {m : ℕ} (hm : 1 ≤ m) {b : ℝ} (hbz : b < zeta (m - 1)) :
    ∃ N₀ : ℕ, ∀ (S : Finset (Eu (m + 1))) (α : ℝ), arccos (-α) ≤ b → IsStressedSet S α →
      S.card ≤ N₀ := by
  by_cases hb0 : 0 ≤ b
  · obtain ⟨N₀, hN⟩ := exists_card_le hm (neg_cos_mul_lt_of_lt_zeta hm hb0 hbz)
    refine ⟨N₀, fun S α hb hS => hN S α ?_ hS⟩
    have hα0 := hS.alpha_pos
    have hα1 := hS.neg_one_lt
    have hbπ : b ≤ π := hbz.le.trans (arccos_le_pi _)
    have := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) hbπ hb
    have hα1' : α ≤ 1 := hS.le_one
    rw [cos_arccos (by linarith) (by linarith)] at this
    linarith
  · exact ⟨0, fun S α hb _ => absurd ((arccos_nonneg _).trans hb) hb0⟩

/-! ## Stationary configurations -/

section Stationary

variable {ι : Type*} [Fintype ι]

/-- `α = -cos D ≤ -cos b = β` for `0 ≤ D ≤ b ≤ π`. -/
theorem neg_cos_le_neg_cos {D b : ℝ} (hD : 0 ≤ D) (hDb : D ≤ b) (hb : b ≤ π) :
    -cos D ≤ -cos b := neg_le_neg (cos_le_cos_of_nonneg_of_le_pi hD hb hDb)

/-- **Lemma 5.2 of Mémoli–Wang**, as stated there: let `m ≥ 1`, `b < ζ_{m-1}`, and let a finite
labelled configuration `x` on `S^m` of diameter `D ∈ (0, b]` carry a nonzero nonnegative
equilibrium stress `w` (stress form (MW2)). Then `D > π/2`, the stressed support is a positively
stressed set at the same diameter, and distinct stressed points satisfy
`⟪y, y'⟫ ≤ 2m cos² b / (1 + (m-1) cos b) - 1`. -/
theorem stressedSupport_separation {m : ℕ} (hm : 1 ≤ m) (x : ι → Eu (m + 1)) (hx : IsUnit x)
    {D b : ℝ} (hD0 : 0 < D) (hDb : D ≤ b) (hbz : b < zeta (m - 1))
    (hpb : PairBound x (-cos D)) {w : ι → ι → ℝ} (hw : IsStress x (-cos D) w) (hw0 : w ≠ 0) :
    π / 2 < D ∧ IsStressedSet (stressedSupport x w) (-cos D) ∧
      ∀ y ∈ stressedSupport x w, ∀ y' ∈ stressedSupport x w, y ≠ y' →
        ⟪y, y'⟫ ≤ 2 * m * cos b ^ 2 / (1 + ((m : ℝ) - 1) * cos b) - 1 := by
  have hbπ : b ≤ π := hbz.le.trans (arccos_le_pi _)
  have hDπ : D < π := by
    refine lt_of_le_of_lt hDb (lt_of_lt_of_le hbz ?_)
    exact (arccos_le_pi _)
  have hcos1 : cos D < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl hDπ.le hD0
    rwa [cos_zero] at this
  have hS := isStressedSet_stressedSupport x hx (by linarith) hpb hw hw0
  have hb0 : 0 ≤ b := hD0.le.trans hDb
  obtain ⟨hα0, hsep⟩ := hS.separation hm (neg_cos_le_neg_cos hD0.le hDb hbπ)
    (neg_cos_mul_lt_of_lt_zeta hm hb0 hbz)
  refine ⟨?_, hS, fun y hy y' hy' hne => ?_⟩
  · by_contra h
    push Not at h
    have : 0 ≤ cos D := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h⟩
    linarith
  · have := hsep y hy y' hy' hne
    have e : 2 * m * (-cos b) ^ 2 / (1 - ((m : ℝ) - 1) * -cos b) - 1 =
        2 * m * cos b ^ 2 / (1 + ((m : ℝ) - 1) * cos b) - 1 := by ring_nf
    rwa [e] at this

/-- **Lemma 5.2, cardinality bound, for stationary configurations**: for `m ≥ 1` and
`b < ζ_{m-1}` there is `N₀(m, b)` such that the stressed support of every stationary
configuration on `S^m` of diameter `D ∈ (0, b]` has at most `N₀` points. -/
theorem exists_stressedSupport_card_le {m : ℕ} (hm : 1 ≤ m) {b : ℝ} (hbz : b < zeta (m - 1)) :
    ∃ N₀ : ℕ, ∀ {ι : Type*} [Fintype ι] (x : ι → Eu (m + 1)), IsUnit x → ∀ D, 0 < D → D ≤ b →
      PairBound x (-cos D) → ∀ w : ι → ι → ℝ, IsStress x (-cos D) w → w ≠ 0 →
        (stressedSupport x w).card ≤ N₀ := by
  obtain ⟨N₀, hN⟩ := exists_card_le_angle hm hbz
  refine ⟨N₀, fun x hx D hD0 hDb hpb w hw hw0 => hN _ _ ?_
    (stressedSupport_separation hm x hx hD0 hDb hbz hpb hw hw0).2.1⟩
  have hbπ : b ≤ π := hbz.le.trans (arccos_le_pi _)
  rw [neg_neg, arccos_cos hD0.le (hDb.trans hbπ)]
  exact hDb

end Stationary

end SphericalRips
