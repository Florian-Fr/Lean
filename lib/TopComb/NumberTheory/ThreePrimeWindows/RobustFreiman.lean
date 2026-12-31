module

public import TopComb.NumberTheory.ThreePrimeWindows.RobustLevSmeliansky
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# A robust version of Freiman's `3k - 4` theorem (Shao–Xu, Theorem 1.1)

Let `ε > 0`, let `A, B ⊆ ℤ` with `|A| = |B| = n ≥ max (3, 2 ε^{-1/2})`, and let `Γ ⊆ A × B` with
`|Γ| ≥ (1 - ε) n²`. If `|A +_Γ B| < (1 + θ - 11 √ε) n` with `θ = (1 + √5) / 2`, then there are
arithmetic progressions `P`, `Q` with a common difference and length at most
`|A +_Γ B| - (1 - 5 √ε) n` such that `|A ∩ P|, |B ∩ Q| ≥ (1 - √ε) n`
(`TopComb.NumberTheory.ThreePrimeWindows.robust_freiman`).

* `exists_arithProg_card_restrictedSum_ge`: Shao–Xu, Proposition 2.2 for arbitrary finite sets of
  integers, after translation and division by the common difference;
* `robust_freiman`: Shao–Xu, Theorem 1.1.

The deduction of Theorem 1.1 follows the source. In the source the sets `A' ⊆ A` and `B' ⊆ B` are
described only by the condition on the elements of `A'`; for `(K, s)`-regularity the elements of
`B'` must also miss at most `√ε n` partners, and both conditions are imposed here.

## References

* X. Shao, M. W. Xu, *A robust version of Freiman's `3k - 4` theorem and applications*,
  arXiv:1711.11060, Theorem 1.1 and Section 2.
-/

@[expose] public section

open Finset Pointwise Function

namespace TopComb.NumberTheory.ThreePrimeWindows

/-- The arithmetic progression `p, p + d, …, p + (L - 1) d` in `ℤ`. -/
def arithProg (p : ℤ) (d L : ℕ) : Finset ℤ := (range L).image fun i : ℕ => p + d * i

theorem mem_arithProg {p x : ℤ} {d L : ℕ} : x ∈ arithProg p d L ↔ ∃ i < L, p + d * i = x := by
  simp [arithProg]

section Swap

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem restrictedSum_image_swap (Γ : Finset (G × G)) :
    restrictedSum (Γ.image Prod.swap) = restrictedSum Γ := by
  simp only [restrictedSum, image_image]
  congr 1; funext p; simp [add_comm]

/-- Regularity is symmetric in the two sets. -/
theorem IsRegular.swap {A B : Finset G} {Γ : Finset (G × G)} {K s : ℝ} (h : IsRegular A B Γ K s) :
    IsRegular B A (Γ.image Prod.swap) K s := by
  have hmem : ∀ a b, (b, a) ∈ Γ.image Prod.swap ↔ (a, b) ∈ Γ := fun a b => by
    simp only [mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨x, y, hxy, rfl, rfl⟩; exact hxy
    · intro hab; exact ⟨a, b, hab, rfl, rfl⟩
  refine ⟨fun p hp => ?_, fun b hb => ?_, fun a ha => ?_, fun x hx => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    have := mem_product.1 (h.subset hq)
    exact mem_product.2 ⟨this.2, this.1⟩
  · simpa only [hmem] using h.right b hb
  · simpa only [hmem] using h.left a ha
  · rw [restrictedSum_image_swap]
    exact h.popular x (by rwa [repCount_comm])

end Swap

section Transfer

variable {u v w : ℤ → ℤ}

theorem restrictedSum_image_prodMap (huvw : ∀ y z, u y + v z = w (y + z))
    (Γ : Finset (ℤ × ℤ)) : restrictedSum (Γ.image (Prod.map u v)) = (restrictedSum Γ).image w := by
  simp only [restrictedSum, image_image]
  congr 1; funext p; simp [huvw]

theorem repCount_image (hu : Injective u) (hv : Injective v) (hw : Injective w)
    (huvw : ∀ y z, u y + v z = w (y + z)) (A B : Finset ℤ) (x : ℤ) :
    repCount (A.image u) (B.image v) (w x) = repCount A B x := by
  unfold repCount
  rw [← prodMap_image_product, filter_image, card_image_of_injective _ (hu.prodMap hv)]
  congr 1
  ext p
  simp [huvw, hw.eq_iff]

/-- Regularity pulls back along maps `u`, `v` with `u y + v z = w (y + z)`, all injective. -/
theorem IsRegular.of_image (hu : Injective u) (hv : Injective v) (hw : Injective w)
    (huvw : ∀ y z, u y + v z = w (y + z)) {A B : Finset ℤ} {Γ : Finset (ℤ × ℤ)} {K s : ℝ}
    (hΓ : Γ ⊆ A ×ˢ B) (h : IsRegular (A.image u) (B.image v) (Γ.image (Prod.map u v)) K s) :
    IsRegular A B Γ K s := by
  have hnot : ∀ a b, (a, b) ∉ Γ → (u a, v b) ∉ Γ.image (Prod.map u v) := by
    intro a b hab hmem
    obtain ⟨q, hq, hqe⟩ := mem_image.1 hmem
    have : q = (a, b) := Prod.ext (hu (congrArg Prod.fst hqe)) (hv (congrArg Prod.snd hqe))
    exact hab (this ▸ hq)
  refine ⟨hΓ, fun a ha => ?_, fun b hb => ?_, fun x hx => ?_⟩
  · refine le_trans (Nat.cast_le.2 ?_) (h.left (u a) (mem_image_of_mem u ha))
    refine card_le_card_of_injOn v (fun b hb => ?_) hv.injOn
    simp only [coe_filter, Set.mem_ofPred_eq] at hb ⊢
    exact ⟨mem_image_of_mem v hb.1, hnot a b hb.2⟩
  · refine le_trans (Nat.cast_le.2 ?_) (h.right (v b) (mem_image_of_mem v hb))
    refine card_le_card_of_injOn u (fun a ha => ?_) hu.injOn
    simp only [coe_filter, Set.mem_ofPred_eq] at ha ⊢
    exact ⟨mem_image_of_mem u ha.1, hnot a b ha.2⟩
  · have := h.popular (w x) (by rwa [repCount_image hu hv hw huvw])
    rw [restrictedSum_image_prodMap huvw] at this
    obtain ⟨y, hy, hyx⟩ := mem_image.1 this
    rwa [hw hyx] at hy

end Transfer

/-- A subgroup of `ℤ` has an element dividing all its elements. -/
theorem exists_dvd_of_addSubgroup (H : AddSubgroup ℤ) : ∃ c ∈ H, ∀ x ∈ H, c ∣ x := by
  obtain ⟨⟨c, hc⟩, hg⟩ := IsAddCyclic.exists_generator (α := H)
  refine ⟨c, hc, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg ⟨x, hx⟩)
  have := congrArg Subtype.val hk
  simp only [AddSubgroup.coe_zsmul, smul_eq_mul] at this
  exact ⟨k, by rw [← this]; ring⟩

/-- Shao–Xu, Proposition 2.2 after normalization, when the range of `B` is at most that of `A`. -/
theorem exists_arithProg_card_restrictedSum_ge_aux {A B : Finset ℤ} {Γ : Finset (ℤ × ℤ)}
    {K s : ℝ} (hcard : #A = #B) (h3 : 3 ≤ #A) (h : IsRegular A B Γ K s) (hK : 2 ≤ K)
    (hs : 0 ≤ s) (hA : A.Nonempty) (hB : B.Nonempty)
    (hmax : B.max' hB - B.min' hB ≤ A.max' hA - A.min' hA) :
    ∃ (p q : ℤ) (d ℓ : ℕ), 0 < d ∧ A ⊆ arithProg p d (ℓ + 1) ∧ B ⊆ arithProg q d (ℓ + 1) ∧
      ((ℓ : ℝ) < 2 * #A - 2 * K - 2 → (ℓ : ℝ) + #A - 2 * s ≤ #(restrictedSum Γ)) ∧
      (2 * (#A : ℝ) - 2 * K - 2 ≤ ℓ →
        (Real.goldenRatio + 1) * #A - 4 * s - 2 * K - Real.goldenRatio ≤
          #(restrictedSum Γ)) := by
  classical
  set a₀ := A.min' hA with ha₀
  set b₀ := B.min' hB with hb₀
  set D : Finset ℤ := A.image (· - a₀) ∪ B.image (· - b₀) with hD
  obtain ⟨c, hcmem, hcdvd⟩ := exists_dvd_of_addSubgroup (AddSubgroup.closure (D : Set ℤ))
  set d : ℕ := c.natAbs with hd
  have hdD : ∀ x ∈ D, (d : ℤ) ∣ x := fun x hx =>
    Int.natAbs_dvd.2 (hcdvd x (AddSubgroup.subset_closure (mem_coe.2 hx)))
  have hdA : ∀ a ∈ A, (d : ℤ) ∣ a - a₀ := fun a ha =>
    hdD _ (mem_union_left _ (mem_image_of_mem _ ha))
  have hdB : ∀ b ∈ B, (d : ℤ) ∣ b - b₀ := fun b hb =>
    hdD _ (mem_union_right _ (mem_image_of_mem _ hb))
  have hdpos : 0 < d := by
    obtain ⟨a, ha, hne⟩ := exists_mem_ne (by omega : 1 < #A) a₀
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · have := hdA a ha
      rw [h0, Nat.cast_zero, zero_dvd_iff, sub_eq_zero] at this
      exact absurd this hne
    · exact h0
  have hdz : (d : ℤ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hdz' : (0 : ℤ) < d := by exact_mod_cast hdpos
  set u : ℤ → ℤ := fun y => a₀ + d * y
  set v : ℤ → ℤ := fun z => b₀ + d * z
  set w : ℤ → ℤ := fun x => a₀ + b₀ + d * x
  have hu : Injective u := fun x y hxy => mul_left_cancel₀ hdz (add_left_cancel hxy)
  have hv : Injective v := fun x y hxy => mul_left_cancel₀ hdz (add_left_cancel hxy)
  have hw : Injective w := fun x y hxy => mul_left_cancel₀ hdz (add_left_cancel hxy)
  have huvw : ∀ y z, u y + v z = w (y + z) := fun y z => by simp only [u, v, w]; ring
  set A₂ := A.image fun a => (a - a₀) / d
  set B₂ := B.image fun b => (b - b₀) / d
  have hAu : A₂.image u = A := by
    rw [image_image]
    conv_rhs => rw [← image_id (s := A)]
    refine image_congr fun a ha => ?_
    simp only [comp_apply, u, id]
    rw [Int.mul_ediv_cancel' (hdA a ha)]; ring
  have hBv : B₂.image v = B := by
    rw [image_image]
    conv_rhs => rw [← image_id (s := B)]
    refine image_congr fun b hb => ?_
    simp only [comp_apply, v, id]
    rw [Int.mul_ediv_cancel' (hdB b hb)]; ring
  have hA₂c : #A₂ = #A := by rw [← hAu, card_image_of_injective _ hu]
  have hB₂c : #B₂ = #B := by rw [← hBv, card_image_of_injective _ hv]
  -- The normalized sets lie in `[0, ℓ]`.
  set ℓ₀ : ℤ := (A.max' hA - a₀) / d
  have hℓ₀ : 0 ≤ ℓ₀ := Int.ediv_nonneg (by linarith [min'_le A _ (max'_mem A hA)]) hdz'.le
  set ℓ : ℕ := ℓ₀.toNat
  have hℓℓ₀ : (ℓ : ℤ) = ℓ₀ := Int.toNat_of_nonneg hℓ₀
  have hA₂ : A₂ ⊆ Icc 0 (ℓ : ℤ) := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
    rw [mem_Icc, hℓℓ₀]
    exact ⟨Int.ediv_nonneg (by linarith [min'_le A a ha]) hdz'.le,
      Int.ediv_le_ediv hdz' (by linarith [le_max' A a ha])⟩
  have hB₂ : B₂ ⊆ Icc 0 (ℓ : ℤ) := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
    rw [mem_Icc, hℓℓ₀]
    exact ⟨Int.ediv_nonneg (by linarith [min'_le B b hb]) hdz'.le,
      Int.ediv_le_ediv hdz' (by linarith [le_max' B b hb])⟩
  have h0A : (0 : ℤ) ∈ A₂ := mem_image.2 ⟨a₀, min'_mem A hA, by simp⟩
  have h0B : (0 : ℤ) ∈ B₂ := mem_image.2 ⟨b₀, min'_mem B hB, by simp⟩
  have hℓA : (ℓ : ℤ) ∈ A₂ := mem_image.2 ⟨A.max' hA, max'_mem A hA, hℓℓ₀.symm⟩
  have hℓpos : 0 < ℓ := by
    by_contra hℓ0
    have hsub : A₂ ⊆ {0} := fun y hy => by
      have := mem_Icc.1 (hA₂ hy)
      rw [mem_singleton]; omega
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  -- `A₂ ∪ B₂` generates `ℤ`.
  have hgen : AddSubgroup.closure ((A₂ ∪ B₂ : Finset ℤ) : Set ℤ) = ⊤ := by
    set C := AddSubgroup.closure ((A₂ ∪ B₂ : Finset ℤ) : Set ℤ)
    have hle : AddSubgroup.closure (D : Set ℤ) ≤ C.map (AddMonoidHom.mulLeft (d : ℤ)) := by
      rw [AddSubgroup.closure_le]
      intro x hx
      refine AddSubgroup.mem_map.2 ⟨x / d, AddSubgroup.subset_closure ?_,
        by simp [Int.mul_ediv_cancel' (hdD x hx)]⟩
      rcases mem_union.1 (mem_coe.1 hx) with hx | hx
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
        exact mem_coe.2 (mem_union_left _ (mem_image_of_mem _ ha))
      · obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
        exact mem_coe.2 (mem_union_right _ (mem_image_of_mem _ hb))
    obtain ⟨y, hy, hyc⟩ := AddSubgroup.mem_map.1 (hle hcmem)
    simp only [AddMonoidHom.coe_mulLeft] at hyc
    have hy1 : y.natAbs = 1 := by
      have := congrArg Int.natAbs hyc
      rw [Int.natAbs_mul, Int.natAbs_natCast, ← hd] at this
      exact (Nat.mul_eq_left hdpos.ne').1 this
    have h1 : (1 : ℤ) ∈ C := by
      rcases Int.natAbs_eq_iff.1 hy1 with h | h
      · rw [h] at hy; exact_mod_cast hy
      · have := C.neg_mem hy; rw [h] at this; simpa using this
    refine (AddSubgroup.eq_top_iff' C).2 fun z => ?_
    simpa using C.zsmul_mem h1 z
  -- The normalized set of pairs.
  set Γ₂ := (A₂ ×ˢ B₂).filter fun p => (u p.1, v p.2) ∈ Γ
  have hΓ₂ : Γ₂.image (Prod.map u v) = Γ := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      exact (mem_filter.1 hq).2
    · intro hp
      have hp' := mem_product.1 (h.subset hp)
      rw [← hAu] at hp'
      rw [← hBv] at hp'
      obtain ⟨y, hy, hyp⟩ := mem_image.1 hp'.1
      obtain ⟨z, hz, hzp⟩ := mem_image.1 hp'.2
      refine mem_image.2 ⟨(y, z), mem_filter.2 ⟨mem_product.2 ⟨hy, hz⟩, ?_⟩, ?_⟩
      · simp only [hyp, hzp]; exact hp
      · simp [hyp, hzp]
  have h₂ : IsRegular A₂ B₂ Γ₂ K s :=
    IsRegular.of_image hu hv hw huvw (filter_subset _ _) (by rw [hAu, hBv, hΓ₂]; exact h)
  have hS₂ : #(restrictedSum Γ₂) = #(restrictedSum Γ) := by
    rw [← hΓ₂, restrictedSum_image_prodMap huvw, card_image_of_injective _ hw]
  have main := card_restrictedSum_ge_of_subset_Icc hℓpos hA₂ hB₂ (by rw [hA₂c, hB₂c, hcard])
    (by rw [hA₂c]; exact h3) h0A hℓA h0B hgen h₂ hK hs
  rw [hA₂c, hS₂] at main
  refine ⟨a₀, b₀, d, ℓ, hdpos, fun a ha => ?_, fun b hb => ?_, main⟩
  · have hy := hA₂ (mem_image_of_mem (fun a => (a - a₀) / d) ha)
    rw [mem_Icc] at hy
    refine mem_arithProg.2 ⟨((a - a₀) / d).toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg hy.1, Int.mul_ediv_cancel' (hdA a ha)]; ring
  · have hy := hB₂ (mem_image_of_mem (fun b => (b - b₀) / d) hb)
    rw [mem_Icc] at hy
    refine mem_arithProg.2 ⟨((b - b₀) / d).toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg hy.1, Int.mul_ediv_cancel' (hdB b hb)]; ring

/-- **Shao–Xu, Proposition 2.2 for arbitrary finite sets of integers.** If `|A| = |B| ≥ 3` and
`A +_Γ B` is `(K, s)`-regular with `K ≥ 2`, `s ≥ 0`, then `A` and `B` lie in arithmetic
progressions with a common difference and `ℓ + 1` terms such that `|A +_Γ B| ≥ ℓ + |A| - 2 s` if
`ℓ < 2|A| - 2K - 2`, and `|A +_Γ B| ≥ (θ + 1) |A| - 4 s - 2 K - θ` otherwise. -/
theorem exists_arithProg_card_restrictedSum_ge {A B : Finset ℤ} {Γ : Finset (ℤ × ℤ)}
    {K s : ℝ} (hcard : #A = #B) (h3 : 3 ≤ #A) (h : IsRegular A B Γ K s) (hK : 2 ≤ K)
    (hs : 0 ≤ s) :
    ∃ (p q : ℤ) (d ℓ : ℕ), 0 < d ∧ A ⊆ arithProg p d (ℓ + 1) ∧ B ⊆ arithProg q d (ℓ + 1) ∧
      ((ℓ : ℝ) < 2 * #A - 2 * K - 2 → (ℓ : ℝ) + #A - 2 * s ≤ #(restrictedSum Γ)) ∧
      (2 * (#A : ℝ) - 2 * K - 2 ≤ ℓ →
        (Real.goldenRatio + 1) * #A - 4 * s - 2 * K - Real.goldenRatio ≤
          #(restrictedSum Γ)) := by
  have hA : A.Nonempty := card_pos.1 (by omega)
  have hB : B.Nonempty := card_pos.1 (by omega)
  rcases le_total (B.max' hB - B.min' hB) (A.max' hA - A.min' hA) with hm | hm
  · exact exists_arithProg_card_restrictedSum_ge_aux hcard h3 h hK hs hA hB hm
  · obtain ⟨p, q, d, ℓ, hd, hBP, hAQ, h1, h2⟩ := exists_arithProg_card_restrictedSum_ge_aux
      hcard.symm (hcard ▸ h3) h.swap hK hs hB hA hm
    rw [restrictedSum_image_swap, ← hcard] at h1 h2
    exact ⟨q, p, d, ℓ, hd, hAQ, hBP, h1, h2⟩

/-- If the numbers `f x ≥ 0` sum to at most `t²`, at most `t` of them exceed `t`. -/
theorem card_filter_lt_le {X : Type*} {S : Finset X} (f : X → ℕ) {t : ℝ} (ht : 0 < t)
    (hsum : (∑ x ∈ S, (f x : ℝ)) ≤ t * t) : (#{x ∈ S | t < f x} : ℝ) ≤ t := by
  have h1 : (#{x ∈ S | t < f x} : ℝ) * t ≤ ∑ x ∈ S.filter (fun x => t < f x), (f x : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => (mem_filter.1 hx).2.le
  have h2 : ∑ x ∈ S.filter (fun x => t < f x), (f x : ℝ) ≤ ∑ x ∈ S, (f x : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  exact le_of_mul_le_mul_right (h1.trans (h2.trans hsum)) ht

/-- **Shao–Xu, Theorem 1.1 (robust Freiman `3k - 4` theorem).** Let `ε > 0` and let `A, B ⊆ ℤ`
with `|A| = |B| = n`, `n ≥ 3` and `√ε n ≥ 2`. Let `Γ ⊆ A × B` with `|Γ| ≥ (1 - ε) n²`. If
`|A +_Γ B| < (1 + θ - 11 √ε) n` with `θ = (1 + √5) / 2`, then there are arithmetic progressions
`P = {a₀ + d i | i ≤ ℓ}`, `Q = {b₀ + d i | i ≤ ℓ}` with `d ≥ 1` and
`ℓ + 1 ≤ |A +_Γ B| - (1 - 5 √ε) n` such that `|A ∩ P| ≥ (1 - √ε) n` and `|B ∩ Q| ≥ (1 - √ε) n`. -/
theorem robust_freiman (ε : ℝ) (hε : 0 < ε) (A B : Finset ℤ) (Γ : Finset (ℤ × ℤ)) (n : ℕ)
    (hA : A.card = n) (hB : B.card = n) (hn3 : 3 ≤ n) (hnε : 2 ≤ Real.sqrt ε * n)
    (hΓ : Γ ⊆ A ×ˢ B) (hΓcard : (1 - ε) * (n : ℝ) ^ 2 ≤ Γ.card)
    (hS : ((restrictedSum Γ).card : ℝ) < (1 + Real.goldenRatio - 11 * Real.sqrt ε) * n) :
    ∃ a₀ b₀ d : ℤ, ∃ ℓ : ℕ, 1 ≤ d ∧
      ((ℓ : ℝ) + 1) ≤ (restrictedSum Γ).card - (1 - 5 * Real.sqrt ε) * n ∧
      (1 - Real.sqrt ε) * n ≤ ((A.filter fun a => ∃ i : ℕ, i ≤ ℓ ∧ a = a₀ + d * i).card : ℝ) ∧
      (1 - Real.sqrt ε) * n ≤ ((B.filter fun b => ∃ i : ℕ, i ≤ ℓ ∧ b = b₀ + d * i).card : ℝ) := by
  classical
  replace hS : (#(restrictedSum Γ) : ℝ) < (Real.goldenRatio + 1 - 11 * √ε) * n := by
    rw [add_comm Real.goldenRatio]; exact hS
  set t : ℝ := √ε * n with htdef
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have hsq : √ε * √ε = ε := Real.mul_self_sqrt hε.le
  have hsqpos : 0 < √ε := Real.sqrt_pos.2 hε
  have htt : t * t = ε * n ^ 2 := by
    rw [htdef, show √ε * n * (√ε * n) = (√ε * √ε) * n ^ 2 by ring, hsq]
  have hS0 : (0 : ℝ) ≤ #(restrictedSum Γ) := Nat.cast_nonneg _
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hsmall : 11 * √ε < 3 := by
    have : 0 < (Real.goldenRatio + 1 - 11 * √ε) * n := lt_of_le_of_lt hS0 hS
    have := (pos_of_mul_pos_left this (by linarith : (0 : ℝ) ≤ n))
    linarith
  -- The missing pairs.
  set Mc := (A ×ˢ B).filter fun p => p ∉ Γ
  have hMc : (#Mc : ℝ) ≤ t * t := by
    have h1 := card_filter_add_card_filter_not (s := A ×ˢ B) (fun p => p ∈ Γ)
    have hfilt : (A ×ˢ B).filter (fun p => p ∈ Γ) = Γ := by
      ext p; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hp => hΓ hp
    rw [hfilt, card_product, hA, hB] at h1
    have : (#Γ : ℝ) + #Mc = n * n := by exact_mod_cast h1
    have hn2 : (n : ℝ) ^ 2 = n * n := sq _
    have : (1 - ε) * (n : ℝ) ^ 2 = n ^ 2 - ε * n ^ 2 := by ring
    rw [htt]; linarith
  have hsumA : (∑ a ∈ A, (#{b ∈ B | (a, b) ∉ Γ} : ℝ)) = #Mc := by
    have : #Mc = ∑ a ∈ A, #{b ∈ B | (a, b) ∉ Γ} := by simp only [Mc, card_filter, sum_product]
    rw [this]; push_cast; rfl
  have hsumB : (∑ b ∈ B, (#{a ∈ A | (a, b) ∉ Γ} : ℝ)) = #Mc := by
    have : #Mc = ∑ b ∈ B, #{a ∈ A | (a, b) ∉ Γ} := by
      simp only [Mc, card_filter, sum_product_right]
    rw [this]; push_cast; rfl
  -- Elements with few missing partners.
  set A₀ := A.filter fun a => (#{b ∈ B | (a, b) ∉ Γ} : ℝ) ≤ t
  set B₀ := B.filter fun b => (#{a ∈ A | (a, b) ∉ Γ} : ℝ) ≤ t
  have ht0 : 0 < t := by linarith
  have hA₀ : (n : ℝ) - t ≤ #A₀ := by
    have h1 := card_filter_lt_le (S := A) (fun a => #{b ∈ B | (a, b) ∉ Γ}) ht0
      (by rw [hsumA]; exact hMc)
    have h2 := card_filter_add_card_filter_not (s := A)
      (fun a => (#{b ∈ B | (a, b) ∉ Γ} : ℝ) ≤ t)
    have : (#A₀ : ℝ) + #{a ∈ A | ¬ (#{b ∈ B | (a, b) ∉ Γ} : ℝ) ≤ t} = n := by
      rw [← hA]; exact_mod_cast h2
    simp only [not_le] at this
    linarith
  have hB₀ : (n : ℝ) - t ≤ #B₀ := by
    have h1 := card_filter_lt_le (S := B) (fun b => #{a ∈ A | (a, b) ∉ Γ}) ht0
      (by rw [hsumB]; exact hMc)
    have h2 := card_filter_add_card_filter_not (s := B)
      (fun b => (#{a ∈ A | (a, b) ∉ Γ} : ℝ) ≤ t)
    have : (#B₀ : ℝ) + #{b ∈ B | ¬ (#{a ∈ A | (a, b) ∉ Γ} : ℝ) ≤ t} = n := by
      rw [← hB]; exact_mod_cast h2
    simp only [not_le] at this
    linarith
  set m := min #A₀ #B₀
  obtain ⟨A', hA'A₀, hA'm⟩ := exists_subset_card_eq (min_le_left #A₀ #B₀)
  obtain ⟨B', hB'B₀, hB'm⟩ := exists_subset_card_eq (min_le_right #A₀ #B₀)
  have hm : (n : ℝ) - t ≤ m := by
    rcases min_choice #A₀ #B₀ with h | h <;> rw [show m = _ from h] <;> assumption
  have hm3 : 3 ≤ m := by
    have h1 : √ε * n ≤ (3 / 11) * n := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have : (2 : ℝ) < m := by linarith
    exact_mod_cast (show (2 : ℝ) < m from this)
  have hA'A : A' ⊆ A := hA'A₀.trans (filter_subset _ _)
  have hB'B : B' ⊆ B := hB'B₀.trans (filter_subset _ _)
  -- The regular restricted sumset of `A'` and `B'`.
  set Γ₁ := Γ.filter fun p => p.1 ∈ A' ∧ p.2 ∈ B'
  set Γ' := Γ₁ ∪ (A' ×ˢ B').filter fun p => t ≤ repCount A' B' (p.1 + p.2)
  have hreg : IsRegular A' B' Γ' t t := by
    refine ⟨union_subset (fun p hp => ?_) (filter_subset _ _), fun a ha => ?_, fun b hb => ?_,
      fun x hx => ?_⟩
    · have := (mem_filter.1 hp).2; exact mem_product.2 this
    · refine le_trans (Nat.cast_le.2 (card_le_card fun b hb => ?_))
        (mem_filter.1 (hA'A₀ ha)).2
      simp only [mem_filter] at hb ⊢
      refine ⟨hB'B hb.1, fun hΓab => hb.2 (mem_union_left _ (mem_filter.2 ⟨hΓab, ha, hb.1⟩))⟩
    · refine le_trans (Nat.cast_le.2 (card_le_card fun a ha => ?_))
        (mem_filter.1 (hB'B₀ hb)).2
      simp only [mem_filter] at ha ⊢
      refine ⟨hA'A ha.1, fun hΓab => ha.2 (mem_union_left _ (mem_filter.2 ⟨hΓab, ha.1, hb⟩))⟩
    · have hpos : 0 < repCount A' B' x := by
        have : (0 : ℝ) < repCount A' B' x := by linarith
        exact_mod_cast this
      obtain ⟨p, hp⟩ := card_pos.1 hpos
      have hp' := mem_filter.1 hp
      refine mem_restrictedSum.2 ⟨p, mem_union_right _ (mem_filter.2 ⟨hp'.1, ?_⟩), hp'.2⟩
      rw [hp'.2]; exact hx
  -- Few sums of `A' +_Γ' B'` are outside `A +_Γ B`.
  set S := restrictedSum Γ
  set E := (restrictedSum Γ').filter fun x => x ∉ S
  have hE : (#E : ℝ) ≤ t := by
    have hrep : ∀ x ∈ E, t ≤ repCount A' B' x := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := mem_restrictedSum.1 (mem_filter.1 hx).1
      rcases mem_union.1 hp with hp | hp
      · exact absurd (add_mem_restrictedSum (mem_filter.1 hp).1) (mem_filter.1 hx).2
      · exact (mem_filter.1 hp).2
    set F : ℤ → Finset (ℤ × ℤ) := fun x => (A' ×ˢ B').filter fun p => p.1 + p.2 = x
    have hdisj : (E : Set ℤ).PairwiseDisjoint F := by
      intro x _ y _ hxy
      refine disjoint_filter.2 fun p _ h1 h2 => hxy ?_
      rw [← h1, ← h2]
    have hsub : E.biUnion F ⊆ Mc := by
      intro p hp
      obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hp
      have hpx' := mem_filter.1 hpx
      have hpAB := mem_product.1 hpx'.1
      refine mem_filter.2 ⟨mem_product.2 ⟨hA'A hpAB.1, hB'B hpAB.2⟩, fun hpΓ => ?_⟩
      exact (mem_filter.1 hx).2 (hpx'.2 ▸ add_mem_restrictedSum hpΓ)
    have h1 := card_le_card hsub
    rw [card_biUnion hdisj] at h1
    have h2 : (#E : ℝ) * t ≤ ∑ x ∈ E, (#(F x) : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum hrep
    have h3 : (∑ x ∈ E, (#(F x) : ℝ)) ≤ #Mc := by exact_mod_cast h1
    exact le_of_mul_le_mul_right (h2.trans (h3.trans hMc)) ht0
  have hSE : (#(restrictedSum Γ') : ℝ) ≤ #S + t := by
    have : restrictedSum Γ' ⊆ S ∪ E := fun x hx => by
      by_cases hxS : x ∈ S
      · exact mem_union_left _ hxS
      · exact mem_union_right _ (mem_filter.2 ⟨hx, hxS⟩)
    have h1 := (card_le_card this).trans (card_union_le _ _)
    have : (#(restrictedSum Γ') : ℝ) ≤ #S + #E := by exact_mod_cast h1
    linarith
  -- Proposition 2.2 for `A'`, `B'`.
  obtain ⟨p, q, d, ℓ, hd, hAP, hBQ, h1, h2⟩ := exists_arithProg_card_restrictedSum_ge
    (hA'm.trans hB'm.symm) (by rw [hA'm]; exact hm3) hreg (by linarith) ht0.le
  rw [hA'm] at h1 h2
  have hℓ : (ℓ : ℝ) < 2 * m - 2 * t - 2 := by
    by_contra hℓ
    push Not at hℓ
    have := h2 hℓ
    have : (Real.goldenRatio + 1 - 11 * √ε) * n ≤ #S := by
      have e1 : (Real.goldenRatio + 1) * (n - t) ≤ (Real.goldenRatio + 1) * m :=
        mul_le_mul_of_nonneg_left hm (by linarith)
      have e2 : (3 - Real.goldenRatio) * 2 ≤ (3 - Real.goldenRatio) * t :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have e3 : (Real.goldenRatio + 1 - 11 * √ε) * n = (Real.goldenRatio + 1) * n - 11 * t := by
        rw [htdef]; ring
      linarith
    linarith
  have hmain := h1 hℓ
  have hAPiff : ∀ (a₀ : ℤ) x, x ∈ arithProg a₀ d (ℓ + 1) → ∃ i : ℕ, i ≤ ℓ ∧ x = a₀ + d * i := by
    intro a₀ x hx
    obtain ⟨i, hi, rfl⟩ := mem_arithProg.1 hx
    exact ⟨i, by omega, rfl⟩
  refine ⟨p, q, d, ℓ, by exact_mod_cast hd, ?_, ?_, ?_⟩
  · have e3 : (1 - 5 * √ε) * n = n - 5 * t := by rw [htdef]; ring
    linarith
  · have : A' ⊆ A.filter fun a => ∃ i : ℕ, i ≤ ℓ ∧ a = p + d * i := fun x hx =>
      mem_filter.2 ⟨hA'A hx, hAPiff p x (hAP hx)⟩
    have := card_le_card this
    rw [hA'm] at this
    have : (m : ℝ) ≤ #(A.filter fun a => ∃ i : ℕ, i ≤ ℓ ∧ a = p + d * i) := by
      exact_mod_cast this
    have e3 : (1 - √ε) * n = n - t := by rw [htdef]; ring
    linarith
  · have : B' ⊆ B.filter fun b => ∃ i : ℕ, i ≤ ℓ ∧ b = q + d * i := fun x hx =>
      mem_filter.2 ⟨hB'B hx, hAPiff q x (hBQ hx)⟩
    have := card_le_card this
    rw [hB'm] at this
    have : (m : ℝ) ≤ #(B.filter fun b => ∃ i : ℕ, i ≤ ℓ ∧ b = q + d * i) := by
      exact_mod_cast this
    have e3 : (1 - √ε) * n = n - t := by rw [htdef]; ring
    linarith

end TopComb.NumberTheory.ThreePrimeWindows

end
