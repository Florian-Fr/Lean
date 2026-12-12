module

public import TopComb.Prescribable.Complex

@[expose] public section

/-!
# Radon pairs and convex hulls

Lemma 2.1 of arXiv:2509.07247: a pair `(S, T)` of disjoint index sets is Radon for points
`xᵢ ∈ ℝᵉ` if and only if `0 ∈ conv({(xᵢ, 1) | i ∈ S} ∪ {(−xᵢ, −1) | i ∈ T})`. The images of the
faces of `Δ_M` under the linear map `w ↦ ∑ wᵢ pᵢ` are the convex hulls of the corresponding
points.
-/

noncomputable section

open Finset TopComb

namespace FanCovering

variable {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The linear map `Δ_M → E`, `w ↦ ∑ wᵢ pᵢ`, for a general target `E`; `TopComb.affMap` is the
case `E = ℝᵉ`. Lemma 2.1 uses `E = ℝᵉ × ℝ`. -/
private def sumMap (p : Fin (M + 1) → E) (w : Fin (M + 1) → ℝ) : E := ∑ i, w i • p i

theorem mem_face_iff {σ : Finset (Fin (M + 1))} {w : Fin (M + 1) → ℝ} :
    w ∈ face σ ↔ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ i ∉ σ, w i = 0 := by
  refine ⟨fun ⟨⟨h0, h1⟩, hs⟩ => ⟨h0, h1, fun i hi => notMem_supp.1 fun h => hi (hs h)⟩,
    fun ⟨h0, h1, hs⟩ => ⟨⟨h0, h1⟩, fun i hi => ?_⟩⟩
  by_contra h
  exact mem_supp.1 hi (hs i h)

theorem sum_eq_sum_of_mem_face {σ : Finset (Fin (M + 1))} {w : Fin (M + 1) → ℝ}
    (hw : w ∈ face σ) {F : Type*} [AddCommMonoid F] [Module ℝ F] (g : Fin (M + 1) → F) :
    ∑ i, w i • g i = ∑ i ∈ σ, w i • g i :=
  (sum_subset (subset_univ σ) fun i _ hi => by rw [(mem_face_iff.1 hw).2.2 i hi, zero_smul]).symm

/-- The image of the face `σ` under `w ↦ ∑ wᵢ pᵢ` is the convex hull of `{pᵢ | i ∈ σ}`. -/
private theorem sumMap_image_face (p : Fin (M + 1) → E) (σ : Finset (Fin (M + 1))) :
    sumMap p '' face σ = convexHull ℝ (p '' σ) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨w, hw, rfl⟩
    have h1 : ∑ i ∈ σ, w i = 1 := by
      rw [← (mem_face_iff.1 hw).2.1]
      exact (sum_subset (subset_univ σ) fun i _ hi => (mem_face_iff.1 hw).2.2 i hi)
    rw [sumMap, sum_eq_sum_of_mem_face hw]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => (mem_face_iff.1 hw).1 i) h1
      fun i hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨i, hi, rfl⟩
      refine ⟨vertex i, ⟨vertex_mem_Simplex i, by rw [supp_vertex]; simpa using hi⟩, ?_⟩
      simp [sumMap, vertex]
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
      refine ⟨a • u + b • v, mem_face_iff.2 ⟨fun i => ?_, ?_, fun i hi => ?_⟩, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha ((mem_face_iff.1 hu).1 i))
          (mul_nonneg hb ((mem_face_iff.1 hv).1 i))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
          (mem_face_iff.1 hu).2.1, (mem_face_iff.1 hv).2.1, mul_one, hab]
      · simp [(mem_face_iff.1 hu).2.2 i hi, (mem_face_iff.1 hv).2.2 i hi]
      · simp only [sumMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
          sum_add_distrib, ← smul_sum]

variable {e : ℕ}

/-- **Lemma 2.1.** For disjoint index sets `S`, `T`, the convex hulls of `{xᵢ | i ∈ S}` and
`{xᵢ | i ∈ T}` meet if and only if `0 ∈ conv({(xᵢ, 1) | i ∈ S} ∪ {(−xᵢ, −1) | i ∈ T})`.
Lemma 2.1 of arXiv:2509.07247. -/
theorem lemma_2_1 (x : Fin (M + 1) → Fin e → ℝ) {S T : Finset (Fin (M + 1))}
    (hST : Disjoint S T) :
    (convexHull ℝ (x '' S) ∩ convexHull ℝ (x '' T)).Nonempty ↔
      ((0 : Fin e → ℝ), (0 : ℝ)) ∈ convexHull ℝ
        ((fun i => (x i, (1 : ℝ))) '' S ∪ (fun i => (-x i, (-1 : ℝ))) '' T) := by
  classical
  set y : Fin (M + 1) → (Fin e → ℝ) × ℝ := fun i => if i ∈ S then (x i, 1) else (-x i, -1)
  have hy : (fun i => (x i, (1 : ℝ))) '' S ∪ (fun i => (-x i, (-1 : ℝ))) '' T =
      y '' ↑(S ∪ T) := by
    ext q
    simp only [Set.mem_union, Set.mem_image, Finset.coe_union, y]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨i, Or.inl hi, by simp [Finset.mem_coe.1 hi]⟩
      · exact ⟨i, Or.inr hi, by simp [Finset.disjoint_right.1 hST (Finset.mem_coe.1 hi)]⟩
    · rintro ⟨i, hi | hi, rfl⟩
      · exact Or.inl ⟨i, hi, by simp [Finset.mem_coe.1 hi]⟩
      · exact Or.inr ⟨i, hi, by simp [Finset.disjoint_right.1 hST (Finset.mem_coe.1 hi)]⟩
  rw [hy, ← sumMap_image_face, ← sumMap_image_face,
    ← sumMap_image_face]
  -- the sum of `w • y` splits into its parts on `S` and on `T`
  have split : ∀ w ∈ face (S ∪ T), sumMap y w =
      (∑ i ∈ S, w i • x i - ∑ i ∈ T, w i • x i, ∑ i ∈ S, w i - ∑ i ∈ T, w i) := by
    intro w hw
    rw [sumMap, sum_eq_sum_of_mem_face hw, sum_union hST]
    have hS : ∑ i ∈ S, w i • y i = (∑ i ∈ S, w i • x i, ∑ i ∈ S, w i) := by
      rw [sum_congr rfl (fun i hi => show w i • y i = (w i • x i, w i) by simp [y, hi])]
      refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]
    have hT : ∑ i ∈ T, w i • y i = (-∑ i ∈ T, w i • x i, -∑ i ∈ T, w i) := by
      rw [sum_congr rfl (fun i hi => show w i • y i = (-(w i • x i), -w i) by
        simp [y, Finset.disjoint_right.1 hST hi])]
      refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]
    rw [hS, hT, Prod.mk_add_mk, sub_eq_add_neg, sub_eq_add_neg]
  constructor
  · rintro ⟨q, ⟨a, ha, haq⟩, ⟨b, hb, hbq⟩⟩
    have ha' := mem_face_iff.1 ha
    have hb' := mem_face_iff.1 hb
    have sa : ∑ i ∈ S, a i = 1 := by
      rw [← ha'.2.1]; exact sum_subset (subset_univ S) fun i _ hi => ha'.2.2 i hi
    have sb : ∑ i ∈ T, b i = 1 := by
      rw [← hb'.2.1]; exact sum_subset (subset_univ T) fun i _ hi => hb'.2.2 i hi
    have aT : ∀ i ∈ T, a i = 0 := fun i hi => ha'.2.2 i (Finset.disjoint_right.1 hST hi)
    have bS : ∀ i ∈ S, b i = 0 := fun i hi => hb'.2.2 i (Finset.disjoint_left.1 hST hi)
    set c : Fin (M + 1) → ℝ := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b with hcdef
    have hc : c ∈ face (S ∪ T) := mem_face_iff.2 ⟨fun i => by
        simp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have := ha'.1 i; have := hb'.1 i; positivity, by
        simp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
          ha'.2.1, hb'.2.1]; norm_num, fun i hi => by
        rw [Finset.mem_union, not_or] at hi
        simp [c, ha'.2.2 i hi.1, hb'.2.2 i hi.2]⟩
    have cS : ∀ i ∈ S, c i = (1 / 2 : ℝ) * a i := fun i hi => by simp [c, bS i hi]
    have cT : ∀ i ∈ T, c i = (1 / 2 : ℝ) * b i := fun i hi => by simp [c, aT i hi]
    refine ⟨c, hc, ?_⟩
    rw [split c hc]
    have e1 : ∑ i ∈ S, c i • x i = (1 / 2 : ℝ) • q := by
      rw [← haq, sumMap, sum_eq_sum_of_mem_face ha, smul_sum]
      exact sum_congr rfl fun i hi => by rw [cS i hi, mul_smul]
    have e2 : ∑ i ∈ T, c i • x i = (1 / 2 : ℝ) • q := by
      rw [← hbq, sumMap, sum_eq_sum_of_mem_face hb, smul_sum]
      exact sum_congr rfl fun i hi => by rw [cT i hi, mul_smul]
    have e3 : ∑ i ∈ S, c i = 1 / 2 := by
      rw [sum_congr rfl cS, ← mul_sum, sa, mul_one]
    have e4 : ∑ i ∈ T, c i = 1 / 2 := by
      rw [sum_congr rfl cT, ← mul_sum, sb, mul_one]
    rw [e1, e2, e3, e4, sub_self, sub_self]
  · rintro ⟨w, hw, hw0⟩
    rw [split w hw, Prod.mk.injEq, sub_eq_zero, sub_eq_zero] at hw0
    obtain ⟨hx, hs⟩ := hw0
    have hw' := mem_face_iff.1 hw
    have htot : ∑ i ∈ S, w i + ∑ i ∈ T, w i = 1 := by
      rw [← sum_union hST, ← hw'.2.1]
      exact sum_subset (subset_univ _) fun i _ hi => hw'.2.2 i hi
    have half : ∑ i ∈ S, w i = 1 / 2 := by linarith
    let a : Fin (M + 1) → ℝ := fun i => if i ∈ S then 2 * w i else 0
    let b : Fin (M + 1) → ℝ := fun i => if i ∈ T then 2 * w i else 0
    have ha : a ∈ face S := mem_face_iff.2 ⟨fun i => by
        simp only [a]; split_ifs <;> linarith [hw'.1 i], by
        simp only [a, sum_ite_mem, univ_inter, ← mul_sum, half]; norm_num,
      fun i hi => by simp [a, hi]⟩
    have hb : b ∈ face T := mem_face_iff.2 ⟨fun i => by
        simp only [b]; split_ifs <;> linarith [hw'.1 i], by
        simp only [b, sum_ite_mem, univ_inter, ← mul_sum, ← hs, half]; norm_num,
      fun i hi => by simp [b, hi]⟩
    refine ⟨sumMap x a, ⟨a, ha, rfl⟩, b, hb, ?_⟩
    calc sumMap x b = ∑ i ∈ T, b i • x i := sum_eq_sum_of_mem_face hb x
      _ = ∑ i ∈ T, (2 : ℝ) • (w i • x i) := sum_congr rfl fun i hi => by simp [b, hi, mul_smul]
      _ = ∑ i ∈ S, (2 : ℝ) • (w i • x i) := by rw [← smul_sum, ← smul_sum, hx]
      _ = ∑ i ∈ S, a i • x i := sum_congr rfl fun i hi => by simp [a, hi, mul_smul]
      _ = sumMap x a := (sum_eq_sum_of_mem_face ha x).symm

end FanCovering
