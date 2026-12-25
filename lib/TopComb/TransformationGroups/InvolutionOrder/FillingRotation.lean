module

public import TopComb.Cech.DoubleCoverTrivial
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-!
# Rotations by a right angle in a field of planes

Let `V` be a euclidean space and `P ⊆ V` a plane. Two linearly independent vectors `p, q ∈ P` give
the map

`v ↦ (⟨p, v⟩ q - ⟨q, v⟩ p) / a`, `a² = |p|² |q|² - ⟨p, q⟩²`,

the rotation of `P` by a right angle, extended by `0` to the orthogonal complement
(`TopComb.planeRot`). It depends only on the orientation of `P`, up to a sign
(`TopComb.IsPlaneRot.eq_or_eq_neg`), so the rotations of a continuous field of planes form a double
cover of the base. If all double covers of the base are trivial, then there is a continuous field of
rotations; this is the case `R(x) = {± rotation of P_x}` of `TopComb.exists_continuous_choice`.
-/

noncomputable section

open Set Topology Filter

open scoped InnerProductSpace

namespace TopComb

/-- **Continuous choices of a sign**: let every double cover of `X` be trivial and let
`R(x) = {a, -a}`, `a ≠ -a`, be sets of a topological group `M` such that locally there is a
continuous map `y ↦ a(y) ∈ R(y)`. Then there is a continuous map `A` on `X` with `A(x) ∈ R(x)`. -/
theorem exists_continuous_choice {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [T2Space M]
    [AddGroup M] [ContinuousNeg M] (hX : Cech.TrivialDoubleCoversOn (univ : Set X)) {R : X → Set M}
    (hR : ∀ x, ∀ a ∈ R x, ∀ b ∈ R x, a = b ∨ a = -b) (hneg : ∀ x, ∀ a ∈ R x, -a ∈ R x ∧ a ≠ -a)
    (hloc : ∀ x, ∃ a : X → M, ∀ᶠ y in 𝓝 x, ContinuousAt a y ∧ a y ∈ R y) :
    ∃ A : X → M, Continuous A ∧ ∀ x, A x ∈ R x := by
  classical
  choose a ha using hloc
  have hself : ∀ x, a x x ∈ R x := fun x => (ha x).self_of_nhds.2
  let t : X → X → ZMod 2 := fun x y => if a x y = a y y then 0 else 1
  have htt : ∀ x, t x x = 0 := fun x => ite_eq_left rfl
  -- the relative sign of two local choices is locally constant
  have hsgn : ∀ x y, ContinuousAt (a x) y → a x y ∈ R y → ∀ᶠ z in 𝓝 y, a x z ∈ R z →
      (a x z = a y z ↔ a x y = a y y) := fun x y hc hm => by
    have hy := (ha y).self_of_nhds
    rcases hR y _ hm _ hy.2 with h | h
    · have h1 : a x y ≠ -a y y := h ▸ (hneg y _ hm).2
      filter_upwards [(hc.ne_iff_eventually_ne hy.1.neg).1 h1, ha y] with z hz hz' hzm
      exact iff_of_true ((hR z _ hzm _ hz'.2).resolve_right hz) h
    · have h1 : a x y ≠ a y y := fun h' => (hneg y _ hy.2).2 (h'.symm.trans h)
      filter_upwards [(hc.ne_iff_eventually_ne hy.1).1 h1] with z hz hzm
      exact iff_of_false hz h1
  have ht : Cech.IsSheetData univ t := fun x _ => by
    filter_upwards [ha x, eventually_eventually_nhds.2 (ha x)] with y hy hy'
    filter_upwards [hsgn x y hy.1 hy.2, hy', ha y] with z hz hz' hzy
    have h1 := hz hz'.2
    rw [htt, sub_zero]
    by_cases h2 : a x y = a y y
    · have h3 := h1.2 h2
      simp only [t, h3, h2, sub_self, ite_true]
    · have h3 : a x z ≠ a y z := fun h => h2 (h1.1 h)
      have h4 := (hR z _ hz'.2 _ hzy.2).resolve_left h3
      rcases hR z _ hzy.2 _ (hself z) with h5 | h5
      · have h6 : a x z ≠ a z z := h5 ▸ h3
        simp only [t, h5, h6, h2, ite_true, ite_false, sub_zero]
      · have h6 : a x z = a z z := by rw [h4, h5, neg_neg]
        have h7 : a y z ≠ a z z := fun h => h3 (h6.trans h.symm)
        simp only [t, h6, h7, h2, ite_true, ite_false]
        decide
  obtain ⟨m, hm⟩ := hX t ht
  let A : X → M := fun y => if m y = 0 then a y y else -a y y
  refine ⟨A, continuous_iff_continuousAt.2 fun x => ?_, fun x => ?_⟩
  · have hx := (ha x).self_of_nhds.1
    have h2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    have key : ∀ᶠ y in 𝓝 x, A y = if m x = 0 then a x y else -a x y := by
      filter_upwards [hm x (mem_univ x), ha x] with y hy hy'
      rw [htt, zero_add] at hy
      by_cases h : a x y = a y y
      · have h3 : t x y = 0 := ite_eq_left h
        rw [h3, zero_add] at hy
        simp only [A, hy, h]
      · have h3 : t x y = 1 := ite_eq_right h
        have h4 := (hR y _ hy'.2 _ (hself y)).resolve_left h
        rw [h3] at hy
        rw [← hy]
        rcases h2 (m y) with h5 | h5
        · simp [A, h5, h4]
        · have h6 : (1 + 1 : ZMod 2) = 0 := by decide
          simp [A, h5, h6, h4]
    refine ContinuousAt.congr ?_ (key.mono fun _ h => h.symm)
    by_cases h : m x = 0
    · simpa only [h, ite_true] using hx
    · simp only [h, ite_false]
      exact hx.neg
  · by_cases h : m x = 0
    · simpa only [A, h, ite_true] using hself x
    · simpa only [A, h, ite_false] using (hneg x _ (hself x)).1

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The square of the area of the parallelogram of two vectors. -/
def gramDet (p q : V) : ℝ := ‖p‖ ^ 2 * ‖q‖ ^ 2 - ⟪p, q⟫_ℝ ^ 2

/-- **The rotation of the plane of** `p, q` by a right angle, `0` on the orthogonal complement. -/
def planeRot (p q : V) : V →L[ℝ] V :=
  (√(gramDet p q))⁻¹ • ((innerSL ℝ p).smulRight q - (innerSL ℝ q).smulRight p)

theorem planeRot_apply (p q v : V) :
    planeRot p q v = (√(gramDet p q))⁻¹ • (⟪p, v⟫_ℝ • q - ⟪q, v⟫_ℝ • p) := rfl

theorem gramDet_nonneg (p q : V) : 0 ≤ gramDet p q := by
  have h := real_inner_mul_inner_self_le p q
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  rw [gramDet, sq ⟪p, q⟫_ℝ]
  linarith

theorem planeRot_planeRot {p q : V} (h : gramDet p q ≠ 0) (a b : ℝ) :
    planeRot p q (planeRot p q (a • p + b • q)) = -(a • p + b • q) := by
  have h1 : (√(gramDet p q))⁻¹ * (√(gramDet p q))⁻¹ * gramDet p q = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (gramDet_nonneg p q), inv_mul_cancel₀ h]
  have hc := real_inner_comm p q
  simp only [planeRot_apply, inner_smul_right, inner_sub_right, inner_add_right,
    real_inner_self_eq_norm_sq, hc]
  set r := (√(gramDet p q))⁻¹
  have h2 : r * r * (‖p‖ ^ 2 * ‖q‖ ^ 2 - ⟪p, q⟫_ℝ ^ 2) = 1 := h1
  match_scalars
  · linear_combination -b * h2
  · linear_combination -a * h2

/-- The rotation of another basis of the same plane. -/
theorem planeRot_eq_or_eq_neg {p q : V} (a b c d : ℝ) (h : a * d - b * c ≠ 0) :
    planeRot (a • p + b • q) (c • p + d • q) = planeRot p q ∨
      planeRot (a • p + b • q) (c • p + d • q) = -planeRot p q := by
  have hc := real_inner_comm p q
  have h1 : gramDet (a • p + b • q) (c • p + d • q) = (a * d - b * c) ^ 2 * gramDet p q := by
    simp only [gramDet, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hc]
    ring
  have h2 : ∀ v, ⟪a • p + b • q, v⟫_ℝ • (c • p + d • q) - ⟪c • p + d • q, v⟫_ℝ • (a • p + b • q) =
      (a * d - b * c) • (⟪p, v⟫_ℝ • q - ⟪q, v⟫_ℝ • p) := fun v => by
    simp only [inner_add_left, real_inner_smul_left]
    module
  have h3 : √(gramDet (a • p + b • q) (c • p + d • q)) = |a * d - b * c| * √(gramDet p q) := by
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rcases abs_choice (a * d - b * c) with h4 | h4
  · left
    ext1 v
    rw [planeRot_apply, planeRot_apply, h2, h3, smul_smul, h4, mul_inv, mul_right_comm,
      inv_mul_cancel₀ h, one_mul]
  · right
    ext1 v
    rw [neg_apply, planeRot_apply, planeRot_apply, h2, h3, smul_smul, h4, mul_inv, mul_right_comm,
      inv_neg, neg_mul, inv_mul_cancel₀ h, neg_mul, one_mul, neg_smul]

/-- **The rotations of a plane** `P` by a right angle, extended by `0`. -/
def IsPlaneRot (P : Submodule ℝ V) (A : V →L[ℝ] V) : Prop :=
  ∃ p ∈ P, ∃ q ∈ P, gramDet p q ≠ 0 ∧ A = planeRot p q

section Plane

variable {P : Submodule ℝ V} (hP : Module.finrank ℝ P = 2)

include hP

/-- Two vectors of a plane with nonzero Gram determinant are a basis. -/
theorem exists_eq_add_of_gramDet_ne_zero {p q v : V} (hp : p ∈ P) (hq : q ∈ P)
    (h : gramDet p q ≠ 0) (hv : v ∈ P) : ∃ a b : ℝ, v = a • p + b • q := by
  have hli : LinearIndependent ℝ ![(⟨p, hp⟩ : P), ⟨q, hq⟩] := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h0 : a • p + b • q = 0 := congrArg Subtype.val hab
    have e1 : a * ‖p‖ ^ 2 + b * ⟪p, q⟫_ℝ = 0 := by
      have := congrArg (fun u => ⟪p, u⟫_ℝ) h0
      simpa [inner_add_right, real_inner_smul_right] using this
    have e2 : a * ⟪p, q⟫_ℝ + b * ‖q‖ ^ 2 = 0 := by
      have := congrArg (fun u => ⟪q, u⟫_ℝ) h0
      simpa [inner_add_right, real_inner_smul_right, real_inner_comm p q] using this
    constructor
    · refine (mul_eq_zero.1 (?_ : a * gramDet p q = 0)).resolve_right h
      rw [gramDet]
      linear_combination ‖q‖ ^ 2 * e1 - ⟪p, q⟫_ℝ * e2
    · refine (mul_eq_zero.1 (?_ : b * gramDet p q = 0)).resolve_right h
      rw [gramDet]
      linear_combination ‖p‖ ^ 2 * e2 - ⟪p, q⟫_ℝ * e1
  have : FiniteDimensional ℝ P := FiniteDimensional.of_finrank_pos (by rw [hP]; exact two_pos)
  have hs := hli.span_eq_top_of_card_eq_finrank' (by rw [hP]; rfl)
  have h1 : (⟨v, hv⟩ : P) ∈ Submodule.span ℝ (range ![(⟨p, hp⟩ : P), ⟨q, hq⟩]) := by
    rw [hs]
    trivial
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
    singleton_union, Submodule.mem_span_pair] at h1
  obtain ⟨a, b, h2⟩ := h1
  exact ⟨a, b, (congrArg Subtype.val h2).symm⟩

/-- A plane has a rotation: that of an orthonormal basis. -/
theorem exists_gramDet_ne_zero : ∃ p ∈ P, ∃ q ∈ P, gramDet p q ≠ 0 := by
  have : FiniteDimensional ℝ P := FiniteDimensional.of_finrank_pos (by rw [hP]; exact two_pos)
  let b := (stdOrthonormalBasis ℝ P).reindex (finCongr hP)
  refine ⟨b 0, (b 0).2, b 1, (b 1).2, ?_⟩
  have h0 : ‖(b 0 : V)‖ = 1 := b.orthonormal.1 0
  have h1 : ‖(b 1 : V)‖ = 1 := b.orthonormal.1 1
  have h2 : ⟪(b 0 : V), b 1⟫_ℝ = 0 := b.orthonormal.2 (by decide)
  rw [gramDet, h0, h1, h2]
  norm_num

variable {A A' : V →L[ℝ] V}

theorem IsPlaneRot.apply_apply (h : IsPlaneRot P A) {v : V} (hv : v ∈ P) : A (A v) = -v := by
  obtain ⟨p, hp, q, hq, h0, rfl⟩ := h
  obtain ⟨a, b, rfl⟩ := exists_eq_add_of_gramDet_ne_zero hP hp hq h0 hv
  exact planeRot_planeRot h0 a b

/-- **A plane has two rotations** by a right angle. -/
theorem IsPlaneRot.eq_or_eq_neg (h : IsPlaneRot P A) (h' : IsPlaneRot P A') : A = A' ∨ A = -A' := by
  obtain ⟨p, hp, q, hq, h0, rfl⟩ := h'
  obtain ⟨p', hp', q', hq', h0', rfl⟩ := h
  obtain ⟨a, b, rfl⟩ := exists_eq_add_of_gramDet_ne_zero hP hp hq h0 hp'
  obtain ⟨c, d, rfl⟩ := exists_eq_add_of_gramDet_ne_zero hP hp hq h0 hq'
  refine planeRot_eq_or_eq_neg a b c d fun h1 => h0' ?_
  have hc := real_inner_comm p q
  have h2 : gramDet (a • p + b • q) (c • p + d • q) = (a * d - b * c) ^ 2 * gramDet p q := by
    simp only [gramDet, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hc]
    ring
  rw [h2, h1]
  ring

theorem IsPlaneRot.ne_neg (h : IsPlaneRot P A) : A ≠ -A := fun h1 => by
  obtain ⟨p, hp, q, -, h0, -⟩ := id h
  have h2 : ∀ v, A v = 0 := fun v => by
    have h3 : (2 : ℝ) • A v = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.2 (congrArg (· v) h1)
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  have h3 := h.apply_apply hP hp
  rw [h2, zero_eq_neg] at h3
  exact h0 (by simp [gramDet, h3])

/-- The plane is spanned by each nonzero vector and its image under the rotation. -/
theorem IsPlaneRot.exists_eq_add (h : IsPlaneRot P A) {v w : V} (hv : v ∈ P) (hv0 : v ≠ 0)
    (hw : w ∈ P) : ∃ a b : ℝ, w = a • v + b • A v := by
  have hAv : A v ∈ P := by
    obtain ⟨p, hp, q, hq, h0, rfl⟩ := h
    exact P.smul_mem _ (P.sub_mem (P.smul_mem _ hq) (P.smul_mem _ hp))
  have hinner : ⟪v, A v⟫_ℝ = 0 := by
    obtain ⟨p, hp, q, hq, h0, rfl⟩ := h
    rw [planeRot_apply, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm p v, real_inner_comm q v]
    ring
  have hAv0 : A v ≠ 0 := fun h1 => hv0 (by
    have h2 := h.apply_apply hP hv
    rwa [h1, map_zero, zero_eq_neg] at h2)
  refine exists_eq_add_of_gramDet_ne_zero hP hv hAv ?_ hw
  rw [gramDet, hinner, zero_pow two_ne_zero, sub_zero]
  exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 hv0)) (pow_ne_zero 2
    (norm_ne_zero_iff.2 hAv0))

omit hP in
theorem IsPlaneRot.neg (h : IsPlaneRot P A) : IsPlaneRot P (-A) := by
  obtain ⟨p, hp, q, hq, h0, rfl⟩ := h
  have h1 : gramDet q p = gramDet p q := by
    rw [gramDet, gramDet, real_inner_comm, mul_comm]
  refine ⟨q, hq, p, hp, h1 ▸ h0, ?_⟩
  ext1 v
  rw [neg_apply, planeRot_apply, planeRot_apply, h1, ← smul_neg, neg_sub]

end Plane

/-- The rotation depends continuously on the basis. -/
theorem ContinuousAt.planeRot {X : Type*} [TopologicalSpace X] {p q : X → V} {x : X}
    (hp : ContinuousAt p x) (hq : ContinuousAt q x) (h : gramDet (p x) (q x) ≠ 0) :
    ContinuousAt (fun y => TopComb.planeRot (p y) (q y)) x := by
  have h1 : ContinuousAt (fun y => gramDet (p y) (q y)) x :=
    ((hp.norm.pow 2).mul (hq.norm.pow 2)).sub ((hp.inner hq).pow 2)
  have h2 : √(gramDet (p x) (q x)) ≠ 0 :=
    (Real.sqrt_pos.2 ((gramDet_nonneg _ _).lt_of_ne' h)).ne'
  have h3 : ∀ {f g : X → V}, ContinuousAt f x → ContinuousAt g x →
      ContinuousAt (fun y => (innerSL ℝ (f y)).smulRight (g y)) x := fun {f g} hf hg =>
    ((ContinuousLinearMap.smulRightL ℝ V V).continuous.continuousAt.comp
      ((innerSL ℝ).continuous.continuousAt.comp hf)).clm_apply hg
  exact (h1.sqrt.inv₀ h2).smul ((h3 hp hq).sub (h3 hq hp))

end TopComb
