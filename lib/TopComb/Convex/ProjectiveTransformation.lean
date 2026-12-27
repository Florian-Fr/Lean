module

public import TopComb.Convex.ProjectiveMap
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Determinant

/-!
# Projective transformations with given properties

Projective transformations are induced by linear automorphisms of `E × ℝ`, see
`TopComb.Convex.ProjectiveMap`. This module contains existence statements.

* `TopComb.exists_projectiveDenom_eq`: every affine function `g` that does not vanish identically is
  the denominator of a projective transformation, for instance of `x ↦ (x - p) / g x` with
  `g p ≠ 0`.
* `TopComb.exists_projective_of_disjoint`: **every hyperplane that does not meet a convex set `P`
  can be moved to infinity**: it is the set of zeros of the denominator of a projective
  transformation that is admissible for `P`.
* `TopComb.exists_projective_apply_eq`: a point `y` of the hyperplane can be sent to a given point
  at infinity `w`, that is, `T (y, 1) = (w, 0)`. Lines through `y` become parallel to `w`, see
  `TopComb.Convex.ProjectiveSubspace`.
* `TopComb.exists_projective_two_functionals`: if each of two affine functions `f` and `g` has a
  zero at which the other one does not vanish, there is a projective transformation `x ↦ x'` with
  `l x' = g x / (f x + g x)` for a given linear function `l ≠ 0`.
* `TopComb.bijective_projectiveBlock_iff_det`: in coordinates, the map
  `x ↦ (B x + z) / (a x + α)` comes from a bijective linear map if and only if the determinant of
  the block matrix `(B z; a α)` is not zero.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995,
  Section 2.6 and Exercise 2.17.
-/

public section

open Set Module

namespace TopComb

section Algebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The linear map `(x, t) ↦ (x - t p, g̃ (x, t))` is bijective if `g p ≠ 0`; here `g̃` is the
linear function on `E × ℝ` with `g̃ (x, 1) = g x`. -/
theorem bijective_projectiveBlock_of_ne_zero (g : E →ᵃ[ℝ] ℝ) {p : E} (hp : g p ≠ 0) :
    Function.Bijective (projectiveBlock LinearMap.id (-p) g.linear (g 0)) := by
  have hg : ∀ x, g x = g.linear x + g 0 := fun x => by
    have := g.map_vadd 0 x
    rwa [vadd_eq_add, vadd_eq_add, add_zero] at this
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, t⟩ h
    rw [projectiveBlock_apply, Prod.mk_eq_zero] at h
    obtain ⟨h1, h2⟩ := h
    simp only [LinearMap.id_apply, smul_neg, ← sub_eq_add_neg, sub_eq_zero] at h1 h2
    rw [h1, map_smul, smul_eq_mul, ← mul_add, ← hg, mul_eq_zero, or_iff_left hp] at h2
    rw [h1, h2, zero_smul, Prod.mk_zero_zero]
  · rintro ⟨y, s⟩
    refine ⟨(y + ((s - g.linear y) / g p) • p, (s - g.linear y) / g p), ?_⟩
    rw [projectiveBlock_apply]
    ext
    · simp
    · simp only [map_add, map_smul, smul_eq_mul, add_assoc, ← mul_add, ← hg]
      field_simp
      ring

/-- **Every affine function with a nonzero value is the denominator of a projective
transformation**, for instance of `x ↦ (x - p) / g x`, where `g p ≠ 0`. -/
theorem exists_projectiveDenom_eq (g : E →ᵃ[ℝ] ℝ) {p : E} (hp : g p ≠ 0) :
    ∃ T : (E × ℝ) ≃ₗ[ℝ] (E × ℝ),
      (∀ x, projectiveDenom (T : E × ℝ →ₗ[ℝ] E × ℝ) x = g x) ∧
        (∀ x, T (x, 1) = (x - p, g x)) ∧
          ∀ x, projectiveMap (T : E × ℝ →ₗ[ℝ] E × ℝ) x = (g x)⁻¹ • (x - p) := by
  have hT : ∀ x, projectiveBlock LinearMap.id (-p) g.linear (g 0) (x, 1) = (x - p, g x) := by
    intro x
    have := g.map_vadd 0 x
    rw [vadd_eq_add, vadd_eq_add, add_zero] at this
    rw [projectiveBlock_apply, this]
    simp [sub_eq_add_neg]
  refine ⟨LinearEquiv.ofBijective _ (bijective_projectiveBlock_of_ne_zero g hp),
    fun x => congrArg Prod.snd (hT x), hT, fun x => ?_⟩
  change (projectiveBlock LinearMap.id (-p) g.linear (g 0) (x, 1)).2⁻¹ •
    (projectiveBlock LinearMap.id (-p) g.linear (g 0) (x, 1)).1 = _
  rw [hT]

/-- An affine function without zeros on a convex set has constant sign on it. -/
theorem forall_pos_or_forall_neg_of_convex {P : Set E} (hP : Convex ℝ P) (g : E →ᵃ[ℝ] ℝ)
    (h : ∀ x ∈ P, g x ≠ 0) : (∀ x ∈ P, 0 < g x) ∨ ∀ x ∈ P, g x < 0 := by
  by_contra! hcon
  obtain ⟨⟨x, hx, hx0⟩, y, hy, hy0⟩ := hcon
  obtain ⟨z, hz, hz0⟩ := ((hP.affine_image g).ordConnected).out ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    ⟨hx0, hy0⟩
  exact h z hz hz0

/-- **A hyperplane that does not meet `P` can be moved to infinity** (G. M. Ziegler, *Lectures on
Polytopes*, Section 2.6). Let `P` be a nonempty convex set and let `g` be an affine function without
zeros on `P`. There is a projective transformation that is admissible for `P` and whose denominator
vanishes exactly at the zeros of `g`. -/
theorem exists_projective_of_disjoint {P : Set E} (hP : Convex ℝ P) (hne : P.Nonempty)
    (g : E →ᵃ[ℝ] ℝ) (h : ∀ x ∈ P, g x ≠ 0) :
    ∃ T : (E × ℝ) ≃ₗ[ℝ] (E × ℝ), P ⊆ projectiveDomain (T : E × ℝ →ₗ[ℝ] E × ℝ) ∧
      ∀ x, projectiveDenom (T : E × ℝ →ₗ[ℝ] E × ℝ) x = 0 ↔ g x = 0 := by
  obtain ⟨p, hp⟩ := hne
  rcases forall_pos_or_forall_neg_of_convex hP g h with hg | hg
  · obtain ⟨T, hT, -⟩ := exists_projectiveDenom_eq g (h p hp)
    exact ⟨T, fun x hx => by rw [mem_projectiveDomain, hT]; exact hg x hx, fun x => by rw [hT]⟩
  · obtain ⟨T, hT, -⟩ := exists_projectiveDenom_eq (-g) (p := p) (neg_ne_zero.2 (h p hp))
    refine ⟨T, fun x hx => ?_, fun x => ?_⟩
    · rw [mem_projectiveDomain, hT]
      exact neg_pos.2 (hg x hx)
    · rw [hT]
      exact neg_eq_zero

end Algebra

/-- **A point of the hyperplane at infinity can be prescribed.** Let `g` be an affine function with
`g p ≠ 0` and `g y = 0`, and let `w ≠ 0` be a vector. There is a projective transformation with the
denominator `g` whose linear map sends `(y, 1)` to `(w, 0)`: the lines through `y` are mapped to
lines with the direction `w`. -/
theorem exists_projective_apply_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E →ᵃ[ℝ] ℝ) {p y w : E} (hp : g p ≠ 0) (hy : g y = 0) (hw : w ≠ 0) :
    ∃ T : (E × ℝ) ≃ₗ[ℝ] (E × ℝ), (∀ x, projectiveDenom (T : E × ℝ →ₗ[ℝ] E × ℝ) x = g x) ∧
      T (y, 1) = (w, 0) := by
  obtain ⟨T, hT, hT1, -⟩ := exists_projectiveDenom_eq g hp
  have hne : y - p ≠ 0 := sub_ne_zero.2 fun h => hp (h ▸ hy)
  obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) hne hw
  refine ⟨T.trans (A.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ)), fun x => ?_, ?_⟩
  · exact hT x
  · rw [LinearEquiv.trans_apply, hT1, hy]
    exact Prod.ext hA rfl

/-! ### Prescribing numerator and denominator -/

section Finite

variable {W W' V : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  [AddCommGroup W'] [Module ℝ W'] [FiniteDimensional ℝ W'] [AddCommGroup V] [Module ℝ V]

/-- Two surjective linear maps from spaces of the same finite dimension to one space differ by a
linear isomorphism. -/
theorem exists_linearEquiv_comp_eq (h : finrank ℝ W = finrank ℝ W') {φ : W →ₗ[ℝ] V}
    {ψ : W' →ₗ[ℝ] V} (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) :
    ∃ T : W ≃ₗ[ℝ] W', ∀ w, ψ (T w) = φ w := by
  have hker : finrank ℝ φ.ker = finrank ℝ ψ.ker := by
    have h1 := φ.finrank_range_add_finrank_ker
    have h2 := ψ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hφ, finrank_top] at h1
    rw [LinearMap.range_eq_top.2 hψ, finrank_top] at h2
    omega
  obtain ⟨q, hq⟩ := φ.ker.exists_isCompl
  obtain ⟨q', hq'⟩ := ψ.ker.exists_isCompl
  let e := φ.equivProdOfSurjectiveOfIsCompl (φ.ker.projectionOnto q hq)
    (LinearMap.range_eq_top.2 hφ) (by simp) (by simpa using hq)
  let e' := ψ.equivProdOfSurjectiveOfIsCompl (ψ.ker.projectionOnto q' hq')
    (LinearMap.range_eq_top.2 hψ) (by simp) (by simpa using hq')
  refine ⟨(e.trans ((LinearEquiv.refl ℝ V).prodCongr (LinearEquiv.ofFinrankEq _ _ hker))).trans
    e'.symm, fun w => ?_⟩
  have h1 : ∀ w', ψ w' = (e' w').1 := fun w' => rfl
  rw [h1, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

end Finite

/-- **Numerator and denominator of a coordinate can be prescribed.** Let `f` and `g` be affine
functions on a finite-dimensional space such that `f p ≠ 0`, `g p = 0`, `g q ≠ 0` and `f q = 0` for
two points `p` and `q`, and let `l` be a nonzero linear function. There is a projective
transformation `x ↦ x'` with the denominator `f + g` and with `l x' = g x / (f x + g x)`. -/
theorem exists_projective_two_functionals {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (f g : E →ᵃ[ℝ] ℝ) {p q : E} (hfp : f p ≠ 0) (hgp : g p = 0)
    (hgq : g q ≠ 0) (hfq : f q = 0) {l : Dual ℝ E} (hl : l ≠ 0) :
    ∃ T : (E × ℝ) ≃ₗ[ℝ] (E × ℝ),
      (∀ x, projectiveDenom (T : E × ℝ →ₗ[ℝ] E × ℝ) x = f x + g x) ∧
        ∀ x, l (projectiveMap (T : E × ℝ →ₗ[ℝ] E × ℝ) x) = g x / (f x + g x) := by
  obtain ⟨f', hf'⟩ := exists_linearMap_apply_prod_one f
  obtain ⟨g', hg'⟩ := exists_linearMap_apply_prod_one g
  let φ : E × ℝ →ₗ[ℝ] ℝ × ℝ := g'.prod (f' + g')
  let ψ : E × ℝ →ₗ[ℝ] ℝ × ℝ := l.prodMap LinearMap.id
  have hφ1 : ∀ x, φ (x, 1) = (g x, f x + g x) := fun x =>
    Prod.ext (hg' x) (congrArg₂ (· + ·) (hf' x) (hg' x))
  have hφ : Function.Surjective φ := by
    rintro ⟨s, t⟩
    refine ⟨((t - s) / f p) • (p, 1) + (s / g q) • (q, 1), ?_⟩
    rw [map_add, map_smul, map_smul, hφ1, hφ1, hgp, hfq]
    ext
    · simp [hgq]
    · simp [hfp, hgq]
  have hψ : Function.Surjective ψ := by
    obtain ⟨v, hv⟩ : ∃ v, l v ≠ 0 := by
      by_contra! h
      exact hl (LinearMap.ext h)
    rintro ⟨s, t⟩
    exact ⟨((s / l v) • v, t), by simp [ψ, hv]⟩
  obtain ⟨T, hT⟩ := exists_linearEquiv_comp_eq rfl hφ hψ
  have h1 : ∀ x, l (T (x, 1)).1 = g x := fun x => by
    have := congrArg Prod.fst ((hT (x, 1)).trans (hφ1 x))
    exact this
  have h2 : ∀ x, (T (x, 1)).2 = f x + g x := fun x => by
    have := congrArg Prod.snd ((hT (x, 1)).trans (hφ1 x))
    exact this
  refine ⟨T, h2, fun x => ?_⟩
  have h3 : projectiveMap (T : E × ℝ →ₗ[ℝ] E × ℝ) x = (T (x, 1)).2⁻¹ • (T (x, 1)).1 := rfl
  rw [h3, map_smul, h1, h2, smul_eq_mul, inv_mul_eq_div]

/-! ### The determinant -/

/-- Adding a constant `z'` to a projective map does not change whether the linear map is
bijective. -/
theorem bijective_projectiveBlock_add_iff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (B : E →ₗ[ℝ] F) (z z' : F) (a : Dual ℝ E) (α : ℝ) :
    Function.Bijective (projectiveBlock (B + a.smulRight z') (z + α • z') a α) ↔
      Function.Bijective (projectiveBlock B z a α) := by
  let S : F × ℝ ≃ F × ℝ :=
    { toFun := fun w => (w.1 + w.2 • z', w.2)
      invFun := fun w => (w.1 - w.2 • z', w.2)
      left_inv := fun w => by simp
      right_inv := fun w => by simp }
  have h : projectiveBlock (B + a.smulRight z') (z + α • z') a α =
      S ∘ projectiveBlock B z a α := by
    funext w
    refine Prod.ext ?_ rfl
    change B w.1 + a w.1 • z' + w.2 • (z + α • z') =
      B w.1 + w.2 • z + (a w.1 + w.2 * α) • z'
    module
  rw [h, S.bijective.of_comp_iff']

/-- The affine hyperplane `{(x, t) | a x + α t = 1}` of `E × ℝ` is mapped bijectively onto `E` by
`(x, t) ↦ B x + t z + z'` if and only if the linear map with the blocks `B`, `z`, `a`, `α` is
bijective. -/
theorem bijOn_hyperplane_iff_bijective_projectiveBlock {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (B : E →ₗ[ℝ] E) (z z' : E) (a : Dual ℝ E) (α : ℝ) :
    BijOn (fun w : E × ℝ => B w.1 + w.2 • z + z') {w | a w.1 + α * w.2 = 1} univ ↔
      Function.Bijective (projectiveBlock B z a α) := by
  constructor
  · intro h
    have hinj : Function.Injective (projectiveBlock B z a α) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      rw [projectiveBlock_apply, Prod.mk_eq_zero] at hw
      obtain ⟨w₀, hw₀, -⟩ := h.surjOn (mem_univ 0)
      have hw₀' : a w₀.1 + α * w₀.2 = 1 := hw₀
      have h1 : w₀ + w ∈ {w : E × ℝ | a w.1 + α * w.2 = 1} := by
        change a (w₀.1 + w.1) + α * (w₀.2 + w.2) = 1
        rw [map_add]
        linear_combination hw₀' + hw.2
      refine add_eq_left.1 (h.injOn h1 hw₀ ?_)
      change B (w₀.1 + w.1) + (w₀.2 + w.2) • z + z' = B w₀.1 + w₀.2 • z + z'
      rw [map_add, add_smul, add_add_add_comm, hw.1, add_zero]
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  · intro h
    refine ⟨fun _ _ => mem_univ _, fun w hw w' hw' hww => h.1 ?_, fun y _ => ?_⟩
    · have h1 : a w.1 + α * w.2 = 1 := hw
      have h2 : a w'.1 + α * w'.2 = 1 := hw'
      rw [projectiveBlock_apply, projectiveBlock_apply]
      refine Prod.ext (add_right_cancel hww) ?_
      change a w.1 + w.2 * α = a w'.1 + w'.2 * α
      linear_combination h1 - h2
    · obtain ⟨w, hw⟩ := h.2 (y - z', 1)
      rw [projectiveBlock_apply, Prod.mk.injEq] at hw
      refine ⟨w, ?_, ?_⟩
      · change a w.1 + α * w.2 = 1
        linear_combination hw.2
      · change B w.1 + w.2 • z + z' = y
        rw [hw.1, sub_add_cancel]

section Determinant

variable {n : Type*} [Fintype n] [DecidableEq n]

open Matrix

/-- **The determinant condition** (G. M. Ziegler, *Lectures on Polytopes*, Section 2.6). The linear
map of `ℝ^n × ℝ` that induces the map `x ↦ (B x + z) / (a x + α)` is bijective if and only if the
determinant of the block matrix `(B z; a α)` is not zero. -/
theorem bijective_projectiveBlock_iff_det (B : Matrix n n ℝ) (z a : n → ℝ) (α : ℝ) :
    Function.Bijective (projectiveBlock (mulVecLin B) z (dotProductBilin ℝ ℝ a) α) ↔
      (fromBlocks B (replicateCol Unit z) (replicateRow Unit a) (of fun _ _ => α)).det ≠ 0 := by
  let M := fromBlocks B (replicateCol Unit z) (replicateRow Unit a) (of fun _ _ => α)
  let e : ((n ⊕ Unit) → ℝ) ≃ₗ[ℝ] (n → ℝ) × ℝ :=
    (LinearEquiv.sumArrowLequivProdArrow n Unit ℝ ℝ).trans
      ((LinearEquiv.refl ℝ _).prodCongr (LinearEquiv.funUnique Unit ℝ ℝ))
  have h : ∀ v, projectiveBlock (mulVecLin B) z (dotProductBilin ℝ ℝ a) α (e v) = e (M *ᵥ v) := by
    intro v
    have h1 : M *ᵥ v = _ := fromBlocks_mulVec _ _ _ _ v
    rw [h1]
    ext i
    · simp [e, mulVec, dotProduct, mul_comm]
    · simp [e, mulVec, dotProduct, mul_comm]
  have h2 : projectiveBlock (mulVecLin B) z (dotProductBilin ℝ ℝ a) α = e ∘ M.mulVec ∘ e.symm := by
    funext w
    have := h (e.symm w)
    rwa [e.apply_symm_apply] at this
  rw [h2, e.bijective.of_comp_iff', Function.Bijective.of_comp_iff _ e.symm.bijective]
  change _ ↔ M.det ≠ 0
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det]
  exact ⟨fun h => mulVec_injective_iff_isUnit.1 h.1,
    fun h => ⟨mulVec_injective_iff_isUnit.2 h, mulVec_surjective_iff_isUnit.2 h⟩⟩

end Determinant

end TopComb
