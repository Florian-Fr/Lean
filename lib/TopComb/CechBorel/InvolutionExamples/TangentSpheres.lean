module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TopComb.CechBorel.InvolutionExamples.QuaternionFrames
public import TopComb.CechBorel.InvolutionExamples.SkewInvolutions

/-!
# Smooth involutions on `Sⁿ × Sᵐ` with fixed point set `ℝP³`

Let `2 ≤ n ≤ m`. Let `x̂ ∈ ℝᵐ⁺¹` be the vector `x ∈ ℝⁿ⁺¹` followed by zeros, and let `s` be the
isometry which fixes the first three coordinates and changes the signs of the others. Then
`T(x, y) = (s x, s(y - 2⟨x̂, y⟩ x̂))` is a smooth involution on `Sⁿ × Sᵐ`. Its fixed points are the
orthonormal pairs `(x, y)` in `ℝ³`, that is, the unit tangent vectors of `S²`
(`TopComb.tangentInvolution_toMap_eq_self_iff`), and they form a space homeomorphic to `ℝP³`
(`TopComb.fixedTangentHomeomorph`).

This is an example of J. C. Su for case (3) of Theorem VII.8.1 of G. E. Bredon, *Introduction to
Compact Transformation Groups* (Academic Press, 1972), p. 413. With `m = n + k` the sphere bundle of
`τ ⊕ ε`, where `τ` is the tangent bundle of `Sⁿ` and `ε` the trivial bundle of rank `k + 1`, is
`Sⁿ × Sᵐ`: the normal vector at `x` and `k` further unit vectors are a frame of `ε`. The involution
is the differential of `s` on `τ` and `-1` on `ε`.

**Proof.** If `x = s x` and `y = s(y - 2⟨x̂, y⟩ x̂)`, then `⟨x̂, y⟩ = ⟨x̂, y⟩ - 2⟨x̂, y⟩`, hence
`⟨x̂, y⟩ = 0` and `y = s y`. The map `g ↦ (g i ḡ, g j ḡ)` of the unit quaternions to the orthonormal
pairs of imaginary quaternions is surjective, and `g` is determined up to its sign.
-/

@[expose] public section

noncomputable section

open Metric Module TauCeti
open scoped Manifold ContDiff RealInnerProductSpace Quaternion

namespace TopComb

variable {n m : ℕ}

/-- The isometry which fixes the first three coordinates and changes the signs of the others. -/
abbrev firstThree (k : ℕ) : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
  signIsometry fun i => (i : ℕ) < 3

theorem firstThree_initialIncl (h : n ≤ m) (x : EuclideanSpace ℝ (Fin n)) :
    firstThree m (initialIncl h x) = initialIncl h (firstThree n x) := by
  ext i
  rw [signIsometry_apply]
  rcases lt_or_ge (i : ℕ) n with hi | hi
  · rw [initialIncl_apply_of_lt h _ hi, initialIncl_apply_of_lt h _ hi, signIsometry_apply]
  · rw [initialIncl_apply_of_le h _ hi, initialIncl_apply_of_le h _ hi, neg_zero, ite_self]

section Reflection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem norm_sub_two_inner_smul {x : V} (hx : ‖x‖ = 1) (y : V) :
    ‖y - (2 * ⟪x, y⟫) • x‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, real_inner_smul_right,
    norm_smul, hx, Real.norm_eq_abs, mul_one, sq_abs, real_inner_comm]
  ring

theorem sub_two_inner_smul_sub {x : V} (hx : ‖x‖ = 1) (y : V) :
    (y - (2 * ⟪x, y⟫) • x) - (2 * ⟪x, y - (2 * ⟪x, y⟫) • x⟫) • x = y := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx]
  module

end Reflection

/-- The involution `T(x, y) = (s x, s(y - 2⟨x̂, y⟩ x̂))` on `S(ℝⁿ) × S(ℝᵐ)`, `n ≤ m`, where `s`
fixes the first three coordinates and changes the signs of the others. -/
def tangentInvolution (h : n ≤ m) :
    SkewInvolution (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) where
  base := firstThree n
  fibre x y := firstThree m (y - (2 * ⟪initialIncl h x, y⟫) • initialIncl h x)
  contDiff_base := (firstThree n).contDiff
  contDiff_fibre := by
    have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        initialIncl h p.1 := (initialIncl h).contDiff.comp contDiff_fst
    exact (firstThree m).contDiff.comp
      (contDiff_snd.sub ((contDiff_const.mul (h1.inner ℝ contDiff_snd)).smul h1))
  norm_base x hx := by rw [LinearIsometryEquiv.norm_map, hx]
  norm_fibre x y hx hy := by
    rw [LinearIsometryEquiv.norm_map, norm_sub_two_inner_smul (by rwa [LinearIsometry.norm_map]),
      hy]
  base_base x _ := signIsometry_signIsometry _ x
  fibre_fibre x y hx _ := by
    rw [← firstThree_initialIncl, LinearIsometryEquiv.inner_map_map, ← (firstThree m).map_smul,
      ← (firstThree m).map_sub,
      sub_two_inner_smul_sub (by rwa [LinearIsometry.norm_map]), signIsometry_signIsometry]

theorem tangentInvolution_base (h : n ≤ m) (x : EuclideanSpace ℝ (Fin n)) :
    (tangentInvolution h).base x = firstThree n x := rfl

theorem tangentInvolution_fibre (h : n ≤ m) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) : (tangentInvolution h).fibre x y =
      firstThree m (y - (2 * ⟪initialIncl h x, y⟫) • initialIncl h x) := rfl

/-- **The fixed points are the orthonormal pairs in `ℝ³`.** -/
theorem tangentInvolution_toMap_eq_self_iff (h : n ≤ m)
    (p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    (tangentInvolution h).toMap p = p ↔ (∀ i : Fin n, 3 ≤ (i : ℕ) → p.1.1 i = 0) ∧
      (∀ i : Fin m, 3 ≤ (i : ℕ) → p.2.1 i = 0) ∧ ⟪initialIncl h p.1.1, p.2.1⟫ = 0 := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := p
  rw [SkewInvolution.toMap_eq_self_iff, tangentInvolution_base, tangentInvolution_fibre]
  have hn : ∀ {k : ℕ} (z : EuclideanSpace ℝ (Fin k)),
      firstThree k z = z ↔ ∀ i : Fin k, 3 ≤ (i : ℕ) → z i = 0 := fun z =>
    (signIsometry_eq_self_iff _ z).trans (forall_congr' fun i => by rw [not_lt])
  have hx1 : ‖initialIncl h x‖ = 1 := by
    rw [LinearIsometry.norm_map, mem_sphere_zero_iff_norm.1 hx]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : firstThree m (initialIncl h x) = initialIncl h x := by
      rw [firstThree_initialIncl, h1]
    have h0 : ⟪initialIncl h x, y⟫ = 0 := by
      have h4 := congrArg (fun z => ⟪initialIncl h x, z⟫) h2
      have h5 : ⟪initialIncl h x, firstThree m (y - (2 * ⟪initialIncl h x, y⟫) • initialIncl h x)⟫ =
          ⟪initialIncl h x, y - (2 * ⟪initialIncl h x, y⟫) • initialIncl h x⟫ := by
        conv_lhs => rw [← h3, LinearIsometryEquiv.inner_map_map, h3]
      simp only [h5, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx1] at h4
      linarith
    refine ⟨(hn x).1 h1, (hn y).1 ?_, h0⟩
    simpa [h0] using h2
  · rintro ⟨h1, h2, h0⟩
    refine ⟨(hn x).2 h1, ?_⟩
    change firstThree m (y - (2 * ⟪initialIncl h x, y⟫) • initialIncl h x) = y
    rw [show ⟪initialIncl h x, y⟫ = 0 from h0, mul_zero, zero_smul, sub_zero]
    exact (hn y).2 h2

/-! ### The orthonormal pairs in `ℝ³` -/

/-- The point of `S(ℝᵏ)`, `k ≥ 3`, given by an imaginary quaternion of norm one. -/
def imSphere (h : 3 ≤ n) (u : ℍ[ℝ]) (hu : u.re = 0) (hu1 : ‖u‖ = 1) :
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨initialIncl h (imCoord u), mem_sphere_zero_iff_norm.2 (by
    rw [LinearIsometry.norm_map, norm_imCoord hu, hu1])⟩

/-- The unit quaternion given by a point of `S³`. -/
def sphereQuat (x : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) : ℍ[ℝ] :=
  Quaternion.linearIsometryEquivTuple.symm x

theorem norm_sphereQuat (x : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :
    ‖sphereQuat x‖ = 1 :=
  (LinearIsometryEquiv.norm_map _ _).trans (norm_eq_of_mem_sphere x)

theorem continuous_sphereQuat : Continuous sphereQuat :=
  Quaternion.linearIsometryEquivTuple.symm.continuous.comp continuous_subtype_val

theorem sphereQuat_neg (x : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :
    sphereQuat (-x) = -sphereQuat x := map_neg _ _

theorem sphereQuat_injective : Function.Injective sphereQuat := fun _ _ h =>
  Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective h)

theorem exists_sphereQuat_eq {g : ℍ[ℝ]} (hg : ‖g‖ = 1) : ∃ x, sphereQuat x = g :=
  ⟨⟨Quaternion.linearIsometryEquivTuple g, mem_sphere_zero_iff_norm.2 (by
    rw [LinearIsometryEquiv.norm_map, hg])⟩, LinearIsometryEquiv.symm_apply_apply _ _⟩

/-- The map `g ↦ (g i ḡ, g j ḡ)` of `S³` to the orthonormal pairs in `ℝ³`. -/
def frameMap (hn : 3 ≤ n) (hm : 3 ≤ m) (x : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
  (imSphere hn (sphereQuat x * quatI * star (sphereQuat x)) (re_conj _ _ rfl)
      ((norm_conj (norm_sphereQuat x) _).trans norm_quatI),
    imSphere hm (sphereQuat x * quatJ * star (sphereQuat x)) (re_conj _ _ rfl)
      ((norm_conj (norm_sphereQuat x) _).trans norm_quatJ))

theorem continuous_frameMap (hn : 3 ≤ n) (hm : 3 ≤ m) : Continuous (frameMap hn hm) := by
  have h : ∀ u : ℍ[ℝ], Continuous fun x => imCoord (sphereQuat x * u * star (sphereQuat x)) :=
    fun u => continuous_imCoord.comp
      ((continuous_sphereQuat.mul continuous_const).mul
        (continuous_star.comp continuous_sphereQuat))
  exact (((initialIncl hn).continuous.comp (h _)).subtype_mk _).prodMk
    (((initialIncl hm).continuous.comp (h _)).subtype_mk _)

theorem frameMap_eq_iff (hn : 3 ≤ n) (hm : 3 ≤ m)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :
    frameMap hn hm x = frameMap hn hm y ↔ y = x ∨ y = -x := by
  constructor
  · intro h
    have key : ∀ {u : ℍ[ℝ]}, u.re = 0 → ∀ {k : ℕ} (hk : 3 ≤ k),
        initialIncl hk (imCoord (sphereQuat x * u * star (sphereQuat x))) =
          initialIncl hk (imCoord (sphereQuat y * u * star (sphereQuat y))) →
        sphereQuat x * u * star (sphereQuat x) = sphereQuat y * u * star (sphereQuat y) :=
      fun hu _ hk h => by
        rw [← imQuat_imCoord (re_conj (sphereQuat x) _ hu),
          ← imQuat_imCoord (re_conj (sphereQuat y) _ hu), (initialIncl hk).injective h]
    rcases eq_or_eq_neg_of_conj_eq (norm_sphereQuat x) (norm_sphereQuat y)
      (key rfl hn (Subtype.ext_iff.1 (Prod.ext_iff.1 h).1))
      (key rfl hm (Subtype.ext_iff.1 (Prod.ext_iff.1 h).2)) with h | h
    · exact .inl (sphereQuat_injective h)
    · exact .inr (sphereQuat_injective (h.trans (sphereQuat_neg x).symm))
  · rintro (rfl | rfl)
    · rfl
    · simp only [frameMap, sphereQuat_neg, star_neg, neg_mul, mul_neg, neg_neg]

theorem range_frameMap (hn : 3 ≤ n) (h : n ≤ m) : Set.range (frameMap hn (hn.trans h)) =
    {p | (tangentInvolution h).toMap p = p} := by
  have hI : ∀ (z : EuclideanSpace ℝ (Fin 3)),
      initialIncl h (initialIncl hn z) = initialIncl (hn.trans h) z := fun z => by
    ext i
    rcases lt_or_ge (i : ℕ) 3 with hi | hi
    · rw [initialIncl_apply_of_lt h _ (hi.trans_le hn), initialIncl_apply_of_lt hn _ hi,
        initialIncl_apply_of_lt _ _ hi]
    · rw [initialIncl_apply_of_le (hn.trans h) _ hi]
      rcases lt_or_ge (i : ℕ) n with hi' | hi'
      · rw [initialIncl_apply_of_lt h _ hi', initialIncl_apply_of_le hn _ hi]
      · rw [initialIncl_apply_of_le h _ hi']
  ext p
  refine Iff.trans ?_ (tangentInvolution_toMap_eq_self_iff h p).symm
  rw [← mem_range_initialIncl_iff hn, ← mem_range_initialIncl_iff (hn.trans h)]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ?_⟩
    change ⟪initialIncl h (initialIncl hn _), initialIncl (hn.trans h) _⟫ = 0
    rw [hI, LinearIsometry.inner_map_map, ← imQuat.inner_map_map, imQuat_imCoord (re_conj _ _ rfl),
      imQuat_imCoord (re_conj _ _ rfl), inner_conj (norm_sphereQuat x), Quaternion.inner_def]
    simp [quatI, quatJ]
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩, h0⟩
    obtain ⟨g, hg, hgu, hgv⟩ := exists_conj_i_j_eq (re_imQuat u) (re_imQuat v)
      (by rw [imQuat.norm_map, ← (initialIncl hn).norm_map, hu, norm_eq_of_mem_sphere p.1])
      (by rw [imQuat.norm_map, ← (initialIncl (hn.trans h)).norm_map, hv,
        norm_eq_of_mem_sphere p.2])
      (by rw [imQuat.inner_map_map, ← (initialIncl (hn.trans h)).inner_map_map, ← hI, hu, hv, h0])
    obtain ⟨x, rfl⟩ := exists_sphereQuat_eq hg
    refine ⟨x, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change initialIncl hn (imCoord _) = _
      rw [hgu, imCoord_imQuat, hu]
    · change initialIncl (hn.trans h) (imCoord _) = _
      rw [hgv, imCoord_imQuat, hv]

/-- **The fixed point set is `ℝP³`.** -/
def fixedTangentHomeomorph (hn : 3 ≤ n) (h : n ≤ m) :
    RealProjectiveSpace 3 ≃ₜ {p | (tangentInvolution h).toMap p = p} :=
  quotientHomeomorphRangeEq (RealProjectiveSpace.isQuotientMap_mk 3) (frameMap hn (hn.trans h))
    (continuous_frameMap _ _)
    (fun x y => by
      rw [frameMap_eq_iff, RealProjectiveSpace.mk_eq_mk_iff]
      exact or_congr eq_comm ⟨fun h => by rw [h, neg_neg], fun h => by rw [h, neg_neg]⟩)
    (range_frameMap hn h)

end TopComb
