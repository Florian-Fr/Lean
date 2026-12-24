module

public import PaperLib.LinearAlgebra.QuadraticForm.HurwitzRadon
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TopComb.CechBorel.InvolutionExamples.SkewInvolutions

/-!
# Smooth involutions on `Sⁿ × Sᵐ` whose fixed point set consists of two spheres

Let `2 ^ Φ(n)` divide `b - a`, where `Φ(n)` is the number of the integers `1 ≤ i ≤ n` which are
congruent to `0`, `1`, `2` or `4` modulo `8`, and `0 ≤ a, b ≤ m + 1`. Then there are orthogonal
maps `φ(x)` of `ℝᵐ⁺¹`, depending smoothly on `x ∈ Sⁿ`, with `φ(τ x) = φ(x)⁻¹` for
`τ(x₀, x₁, …, x_n) = (x₀, -x₁, …, -x_n)`, such that `φ(e₀)` is the identity on the first `a`
coordinates and `-1` on the others, and `φ(-e₀)` is the identity on the first `b` coordinates and
`-1` on the others (`TopComb.exists_twoSpheresInvolution`). The smooth involution
`T(x, y) = (τ x, φ(x) y)` on `Sⁿ × Sᵐ` has the fixed point set `{e₀} × S^{a-1} ∪ {-e₀} × S^{b-1}`
(`TopComb.fixedTwoSpheresHomeomorph`).

**Proof.** Let `a ≤ b` and `d = b - a`. By the theorem of Hurwitz and Radon there are orthogonal
skew maps `J₁, …, J_n` of `ℝᵈ` with `J_i² = -1` and `J_i J_k = -J_k J_i` for `i ≠ k`. The maps
`ψ(x) = x₀ + ∑ x_i J_i` satisfy `ψ(τ x) ψ(x) = |x|²` and are orthogonal for `|x| = 1`. Let `φ(x)` be
the sum of the identity of the first `a` coordinates, of `-ψ(x)` on the following `d` coordinates
and of `-1` on the other coordinates. For `b ≤ a` one takes `φ(-x)`.

This is case (5) of the examples in Section VII.8 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), p. 415. The book obtains the maps `φ` from the proof
of Theorem VI.11.6 and an approximation by smooth maps.
-/

@[expose] public section

noncomputable section

open Metric Module
open TauCeti (adamsCliffordExp IsHurwitzRadonFamily)
open scoped Manifold ContDiff RealInnerProductSpace

namespace TopComb

/-! ### Orthogonal maps from Hurwitz–Radon families -/

section Family

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  (J : Fin n → V →ₗ[ℝ] V)

/-- The linear map `x₀ + ∑ x_i J_i`. -/
def cliffordMap (x : EuclideanSpace ℝ (Fin (n + 1))) (v : V) : V :=
  x 0 • v + ∑ i, x i.succ • J i v

variable {J} (hJ : IsHurwitzRadonFamily n J)

include hJ

theorem sum_smul_sum_smul (c : Fin n → ℝ) (v : V) :
    ∑ i, c i • J i (∑ j, c j • J j v) = -((∑ i, c i ^ 2) • v) := by
  have h : ∀ i, c i • J i (∑ j, c j • J j v) = ∑ j, (c i * c j) • J i (J j v) := fun i => by
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_smul]
  have hs : (∑ i, ∑ j, (c i * c j) • J i (J j v)) + ∑ i, ∑ j, (c i * c j) • J i (J j v) =
      -((2 * ∑ i, c i ^ 2) • v) := by
    conv_lhs => enter [2]; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_smul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp),
      hJ.sq_eq_neg i v]
    · module
    · rw [mul_comm (c j), ← smul_add, hJ.anticomm hj.symm v, smul_zero]
  rw [Finset.sum_congr rfl fun i _ => h i]
  have h2 : (2 : ℝ) • ∑ i, ∑ j, (c i * c j) • J i (J j v) =
      (2 : ℝ) • -((∑ i, c i ^ 2) • v) := by
    rw [two_smul, hs]
    module
  exact smul_right_injective _ (two_ne_zero' ℝ) h2

/-- `ψ(τ x) ψ(x) = |x|²` for `ψ(x) = x₀ + ∑ x_i J_i`. -/
theorem cliffordMap_cliffordMap (x : EuclideanSpace ℝ (Fin (n + 1))) (v : V) :
    cliffordMap J (signIsometry (· = 0) x) (cliffordMap J x v) = ‖x‖ ^ 2 • v := by
  have h0 : signIsometry (· = 0) x 0 = x 0 := by rw [signIsometry_apply, ite_eq_left rfl]
  have hs : ∀ i : Fin n, signIsometry (· = 0) x i.succ = -x i.succ := fun i => by
    rw [signIsometry_apply, ite_eq_right i.succ_ne_zero]
  have h := sum_smul_sum_smul hJ (fun i => x i.succ) v
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, cliffordMap, h0,
    Finset.sum_congr rfl fun i _ => by rw [hs i, cliffordMap, map_add, map_smul]]
  simp only [neg_smul, smul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib, h]
  rw [cliffordMap, smul_add, Finset.smul_sum,
    Finset.sum_congr rfl fun i _ => smul_comm (x 0) (x i.succ) (J i v)]
  module

theorem inner_cliffordMap (x : EuclideanSpace ℝ (Fin (n + 1))) (v w : V) :
    ⟪cliffordMap J x v, w⟫ = ⟪v, cliffordMap J (signIsometry (· = 0) x) w⟫ := by
  have h0 : signIsometry (· = 0) x 0 = x 0 := by rw [signIsometry_apply, ite_eq_left rfl]
  rw [cliffordMap, cliffordMap, h0, inner_add_left, inner_add_right, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [signIsometry_apply, ite_eq_right i.succ_ne_zero, real_inner_smul_left, real_inner_smul_right,
    hJ.skew_adjoint]
  ring

theorem norm_cliffordMap (x : EuclideanSpace ℝ (Fin (n + 1))) (v : V) :
    ‖cliffordMap J x v‖ = ‖x‖ * ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [← real_inner_self_eq_norm_sq, inner_cliffordMap hJ, cliffordMap_cliffordMap hJ,
    real_inner_smul_right, real_inner_self_eq_norm_sq, mul_pow]

omit hJ in
theorem isLinearMap_cliffordMap (x : EuclideanSpace ℝ (Fin (n + 1))) :
    IsLinearMap ℝ (cliffordMap J x) where
  map_add v w := by
    simp only [cliffordMap, map_add, smul_add, Finset.sum_add_distrib]
    abel
  map_smul c v := by
    simp only [cliffordMap, map_smul, smul_add, Finset.smul_sum]
    rw [smul_comm]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => smul_comm _ _ _)

omit hJ in
theorem cliffordMap_neg (x : EuclideanSpace ℝ (Fin (n + 1))) (v : V) :
    cliffordMap J x (-v) = -cliffordMap J x v := by
  simp only [cliffordMap, map_neg, smul_neg, Finset.sum_neg_distrib, neg_add]

end Family

/-- The coordinates of `ℝᵏ` are smooth functions. -/
theorem contDiff_euclideanCoord {k : ℕ} (i : Fin k) :
    ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin k) => y i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).contDiff

theorem contDiff_cliffordMap {n d : ℕ}
    (J : Fin n → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin d) =>
      cliffordMap J p.1 p.2 := by
  have hc : ∀ i, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin d) =>
      p.1 i := fun i => (contDiff_euclideanCoord _).comp contDiff_fst
  exact ((hc 0).smul contDiff_snd).add (ContDiff.sum fun i _ => (hc i.succ).smul
    ((J i).toContinuousLinearMap.contDiff.comp contDiff_snd))

/-! ### The orthogonal maps on `ℝᵐ⁺¹` -/

section Middle

variable {n a d M : ℕ} (h : a + d ≤ M)

/-- The projection of `ℝᴹ` to the coordinates `a, …, a + d - 1`. -/
def middleProj : EuclideanSpace ℝ (Fin M) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun y := WithLp.toLp 2 fun j => y ⟨a + j, (Nat.add_lt_add_left j.2 a).trans_le h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem middleProj_apply (y : EuclideanSpace ℝ (Fin M)) (j : Fin d) :
    middleProj h y j = y ⟨a + j, (Nat.add_lt_add_left j.2 a).trans_le h⟩ := rfl

theorem sum_sq_middle (y : EuclideanSpace ℝ (Fin M)) :
    ∑ i, y i ^ 2 = ∑ j, middleProj h y j ^ 2 +
      ∑ i : Fin M, if a ≤ (i : ℕ) ∧ (i : ℕ) < a + d then 0 else y i ^ 2 := by
  have h1 : ∑ j, middleProj h y j ^ 2 =
      ∑ i : Fin M, if a ≤ (i : ℕ) ∧ (i : ℕ) < a + d then y i ^ 2 else 0 := by
    refine Finset.sum_of_injOn (fun j : Fin d => ⟨a + j, (Nat.add_lt_add_left j.2 a).trans_le h⟩)
      (fun j _ j' _ hj => Fin.ext (Nat.add_left_cancel (Fin.ext_iff.1 hj))) (fun _ _ => by simp)
      (fun i _ hi => ite_eq_right fun hk => hi ?_) fun j _ => ?_
    · exact ⟨⟨i - a, by omega⟩, by simp, Fin.ext (Nat.add_sub_cancel' hk.1)⟩
    · rw [ite_eq_left ⟨Nat.le_add_right a j, Nat.add_lt_add_left j.2 a⟩, middleProj_apply]
  rw [h1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

variable (J : Fin n → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))

/-- The map of `ℝᴹ` which is the identity on the first `a` coordinates, `-(x₀ + ∑ x_i J_i)` on the
following `d` coordinates, and `-1` on the other coordinates. -/
def twoSpheresMap (x : EuclideanSpace ℝ (Fin (n + 1))) (y : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 fun i => if hi : a ≤ (i : ℕ) ∧ (i : ℕ) < a + d then
    -cliffordMap J x (middleProj h y) ⟨i - a, Nat.sub_lt_left_of_lt_add hi.1 hi.2⟩
    else if (i : ℕ) < a then y i else -y i

theorem twoSpheresMap_apply_middle (x : EuclideanSpace ℝ (Fin (n + 1)))
    (y : EuclideanSpace ℝ (Fin M)) {i : Fin M} (hi : a ≤ (i : ℕ) ∧ (i : ℕ) < a + d) :
    twoSpheresMap h J x y i =
      -cliffordMap J x (middleProj h y) ⟨i - a, Nat.sub_lt_left_of_lt_add hi.1 hi.2⟩ :=
  dite_eq_left hi

theorem twoSpheresMap_apply_outer (x : EuclideanSpace ℝ (Fin (n + 1)))
    (y : EuclideanSpace ℝ (Fin M)) {i : Fin M} (hi : ¬(a ≤ (i : ℕ) ∧ (i : ℕ) < a + d)) :
    twoSpheresMap h J x y i = if (i : ℕ) < a then y i else -y i :=
  dite_eq_right hi

theorem middleProj_twoSpheresMap (x : EuclideanSpace ℝ (Fin (n + 1)))
    (y : EuclideanSpace ℝ (Fin M)) :
    middleProj h (twoSpheresMap h J x y) = -cliffordMap J x (middleProj h y) := by
  ext j
  rw [middleProj_apply, twoSpheresMap_apply_middle h J x y
    ⟨Nat.le_add_right a j, Nat.add_lt_add_left j.2 a⟩, PiLp.neg_apply]
  exact congrArg (fun j => -(cliffordMap J x (middleProj h y)) j)
    (Fin.ext (Nat.add_sub_cancel_left a j))

theorem isLinearMap_twoSpheresMap (x : EuclideanSpace ℝ (Fin (n + 1))) :
    IsLinearMap ℝ (twoSpheresMap h J x) where
  map_add v w := by
    ext i
    rw [PiLp.add_apply]
    by_cases hi : a ≤ (i : ℕ) ∧ (i : ℕ) < a + d
    · simp only [twoSpheresMap_apply_middle h J _ _ hi, map_add,
        (isLinearMap_cliffordMap x).map_add, PiLp.add_apply, neg_add]
    · simp only [twoSpheresMap_apply_outer h J _ _ hi, PiLp.add_apply]
      split_ifs
      exacts [rfl, neg_add _ _]
  map_smul c v := by
    ext i
    rw [PiLp.smul_apply]
    by_cases hi : a ≤ (i : ℕ) ∧ (i : ℕ) < a + d
    · simp only [twoSpheresMap_apply_middle h J _ _ hi, map_smul,
        (isLinearMap_cliffordMap x).map_smul, PiLp.smul_apply, smul_neg]
    · simp only [twoSpheresMap_apply_outer h J _ _ hi, PiLp.smul_apply]
      split_ifs
      exacts [rfl, (smul_neg _ _).symm]

theorem contDiff_twoSpheresMap :
    ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin M) =>
      twoSpheresMap h J p.1 p.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  by_cases hi : a ≤ (i : ℕ) ∧ (i : ℕ) < a + d
  · simp only [twoSpheresMap_apply_middle h J _ _ hi]
    exact ((contDiff_euclideanCoord _).comp ((contDiff_cliffordMap J).comp
      (contDiff_fst.prodMk ((middleProj h).toContinuousLinearMap.contDiff.comp contDiff_snd)))).neg
  · simp only [twoSpheresMap_apply_outer h J _ _ hi]
    split_ifs
    · exact (contDiff_euclideanCoord _).comp contDiff_snd
    · exact ((contDiff_euclideanCoord _).comp contDiff_snd).neg

variable {J} (hJ : IsHurwitzRadonFamily n J)

include hJ

theorem norm_twoSpheresMap {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : ‖x‖ = 1)
    (y : EuclideanSpace ℝ (Fin M)) : ‖twoSpheresMap h J x y‖ = ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, sum_sq_middle h,
    sum_sq_middle h y, ← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq,
    middleProj_twoSpheresMap, norm_neg, norm_cliffordMap hJ, hx, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rfl
  · rw [twoSpheresMap_apply_outer h J x y hi]
    split_ifs
    exacts [rfl, neg_sq _]

theorem twoSpheresMap_twoSpheresMap {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : ‖x‖ = 1)
    (y : EuclideanSpace ℝ (Fin M)) :
    twoSpheresMap h J (signIsometry (· = 0) x) (twoSpheresMap h J x y) = y := by
  ext i
  by_cases hi : a ≤ (i : ℕ) ∧ (i : ℕ) < a + d
  · rw [twoSpheresMap_apply_middle h J _ _ hi, middleProj_twoSpheresMap, cliffordMap_neg,
      cliffordMap_cliffordMap hJ, hx, one_pow, one_smul, PiLp.neg_apply, neg_neg, middleProj_apply]
    exact congrArg y (Fin.ext (Nat.add_sub_cancel' hi.1))
  · rw [twoSpheresMap_apply_outer h J _ _ hi, twoSpheresMap_apply_outer h J _ _ hi]
    split_ifs
    exacts [rfl, neg_neg _]

omit hJ

theorem twoSpheresMap_of_succ_eq_zero (x : EuclideanSpace ℝ (Fin (n + 1)))
    (hx : ∀ i : Fin n, x i.succ = 0) (y : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    twoSpheresMap h J x y i = if (i : ℕ) < a then y i else
      if (i : ℕ) < a + d then -(x 0 * y i) else -y i := by
  by_cases hi : a ≤ (i : ℕ) ∧ (i : ℕ) < a + d
  · rw [twoSpheresMap_apply_middle h J _ _ hi, ite_eq_right hi.1.not_gt, ite_eq_left hi.2,
      cliffordMap, Finset.sum_eq_zero fun i _ => by rw [hx i, zero_smul], add_zero,
      PiLp.smul_apply, middleProj_apply, smul_eq_mul]
    exact congrArg (fun j => -(x 0 * y j)) (Fin.ext (Nat.add_sub_cancel' hi.1))
  · rw [twoSpheresMap_apply_outer h J _ _ hi]
    split_ifs
    exacts [rfl, by omega, rfl]

end Middle

/-! ### The involutions -/

/-- **Smooth families of orthogonal maps with given values at two points.** If `2 ^ Φ(n)` divides
`b - a` and `a, b ≤ M`, then there are orthogonal maps `φ(x)` of `ℝᴹ`, `x ∈ Sⁿ`, depending smoothly
on `x`, with `φ(τ x) = φ(x)⁻¹` for `τ(x₀, x₁, …, x_n) = (x₀, -x₁, …, -x_n)`, such that `φ(e₀)` is
the identity on the first `a` coordinates and `-1` on the others, and `φ(-e₀)` is the identity on
the first `b` coordinates and `-1` on the others. -/
theorem exists_twoSpheresInvolution {n M a b : ℕ} (ha : a ≤ M) (hb : b ≤ M)
    (h : (2 : ℤ) ^ adamsCliffordExp n ∣ (b : ℤ) - a) :
    ∃ D : SkewInvolution (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin M)),
      (∀ x, D.base x = signIsometry (· = 0) x) ∧
      (∀ x, ‖x‖ = 1 → ∃ φ : EuclideanSpace ℝ (Fin M) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin M),
        ∀ y, φ y = D.fibre x y) ∧
      (∀ x, ‖x‖ = 1 → ∀ y, D.fibre (D.base x) (D.fibre x y) = y) ∧
      (∀ y, D.fibre (EuclideanSpace.single 0 1) y = signIsometry (fun i => (i : ℕ) < a) y) ∧
      ∀ y, D.fibre (-EuclideanSpace.single 0 1) y = signIsometry (fun i => (i : ℕ) < b) y := by
  wlog hab : a ≤ b generalizing a b
  · obtain ⟨D, h1, h2, h5, h3, h4⟩ := this hb ha ((dvd_neg.2 h).trans (by rw [neg_sub])) (by omega)
    refine ⟨{ base := D.base
              fibre x y := D.fibre (-x) y
              contDiff_base := D.contDiff_base
              contDiff_fibre := D.contDiff_fibre.comp (contDiff_fst.neg.prodMk contDiff_snd)
              norm_base := D.norm_base
              norm_fibre x y hx := D.norm_fibre _ y (by rwa [norm_neg])
              base_base := D.base_base
              fibre_fibre x y hx hy := by
                have := D.fibre_fibre (-x) y (by rwa [norm_neg]) hy
                rwa [h1, map_neg, ← h1] at this }, h1, fun x hx => h2 _ (by rwa [norm_neg]),
              fun x hx y => ?_, h4,
              fun y => ?_⟩
    · have := h5 (-x) (by rwa [norm_neg]) y
      rwa [h1, map_neg, ← h1] at this
    change D.fibre (- -_) y = _
    rw [neg_neg, h3]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hd : 2 ^ adamsCliffordExp n ∣ d := by
    rw [Nat.cast_add, add_sub_cancel_left] at h
    exact_mod_cast h
  obtain ⟨J, hJ⟩ : ∃ J : Fin n → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d),
      IsHurwitzRadonFamily n J := by
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · refine ⟨fun _ => 0, TauCeti.isHurwitzRadonFamily_iff.2 ⟨fun _ _ _ => ?_,
        fun _ _ => Subsingleton.elim _ _, fun _ _ _ _ => Subsingleton.elim _ _⟩⟩
      simp
    · exact HurwitzRadon.exists_isHurwitzRadonFamily_of_lt_radonHurwitz hd0
        ((TauCeti.two_pow_adamsCliffordExp_dvd_iff hd0.ne' n).1 hd)
  refine ⟨{ base := signIsometry (· = 0)
            fibre := twoSpheresMap hb J
            contDiff_base := (signIsometry _).contDiff
            contDiff_fibre := contDiff_twoSpheresMap hb J
            norm_base x hx := by rw [LinearIsometryEquiv.norm_map, hx]
            norm_fibre x y hx hy := by rw [norm_twoSpheresMap hb hJ hx, hy]
            base_base x _ := signIsometry_signIsometry _ x
            fibre_fibre x y hx _ := twoSpheresMap_twoSpheresMap hb hJ hx y },
    fun _ => rfl, fun x hx => ?_, fun x hx y => twoSpheresMap_twoSpheresMap hb hJ hx y,
    fun y => ?_, fun y => ?_⟩
  · exact ⟨LinearIsometry.toLinearIsometryEquiv
      ⟨(isLinearMap_twoSpheresMap hb J x).mk' _, norm_twoSpheresMap hb hJ hx⟩ rfl, fun _ => rfl⟩
  · ext i
    refine (twoSpheresMap_of_succ_eq_zero hb _ (fun i => ?_) y i).trans ?_
    · simp
    · rw [signIsometry_apply]
      split_ifs <;> simp
  · ext i
    refine (twoSpheresMap_of_succ_eq_zero hb _ (fun i => ?_) y i).trans ?_
    · simp
    · rw [signIsometry_apply]
      split_ifs <;> first | omega | simp

/-- A unit vector of `ℝⁿ⁺¹` with `τ x = x`, `τ(x₀, x₁, …, x_n) = (x₀, -x₁, …, -x_n)`, is one of the
vectors `±e₀`. -/
theorem eq_single_or_eq_neg_single {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : ‖x‖ = 1)
    (h : signIsometry (· = 0) x = x) :
    x = EuclideanSpace.single 0 1 ∨ x = -EuclideanSpace.single 0 1 := by
  have h0 := (signIsometry_eq_self_iff _ x).1 h
  have hs : x = x 0 • EuclideanSpace.single 0 1 := by
    ext i
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · rw [h0 i hi]
      simp [hi]
  rw [hs, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at hx
  rcases eq_or_eq_neg_of_abs_eq hx with h1 | h1 <;> rw [h1] at hs
  · exact .inl (by rw [hs, one_smul])
  · exact .inr (by rw [hs, neg_one_smul])

section Fixed

variable {n m a b : ℕ}
  {D : SkewInvolution (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin m))}
  (ha : a ≤ m) (hb : b ≤ m)
  (h1 : ∀ x, D.base x = signIsometry (· = 0) x)
  (h3 : ∀ y, D.fibre (EuclideanSpace.single 0 1) y = signIsometry (fun i => (i : ℕ) < a) y)
  (h4 : ∀ y, D.fibre (-EuclideanSpace.single 0 1) y = signIsometry (fun i => (i : ℕ) < b) y)

include h1 h3 h4 in
/-- The fixed points of the involution are the points `(e₀, y)` with `y_i = 0` for `i ≥ a` and
`(-e₀, y)` with `y_i = 0` for `i ≥ b`. -/
theorem twoSpheres_toMap_eq_self_iff
    (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    D.toMap p = p ↔
      ((p.1 : EuclideanSpace ℝ (Fin (n + 1))) = EuclideanSpace.single 0 1 ∧
        ∀ i : Fin m, a ≤ i → (p.2 : EuclideanSpace ℝ (Fin m)) i = 0) ∨
      (p.1 : EuclideanSpace ℝ (Fin (n + 1))) = -EuclideanSpace.single 0 1 ∧
        ∀ i : Fin m, b ≤ i → (p.2 : EuclideanSpace ℝ (Fin m)) i = 0 := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := p
  rw [D.toMap_eq_self_iff, h1]
  have he : signIsometry (· = 0) (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) =
      EuclideanSpace.single 0 1 :=
    (signIsometry_eq_self_iff _ _).2 fun i hi => by simp [hi]
  constructor
  · rintro ⟨hx1, hy1⟩
    rcases eq_single_or_eq_neg_single (mem_sphere_zero_iff_norm.1 hx) hx1 with rfl | rfl
    · refine .inl ⟨rfl, fun i hi => ?_⟩
      exact (signIsometry_eq_self_iff _ y).1 ((h3 y).symm.trans hy1) i hi.not_gt
    · refine .inr ⟨rfl, fun i hi => ?_⟩
      exact (signIsometry_eq_self_iff _ y).1 ((h4 y).symm.trans hy1) i hi.not_gt
  · rintro (⟨rfl, hy1⟩ | ⟨rfl, hy1⟩)
    · exact ⟨he, (h3 y).trans ((signIsometry_eq_self_iff _ y).2 fun i hi => hy1 i (not_lt.1 hi))⟩
    · exact ⟨(map_neg _ _).trans (congrArg _ he),
        (h4 y).trans ((signIsometry_eq_self_iff _ y).2 fun i hi => hy1 i (not_lt.1 hi))⟩

/-- The inclusion of `S^{a-1}` in `S^{m-1}` as the sphere of the first `a` coordinates. -/
def sphereInitialIncl (h : a ≤ m) (z : sphere (0 : EuclideanSpace ℝ (Fin a)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
  ⟨initialIncl h z, mem_sphere_zero_iff_norm.2
    (((initialIncl h).norm_map _).trans (norm_eq_of_mem_sphere z))⟩

theorem continuous_sphereInitialIncl (h : a ≤ m) : Continuous (sphereInitialIncl h) :=
  ((initialIncl h).continuous.comp continuous_subtype_val).subtype_mk _

theorem injective_sphereInitialIncl (h : a ≤ m) : Function.Injective (sphereInitialIncl h) :=
  fun _ _ hz => Subtype.ext ((initialIncl h).injective (Subtype.ext_iff.1 hz))

theorem mem_range_sphereInitialIncl_iff (h : a ≤ m) (y : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    y ∈ Set.range (sphereInitialIncl h) ↔
      ∀ i : Fin m, a ≤ i → (y : EuclideanSpace ℝ (Fin m)) i = 0 := by
  rw [← mem_range_initialIncl_iff h]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, hz⟩
    refine ⟨⟨z, mem_sphere_zero_iff_norm.2 ?_⟩, Subtype.ext hz⟩
    rw [← (initialIncl h).norm_map, hz, norm_eq_of_mem_sphere y]

/-- The point `e₀` of `Sⁿ`. -/
def firstPole (n : ℕ) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- **The fixed point set is the disjoint union of two spheres.** The fixed point set of the
involution `T(x, y) = (τ x, φ(x) y)` on `Sⁿ × S^{m-1}` is homeomorphic to `S^{a-1} + S^{b-1}`. -/
def fixedTwoSpheresHomeomorph :
    sphere (0 : EuclideanSpace ℝ (Fin a)) 1 ⊕ sphere (0 : EuclideanSpace ℝ (Fin b)) 1 ≃ₜ
      {p | D.toMap p = p} :=
  homeomorphRangeEq (Sum.elim (fun z => (firstPole n, sphereInitialIncl ha z))
      fun z => (-firstPole n, sphereInitialIncl hb z))
    ((continuous_const.prodMk (continuous_sphereInitialIncl ha)).sumElim
      (continuous_const.prodMk (continuous_sphereInitialIncl hb)))
    (Function.Injective.sumElim
      (fun _ _ h => injective_sphereInitialIncl ha (Prod.ext_iff.1 h).2)
      (fun _ _ h => injective_sphereInitialIncl hb (Prod.ext_iff.1 h).2)
      fun _ _ h => ne_neg_of_mem_unit_sphere ℝ (firstPole n) (Prod.ext_iff.1 h).1)
    (by
      ext p
      refine Iff.trans ?_ (twoSpheres_toMap_eq_self_iff h1 h3 h4 p).symm
      rw [Set.Sum.elim_range, Set.mem_union, ← mem_range_sphereInitialIncl_iff ha,
        ← mem_range_sphereInitialIncl_iff hb]
      refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
      · rintro ⟨z, rfl⟩
        exact ⟨rfl, z, rfl⟩
      · rintro ⟨h, z, hz⟩
        exact ⟨z, Prod.ext (Subtype.ext h.symm) hz⟩
      · rintro ⟨z, rfl⟩
        exact ⟨rfl, z, rfl⟩
      · rintro ⟨h, z, hz⟩
        exact ⟨z, Prod.ext (Subtype.ext h.symm) hz⟩)

end Fixed

end TopComb
