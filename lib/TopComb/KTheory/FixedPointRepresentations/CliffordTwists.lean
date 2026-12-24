module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.RingTheory.Complex
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.Trace.RestrictScalars
public import TopComb.KTheory.FixedPointRepresentations.CliffordMatrices
public import TopComb.KTheory.FixedPointRepresentations.SphereTwists

@[expose] public section

/-!
# Twists of `S^{2n} × S^N` given by Clifford matrices

Let `χ` be a character of the group `G`, which acts on `ℂⁿ × ℝ` by `g (z, s) = (χ(g) z, s)`. For
every integral polynomial `Q` and all large `N` there is a twist (`TopComb.SphereTwist`) of
`ℂⁿ × ℝ` and `ℝ^{N + 1}` such that the difference of the characters of `G` on `ℝ^{N + 1}` over the
poles `(0, 1)` and `(0, -1)` is

`2 Re ((1 - χ(g))^{n + 1} Q(χ(g)))`

(`TopComb.exists_sphereTwist`). It is given by the unitary matrices of
`TopComb.CliffordMatrices.cocycle` on a subspace `ℂ^m ⊆ ℝ^{N + 1}` and by the identity on the
orthogonal complement.

These statements are used for Exercise VI.8 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (p. 367).
-/

noncomputable section

open Function Module Matrix
open scoped ComplexConjugate ContDiff RealInnerProductSpace

namespace TopComb

/-! ### Coordinates of the first factor -/

section Coordinates

/-- **Euclidean spaces of equal dimensions** are isometric. -/
theorem nonempty_linearIsometryEquiv_of_finrank_eq {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (h : finrank ℝ V = finrank ℝ W) : Nonempty (V ≃ₗᵢ[ℝ] W) :=
  ⟨((stdOrthonormalBasis ℝ V).reindex (finCongr h)).repr.trans (stdOrthonormalBasis ℝ W).repr.symm⟩

/-- **Coordinates on a Euclidean space of dimension `2 n + 1`**: it is the space `ℂⁿ × ℝ` with the
rotations `(z, s) ↦ (t z, s)`, `t` in the circle group. -/
structure RotationCoordinates (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (n : ℕ) where
  /-- The complex coordinates. -/
  coord : V →L[ℝ] (Fin n → ℂ)
  /-- The real coordinate. -/
  height : V →L[ℝ] ℝ
  sum_eq : ∀ v, ∑ j, coord v j * conj (coord v j) + (height v : ℂ) ^ 2 = (‖v‖ : ℂ) ^ 2
  ext_coord : ∀ v w, coord v = coord w → height v = height w → v = w
  /-- The rotations. -/
  rotation : Circle → V →L[ℝ] V
  coord_rotation : ∀ t v, coord (rotation t v) = fun j => (t : ℂ) * coord v j
  height_rotation : ∀ t v, height (rotation t v) = height v
  /-- The pole `(0, 1)`. -/
  pole : V
  coord_pole : coord pole = 0
  height_pole : height pole = 1

theorem nonempty_rotationCoordinates (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (n : ℕ) [Fact (finrank ℝ V = 2 * n + 1)] : Nonempty (RotationCoordinates V n) := by
  have hV : finrank ℝ V = 2 * n + 1 := Fact.out
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ (2 * n)
  let W := WithLp 2 (EuclideanSpace ℂ (Fin n) × ℝ)
  have hW : finrank ℝ W = 2 * n + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℂ (Fin n) × ℝ)).finrank_eq, finrank_prod,
      finrank_real_of_complex, finrank_euclideanSpace_fin, finrank_self]
  obtain ⟨L⟩ := nonempty_linearIsometryEquiv_of_finrank_eq (hV.trans hW.symm)
  let Z : V →ₗ[ℝ] (Fin n → ℂ) :=
    { toFun := fun v => (L v).fst.ofLp
      map_add' := fun v w => by rw [map_add]; rfl
      map_smul' := fun r v => by rw [map_smul]; rfl }
  let S : V →ₗ[ℝ] ℝ :=
    { toFun := fun v => (L v).snd
      map_add' := fun v w => by rw [map_add]; rfl
      map_smul' := fun r v => by rw [map_smul]; rfl }
  let R (t : Circle) : V →ₗ[ℝ] V :=
    { toFun := fun v => L.symm (WithLp.toLp 2 ((t : ℂ) • (L v).fst, (L v).snd))
      map_add' := fun v w => by
        rw [← map_add, map_add, WithLp.add_fst, smul_add]; rfl
      map_smul' := fun r v => by
        rw [← map_smul, map_smul, WithLp.smul_fst, smul_comm]; rfl }
  have hR (t : Circle) (v : V) : L (R t v) = WithLp.toLp 2 ((t : ℂ) • (L v).fst, (L v).snd) :=
    L.apply_symm_apply _
  have hP := L.apply_symm_apply (WithLp.toLp 2 (0, 1))
  exact ⟨{
    coord := LinearMap.toContinuousLinearMap Z
    height := LinearMap.toContinuousLinearMap S
    sum_eq := fun v => by
      have h1 := WithLp.prod_norm_sq_eq_of_L2 (L v)
      rw [L.norm_map, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at h1
      refine Eq.trans ?_ ((congrArg Complex.ofReal h1.symm).trans (Complex.ofReal_pow _ _))
      rw [Complex.ofReal_add, Complex.ofReal_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) (Complex.ofReal_pow _ _).symm
      exact (Complex.mul_conj' _).trans (Complex.ofReal_pow _ _).symm
    ext_coord := fun v w h1 h2 => L.injective (WithLp.ofLp_injective 2 (Prod.ext
      (WithLp.ofLp_injective 2 h1) h2))
    rotation := fun t => LinearMap.toContinuousLinearMap (R t)
    coord_rotation := fun t v => congrArg (fun w : W => w.fst.ofLp) (hR t v)
    height_rotation := fun t v => by
      change (L (R t v)).snd = (L v).snd
      rw [hR]
      rfl
    pole := L.symm (WithLp.toLp 2 (0, 1))
    coord_pole := congrArg (fun w : W => w.fst.ofLp) hP
    height_pole := congrArg (fun w : W => w.snd) hP }⟩

namespace RotationCoordinates

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  (r : RotationCoordinates V n)

theorem norm_rotation (t : Circle) (v : V) : ‖r.rotation t v‖ = ‖v‖ := by
  have h := r.sum_eq (r.rotation t v)
  rw [r.height_rotation, r.coord_rotation] at h
  have h1 : (‖r.rotation t v‖ : ℂ) ^ 2 = (‖v‖ : ℂ) ^ 2 := by
    rw [← h, ← r.sum_eq v]
    refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_mul, mul_mul_mul_comm, CliffordMatrices.circle_mul_conj, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h1)

/-- The representation of `G` on `ℂⁿ × ℝ` given by a character. -/
def rot {G : Type} [Group G] (χ : G →* Circle) : G →* (V →L[ℝ] V) where
  toFun g := r.rotation (χ g)
  map_one' := ContinuousLinearMap.ext fun v => r.ext_coord _ _ (by
    rw [r.coord_rotation]; funext j; simp) (r.height_rotation _ _)
  map_mul' g h := ContinuousLinearMap.ext fun v => r.ext_coord _ _ (by
    change _ = r.coord (r.rotation _ (r.rotation _ v))
    rw [r.coord_rotation, r.coord_rotation, r.coord_rotation]
    funext j
    rw [map_mul, Circle.coe_mul, mul_assoc]) (by
    change _ = r.height (r.rotation _ (r.rotation _ v))
    rw [r.height_rotation, r.height_rotation, r.height_rotation])

theorem norm_pole : ‖r.pole‖ = 1 := by
  have h := r.sum_eq r.pole
  rw [r.coord_pole, r.height_pole] at h
  have h1 : (‖r.pole‖ : ℂ) ^ 2 = 1 := by rw [← h]; simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [one_pow]; exact_mod_cast h1)

/-- The poles are the fixed points of a nontrivial rotation on the unit sphere. -/
theorem rotation_eq_iff {t : Circle} (ht : t ≠ 1) {v : V} (hv : ‖v‖ = 1) :
    r.rotation t v = v ↔ v = r.pole ∨ v = -r.pole := by
  have ht' : (t : ℂ) - 1 ≠ 0 := fun h => ht (Circle.coe_injective
    ((sub_eq_zero.1 h).trans Circle.coe_one.symm))
  constructor
  · intro h
    have h1 : r.coord v = 0 := by
      funext j
      have h2 := congrFun ((r.coord_rotation t v).symm.trans (congrArg r.coord h)) j
      exact (mul_eq_zero.1 (show ((t : ℂ) - 1) * r.coord v j = 0 by
        rw [sub_mul, one_mul]; exact sub_eq_zero.2 h2)).resolve_left ht'
    have h2 := r.sum_eq v
    rw [h1, hv] at h2
    have h3 : r.height v ^ 2 = 1 := by
      have h4 : (r.height v : ℂ) ^ 2 = 1 := by simpa using h2
      exact_mod_cast h4
    rcases mul_self_eq_one_iff.1 ((sq _).symm.trans h3) with h4 | h4
    · exact .inl (r.ext_coord _ _ (h1.trans r.coord_pole.symm) (h4.trans r.height_pole.symm))
    · refine .inr (r.ext_coord _ _ ?_ ?_)
      · rw [h1, map_neg, r.coord_pole, neg_zero]
      · rw [h4, map_neg, r.height_pole]
  · have h : r.rotation t r.pole = r.pole := r.ext_coord _ _ (by
      rw [r.coord_rotation, r.coord_pole]; funext j; exact mul_zero _) (r.height_rotation _ _)
    rintro (rfl | rfl)
    · exact h
    · rw [map_neg, h]

end RotationCoordinates

end Coordinates

/-! ### Extension of the matrices to a larger space -/

section Extension

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The real linear map of a complex matrix. -/
def realMatrixOp (M : Matrix ι ι ℂ) : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι :=
  (toEuclideanCLM (n := ι) (𝕜 := ℂ) M).restrictScalars ℝ

theorem realMatrixOp_mul (M M' : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    realMatrixOp (M * M') v = realMatrixOp M (realMatrixOp M' v) :=
  DFunLike.congr_fun (map_mul (toEuclideanCLM (n := ι) (𝕜 := ℂ)) M M') v

theorem realMatrixOp_sub (M M' : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    realMatrixOp (M - M') v = realMatrixOp M v - realMatrixOp M' v := by
  rw [realMatrixOp, map_sub]
  rfl

theorem realMatrixOp_one (v : EuclideanSpace ℂ ι) : realMatrixOp (1 : Matrix ι ι ℂ) v = v :=
  DFunLike.congr_fun (map_one (toEuclideanCLM (n := ι) (𝕜 := ℂ))) v

theorem norm_realMatrixOp {M : Matrix ι ι ℂ} (h : Mᴴ * M = 1) (v : EuclideanSpace ℂ ι) :
    ‖realMatrixOp M v‖ = ‖v‖ := by
  have h1 : (toEuclideanCLM (n := ι) (𝕜 := ℂ) M).adjoint (toEuclideanCLM (n := ι) (𝕜 := ℂ) M v) =
      v := by
    have h2 := congrArg (toEuclideanCLM (n := ι) (𝕜 := ℂ)) h
    rw [map_mul, map_one, ← star_eq_conjTranspose, map_star] at h2
    exact DFunLike.congr_fun h2 v
  have h3 := ContinuousLinearMap.adjoint_inner_left (toEuclideanCLM (n := ι) (𝕜 := ℂ) M) v
    (toEuclideanCLM (n := ι) (𝕜 := ℂ) M v)
  rw [h1, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h3
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h3)).symm

theorem trace_realMatrixOp (M : Matrix ι ι ℂ) :
    LinearMap.trace ℝ (EuclideanSpace ℂ ι) (realMatrixOp M).toLinearMap = 2 * M.trace.re := by
  refine (LinearMap.trace_restrictScalars (R := ℝ) (A := ℂ)
    (toEuclideanCLM (n := ι) (𝕜 := ℂ) M).toLinearMap).trans ?_
  rw [Algebra.trace_complex_apply]
  congr 2
  exact trace_toLin_eq M (EuclideanSpace.basisFun ι ℂ).toBasis

variable (i : EuclideanSpace ℂ ι →ₗᵢ[ℝ] F)

/-- The orthogonal projection of `F` onto the image of the isometric embedding `i`, as a map to the
source of `i`. -/
def coproj : F →L[ℝ] EuclideanSpace ℂ ι := i.toContinuousLinearMap.adjoint

omit [DecidableEq ι] in
theorem coproj_apply (v : EuclideanSpace ℂ ι) : coproj i (i v) = v :=
  ext_inner_left ℝ fun w => by
    rw [coproj, ContinuousLinearMap.adjoint_inner_right]
    exact i.inner_map_map w v

/-- The extension of the matrix `M` by the identity on the orthogonal complement of the image of the
isometric embedding `i`. -/
def extendOp (M : Matrix ι ι ℂ) : F →L[ℝ] F :=
  .id ℝ F + i.toContinuousLinearMap.comp ((realMatrixOp (M - 1)).comp (coproj i))

theorem extendOp_apply (M : Matrix ι ι ℂ) (f : F) :
    extendOp i M f = f - i (coproj i f) + i (realMatrixOp M (coproj i f)) := by
  have h : realMatrixOp (M - 1) (coproj i f) = realMatrixOp M (coproj i f) - coproj i f := by
    rw [realMatrixOp_sub, realMatrixOp_one]
  change f + i (realMatrixOp (M - 1) (coproj i f)) = _
  rw [h, map_sub]
  abel

theorem coproj_extendOp (M : Matrix ι ι ℂ) (f : F) :
    coproj i (extendOp i M f) = realMatrixOp M (coproj i f) := by
  rw [extendOp_apply, map_add, map_sub, coproj_apply, coproj_apply, sub_self, zero_add]

theorem extendOp_one (f : F) : extendOp i 1 f = f := by
  rw [extendOp_apply, realMatrixOp_one, sub_add_cancel]

theorem extendOp_mul (M M' : Matrix ι ι ℂ) (f : F) :
    extendOp i (M * M') f = extendOp i M (extendOp i M' f) := by
  rw [extendOp_apply i M, coproj_extendOp, extendOp_apply i M', extendOp_apply i (M * M'),
    realMatrixOp_mul, add_sub_cancel_right]

theorem norm_extendOp {M : Matrix ι ι ℂ} (h : Mᴴ * M = 1) (f : F) : ‖extendOp i M f‖ = ‖f‖ := by
  have ho (v : EuclideanSpace ℂ ι) : ⟪f - i (coproj i f), i v⟫ = 0 := by
    have h1 : ⟪f - i (coproj i f), i v⟫ = ⟪coproj i (f - i (coproj i f)), v⟫ :=
      (ContinuousLinearMap.adjoint_inner_left i.toContinuousLinearMap _ _).symm
    rw [h1, map_sub, coproj_apply, sub_self, inner_zero_left]
  have hn (v : EuclideanSpace ℂ ι) :
      ‖f - i (coproj i f) + i v‖ ^ 2 = ‖f - i (coproj i f)‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, ho, mul_zero, add_zero, i.norm_map]
  have h2 := hn (coproj i f)
  rw [sub_add_cancel] at h2
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), extendOp_apply, hn, norm_realMatrixOp h, h2]

theorem trace_extendOp [FiniteDimensional ℝ F] (M : Matrix ι ι ℂ) :
    LinearMap.trace ℝ F (extendOp i M).toLinearMap =
      finrank ℝ F + 2 * (M.trace.re - Fintype.card ι) := by
  have h : (extendOp i M).toLinearMap = LinearMap.id +
      i.toLinearMap ∘ₗ ((realMatrixOp (M - 1)).toLinearMap ∘ₗ (coproj i).toLinearMap) := rfl
  have h2 : (coproj i).toLinearMap ∘ₗ i.toLinearMap = LinearMap.id :=
    LinearMap.ext (coproj_apply i)
  rw [h, map_add, LinearMap.trace_id, LinearMap.trace_comp_comm', LinearMap.comp_assoc, h2,
    LinearMap.comp_id, trace_realMatrixOp, trace_sub, trace_one, Complex.sub_re, Complex.natCast_re]

/-- The extension depends smoothly on the matrix. -/
theorem contDiff_extendOp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M : V → Matrix ι ι ℂ} (h : ∀ j k, ContDiff ℝ ∞ fun v => M v j k) :
    ContDiff ℝ ∞ fun v => extendOp i (M v) := by
  let Λ : (ι → ι → ℂ) →ₗ[ℝ] (F →L[ℝ] F) :=
    { toFun := fun A => i.toContinuousLinearMap.comp ((realMatrixOp (Matrix.of A)).comp (coproj i))
      map_add' := fun A B => ContinuousLinearMap.ext fun f => by
        refine (congrArg i (DFunLike.congr_fun (map_add (toEuclideanCLM (n := ι) (𝕜 := ℂ))
          (Matrix.of A) (Matrix.of B)) (coproj i f))).trans (map_add i _ _)
      map_smul' := fun r A => ContinuousLinearMap.ext fun f => by
        refine (congrArg i (DFunLike.congr_fun (map_smul (toEuclideanCLM (n := ι) (𝕜 := ℂ))
          (r : ℂ) (Matrix.of A)) (coproj i f))).trans (map_smul i r _) }
  have h1 : ContDiff ℝ ∞ fun v => fun j k => (M v - 1) j k :=
    contDiff_pi.2 fun j => contDiff_pi.2 fun k => (h j k).sub contDiff_const
  exact contDiff_const.add ((LinearMap.toContinuousLinearMap Λ).contDiff.comp h1)

end Extension

/-! ### The twist of the Clifford matrices -/

section Twist

variable {G : Type} [Group G] (χ : G →* Circle) {V F : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

namespace RotationCoordinates

theorem sum_eq_one (r : RotationCoordinates V n) {v : V} (hv : ‖v‖ = 1) :
    ∑ j, r.coord v j * conj (r.coord v j) + (r.height v : ℂ) ^ 2 = 1 := by
  rw [r.sum_eq, hv, Complex.ofReal_one, one_pow]

end RotationCoordinates

/-- **The twist of equivariant Clifford matrices** on `V = ℂⁿ × ℝ` and a Euclidean space `F` with
an isometric embedding of the space on which the matrices act. -/
def cliffordTwist [CompleteSpace F] (r : RotationCoordinates V n) (c : CliffordMatrices n)
    (i : EuclideanSpace ℂ c.ι →ₗᵢ[ℝ] F) : SphereTwist G V F where
  rot := r.rot χ
  norm_rot g v := r.norm_rotation _ v
  twist g v := extendOp i (c.cocycle (χ g) (r.coord v) (r.height v))
  contDiff_twist g := contDiff_extendOp i fun j k =>
    (c.contDiff_cocycle (χ g) j k).comp (r.coord.contDiff.prodMk r.height.contDiff)
  norm_twist g v f hv := norm_extendOp i (c.conjTranspose_cocycle_mul (r.sum_eq_one hv) _) f
  twist_one v f _ := by rw [map_one, c.cocycle_one, extendOp_one]
  twist_mul g h v f hv := by
    change _ = extendOp i (c.cocycle (χ g) (r.coord (r.rotation (χ h) v))
      (r.height (r.rotation (χ h) v))) _
    rw [map_mul, c.cocycle_mul (r.sum_eq_one hv), extendOp_mul, r.coord_rotation,
      r.height_rotation]

open Polynomial in
/-- **Twists with a prescribed character**: let `χ` be a nontrivial character of the group `G`, let
`n ≥ 0` and let `Q` be an integral polynomial. For all large `N` and all Euclidean spaces `V`, `F`
of the dimensions `2 n + 1` and `N + 1` there is a twist of `V` and `F` with exactly two fixed
points `e`, `-e` in the unit sphere of `V`, such that the difference of the characters of `G` on `F`
over `e` and over `-e` is `2 Re ((1 - χ)^{n + 1} Q(χ))`. The subspaces of `F` which are fixed over
`e` and over `-e` are not zero. -/
theorem exists_sphereTwist (hχ : ∃ g, χ g ≠ 1) (n : ℕ) (Q : ℤ[X]) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
    ∀ (V F : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup F]
      [InnerProductSpace ℝ F] [Fact (finrank ℝ V = 2 * n + 1)] [Fact (finrank ℝ F = N + 1)],
    ∃ (c : SphereTwist G V F) (e : V), ‖e‖ = 1 ∧
      (∀ v, ‖v‖ = 1 → ((∀ g, c.rot g v = v) ↔ v = e ∨ v = -e)) ∧
      (∀ g, LinearMap.trace ℝ F (c.twist g e).toLinearMap -
        LinearMap.trace ℝ F (c.twist g (-e)).toLinearMap =
          2 * ((1 - (χ g : ℂ)) ^ (n + 1) * aeval (χ g : ℂ) Q).re) ∧
      0 < finrank ℝ (c.fixedSubspace e) ∧ 0 < finrank ℝ (c.fixedSubspace (-e)) := by
  obtain ⟨c, hc⟩ := exists_cliffordMatrices n Q
  refine ⟨2 * Fintype.card c.ι, fun N hN V F _ _ _ _ _ _ => ?_⟩
  have hF : finrank ℝ F = N + 1 := Fact.out
  have : FiniteDimensional ℝ F := .of_fact_finrank_eq_succ N
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨r⟩ := nonempty_rotationCoordinates V n
  have hι : finrank ℝ (EuclideanSpace ℂ c.ι) = 2 * Fintype.card c.ι := by
    rw [finrank_real_of_complex, finrank_euclideanSpace]
  obtain ⟨i₀⟩ : Nonempty (EuclideanSpace ℂ c.ι →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N + 1))) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.2 (by rw [hι, Fintype.card_fin]; omega)
  obtain ⟨L⟩ := nonempty_linearIsometryEquiv_of_finrank_eq
    ((finrank_euclideanSpace_fin (𝕜 := ℝ)).trans hF.symm)
  let i : EuclideanSpace ℂ c.ι →ₗᵢ[ℝ] F := L.toLinearIsometry.comp i₀
  have hpos (v : V) : 0 < finrank ℝ ((cliffordTwist χ r c i).fixedSubspace v) := by
    have h1 : LinearMap.ker (coproj i).toLinearMap ≤ (cliffordTwist χ r c i).fixedSubspace v :=
      fun f hf g => by
        refine (extendOp_apply i _ f).trans ?_
        rw [show coproj i f = 0 from hf, map_zero, map_zero, map_zero, sub_zero, add_zero]
    have h2 := Submodule.finrank_mono h1
    have h3 := LinearMap.finrank_range_add_finrank_ker (coproj i).toLinearMap
    have h4 := Submodule.finrank_le (LinearMap.range (coproj i).toLinearMap)
    omega
  refine ⟨cliffordTwist χ r c i, r.pole, r.norm_pole, fun v hv => ?_, fun g => ?_, hpos _, hpos _⟩
  · obtain ⟨g₀, hg₀⟩ := hχ
    refine ⟨fun h => (r.rotation_eq_iff hg₀ hv).1 (h g₀), fun h g => ?_⟩
    by_cases hg : χ g = 1
    · change r.rotation (χ g) v = v
      rw [hg]
      exact DFunLike.congr_fun (map_one (r.rot (MonoidHom.id Circle))) v
    · exact (r.rotation_eq_iff hg hv).2 h
  · change LinearMap.trace ℝ F (extendOp i (c.cocycle (χ g) (r.coord r.pole)
      (r.height r.pole))).toLinearMap - LinearMap.trace ℝ F (extendOp i (c.cocycle (χ g)
        (r.coord (-r.pole)) (r.height (-r.pole)))).toLinearMap = _
    rw [map_neg, map_neg, r.coord_pole, r.height_pole, neg_zero, trace_extendOp, trace_extendOp,
      pow_succ', mul_assoc, ← hc, ← c.trace_cocycle_sub, Complex.sub_re]
    ring

end Twist

end TopComb
