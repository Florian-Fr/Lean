module

public import TopComb.WreathSquare.AdditiveAlgebra
public import TopComb.WreathSquare.Diagonal
public import TopComb.Cohomology.DoubleCover.TransferRing
public import TopComb.KunnethProducts.Kunneth

@[expose] public section

/-!
# An additive basis of the cohomology of `(X × X × S^k)/±`

Let `W = WreathSquare X k` be the orbit space of `X × X × S^k` under `(x, y, s) ↦ (y, x, -s)`, let
`f ∈ H¹(W; 𝔽₂)` be the class of the double cover, and let `H*(X) = Height.HRing X` be the total
cohomology with coefficients in `𝔽₂`.

* `crossRing x y = pr₁^* x · pr₂^* y`, the external product in total cohomology.
* `transferProd X k : H*(X × X) → H*(W)`, the transfer `T(b)` of the pullback of `b` to
  `X × X × S^k`; `transferSphere X k : H*(X × X) → H*(W)`, the transfer `T'(b)` of the product of
  this pullback with a generator `z` of `H^k(S^k)`; the degree of `T'(b)` is that of `b` plus `k`.
* Products: `T(b) · x = T(b · c)` and `T'(b) · x = T'(b · c)` if `x` restricts to the pullback of
  `c` on `X × X × S^k` (`transferClass_mul`); `f · T(b) = 0`, `f · T'(b) = 0`;
  `T'(1) = f^k` (`transferSphere_one`).

**Theorem** (`additiveBasis`). Let the groups `Hⁱ(X; 𝔽₂)` be finite dimensional, `k ≥ 1`, let `v_i`,
`i ∈ I`, be a basis of `H*(X; 𝔽₂)` with a linear order on `I`, and let `P_i` be classes of `W` whose
pullbacks to `X × X × S^k` are those of `v_i × v_i`. Then

`P_i f^j` (`i ∈ I`, `0 ≤ j ≤ k`), `T(v_i × v_j)` and `T'(v_i × v_j)` (`i < j`)

form a basis of `H*(W; 𝔽₂)`.

This is Theorem 3.6 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, with `d = k + 1`,
for an arbitrary choice of the classes `P_i`, which are denoted by `(v_i ⊗ v_i) ⊗ 1` there. The
proof uses the transfer sequence of the double cover `X × X × S^k → W` in place of a spectral
sequence.
-/

noncomputable section

namespace TopComb

open Topology Examples Module CategoryTheory
open TopComb.Postnikov (pull pull_comp)

/-! ### External products in total cohomology -/

namespace Height

variable {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y']

/-- **The external product** `pr₁^* x · pr₂^* y ∈ H*(X × Y; 𝔽₂)`. -/
def crossRing (x : HRing X) (y : HRing Y) : HRing (X × Y) :=
  pullRing (.fst : C(X × Y, X)) x * pullRing (.snd : C(X × Y, Y)) y

/-- The external product of homogeneous classes. -/
theorem crossRing_cls {p q n : ℕ} (h : p + q = n) (a : H X p) (b : H Y q) :
    crossRing (cls p a) (cls q b) = cls n (cross h a b) := by
  rw [crossRing, pullRing_cls, pullRing_cls, cls_mul h]
  rfl

theorem pullRing_prodMap_crossRing (f : C(X, X')) (g : C(Y, Y')) (x : HRing X') (y : HRing Y') :
    pullRing (f.prodMap g) (crossRing x y) = crossRing (pullRing f x) (pullRing g y) := by
  rw [crossRing, crossRing, map_mul, ← pullRing_comp, ← pullRing_comp, ← pullRing_comp,
    ← pullRing_comp]
  rfl

theorem pullRing_swap_crossRing (x : HRing X) (y : HRing Y) :
    pullRing (.prodSwap : C(Y × X, X × Y)) (crossRing x y) = crossRing y x := by
  rw [crossRing, crossRing, map_mul, ← pullRing_comp, ← pullRing_comp, mul_comm]
  rfl

theorem crossRing_mul (x x' : HRing X) (y y' : HRing Y) :
    crossRing x y * crossRing x' y' = crossRing (x * x') (y * y') := by
  rw [crossRing, crossRing, crossRing, map_mul, map_mul]
  ring

@[simp] theorem crossRing_one : crossRing (1 : HRing X) (1 : HRing Y) = 1 := by
  rw [crossRing, map_one, map_one, one_mul]

/-- **Künneth**: the external products of the elements of two bases form a basis. -/
def crossBasis (hY : ∀ p, Module.Finite F (H Y p)) {I J : Type*} (b : Basis I F (HRing X))
    (b' : Basis J F (HRing Y)) : Basis (I × J) F (HRing (X × Y)) :=
  (exists_basis_cohomologyRing_prod hY b b').choose

@[simp] theorem crossBasis_apply (hY : ∀ p, Module.Finite F (H Y p)) {I J : Type*}
    (b : Basis I F (HRing X)) (b' : Basis J F (HRing Y)) (i : I) (j : J) :
    crossBasis hY b b' (i, j) = crossRing (b i) (b' j) :=
  (exists_basis_cohomologyRing_prod hY b b').choose_spec i j

/-! ### The cohomology of the sphere -/

/-- There is a class of `H^k(S^k; 𝔽₂)` whose transfer is the generator of `H^k(ℝP^k; 𝔽₂)`. -/
theorem exists_sphereClass (k : ℕ) : ∃ z : H (Sphere k) k,
    DoubleCover.transfer (Geometry.antipodal_principal k) k z =
      mono (Geometry.antipodalClass k) k :=
  (DoubleCover.w₁_cup_eq_zero_iff (Geometry.antipodal_principal k) (add_comm 1 k) _).mp
    ((mono_succ _ _).symm.trans
      (not_not.mp (mt (Geometry.antipodal_power_iff k k).mp (lt_irrefl k))))

/-- A generator of `H^k(S^k; 𝔽₂)`, chosen so that its transfer is the generator of
`H^k(ℝP^k; 𝔽₂)`. For `k ≥ 1` it is the only nonzero class. -/
def sphereClass (k : ℕ) : H (Sphere k) k := (exists_sphereClass k).choose

theorem transfer_sphereClass (k : ℕ) :
    DoubleCover.transfer (Geometry.antipodal_principal k) k (sphereClass k) =
      mono (Geometry.antipodalClass k) k := (exists_sphereClass k).choose_spec

theorem sphereClass_ne_zero (k : ℕ) : sphereClass k ≠ 0 := by
  intro h
  have h1 := transfer_sphereClass k
  rw [h, map_zero] at h1
  cases k with
  | zero =>
    have : Nonempty (RP 0) := (sphere_nonempty 0).map (projection 0)
    exact one_ne_zero h1.symm
  | succ k => exact (Geometry.antipodal_power_iff (k + 1) k).mpr (Nat.lt_succ_self k) h1.symm

/-- The transfer of the generator of `H^k(S^k; 𝔽₂)`, in total cohomology. -/
theorem transferRing_sphereClass (k : ℕ) :
    DoubleCover.transferRing (Geometry.antipodal_principal k) (cls k (sphereClass k)) =
      cls 1 (Geometry.antipodalClass k) ^ k := by
  rw [DoubleCover.transferRing_cls, transfer_sphereClass, cls_mono]

/-- For `k ≥ 1` the generator is invariant under the antipodal map. -/
theorem pullRing_deck_sphereClass {k : ℕ} (hk : 1 ≤ k) :
    pullRing (DoubleCover.deck (Geometry.antipodal_principal k) (-1)) (cls k (sphereClass k)) =
      cls k (sphereClass k) := by
  have h := DoubleCover.pullRing_transferRing (Geometry.antipodal_principal k)
    (cls k (sphereClass k))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h0 : pullRing (projection (k + 1)) (cls 1 (Geometry.antipodalClass (k + 1))) = 0 :=
    (DoubleCover.pullRing_eq_zero_iff (Geometry.antipodal_principal (k + 1)) _).mpr
      ⟨1, mul_one _⟩
  rw [transferRing_sphereClass, map_pow, h0, zero_pow (Nat.succ_ne_zero k)] at h
  exact add_left_cancel (h.symm.trans (hRing_add_self _).symm)

/-- The classes `1` and `z` of the sphere `S^k`. -/
def sphereFamily (k : ℕ) : Fin 2 → HRing (Sphere k) := ![1, cls k (sphereClass k)]

theorem pullRing_deck_sphereFamily {k : ℕ} (hk : 1 ≤ k) (e : Fin 2) :
    pullRing (DoubleCover.deck (Geometry.antipodal_principal k) (-1)) (sphereFamily k e) =
      sphereFamily k e := by
  fin_cases e
  · exact map_one _
  · exact pullRing_deck_sphereClass hk

/-- For `k ≥ 1` the classes `1` and `z` form a basis of `H*(S^k; 𝔽₂)`. -/
def sphereBasis {k : ℕ} (hk : 1 ≤ k) : Basis (Fin 2) F (HRing (Sphere k)) :=
  Basis.mk (v := sphereFamily k) (by
    have hk0 : (0 : ℕ) ≠ k := by omega
    rw [sphereFamily, LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrArg (fun x : HRing (Sphere k) ↦ x 0) h
    have h1 := congrArg (fun x : HRing (Sphere k) ↦ x k) h
    simp only [DirectSum.add_apply, DirectSum.smul_apply, ← cls_one, cls_apply_same,
      cls_apply_ne hk0, cls_apply_ne hk0.symm, smul_zero, add_zero, zero_add] at h0 h1
    have : Nonempty (Sphere k) := sphere_nonempty k
    exact ⟨(smul_eq_zero.mp h0).resolve_right one_ne_zero,
      (smul_eq_zero.mp h1).resolve_right (sphereClass_ne_zero k)⟩) (by
    rintro x -
    induction x using DoubleCover.hRing_induction with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | cls n a =>
      by_cases h0 : n = 0
      · subst h0
        have : PathConnectedSpace (Sphere k) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
          exact WreathSquare.pathConnectedSpace_sphere k
        obtain ⟨s⟩ := sphere_nonempty k
        have h := TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne
          (k := F) (X := TopCat.of (Sphere k)) s a
        rw [h, map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      by_cases h1 : n = k
      · subst h1
        have h : finrank F (H (Sphere n) n) = 1 := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
          exact finrank_sphere k
        obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one h (sphereClass_ne_zero n) a
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
      · have := subsingleton_sphere_of_ne h0 h1
        rw [Subsingleton.elim a 0, map_zero]
        exact Submodule.zero_mem _)

@[simp] theorem sphereBasis_apply {k : ℕ} (hk : 1 ≤ k) (e : Fin 2) :
    sphereBasis hk e = sphereFamily k e := Basis.mk_apply _ _ _

end Height

namespace WreathSquare

open Height Height.DoubleCover IsSwapSequence

variable {X : Type} [TopologicalSpace X] {k : ℕ}

/-! ### The cohomology of `X × X × S^k` -/

/-- The map of the classes `b ∈ H*(X × X)` to classes of `X × X × S^k`: the pullback for `e = 0` and
the product of the pullback with the generator of `H^k(S^k)` for `e = 1`. -/
def coverClass (X : Type) [TopologicalSpace X] (k : ℕ) (e : Fin 2) :
    HRing (X × X) →ₗ[F] HRing (Cover X k) :=
  LinearMap.mulRight F (pullRing (Cover.toSphere (X := X)) (sphereFamily k e)) ∘ₗ
    (cohomologyRingMap (TopCat.ofHom (Cover.toProd (X := X) (k := k)))).toLinearMap

theorem coverClass_apply (e : Fin 2) (b : HRing (X × X)) : coverClass X k e b =
    pullRing Cover.toProd b * pullRing Cover.toSphere (sphereFamily k e) := rfl

@[simp] theorem coverClass_zero (b : HRing (X × X)) :
    coverClass X k 0 b = pullRing Cover.toProd b := by
  rw [coverClass_apply]
  exact (congrArg _ (map_one _)).trans (mul_one _)

theorem coverClass_one (b : HRing (X × X)) : coverClass X k 1 b =
    pullRing Cover.toProd b * pullRing Cover.toSphere (cls k (sphereClass k)) := rfl

theorem coverClass_mul (e : Fin 2) (b c : HRing (X × X)) :
    coverClass X k e (b * c) = coverClass X k e b * pullRing Cover.toProd c := by
  rw [coverClass_apply, coverClass_apply, map_mul]
  ring

/-- The deck transformation exchanges the two factors of `X × X`. -/
theorem pullRing_deck_coverClass (hk : 1 ≤ k) (e : Fin 2) (b : HRing (X × X)) :
    pullRing (deck (isQuotientCoveringMap_mk (X := X) (k := k)) (-1)) (coverClass X k e b) =
      coverClass X k e (pullRing .prodSwap b) := by
  have h1 : (Cover.toSphere (X := X)).comp
      (deck (isQuotientCoveringMap_mk (X := X) (k := k)) (-1)) =
        (deck (Geometry.antipodal_principal k) (-1)).comp Cover.toSphere :=
    ContinuousMap.ext fun p ↦ (TauCeti.Sphere.neg_one_smul (Cover.toSphere p)).symm
  rw [coverClass_apply, coverClass_apply, map_mul, ← pullRing_comp, ← pullRing_comp,
    ← pullRing_comp, h1, pullRing_comp _ (deck _ _), pullRing_deck_sphereFamily hk]
  rfl

/-- **The basis of `H*(X × X × S^k)`** of the classes `v_i × v_j` and `(v_i × v_j) z`. -/
def coverBasis (hk : 1 ≤ k) (hX : ∀ p, Module.Finite F (H X p)) {I : Type*}
    (v : Basis I F (HRing X)) : Basis ((I × I) × Fin 2) F (HRing (Cover X k)) :=
  (crossBasis (finite_sphere k) (crossBasis hX v v) (sphereBasis hk)).map
    (cohomologyRingEquiv (TopCat.ofHom (Cover.homeomorph X k : C(Cover X k, (X × X) × Sphere k)))
      (bijective_cohomologyMap_homeomorph F _)).toLinearEquiv

theorem coverBasis_apply (hk : 1 ≤ k) (hX : ∀ p, Module.Finite F (H X p)) {I : Type*}
    (v : Basis I F (HRing X)) (i j : I) (e : Fin 2) :
    coverBasis hk hX v ((i, j), e) = coverClass X k e (crossRing (v i) (v j)) := by
  rw [coverBasis, Basis.map_apply, crossBasis_apply, crossBasis_apply, sphereBasis_apply]
  change pullRing (Cover.homeomorph X k : C(Cover X k, (X × X) × Sphere k)) (crossRing _ _) = _
  rw [crossRing, map_mul, ← pullRing_comp, ← pullRing_comp]
  rfl

/-! ### The classes `T(b)` and `T'(b)` -/

/-- **The transfers** `T(b)`, for `e = 0`, and `T'(b)`, for `e = 1`, of the classes `b × 1` and
`b × z` of `X × X × S^k`. -/
def transferClass (X : Type) [TopologicalSpace X] (k : ℕ) (e : Fin 2) :
    HRing (X × X) →ₗ[F] HRing (WreathSquare X k) :=
  transferRing (isQuotientCoveringMap_mk (X := X) (k := k)) ∘ₗ coverClass X k e

/-- **The class `T(b)`**, the transfer of the pullback of `b ∈ H*(X × X)` to `X × X × S^k`. -/
abbrev transferProd (X : Type) [TopologicalSpace X] (k : ℕ) :
    HRing (X × X) →ₗ[F] HRing (WreathSquare X k) := transferClass X k 0

/-- **The class `T'(b)`**, the transfer of the product of the pullback of `b ∈ H*(X × X)` with the
generator of `H^k(S^k)`. -/
abbrev transferSphere (X : Type) [TopologicalSpace X] (k : ℕ) :
    HRing (X × X) →ₗ[F] HRing (WreathSquare X k) := transferClass X k 1

/-- `T(b) · x = T(b · c)` and `T'(b) · x = T'(b · c)`, if `x` restricts to the pullback of `c`. -/
theorem transferClass_mul (e : Fin 2) (b : HRing (X × X)) {c : HRing (X × X)}
    {x : HRing (WreathSquare X k)} (hx : pullRing mk x = pullRing Cover.toProd c) :
    transferClass X k e b * x = transferClass X k e (b * c) := by
  change transferRing _ (coverClass X k e b) * x = transferRing _ (coverClass X k e (b * c))
  rw [← transferRing_mul_pullRing, hx, coverClass_mul]

/-- `f · T(b) = 0` and `f · T'(b) = 0`. -/
@[simp] theorem firstClass_mul_transferClass (e : Fin 2) (b : HRing (X × X)) :
    cls 1 (firstClass X k) * transferClass X k e b = 0 :=
  (cls_w₁_mul_eq_zero_iff isQuotientCoveringMap_mk _).mpr ⟨_, rfl⟩

/-- `T'(1) = f^k`. -/
theorem transferSphere_one : transferSphere X k 1 = cls 1 (firstClass X k) ^ k := by
  change transferRing _ (coverClass X k 1 1) = _
  rw [coverClass_one, map_one, one_mul]
  refine (transferRing_natural isQuotientCoveringMap_mk (Geometry.antipodal_principal k)
    Cover.toSphere (toProjective X k) (fun p ↦ (toProjective_mk p.1 p.2.1 p.2.2).symm)
    (fun p ↦ (TauCeti.Sphere.neg_one_smul (Cover.toSphere p)).symm) _).trans ?_
  rw [transferRing_sphereClass, map_pow, pullRing_cls, pull_toProjective]

/-- **`T'(c) = f^k x`**, if `x` restricts to the pullback of `c`. In particular, with the classes
`P(v)` that restrict to `v × v`, one has `T'(v × v) = f^k P(v)`. -/
theorem transferSphere_eq {c : HRing (X × X)} {x : HRing (WreathSquare X k)}
    (hx : pullRing mk x = pullRing Cover.toProd c) :
    transferSphere X k c = x * cls 1 (firstClass X k) ^ k := by
  rw [← transferSphere_one, mul_comm, transferClass_mul _ _ hx, one_mul]

/-- `T(b)` and `T'(b)` do not change if the two factors of `X × X` are exchanged. -/
theorem transferClass_swap (hk : 1 ≤ k) (e : Fin 2) (b : HRing (X × X)) :
    transferClass X k e (pullRing .prodSwap b) = transferClass X k e b := by
  change transferRing _ (coverClass X k e _) = transferRing _ (coverClass X k e _)
  rw [← pullRing_deck_coverClass hk, transferRing_deck]

/-- The pullback of `T(b)` and `T'(b)` to `X × X × S^k` for `k ≥ 1`. -/
theorem pullRing_mk_transferClass (hk : 1 ≤ k) (e : Fin 2) (b : HRing (X × X)) :
    pullRing mk (transferClass X k e b) = coverClass X k e (b + pullRing .prodSwap b) := by
  change pullRing mk (transferRing _ (coverClass X k e b)) = _
  rw [pullRing_transferRing, pullRing_deck_coverClass hk, map_add]

/-! ### The basis -/

section Basis

variable {I : Type*} (hk : 1 ≤ k) (hX : ∀ p, Module.Finite F (H X p)) (v : Basis I F (HRing X))
  (P : I → HRing (WreathSquare X k))
  (hP : ∀ i, pullRing mk (P i) = pullRing Cover.toProd (crossRing (v i) (v i)))

include hP in
/-- The transfer sequence of the double cover `X × X × S^k → WreathSquare X k`. -/
theorem isSwapSequence : IsSwapSequence (cls 1 (firstClass X k)) k
    (cohomologyRingMap (K := F) (TopCat.ofHom (mk (X := X) (k := k)))).toLinearMap
    (transferRing isQuotientCoveringMap_mk)
    (cohomologyRingMap (K := F) (TopCat.ofHom
      (deck (isQuotientCoveringMap_mk (X := X) (k := k)) (-1)))).toLinearMap
    (coverBasis hk hX v) P where
  p_t := pullRing_transferRing isQuotientCoveringMap_mk
  t_p := transferRing_pullRing isQuotientCoveringMap_mk
  mul_eq_zero := (cls_w₁_mul_eq_zero_iff isQuotientCoveringMap_mk _).mp
  mul_t y := (cls_w₁_mul_eq_zero_iff isQuotientCoveringMap_mk _).mpr ⟨y, rfl⟩
  ker_p := (pullRing_eq_zero_iff isQuotientCoveringMap_mk _).mp
  p_mul x := (pullRing_eq_zero_iff isQuotientCoveringMap_mk _).mpr ⟨x, rfl⟩
  pow_eq_zero := by rw [← cls_mono, mono_firstClass_eq_zero, map_zero]
  swap i j e := by
    rw [coverBasis_apply, coverBasis_apply, ← pullRing_swap_crossRing (v i) (v j)]
    exact pullRing_deck_coverClass hk e _
  p_P i := by
    rw [coverBasis_apply, coverClass_zero]
    exact hP i
  t_diag i := by
    have h := transferSphere_eq (hP i)
    rw [coverBasis_apply, ← h]
    rfl

variable [LinearOrder I]

/-- **The additive basis of `H*((X × X × S^k)/±; 𝔽₂)`**, for `k ≥ 1` and a space `X` with finite
dimensional cohomology groups (Theorem 3.6 of arXiv:2004.12350). Let `v_i`, `i ∈ I`, be a basis of
`H*(X; 𝔽₂)`, and let `P_i` be classes with the same pullback to `X × X × S^k` as `v_i × v_i`. The
basis consists of the classes `P_i f^j`, `i ∈ I`, `0 ≤ j ≤ k`, and `T(v_i × v_j)`, `T'(v_i × v_j)`,
`i < j`; see `additiveBasis_inl`, `additiveBasis_inr`. -/
def additiveBasis : Basis ((I × Fin (k + 1)) ⊕ (Pairs I × Fin 2)) F (HRing (WreathSquare X k)) :=
  (isSwapSequence hk hX v P hP).basis

/-- The elements `P_i f^j` of the basis. -/
@[simp] theorem additiveBasis_inl (i : I) (j : Fin (k + 1)) :
    additiveBasis hk hX v P hP (.inl (i, j)) = P i * cls 1 (firstClass X k) ^ (j : ℕ) := by
  rw [additiveBasis, coe_basis]
  rfl

/-- The elements `T(v_i × v_j)`, for `e = 0`, and `T'(v_i × v_j)`, for `e = 1`, of the basis. -/
@[simp] theorem additiveBasis_inr (q : Pairs I) (e : Fin 2) :
    additiveBasis hk hX v P hP (.inr (q, e)) =
      transferClass X k e (crossRing (v q.1.1) (v q.1.2)) := by
  rw [additiveBasis, coe_basis]
  exact congrArg (transferRing isQuotientCoveringMap_mk) (coverBasis_apply hk hX v _ _ _)

end Basis

end WreathSquare

end TopComb
