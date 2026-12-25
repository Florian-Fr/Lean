module

public import TopComb.WreathSquare.PermutationClasses
public import TopComb.WreathSquare.TotalClass
public import TopComb.WreathSquare.TowerAlgebra

/-!
# The class of degree `2^m - 1` of the permutation representation and the iterated wreath product

Let `𝒮_m ⊆ 𝔖_{2^m}` be the iterated wreath product of `m` groups of order two, and let
`V_{m,1}, …, V_{m,m}` be the classes of degrees `1, 2, …, 2^{m-1}` in the cohomology of `𝒮_m`. The
restriction `D_{m,0}` to `𝒮_m` of the Stiefel–Whitney class `w_{m,0}` of degree `2^m - 1` of the
permutation representation of `𝔖_{2^m}` is the product of these classes.

* `ProjectionBundle.HasRank.sw_wreath_pred`: if the top class of a bundle `E` of rank `n` vanishes,
  then `w_{2n-1}(S²E) = P(w_{n-1}(E)) f`;
* `WreathTower.cls_sw_bundle_pred`: the class of degree `2^m - 1` of the bundle over
  `Pe(ℝ^d, 2^m)/𝒮_m` is the product `V_{m,1} ⋯ V_{m,m}`;
* `WreathTower.towerRestriction m`: the restriction `H*(𝔖_{2^m}; 𝔽₂) → H*(𝒮_m; 𝔽₂)`;
* `WreathTower.towerRestriction_permClass`: **`D_{m,0} = V_{m,1} ⋯ V_{m,m}`**;
* `WreathTower.towerRestriction_mul_eq_zero`, `WreathTower.towerRestriction_mem_adjoin`: the
  product of `D_{m,0}` with a class that restricts to zero on `E_m` is zero, and all multiples of
  `D_{m,0}` lie in the polynomial ring on the classes `V_{m,r}`.

This is Lemma 3.13 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Module TauCeti Equiv
open TopComb.Height TopComb.Examples
open TopComb.Postnikov (pull pull_comp pull_id)

namespace TopComb

/-! ### The wreath square of a bundle with vanishing top class -/

namespace ProjectionBundle

open WreathSquare

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {E : ProjectionBundle X V}

/-- If `E` has rank `j + 1` and `w_{j+1}(E) = 0`, then `w_{2j+1}(S²E) = P(w_j(E)) f`. -/
theorem HasRank.sw_wreath_pred {j : ℕ} (hr : E.HasRank (j + 1)) (h0 : hr.sw (j + 1) = 0) (k : ℕ) :
    (hr.wreath k).sw (2 * j + 1) =
      cup rfl (powerOp k (hr.sw j)) (WreathSquare.firstClass X k) := by
  have h1 : (∑ s ∈ Finset.range (j + 1 + 1), ∑ r ∈ Finset.range s,
      transferProd X k (crossRing (cls r (hr.sw r)) (cls s (hr.sw s))) :
        HRing (WreathSquare X k)) (2 * j + 1) = 0 := by
    rw [DFinsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [DFinsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun r hr' ↦ ?_
    have h2 := Finset.mem_range.1 hs
    have h3 := Finset.mem_range.1 hr'
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h4 | rfl
    · rw [crossRing_cls rfl, transferProd_cls]
      exact cls_apply_ne (by omega) _
    · rw [h0, map_zero, crossRing, map_zero, mul_zero, map_zero]
      rfl
  have h2 : ∑ r ∈ Finset.range j,
      (cls (2 * r) (powerOp k (hr.sw r)) * (1 + cls 1 (WreathSquare.firstClass X k)) ^ (j + 1 - r) :
        HRing (WreathSquare X k)) (2 * j + 1) = 0 := by
    refine Finset.sum_eq_zero fun r hr' ↦ ?_
    have h3 := Finset.mem_range.1 hr'
    exact mul_apply_eq_zero (fun i hi ↦ cls_apply_ne hi.ne' _)
      (one_add_cls_pow_apply_eq_zero _ _) (by omega)
  rw [← HasRank.totalSW_apply, hr.totalSW_wreath, DirectSum.add_apply, h1, zero_add,
    DFinsupp.finsetSum_apply, Finset.sum_range_succ, Finset.sum_range_succ, h2, h0, powerOp_zero,
    map_zero, zero_mul, Nat.add_sub_cancel_left, pow_one, mul_add, mul_one, DirectSum.add_apply,
    cls_apply_ne (by omega), cls_mul rfl, cls_apply_same]
  simp

end ProjectionBundle

/-- The class `P(a)`, as an element of the cohomology ring, depends only on the element `a` of the
cohomology ring. -/
theorem WreathSquare.cls_powerOp_congr {X : Type} [TopologicalSpace X] (k : ℕ) {i j : ℕ}
    {a : H X i} {b : H X j} (h : cls i a = cls j b) :
    cls (2 * i) (WreathSquare.powerOp k a) = cls (2 * j) (WreathSquare.powerOp k b) := by
  by_cases hij : i = j
  · subst hij
    rw [cls_injective _ h]
  · have h1 : a = 0 := by
      have h2 := congrArg (fun z : HRing X ↦ z i) h
      simpa only [cls_apply_same, cls_apply_ne hij] using h2
    have h2 : b = 0 := by
      have h2 := congrArg (fun z : HRing X ↦ z j) h
      simpa only [cls_apply_same, cls_apply_ne (Ne.symm hij)] using h2.symm
    rw [h1, h2, powerOp_zero, powerOp_zero, map_zero, map_zero]

namespace WreathTower

open GroupCohomologyTwo ProjectionBundle WreathSquare

/-! ### The spheres of finite dimension -/

variable (k m : ℕ)

/-- The top class of the bundle over `Pe(ℝ^d, 2^m)/𝒮_m` vanishes. -/
theorem sw_bundle_top : (hasRank_bundle k m).sw (2 ^ m) = 0 := by
  induction m with
  | zero =>
    rw [← HasRank.totalSW_apply, totalSW_bundle_zero, ← cls_one]
    exact cls_apply_ne one_ne_zero _
  | succ m ih =>
    have h := ((hasRank_bundle k m).sw_wreath_top_eq_zero_iff k).2 ih
    have h1 : ∀ n, n = 2 * 2 ^ m → (hasRank_bundle k (m + 1)).sw n = 0 := by
      rintro _ rfl
      exact (HasRank.sw_congr _ _ _).trans h
    exact h1 _ (pow_succ' 2 m)

/-- **The class of degree `2^m - 1` over the spheres of finite dimension** is the product of the
classes `V_{m,1}, …, V_{m,m}`. -/
theorem cls_sw_bundle_pred :
    cls (2 ^ m - 1) ((hasRank_bundle k m).sw (2 ^ m - 1)) = ∏ r, gen k m r := by
  induction m with
  | zero => exact cls_one.trans (Fin.prod_univ_zero _).symm
  | succ m ih =>
    obtain ⟨j, hj⟩ : ∃ j, 2 ^ m = j + 1 :=
      ⟨2 ^ m - 1, by have := Nat.one_le_two_pow (n := m); omega⟩
    have hr : (bundle k m).HasRank (j + 1) := hj ▸ hasRank_bundle k m
    have h0 : hr.sw (j + 1) = 0 := by
      have h : ∀ n, n = 2 ^ m → hr.sw n = 0 := by
        rintro _ rfl
        exact (HasRank.sw_congr _ _ _).trans (sw_bundle_top k m)
      exact h _ hj.symm
    have h1 : cls j (hr.sw j) = ∏ r, gen k m r := by
      rw [← ih]
      have h : ∀ n, n = 2 ^ m - 1 → cls n (hr.sw n) =
          cls (2 ^ m - 1) ((hasRank_bundle k m).sw (2 ^ m - 1)) := by
        rintro _ rfl
        rw [HasRank.sw_congr hr (hasRank_bundle k m)]
      exact h _ (by omega)
    have h2 : IsPowerOf k (∏ r, gen k m r) (∏ r : Fin m,
        (gen k (m + 1) r.succ : HRing (WreathSquare (WreathTower k m) k))) :=
      .prod (finite_cohomology k m) _ fun r _ ↦ ⟨_, _, rfl, gen_succ k m r⟩
    have h3 : ∏ r : Fin m, (gen k (m + 1) r.succ : HRing (WreathSquare (WreathTower k m) k)) =
        cls (2 * j) (powerOp k (hr.sw j)) := by
      obtain ⟨n, a, h, h'⟩ := h2
      exact h'.trans (cls_powerOp_congr k (h.symm.trans h1.symm))
    have h4 : ∀ n, n = 2 * j + 1 → cls n ((hasRank_bundle k (m + 1)).sw n) =
        cls (2 * j + 1) ((hr.wreath k).sw (2 * j + 1)) := by
      rintro _ rfl
      exact congrArg _ (HasRank.sw_congr _ _ _)
    refine (h4 _ (by rw [pow_succ]; omega)).trans ?_
    rw [hr.sw_wreath_pred h0]
    refine (cls_mul rfl (powerOp k (hr.sw j)) _).symm.trans (.trans ?_
      (Fin.prod_univ_succ (gen k (m + 1))).symm)
    exact (congrArg₂ (· * ·) h3.symm (gen_zero k m).symm).trans (mul_comm _ _)

/-! ### The spheres of infinite dimension -/

theorem toInfinite_orbitProj {k : ℕ} : ∀ (m : ℕ) (y : SphereProduct k m),
    toInfinite k m (orbitProj k m y) = infiniteOrbitProj m (sphereProductMap k m y)
  | 0, _ => rfl
  | m + 1, y => by
    obtain ⟨y₁, y₂, x, rfl⟩ := exists_join y
    change InfiniteWreathSquare.ofFinite _ k (WreathSquare.map (toInfinite k m)
      (WreathSquare.mk (orbitProj k m y₁, orbitProj k m y₂, x))) = _
    rw [WreathSquare.map_mk, InfiniteWreathSquare.ofFinite_mk, toInfinite_orbitProj m,
      toInfinite_orbitProj m]
    rfl

/-- The restriction to the spheres of finite dimension sends `V_{m,r}` to `V_{m,r}`. -/
theorem pullRing_toInfinite_infiniteGen (r : Fin m) :
    pullRing (toInfinite k m) (infiniteGen m r) = gen k m r := by
  induction m with
  | zero => exact r.elim0
  | succ m ih =>
    have h (z : HRing (InfiniteWreathSquare (InfiniteWreathTower m))) :
        pullRing (toInfinite k (m + 1)) z = pullRing (WreathSquare.map (toInfinite k m))
          (pullRing (InfiniteWreathSquare.ofFinite (InfiniteWreathTower m) k) z) :=
      pullRing_comp _ _ z
    refine (h _).trans ?_
    induction r using Fin.cases with
    | zero =>
      rw [infiniteGen_zero, pullRing_cls, pullRing_cls,
        InfiniteWreathSquare.pull_ofFinite_firstClass, pull_map_firstClass]
      rfl
    | succ r =>
      rw [infiniteGen_succ, pullRing_cls, pullRing_cls,
        InfiniteWreathSquare.pull_ofFinite_powerOp (finite_cohomology_infinite m),
        pull_map_powerOp]
      refine (cls_powerOp_congr k ?_).trans (gen_succ k m r).symm
      exact (pullRing_cls _ _ _).symm.trans (ih r)

/-- A class of `𝒮_m` is determined by its restrictions to the spheres of finite dimension. -/
theorem eq_of_pullRing_toInfinite {x y : HRing (InfiniteWreathTower m)}
    (h : ∀ k, pullRing (toInfinite k m) x = pullRing (toInfinite k m) y) : x = y :=
  DFinsupp.ext fun n ↦ (bijective_pull_toInfinite (n + 1) m n n.lt_succ_self).injective (by
    rw [← pullRing_apply, h, pullRing_apply])

/-- **The restriction** `H*(𝔖_{2^m}; 𝔽₂) → H*(𝒮_m; 𝔽₂)` to the iterated wreath product `𝒮_m`, with
values in the cohomology of the classifying space `Pe(ℝ^∞, 2^m)/𝒮_m`. -/
def towerRestriction (m : ℕ) :
    HRing (classifyingSpace (Perm (Fin (2 ^ m)))) →ₐ[F] HRing (InfiniteWreathTower m) :=
  (freeModelRingEquiv (isQuotientCoveringMap_infiniteOrbitProj m)).toAlgHom.comp
    (groupResRing (sylowHom m))

theorem towerRestriction_cls (n : ℕ) (x : H (classifyingSpace (Perm (Fin (2 ^ m)))) n) :
    towerRestriction m (cls n x) = cls n (freeModelEquiv (isQuotientCoveringMap_infiniteOrbitProj m)
      n (groupRes (sylowHom m) n x)) :=
  (congrArg (freeModelRingEquiv (isQuotientCoveringMap_infiniteOrbitProj m))
    (groupResRing_cls _ n x)).trans (freeModelRingEquiv_cls _ n _)

theorem towerRestriction_injective : Function.Injective (towerRestriction m) :=
  (freeModelRingEquiv (isQuotientCoveringMap_infiniteOrbitProj m)).injective.comp fun x y h ↦
    DFinsupp.ext fun n ↦ groupRes_sylowHom_injective m n
      ((groupResRing_apply _ x n).symm.trans ((congrArg (fun z : HRing _ ↦ z n) h).trans
        (groupResRing_apply _ y n)))

/-- The restriction from `𝔖_{2^m}` to `E_m` is the restriction to `𝒮_m` followed by the restriction
from `𝒮_m` to `E_m`. -/
theorem elementaryRestriction_towerRestriction
    (z : HRing (classifyingSpace (Perm (Fin (2 ^ m))))) :
    elementaryRestriction m (towerRestriction m z) = symmetricRestriction m z := by
  refine (torusEquiv m).injective ?_
  rw [torusEquiv_elementaryRestriction, torusEquiv_symmetricRestriction]
  refine (pullRing_freeModelRingEquiv _ (isQuotientCoveringMap_elementaryProj m) (elementaryHom m)
    (toSphereProduct m) (toSphereProduct_smul m) _ (toTower_elementaryProj m) _).trans ?_
  exact congrArg _ (groupResRing_comp (sylowHom m) (elementaryHom m) z).symm

/-- **The classes over the spheres of finite dimension**: the class `w_i` of the permutation
representation of `𝔖_{2^m}` restricts to the class `w_i` of the bundle over `Pe(ℝ^d, 2^m)/𝒮_m`. -/
theorem pullRing_toInfinite_towerRestriction_permClass (i : ℕ) :
    pullRing (toInfinite k m) (towerRestriction m (cls i (permClass (2 ^ m) i))) =
      cls i ((hasRank_bundle k m).sw i) := by
  rw [towerRestriction_cls, pullRing_cls, permClass, groupRes_repClass, freeModelEquiv_repClass,
    ← sw_permRep_orbitProj]
  exact congrArg (cls i) (RepresentationBundle.pull_sw _ _ _ _ (.id _) (sphereProductMap k m)
    (sphereProductMap_smul k m) (.refl ℝ _) (fun _ _ ↦ rfl) (toInfinite k m)
    (toInfinite_orbitProj m) i)

/-- **`D_{m,0} = V_{m,1} ⋯ V_{m,m}`**: the restriction to `𝒮_m` of the class `w_{m,0}` of degree
`2^m - 1` of the permutation representation of `𝔖_{2^m}` is the product of the classes `V_{m,r}`.
This is the second equation in formula (53) in Lemma 3.13 of arXiv:2004.12350. -/
theorem towerRestriction_permClass :
    towerRestriction m (cls (2 ^ m - 1) (permClass (2 ^ m) (2 ^ m - 1))) =
      ∏ r, infiniteGen m r := by
  refine eq_of_pullRing_toInfinite m fun k ↦ ?_
  rw [pullRing_toInfinite_towerRestriction_permClass, cls_sw_bundle_pred, map_prod]
  exact Finset.prod_congr rfl fun r _ ↦ (pullRing_toInfinite_infiniteGen k m r).symm

/-- **The first equation in formula (53)** in Lemma 3.13 of arXiv:2004.12350: `D_{m,0} x = 0` for
the classes `x` of `𝒮_m` that restrict to zero on `E_m`. -/
theorem towerRestriction_mul_eq_zero {x : HRing (InfiniteWreathTower m)}
    (hx : elementaryRestriction m x = 0) :
    towerRestriction m (cls (2 ^ m - 1) (permClass (2 ^ m) (2 ^ m - 1))) * x = 0 := by
  rw [towerRestriction_permClass, prod_infiniteGen_mul_eq_zero m hx]

/-- **Formula (52)** in Lemma 3.13 of arXiv:2004.12350: the restriction to `𝒮_m` sends the ideal
generated by the class `w_{m,0}` into the polynomial ring on the classes `V_{m,1}, …, V_{m,m}`. -/
theorem towerRestriction_mem_adjoin {z : HRing (classifyingSpace (Perm (Fin (2 ^ m))))}
    (hz : z ∈ Ideal.span {cls (2 ^ m - 1) (permClass (2 ^ m) (2 ^ m - 1))}) :
    towerRestriction m z ∈ Algebra.adjoin F (Set.range (infiniteGen m)) := by
  obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton.1 hz
  rw [map_mul, towerRestriction_permClass]
  exact prod_infiniteGen_mul_mem_adjoin m _

end WreathTower

end TopComb
