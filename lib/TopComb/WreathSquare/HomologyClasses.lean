module

public import TopComb.Cohomology.ModTwo.HomologyPairing
public import TopComb.WreathSquare.AdditiveInjective
public import TopComb.WreathSquare.PowerProducts
public import TopComb.WreathSquare.TotalClassDiagonal

@[expose] public section

/-!
# Homology classes of `(X × X × S^k)/±`

Let `W = WreathSquare X k = (X × X × S^k)/±`, let `f ∈ H¹(W; 𝔽₂)` be the class of the double cover
`X × X × S^k → W`, and let `P(a)`, `T(b)` and `T'(b)` be the cohomology classes of
`TopComb.WreathSquare.Additive` and `TopComb.WreathSquare.PowerOperation`. This file defines
homology classes of `W` by means of homology classes of `X`.

* `fibreHomology s w`: the image of `w ∈ H_*(X × X)` under the inclusion of the fibre over `s`;
* `sphereHomology w`: the image of `w × [S^k]` under the double cover `X × X × S^k → W`;
* `squareClass k j u`, for `u ∈ H_d(X)` and `j ≤ k`: the class of degree `2d + j` with
  `⟨P(a) f^l, squareClass k j u⟩ = δ_{lj} ⟨a, u⟩`, on which all classes `T(b)` vanish, and with
  `⟨T'(b), squareClass k j u⟩ = δ_{jk} ⟨b, u × u⟩` (`IsSquareClass`). For a space `X` with finite
  dimensional cohomology groups there is exactly one such class (`exists_isSquareClass`,
  `IsSquareClass.unique`).
* `squareClass_zero`: `squareClass k 0 u` is the image of `u × u` under the inclusion of a fibre;
  `capSum_squareClass_succ`: `squareClass k (j + 1) u ∩ f = squareClass k j u`.

With `d = k + 1`, the classes `fibreHomology s (u × v)`, `sphereHomology (u × v)` and
`squareClass k j u` are the classes `(u ⊗ v) ⊗ 1`, `(u ⊗ v) ⊗ h_{d-1}` and `(u ⊗ u) ⊗ f_j` in
Theorem 3.7 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler, *Equivariant
cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350. The third condition on
`squareClass k k u` says that its transfer to `X × X × S^k` is `u × u × [S^k]`.
-/

noncomputable section

namespace TopComb.WreathSquare

open Topology Examples Module Height Height.DoubleCover IsSwapSequence
open TopComb.Postnikov (pull pull_comp)

variable {X : Type} [TopologicalSpace X] {k : ℕ}

/-! ### The fundamental class of the sphere -/

theorem exists_sphereHomologyClass (k : ℕ) :
    ∃ u : HomologyGroup (Sphere k) k, dualEquiv (Sphere k) k (sphereClass k) u = 1 := by
  have h : dualEquiv (Sphere k) k (sphereClass k) ≠ 0 :=
    (dualEquiv (Sphere k) k).map_ne_zero_iff.2 (sphereClass_ne_zero k)
  by_contra! hu
  exact h (LinearMap.ext fun u ↦ (bit _).resolve_right (hu u))

/-- The homology class `[S^k] ∈ H_k(S^k; 𝔽₂)` on which the generator of `H^k(S^k; 𝔽₂)` is `1`. -/
def sphereHomologyClass (k : ℕ) : HomologyGroup (Sphere k) k :=
  (exists_sphereHomologyClass k).choose

@[simp] theorem dualEquiv_sphereHomologyClass (k : ℕ) :
    dualEquiv (Sphere k) k (sphereClass k) (sphereHomologyClass k) = 1 :=
  (exists_sphereHomologyClass k).choose_spec

theorem evalRing_sphereFamily (hk : 1 ≤ k) (e : Fin 2) :
    evalRing (sphereFamily k e) (hcls k (sphereHomologyClass k)) = if e = 1 then 1 else 0 := by
  fin_cases e
  · change evalRing (1 : HRing (Sphere k)) _ = 0
    rw [← cls_one, evalRing_cls_hcls_ne (by omega)]
  · change evalRing (cls k (sphereClass k)) _ = 1
    rw [evalRing_cls_hcls, dualEquiv_sphereHomologyClass]

/-! ### Classes of a fibre and of the double cover -/

theorem evalRing_crossRing {Y : Type} [TopologicalSpace Y] (x : HRing X) (y : HRing Y)
    (u : HomologySum X) (v : HomologySum Y) :
    evalRing (crossRing x y) (crossSum u v) = evalRing x u * evalRing y v :=
  evalRing_crossSum x y u v

/-- The image of a homology class of `X × X` under the inclusion of the fibre over `s`. -/
def fibreHomology (X : Type) [TopologicalSpace X] {k : ℕ} (s : Sphere k) :
    HomologySum (X × X) →ₗ[F] HomologySum (WreathSquare X k) := pushSum (fibre X s)

/-- The homology class `w × [S^k]` of `X × X × S^k`. -/
def coverHomology (X : Type) [TopologicalSpace X] (k : ℕ) :
    HomologySum (X × X) →ₗ[F] HomologySum (Cover X k) :=
  pushSum ((Cover.homeomorph X k).symm : C((X × X) × Sphere k, Cover X k)) ∘ₗ
    crossSum.flip (hcls k (sphereHomologyClass k))

/-- The image of the homology class `w × [S^k]` under the double cover `X × X × S^k → W`. -/
def sphereHomology (X : Type) [TopologicalSpace X] (k : ℕ) :
    HomologySum (X × X) →ₗ[F] HomologySum (WreathSquare X k) := pushSum mk ∘ₗ coverHomology X k

theorem evalRing_fibreHomology (s : Sphere k) (x : HRing (WreathSquare X k))
    (w : HomologySum (X × X)) :
    evalRing x (fibreHomology X s w) = evalRing (pullRing (fibre X s) x) w := evalRing_pushSum _ _ _

theorem evalRing_coverClass (hk : 1 ≤ k) (e : Fin 2) (b : HRing (X × X))
    (w : HomologySum (X × X)) :
    evalRing (coverClass X k e b) (coverHomology X k w) = if e = 1 then evalRing b w else 0 := by
  have h : pullRing ((Cover.homeomorph X k).symm : C((X × X) × Sphere k, Cover X k))
      (coverClass X k e b) = crossRing b (sphereFamily k e) := by
    rw [coverClass_apply, map_mul, ← pullRing_comp, ← pullRing_comp]
    rfl
  rw [coverHomology, LinearMap.comp_apply, LinearMap.flip_apply, evalRing_pushSum, h,
    evalRing_crossRing, evalRing_sphereFamily hk, mul_ite, mul_one, mul_zero]

theorem evalRing_sphereHomology (x : HRing (WreathSquare X k)) (w : HomologySum (X × X)) :
    evalRing x (sphereHomology X k w) = evalRing (pullRing mk x) (coverHomology X k w) := by
  rw [sphereHomology, LinearMap.comp_apply, evalRing_pushSum]

/-- The class `f` restricts to zero on `X × X × S^k`. -/
theorem pullRing_mk_firstClass : pullRing (mk (X := X) (k := k)) (cls 1 (firstClass X k)) = 0 := by
  rw [pullRing_cls]
  exact (congrArg _ (pull_class_zero isQuotientCoveringMap_mk _)).trans (map_zero _)

theorem pullRing_fibre_firstClass (s : Sphere k) :
    pullRing (fibre X s) (cls 1 (firstClass X k)) = 0 := by
  rw [pullRing_cls, pull_fibre_firstClass, map_zero]

theorem fibreHomology_crossSum_hcls (s : Sphere k) {p q : ℕ} (u : HomologyGroup X p)
    (v : HomologyGroup X q) : fibreHomology X s (crossSum (hcls p u) (hcls q v)) =
      hcls (p + q) (pushHomology (fibre X s) _ (homologyCross p q u v)) := by
  rw [fibreHomology, crossSum_hcls, pushSum_hcls]

theorem exists_sphereHomology_crossSum_hcls {p q : ℕ} (u : HomologyGroup X p)
    (v : HomologyGroup X q) :
    ∃ w, sphereHomology X k (crossSum (hcls p u) (hcls q v)) = hcls (p + q + k) w := by
  rw [sphereHomology, coverHomology, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.flip_apply, crossSum_hcls, crossSum_hcls, pushSum_hcls, pushSum_hcls]
  exact ⟨_, rfl⟩

/-- `⟨P(a) f^l, i_* w⟩ = δ_{l0} ⟨a × a, w⟩`. -/
theorem evalRing_powerOp_fibreHomology (s : Sphere k) {i : ℕ} (a : H X i) (l : ℕ)
    (w : HomologySum (X × X)) :
    evalRing (cls (2 * i) (powerOp k a) * cls 1 (firstClass X k) ^ l) (fibreHomology X s w) =
      if l = 0 then evalRing (crossRing (cls i a) (cls i a)) w else 0 := by
  rw [evalRing_fibreHomology, map_mul, map_pow, pullRing_fibre_firstClass, pullRing_cls,
    pull_fibre_powerOp, crossRing_cls (two_mul i).symm]
  split_ifs with h
  · rw [h, pow_zero, mul_one]
  · rw [zero_pow h, mul_zero, map_zero, LinearMap.zero_apply]

/-- `⟨T(b), i_* w⟩ = ⟨b + τ^* b, w⟩` and `⟨T'(b), i_* w⟩ = 0`. -/
theorem evalRing_transferClass_fibreHomology (hk : 1 ≤ k) (s : Sphere k) (e : Fin 2)
    (b : HRing (X × X)) (w : HomologySum (X × X)) :
    evalRing (transferClass X k e b) (fibreHomology X s w) =
      if e = 0 then evalRing (b + pullRing .prodSwap b) w else 0 := by
  rw [evalRing_fibreHomology]
  fin_cases e
  · exact congrArg (fun x ↦ evalRing x w) (pullRing_fibre_transferProd s b)
  · change evalRing (pullRing (fibre X s) (transferClass X k 1 b)) w = 0
    have h : pullRing (Cover.toSphere.comp (Cover.slice X s)) (cls k (sphereClass k)) = 0 := by
      have h1 : Cover.toSphere.comp (Cover.slice X s) =
          (ContinuousMap.const Unit s).comp (ContinuousMap.const (X × X) ()) := rfl
      have h2 : Subsingleton (H Unit k) := ModuleCat.subsingleton_of_isZero
        (TauCeti.isZero_singularCohomology_of_contractibleSpace _ _ _ _ (by omega))
      rw [h1, pullRing_comp, pullRing_cls, Subsingleton.elim (pull _ R k _) 0, map_zero, map_zero]
    rw [fibre_eq_comp, pullRing_comp, pullRing_mk_transferClass hk, coverClass_one, map_mul,
      ← pullRing_comp _ Cover.toSphere, h, mul_zero, map_zero, LinearMap.zero_apply]

/-- `⟨P(a) f^l, p_* (w × [S^k])⟩ = 0`. -/
theorem evalRing_powerOp_sphereHomology (hk : 1 ≤ k) {i : ℕ} (a : H X i) (l : ℕ)
    (w : HomologySum (X × X)) :
    evalRing (cls (2 * i) (powerOp k a) * cls 1 (firstClass X k) ^ l) (sphereHomology X k w) =
      0 := by
  rw [evalRing_sphereHomology, map_mul, map_pow, pullRing_mk_firstClass, pullRing_mk_powerOp]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [pow_zero, mul_one, ← coverClass_zero, evalRing_coverClass hk, ite_eq_right zero_ne_one]
  · rw [zero_pow hl.ne', mul_zero, map_zero, LinearMap.zero_apply]

/-- `⟨T(b), p_* (w × [S^k])⟩ = 0` and `⟨T'(b), p_* (w × [S^k])⟩ = ⟨b + τ^* b, w⟩`. -/
theorem evalRing_transferClass_sphereHomology (hk : 1 ≤ k) (e : Fin 2) (b : HRing (X × X))
    (w : HomologySum (X × X)) :
    evalRing (transferClass X k e b) (sphereHomology X k w) =
      if e = 1 then evalRing (b + pullRing .prodSwap b) w else 0 := by
  rw [evalRing_sphereHomology, pullRing_mk_transferClass hk, evalRing_coverClass hk]

/-! ### The classes `(u ⊗ u) ⊗ f_j` -/

/-- The conditions on the class `(u ⊗ u) ⊗ f_j`, for `u ∈ H_d(X; 𝔽₂)`. -/
structure IsSquareClass (k j : ℕ) {d : ℕ} (u : HomologyGroup X d)
    (w : HomologySum (WreathSquare X k)) : Prop where
  /-- `⟨P(a) f^l, w⟩ = δ_{lj} ⟨a, u⟩`. -/
  powerOp {i : ℕ} (a : H X i) (l : ℕ) :
    evalRing (cls (2 * i) (powerOp k a) * cls 1 (firstClass X k) ^ l) w =
      if l = j then evalRing (cls i a) (hcls d u) else 0
  /-- `⟨T(b), w⟩ = 0`. -/
  transferProd (b : HRing (X × X)) : evalRing (transferProd X k b) w = 0
  /-- `⟨T'(b), w⟩ = δ_{jk} ⟨b, u × u⟩`. -/
  transferSphere (b : HRing (X × X)) : evalRing (transferSphere X k b) w =
    if j = k then evalRing b (crossSum (hcls d u) (hcls d u)) else 0

/-- The transfer `T(v × v)` is zero. -/
theorem transferProd_crossRing_self {i : ℕ} (a : H X i) :
    transferProd X k (crossRing (cls i a) (cls i a)) = 0 := by
  change transferRing _ (coverClass X k 0 _) = 0
  rw [coverClass_zero, ← pullRing_mk_powerOp, transferRing_pullRing]

/-- `T'(v × v) = P(v) f^k`. -/
theorem transferSphere_crossRing_self {i : ℕ} (a : H X i) :
    transferSphere X k (crossRing (cls i a) (cls i a)) =
      cls (2 * i) (powerOp k a) * cls 1 (firstClass X k) ^ k :=
  transferSphere_eq (pullRing_mk_powerOp a)

private theorem mul_self_bit (x : F) : x * x = x := by rcases bit x with rfl | rfl <;> rfl

section Exists

variable {j d : ℕ} {I : Type*} [LinearOrder I]

/-- The conditions on `(u ⊗ u) ⊗ f_j` follow from the values on the elements of the additive
basis of the cohomology. -/
theorem isSquareClass_of_powerBasis (hk : 1 ≤ k) (hj : j ≤ k) (hX : ∀ p, Module.Finite F (H X p))
    {e : I → ℕ} {v : ∀ i, H X (e i)} (B : Basis I F (HRing X)) (hB : ∀ i, B i = cls (e i) (v i))
    (u : HomologyGroup X d) (w : HomologySum (WreathSquare X k))
    (h1 : ∀ i (l : Fin (k + 1)), evalRing (powerBasis hk hX B hB (.inl (i, l))) w =
      if (l : ℕ) = j then evalRing (B i) (hcls d u) else 0)
    (h2 : ∀ q : Pairs I, evalRing (powerBasis hk hX B hB (.inr (q, 0))) w = 0)
    (h3 : ∀ q : Pairs I, evalRing (powerBasis hk hX B hB (.inr (q, 1))) w = if j = k then
      evalRing (B q.1.1) (hcls d u) * evalRing (B q.1.2) (hcls d u) else 0) :
    IsSquareClass k j u w := by
  have hs (i i' : I) : pullRing .prodSwap (crossRing (B i) (B i')) = crossRing (B i') (B i) :=
    pullRing_swap_crossRing _ _
  have hT (b : HRing (X × X)) : evalRing (transferProd X k b) w = 0 := by
    refine LinearMap.congr_fun (f := evalRing.flip w ∘ₗ transferProd X k) (g := 0)
      ((crossBasis hX B B).ext fun ⟨i, i'⟩ ↦ ?_) b
    rw [crossBasis_apply, LinearMap.zero_apply, LinearMap.comp_apply, LinearMap.flip_apply]
    have key (i i' : I) (h : i < i') :
        evalRing (transferProd X k (crossRing (B i) (B i'))) w = 0 := by
      have := h2 ⟨(i, i'), h⟩
      rwa [powerBasis_inr, ← hB, ← hB] at this
    rcases lt_trichotomy i i' with h | rfl | h
    · exact key i i' h
    · rw [hB, transferProd_crossRing_self, map_zero, LinearMap.zero_apply]
    · rw [← hs, transferClass_swap hk, key i' i h]
  have hP (i : I) (l : ℕ) :
      evalRing (cls (2 * e i) (powerOp k (v i)) * cls 1 (firstClass X k) ^ l) w =
        if l = j then evalRing (cls (e i) (v i)) (hcls d u) else 0 := by
    rcases lt_or_ge k l with hl | hl
    · rw [firstClass_pow_eq_zero hl, mul_zero, map_zero, LinearMap.zero_apply,
        ite_eq_right (by omega)]
    · have := h1 i ⟨l, Nat.lt_succ_of_le hl⟩
      rwa [powerBasis_inl, hB] at this
  refine ⟨fun {i} a l ↦ ?_, hT, fun b ↦ ?_⟩
  · let φ : H X i →+ F :=
      { toFun a := evalRing (cls (2 * i) (powerOp k a) * cls 1 (firstClass X k) ^ l) w
        map_zero' := by rw [powerOp_zero, map_zero, zero_mul, map_zero, LinearMap.zero_apply]
        map_add' a a' := by
          have h : evalRing (transferProd X k (crossRing (cls i a) (cls i a')) *
              cls 1 (firstClass X k) ^ l) w = 0 := by
            cases l with
            | zero => rw [pow_zero, mul_one, hT]
            | succ l => rw [pow_succ', ← mul_assoc, mul_comm (transferProd X k _),
                firstClass_mul_transferClass, zero_mul, map_zero, LinearMap.zero_apply]
          rw [cls_powerOp_add, add_mul, add_mul, map_add, map_add, LinearMap.add_apply,
            LinearMap.add_apply, h, add_zero] }
    let ψ : H X i →ₗ[F] F := if l = j then evalRing.flip (hcls d u) ∘ₗ cls i else 0
    have h : φ.toZModLinearMap 2 = ψ := by
      have hB' (i : I) : ∃ a, B i = cls (e i) a := ⟨_, hB i⟩
      refine (degreeBasis B hB' i).ext fun ⟨i', hi'⟩ ↦ ?_
      obtain rfl := hi'
      rw [degreeBasis_apply, hB, cls_apply_same]
      refine (hP i' l).trans ?_
      dsimp only [ψ]
      split_ifs <;> rfl
    refine (LinearMap.congr_fun h a).trans ?_
    dsimp only [ψ]
    split_ifs <;> rfl
  · let ψ : HRing (X × X) →ₗ[F] F :=
      if j = k then evalRing.flip (crossSum (hcls d u) (hcls d u)) else 0
    have hψ (b) : ψ b = if j = k then evalRing b (crossSum (hcls d u) (hcls d u)) else 0 := by
      dsimp only [ψ]
      split_ifs <;> rfl
    rw [← hψ]
    refine LinearMap.congr_fun (f := evalRing.flip w ∘ₗ transferSphere X k)
      ((crossBasis hX B B).ext fun ⟨i, i'⟩ ↦ ?_) b
    rw [crossBasis_apply, LinearMap.comp_apply, LinearMap.flip_apply, hψ, evalRing_crossRing]
    have key (i i' : I) (h : i < i') : evalRing (transferSphere X k (crossRing (B i) (B i'))) w =
        if j = k then evalRing (B i) (hcls d u) * evalRing (B i') (hcls d u) else 0 := by
      have := h3 ⟨(i, i'), h⟩
      rwa [powerBasis_inr, ← hB, ← hB] at this
    rcases lt_trichotomy i i' with h | rfl | h
    · exact key i i' h
    · rw [mul_self_bit, hB, transferSphere_crossRing_self, hP]
      simp only [eq_comm]
    · rw [← hs, transferClass_swap hk, key i' i h, mul_comm]

/-- **Uniqueness of the class `(u ⊗ u) ⊗ f_j`.** -/
theorem IsSquareClass.unique (hk : 1 ≤ k) (hX : ∀ p, Module.Finite F (H X p))
    {u : HomologyGroup X d} {w w' : HomologySum (WreathSquare X k)} (h : IsSquareClass k j u w)
    (h' : IsSquareClass k j u w') : w = w' := by
  let B := homogeneousBasis (X := X) fun p ↦ finBasis F (H X p)
  let := IsWellOrder.linearOrder (WellOrderingRel (α := Σ p, Fin (finrank F (H X p))))
  refine evalRing_flip_injective ((powerBasis hk hX B (homogeneousBasis_apply _)).ext fun s ↦ ?_)
  rw [LinearMap.flip_apply, LinearMap.flip_apply]
  obtain ⟨i, l⟩ | ⟨q, e⟩ := s
  · rw [powerBasis_inl, h.powerOp, h'.powerOp]
  · rw [powerBasis_inr]
    fin_cases e
    · exact (h.transferProd _).trans (h'.transferProd _).symm
    · exact (h.transferSphere _).trans (h'.transferSphere _).symm

private theorem exists_isSquareClass_of_basis (hk : 1 ≤ k) (hj : j ≤ k)
    (hX : ∀ p, Module.Finite F (H X p)) {e : I → ℕ} {v : ∀ i, H X (e i)} (B : Basis I F (HRing X))
    (hB : ∀ i, B i = cls (e i) (v i)) (u : HomologyGroup X d) :
    ∃ w : HomologySum (WreathSquare X k), IsSquareClass k j u w := by
  let W := powerBasis hk hX B hB
  let val (i) : F := evalRing (B i) (hcls d u)
  have hval : {i | val i ≠ 0}.Finite :=
    finite_evalRing_ne_zero hX B (fun i ↦ ⟨_, hB i⟩) (hcls d u)
  let g : _ → F := Sum.elim (fun s : I × Fin (k + 1) ↦ if (s.2 : ℕ) = j then val s.1 else 0)
    fun s : Pairs I × Fin 2 ↦ if s.2 = 1 then if j = k then val s.1.1.1 * val s.1.1.2 else 0 else 0
  have hg : {s | W.constr ℕ g (W s) ≠ 0}.Finite := by
    simp only [Basis.constr_basis]
    refine Set.Finite.subset (((hval.prod Set.finite_univ).image Sum.inl).union
      ((((hval.prod hval).preimage Subtype.val_injective.injOn).prod Set.finite_univ).image
        Sum.inr)) ?_
    rintro (⟨i, l⟩ | ⟨q, e⟩) hs
    · refine .inl ⟨(i, l), ⟨fun h ↦ hs ?_, trivial⟩, rfl⟩
      change (if (l : ℕ) = j then val i else 0) = 0
      rw [h, ite_self]
    · refine .inr ⟨(q, e), ⟨⟨fun h ↦ hs ?_, fun h ↦ hs ?_⟩, trivial⟩, rfl⟩ <;>
      · change (if e = 1 then if j = k then val q.1.1 * val q.1.2 else 0 else 0) = 0
        simp only [h, zero_mul, mul_zero, ite_self]
  obtain ⟨w, hw⟩ := exists_homologySum_of_dual (finite_cohomology hX) W
    (exists_powerBasis_eq_cls hk hX B hB) (W.constr ℕ g) hg
  refine ⟨w, isSquareClass_of_powerBasis hk hj hX B hB u w (fun i l ↦ ?_) (fun q ↦ ?_)
    fun q ↦ ?_⟩ <;>
  · refine (hw _).trans ((W.constr_basis ℕ g _).trans ?_)
    rfl

/-- **Existence of the class `(u ⊗ u) ⊗ f_j`**, for a space with finite dimensional cohomology
groups. -/
theorem exists_isSquareClass (hk : 1 ≤ k) (hj : j ≤ k) (hX : ∀ p, Module.Finite F (H X p))
    (u : HomologyGroup X d) : ∃ w : HomologySum (WreathSquare X k), IsSquareClass k j u w :=
  let := IsWellOrder.linearOrder (WellOrderingRel (α := Σ p, Fin (finrank F (H X p))))
  exists_isSquareClass_of_basis hk hj hX (homogeneousBasis fun p ↦ finBasis F (H X p))
    (homogeneousBasis_apply _) u

end Exists

open Classical in
/-- **The class `(u ⊗ u) ⊗ f_j`** of `(X × X × S^k)/±`, for `u ∈ H_d(X; 𝔽₂)` and `j ≤ k`: the class
with the properties in `IsSquareClass`. (The value is `0` if there is no such class.) -/
def squareClass (k j : ℕ) {d : ℕ} (u : HomologyGroup X d) : HomologySum (WreathSquare X k) :=
  if h : ∃ w, IsSquareClass k j u w then h.choose else 0

section Properties

variable {j d : ℕ}

theorem isSquareClass_squareClass (hk : 1 ≤ k) (hj : j ≤ k) (hX : ∀ p, Module.Finite F (H X p))
    (u : HomologyGroup X d) : IsSquareClass k j u (squareClass k j u) := by
  have h := exists_isSquareClass hk hj hX u
  rw [squareClass, dite_eq_left h]
  exact h.choose_spec

/-- The homology cross product `u × u` is invariant under the exchange of the factors. -/
theorem pushSum_prodSwap_crossSum_self (u : HomologyGroup X d) :
    pushSum (.prodSwap : C(X × X, X × X)) (crossSum (hcls d u) (hcls d u)) =
      crossSum (hcls d u) (hcls d u) := by
  rw [crossSum_hcls, pushSum_hcls]
  exact congrArg (hcls (d + d)) (swap_cross_self u rfl)

/-- The image of `u × u` under the inclusion of a fibre has the properties of `(u ⊗ u) ⊗ f_0`. -/
theorem isSquareClass_fibreHomology (hk : 1 ≤ k) (s : Sphere k) (u : HomologyGroup X d) :
    IsSquareClass k 0 u (fibreHomology X s (crossSum (hcls d u) (hcls d u))) where
  powerOp a l := by
    rw [evalRing_powerOp_fibreHomology, evalRing_crossRing, mul_self_bit]
  transferProd b := by
    rw [evalRing_transferClass_fibreHomology hk, ite_eq_left rfl, map_add, LinearMap.add_apply,
      ← evalRing_pushSum, pushSum_prodSwap_crossSum_self]
    exact CharTwo.add_self_eq_zero _
  transferSphere b := by
    rw [evalRing_transferClass_fibreHomology hk, ite_eq_right _root_.one_ne_zero,
      ite_eq_right (by omega)]

/-- **`(u ⊗ u) ⊗ f_0` is the image of `u × u` under the inclusion of a fibre `X × X`.** -/
theorem squareClass_zero (hk : 1 ≤ k) (hX : ∀ p, Module.Finite F (H X p)) (s : Sphere k)
    (u : HomologyGroup X d) :
    squareClass k 0 u = fibreHomology X s (crossSum (hcls d u) (hcls d u)) :=
  (isSquareClass_squareClass hk (Nat.zero_le k) hX u).unique hk hX
    (isSquareClass_fibreHomology hk s u)

/-- **The cap product with `f` lowers the index**: `((u ⊗ u) ⊗ f_{j+1}) ∩ f = (u ⊗ u) ⊗ f_j`. -/
theorem capSum_squareClass_succ (hk : 1 ≤ k) (hj : j < k) (hX : ∀ p, Module.Finite F (H X p))
    (u : HomologyGroup X d) :
    capSum (firstClass X k) (squareClass k (j + 1) u) = squareClass k j u := by
  have h := isSquareClass_squareClass hk (Nat.succ_le_of_lt hj) hX u
  refine IsSquareClass.unique hk hX ⟨fun a l ↦ ?_, fun b ↦ ?_, fun b ↦ ?_⟩
    (isSquareClass_squareClass hk hj.le hX u)
  · rw [evalRing_capSum, mul_left_comm, ← pow_succ', h.powerOp]
    simp only [Nat.succ_inj]
  · rw [evalRing_capSum, firstClass_mul_transferClass, map_zero, LinearMap.zero_apply]
  · rw [evalRing_capSum, firstClass_mul_transferClass, map_zero, LinearMap.zero_apply,
      ite_eq_right hj.ne]

/-- The transfer of `(u ⊗ u) ⊗ f_k` to `X × X × S^k` is `u × u × [S^k]`: the evaluations of the
transfers of cohomology classes on the first class are the evaluations on the second. -/
theorem evalRing_transferRing_squareClass (hk : 1 ≤ k) (hX : ∀ p, Module.Finite F (H X p))
    (u : HomologyGroup X d) (y : HRing (Cover X k)) :
    evalRing (transferRing isQuotientCoveringMap_mk y) (squareClass k k u) =
      evalRing y (coverHomology X k (crossSum (hcls d u) (hcls d u))) := by
  have h := isSquareClass_squareClass hk le_rfl hX u
  let B := homogeneousBasis (X := X) fun p ↦ finBasis F (H X p)
  refine LinearMap.congr_fun
    (f := evalRing.flip (squareClass k k u) ∘ₗ transferRing isQuotientCoveringMap_mk)
    (g := evalRing.flip (coverHomology X k (crossSum (hcls d u) (hcls d u))))
    ((coverBasis hk hX B).ext fun ⟨⟨i, i'⟩, e⟩ ↦ ?_) y
  rw [coverBasis_apply, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.flip_apply,
    evalRing_coverClass hk]
  fin_cases e
  · exact h.transferProd _
  · exact (h.transferSphere _).trans ((ite_eq_left rfl).trans (ite_eq_left rfl).symm)

private theorem eq_hcls_of_evalRing {Y : Type} [TopologicalSpace Y] {w : HomologySum Y} {m : ℕ}
    (h : ∀ n ≠ m, ∀ a : H Y n, evalRing (cls n a) w = 0) : w = hcls m (w m) :=
  eq_of_evalRing fun n a ↦ by
    by_cases hn : n = m
    · subst hn
      rw [evalRing_cls, evalRing_cls_hcls]
    · rw [h n hn, evalRing_cls_hcls_ne hn]

/-- **The class `(u ⊗ u) ⊗ f_j` has degree `2 deg u + j`.** -/
theorem exists_squareClass_eq_hcls (hk : 1 ≤ k) (hj : j ≤ k) (hX : ∀ p, Module.Finite F (H X p))
    (u : HomologyGroup X d) : ∃ w, squareClass k j u = hcls (2 * d + j) w := by
  have h := isSquareClass_squareClass hk hj hX u
  refine ⟨_, eq_hcls_of_evalRing (m := 2 * d + j) fun n hn a ↦ ?_⟩
  let B := homogeneousBasis (X := X) fun p ↦ finBasis F (H X p)
  have hB := homogeneousBasis_apply (X := X) fun p ↦ finBasis F (H X p)
  let := IsWellOrder.linearOrder (WellOrderingRel (α := Σ p, Fin (finrank F (H X p))))
  have hdeg (i) (hi : i.1 ≠ d) : evalRing (B i) (hcls d u) = 0 := by
    rw [hB, evalRing_cls_hcls_ne hi]
  have hW := exists_powerBasis_eq_cls hk hX B hB
  refine LinearMap.congr_fun
    (f := evalRing.flip (squareClass k j u) ∘ₗ cls n) (g := 0)
    ((degreeBasis (powerBasis hk hX B hB) hW n).ext fun ⟨s, hs⟩ ↦ ?_) a
  rw [LinearMap.comp_apply, cls_degreeBasis, LinearMap.flip_apply, LinearMap.zero_apply]
  obtain ⟨i, l⟩ | ⟨q, e⟩ := s
  · rw [powerBasis_inl, h.powerOp, ← hB]
    split_ifs with hl
    · refine hdeg i fun hi ↦ hn ?_
      rw [← hs, ← hl, ← hi]
      rfl
    · rfl
  · rw [powerBasis_inr, ← hB, ← hB]
    fin_cases e
    · exact h.transferProd _
    · refine (h.transferSphere _).trans ?_
      rw [evalRing_crossRing]
      split_ifs with hl
      · by_cases h1 : q.1.1.1 = d
        · rw [hdeg q.1.2 fun h2 ↦ hn ?_, mul_zero]
          rw [← hs, hl]
          change q.1.1.1 + q.1.2.1 + 1 * k = _
          rw [h1, h2]
          ring
        · rw [hdeg _ h1, zero_mul]
      · rfl

end Properties

end TopComb.WreathSquare
