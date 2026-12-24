module

public import TopComb.ClassifyingSpaces.Circle.CircleLocalization
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Specialization of the Borel cohomology of a circle action

Let `K` be a field of characteristic zero and let the circle act on `X` with fixed point set `F`.
The Borel construction of `F` is `BS¹ × F`, with cohomology ring `H^*(F; K)[t]`. Restriction to `F`
and evaluation at `t = 1` give a homomorphism of `K`-algebras `Θ : H^*(X_{S¹}; K) → H^*(F; K)`.
Under the hypotheses of the localization theorem `Θ` is surjective with kernel `(t - 1) H^*(X_{S¹};
K)`, so

`H^*(X_{S¹}; K) ⊗_{H^*(BS¹; K)} K_η ≅ H^*(F; K)`

for the evaluation `η : H^*(BS¹; K) → K`, `η(c) = 1` (T. tom Dieck, *Transformation Groups*, de
Gruyter 1987, III.(4.15), for `p = 0`).

* `TopComb.CircleBorel.trivialBaseEquiv`: the ring `H^*(X_{S¹}; K) ≅ H^*(X; K)[t]` for trivial
  actions;
* `TopComb.CircleBorel.fixedSpecialization`: the homomorphism `Θ`;
* `TopComb.CircleBorel.fixedSpecialization_eq_zero_iff`: its kernel;
* `TopComb.CircleBorel.exists_tensorSpecializationEquiv`: the isomorphism with the tensor product;
* `TopComb.CircleBorel.fixedSpecialization_parity`: compatibility with the grading by parity;
* `TopComb.CircleBorel.fixedSpecialization_natural`: naturality for equivariant maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti DirectSum TensorProduct

namespace TopComb

/-! ### Evaluation of polynomials at one -/

section Algebra

variable (K R : Type*) [CommRing K] [Ring R] [Algebra K R]

/-- Evaluation at `1` of polynomials over a ring that need not be commutative. -/
def polynomialEvalOne : Polynomial R →ₐ[K] R where
  toRingHom := Polynomial.eval₂RingHom' (RingHom.id R) 1 fun _ ↦ Commute.one_right _
  commutes' _ := Polynomial.eval₂_C _ _

/-- The evaluation of a constant polynomial. -/
@[simp] theorem polynomialEvalOne_C (a : R) : polynomialEvalOne K R (Polynomial.C a) = a :=
  Polynomial.eval₂_C _ _

/-- The evaluation of the variable at `1`. -/
@[simp] theorem polynomialEvalOne_X : polynomialEvalOne K R Polynomial.X = 1 :=
  Polynomial.eval₂_X _ _

variable {R}

/-- Division with remainder by `T - 1`. -/
theorem exists_eq_C_add_X_sub_one_mul (P : Polynomial R) :
    ∃ Q, P = Polynomial.C (polynomialEvalOne K R P) + (Polynomial.X - 1) * Q := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨P', hP'⟩ := hP
    obtain ⟨Q', hQ'⟩ := hQ
    refine ⟨P' + Q', ?_⟩
    rw [map_add, Polynomial.C_add, mul_add, add_add_add_comm, ← hP', ← hQ']
  | monomial n a =>
    refine ⟨(∑ i ∈ Finset.range n, Polynomial.X ^ i) * Polynomial.C a, ?_⟩
    rw [← mul_assoc, mul_geom_sum, sub_mul, one_mul, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul,
      map_pow, polynomialEvalOne_X, one_pow, mul_one, polynomialEvalOne_C, Polynomial.X_pow_mul]
    abel

variable {K} {A B : Type*} [Ring A] [Ring B] [Algebra K A] [Algebra K B]

/-- **Specialization after localization.** Let `i : A → B` be a homomorphism, `t ∈ A` an element and
`B ≅ R[T]` with `i(t)` corresponding to `T`. If a power of `t` annihilates the kernel and the
cokernel of `i`, then restriction along `i` followed by the evaluation at `T = 1` is surjective with
kernel `(t - 1) A`. -/
theorem specialization_of_localization (i : A →ₐ[K] B) (e : Polynomial R ≃ₐ[K] B) (t : A)
    (hit : i t = e Polynomial.X) {r : ℕ}
    (hker : ∀ x, i x = 0 → t ^ r * x = 0) (hcoker : ∀ y, ∃ x, i x = i t ^ r * y) :
    (Function.Surjective fun x ↦ polynomialEvalOne K R (e.symm (i x))) ∧
      ∀ x, polynomialEvalOne K R (e.symm (i x)) = 0 ↔ ∃ z, x = (t - 1) * z := by
  have he (y : B) : e.symm (i t * y) = Polynomial.X * e.symm y := by
    rw [map_mul, hit, e.symm_apply_apply]
  refine ⟨fun a ↦ ?_, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · obtain ⟨x, hx⟩ := hcoker (e (Polynomial.C a))
    refine ⟨x, ?_⟩
    change polynomialEvalOne K R (e.symm (i x)) = a
    rw [hx, map_mul, map_pow, hit, e.symm_apply_apply, e.symm_apply_apply, map_mul, map_pow,
      polynomialEvalOne_X, one_pow, one_mul, polynomialEvalOne_C]
  · obtain ⟨Q, hQ⟩ := exists_eq_C_add_X_sub_one_mul K (e.symm (i x))
    rw [hx, Polynomial.C_0, zero_add] at hQ
    have hQ' : i x = (i t - 1) * e Q := by
      rw [← e.apply_symm_apply (i x), hQ, map_mul, map_sub, map_one, hit]
    obtain ⟨q, hq⟩ := hcoker (e Q)
    have hc : t ^ r * (t - 1) = (t - 1) * t ^ r :=
      (((Commute.refl t).pow_left r).sub_right (Commute.one_right _)).eq
    have h₀ : i (t ^ r * x - (t - 1) * q) = 0 := by
      have hc' := congrArg i hc
      simp only [map_mul, map_pow, map_sub, map_one] at hc' ⊢
      rw [hQ', hq, ← mul_assoc, ← mul_assoc, hc', sub_self]
    have h₁ : t ^ (r + r) * x = (t - 1) * (t ^ r * q) := by
      have h := hker _ h₀
      rw [mul_sub, sub_eq_zero, ← mul_assoc, ← mul_assoc, hc] at h
      rw [pow_add, h, mul_assoc]
    have h₂ := mul_geom_sum t (r + r)
    refine ⟨t ^ r * q - (∑ j ∈ Finset.range (r + r), t ^ j) * x, ?_⟩
    rw [mul_sub, ← h₁, ← mul_assoc, h₂, sub_mul, one_mul, sub_sub_cancel]
  · rintro ⟨z, rfl⟩
    rw [map_mul, map_mul, map_mul, map_sub, map_one, hit, map_sub, map_one, e.symm_apply_apply,
      map_sub, map_one, polynomialEvalOne_X, sub_self, zero_mul]

/-- Two surjective homomorphisms with the same kernel have isomorphic targets. -/
theorem exists_algEquiv_of_ker_eq {C : Type*} [Ring C] [Algebra K C] (f : A →ₐ[K] B) (g : A →ₐ[K] C)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : ∀ a, f a = 0 ↔ g a = 0) :
    ∃ e : B ≃ₐ[K] C, ∀ a, e (f a) = g a := by
  have h' (a a' : A) : f a = f a' ↔ g a = g a' := by
    rw [← sub_eq_zero, ← map_sub, h, map_sub, sub_eq_zero]
  let φ (b : B) : C := g (Function.surjInv hf b)
  have hφ (a : A) : φ (f a) = g a := (h' _ _).1 (Function.surjInv_eq hf _)
  let F : B →ₐ[K] C :=
    { toFun := φ
      map_one' := by rw [← map_one f, hφ, map_one]
      map_mul' := fun x y ↦ by
        obtain ⟨a, rfl⟩ := hf x
        obtain ⟨b, rfl⟩ := hf y
        rw [← map_mul, hφ, hφ, hφ, map_mul]
      map_zero' := by rw [← map_zero f, hφ, map_zero]
      map_add' := fun x y ↦ by
        obtain ⟨a, rfl⟩ := hf x
        obtain ⟨b, rfl⟩ := hf y
        rw [← map_add, hφ, hφ, hφ, map_add]
      commutes' := fun k ↦ by rw [← f.commutes, hφ, g.commutes] }
  refine ⟨AlgEquiv.ofBijective F ⟨fun x y hxy ↦ ?_, fun c ↦ ?_⟩, hφ⟩
  · obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    exact (h' _ _).2 ((hφ a).symm.trans (Eq.trans hxy (hφ b)))
  · obtain ⟨a, rfl⟩ := hg c
    exact ⟨f a, hφ a⟩

end Algebra

namespace CircleBorel

open CircleRelative (incl projection)

/-! ### Trivial actions -/

section Trivial

variable (K : Type) [CommRing K] {X : Type} [TopologicalSpace X] [MulAction Circle X]
  (hX : ∀ (g : Circle) (x : X), g • x = x)

/-- For a trivial action the map `ES¹ × X → X_{S¹} → X` is an isomorphism in cohomology. -/
theorem bijective_projection (n : ℕ) : Function.Bijective (cohomologyMap (K := K)
    (TopCat.ofHom ((projection hX).comp ⟨CircleNumeration.proj (P := MilnorJoin Circle × X),
      continuous_quotient_mk'⟩)) n) := by
  have := Lashof.contractible Circle
  let a : ContinuousMap.HomotopyEquiv (MilnorJoin Circle × X) X :=
    (Homeomorph.prodComm (MilnorJoin Circle) X).toHomotopyEquiv.trans
      (ContinuousMap.HomotopyEquiv.prodContractible X (MilnorJoin Circle))
  have h : (projection hX).comp ⟨CircleNumeration.proj (P := MilnorJoin Circle × X),
      continuous_quotient_mk'⟩ = a.toFun := by
    ext x
    change x.2 = ContinuousMap.HomotopyEquiv.prodContractible X (MilnorJoin Circle) (x.2, x.1)
    exact (ContinuousMap.congr_fun (ContinuousMap.HomotopyEquiv.prodContractible_toFun
      (X := X) (Y := MilnorJoin Circle)) (x.2, x.1)).symm
  rw [h]
  exact (homotopyPullback a (ModuleCat.of K K) n).bijective

variable (X) in
/-- The class `t` is an Euler class of the line bundle of `ES¹ × X → X_{S¹}`. -/
theorem isLineEulerClass_baseChern [ContinuousSMul Circle X] :
    (CircleNumeration.ofJoin X).IsLineEulerClass 1 (baseChern K X) :=
  (isLineEulerClass_circleChern K).pullback _ _ _

variable [ContinuousSMul Circle X]

/-- **Borel cohomology of a trivial action**: `H^*(X_{S¹}; K) ≅ H^*(X; K)[t]`, where the
coefficients are pulled back along the projection `X_{S¹} → X`. -/
def trivialBaseEquiv :
    Polynomial (CohomologyRing K (TopCat.of X)) ≃ₐ[K] CohomologyRing K (TopCat.of (Base X)) :=
  (isLineEulerClass_baseChern K X).polynomialEquiv (projection hX) (bijective_projection K hX)

/-- On coefficients the isomorphism is the pullback along `X_{S¹} → X`. -/
@[simp] theorem trivialBaseEquiv_C (x : CohomologyRing K (TopCat.of X)) :
    trivialBaseEquiv K hX (Polynomial.C x) =
      cohomologyRingMap (TopCat.ofHom (projection hX)) x := by
  change polynomialMap (TopCat.ofHom (projection hX)) (baseChern K X) _ = _
  rw [polynomialMap_C]

/-- The isomorphism maps the variable to `t`. -/
@[simp] theorem trivialBaseEquiv_X :
    trivialBaseEquiv K hX Polynomial.X = baseClass K X := by
  change polynomialMap (TopCat.ofHom (projection hX)) (baseChern K X) _ = _
  rw [polynomialMap_X]
  rfl

/-- For a trivial action: the evaluation `H^*(X_{S¹}; K) ≅ H^*(X; K)[t] → H^*(X; K)` at `t = 1`. -/
def trivialEvaluation :
    CohomologyRing K (TopCat.of (Base X)) →ₐ[K] CohomologyRing K (TopCat.of X) :=
  (polynomialEvalOne K _).comp (trivialBaseEquiv K hX).symm.toAlgHom

/-- The evaluation is a left inverse of the pullback along `X_{S¹} → X`. -/
@[simp] theorem trivialEvaluation_projection (x : CohomologyRing K (TopCat.of X)) :
    trivialEvaluation K hX (cohomologyRingMap (TopCat.ofHom (projection hX)) x) = x := by
  rw [← trivialBaseEquiv_C]
  exact (congrArg (polynomialEvalOne K _) ((trivialBaseEquiv K hX).symm_apply_apply _)).trans
    (polynomialEvalOne_C K _ x)

/-- The evaluation maps `t` to `1`. -/
@[simp] theorem trivialEvaluation_baseClass : trivialEvaluation K hX (baseClass K X) = 1 := by
  rw [← trivialBaseEquiv_X K hX]
  exact (congrArg (polynomialEvalOne K _) ((trivialBaseEquiv K hX).symm_apply_apply _)).trans
    (polynomialEvalOne_X K _)

/-- **Parity.** The evaluation maps a class of degree `n` to a sum of classes in degrees congruent
to `n` modulo two. -/
theorem trivialEvaluation_parity {n : ℕ} (y : CohomologyGroup K (TopCat.of (Base X)) n) {i : ℕ}
    (hi : i % 2 ≠ n % 2) : trivialEvaluation K hX (cohomologyOf n y) i = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hpull (a : CohomologyGroup K (TopCat.of X) n) : trivialEvaluation K hX (cohomologyOf n
        (cohomologyMap (TopCat.ofHom (projection hX)) n a)) i = 0 := by
      rw [← cohomologyRingMap_of, trivialEvaluation_projection]
      exact DirectSum.of_eq_of_ne _ _ _ fun h ↦ hi (by rw [h])
    match n, y, ih, hpull with
    | 0, y, _, hpull =>
      obtain ⟨a, rfl⟩ := ((isLineEulerClass_baseChern K X).bijective_low (projection hX)
        (ModuleCat.of K K) (bijective_projection K hX) two_pos).2 y
      exact hpull a
    | 1, y, _, hpull =>
      obtain ⟨a, rfl⟩ := ((isLineEulerClass_baseChern K X).bijective_low (projection hX)
        (ModuleCat.of K K) (bijective_projection K hX) one_lt_two).2 y
      exact hpull a
    | p + 2, y, ih, hpull =>
      obtain ⟨⟨a, b⟩, rfl⟩ := ((isLineEulerClass_baseChern K X).bijective_split (projection hX)
        (ModuleCat.of K K) (bijective_projection K hX) p).2 y
      have hb : cohomologyOf (p + 2) (cupRight (ModuleCat.of K K) (baseChern K X) p (p + 2) rfl b) =
          cohomologyOf p b * baseClass K X := by
        rw [cupRight_eq_cohomologyCup, baseClass, cohomologyOf_mul rfl]
      have h := ih p (by omega) b (by omega)
      change trivialEvaluation K hX (cohomologyOf (p + 2) (cohomologyMap (TopCat.ofHom
        (projection hX)) (p + 2) a + _)) i = 0
      rw [map_add, map_add, DirectSum.add_apply, hpull a, zero_add]
      refine (congrArg (fun z ↦ trivialEvaluation K hX z i) hb).trans ?_
      rw [map_mul, trivialEvaluation_baseClass, mul_one]
      exact h

end Trivial

/-! ### Restriction to the fixed point set -/

section Fixed

variable (K : Type) [CommRing K] (X : Type) [TopologicalSpace X] [MulAction Circle X]

omit [TopologicalSpace X] in
/-- The circle acts trivially on the fixed point set. -/
theorem fixedSet_smul (g : Circle) (x : fixedSetSubMulAction Circle X) : g • x = x :=
  Subtype.ext (x.2 g)

variable [ContinuousSMul Circle X]

/-- **The specialization homomorphism** `Θ : H^*(X_{S¹}; K) → H^*(X^{S¹}; K)`: restriction to the
fixed point set followed by the evaluation at `t = 1`. -/
def fixedSpecialization : CohomologyRing K (TopCat.of (Base X)) →ₐ[K]
    CohomologyRing K (TopCat.of (fixedSetSubMulAction Circle X)) :=
  (trivialEvaluation K (fixedSet_smul X)).comp
    (cohomologyRingMap (TopCat.ofHom (incl (fixedSetSubMulAction Circle X))))

/-- The definition of `Θ` as a composition. -/
theorem fixedSpecialization_apply (x : CohomologyRing K (TopCat.of (Base X))) :
    fixedSpecialization K X x = trivialEvaluation K (fixedSet_smul X) (cohomologyRingMap
      (TopCat.ofHom (incl (fixedSetSubMulAction Circle X))) x) := rfl

/-- The homomorphism `Θ` maps `t` to `1`. -/
@[simp] theorem fixedSpecialization_baseClass : fixedSpecialization K X (baseClass K X) = 1 := by
  rw [fixedSpecialization_apply, cohomologyRingMap_incl_baseClass, trivialEvaluation_baseClass]

variable {X}

/-- **Parity.** The homomorphism `Θ` maps a class of degree `n` to a sum of classes in degrees
congruent to `n` modulo two. -/
theorem fixedSpecialization_parity {n : ℕ} (y : CohomologyGroup K (TopCat.of (Base X)) n) {i : ℕ}
    (hi : i % 2 ≠ n % 2) : fixedSpecialization K X (cohomologyOf n y) i = 0 := by
  rw [fixedSpecialization_apply, cohomologyRingMap_of]
  exact trivialEvaluation_parity K _ _ hi

variable {K}

/-- **The specialization theorem.** If the localization theorem holds for the fixed point set, then
`Θ` is surjective with kernel `(t - 1) H^*(X_{S¹}; K)`. -/
theorem fixedSpecialization_of_localIso (h : IsCircleLocalIso K (fixedSetSubMulAction Circle X)) :
    Function.Surjective (fixedSpecialization K X) ∧
      ∀ x, fixedSpecialization K X x = 0 ↔ ∃ z, x = (baseClass K X - 1) * z := by
  obtain ⟨r, hker, hcoker⟩ := h
  exact specialization_of_localization (K := K)
    (cohomologyRingMap (TopCat.ofHom (incl (fixedSetSubMulAction Circle X))))
    (trivialBaseEquiv K (fixedSet_smul X)) (baseClass K X)
    (by rw [cohomologyRingMap_incl_baseClass, trivialBaseEquiv_X]) hker
    (fun y ↦ by rw [cohomologyRingMap_incl_baseClass]; exact hcoker y)

section Field

variable {K : Type} [Field K] [CharZero K] [T2Space X]
  (htaut : IsCircleTaut K (fixedSetSubMulAction Circle X))
  (hfin : IsFiniteSubgroupType (subMulActionCompl (fixedSetSubMulAction Circle X)))

include htaut hfin

/-- The localization theorem for the fixed point set of a circle action. -/
theorem isCircleLocalIso_fixedSet : IsCircleLocalIso K (fixedSetSubMulAction Circle X) :=
  circleLocalization (isClosed_fixedSetSubMulAction _ _) htaut hfin

/-- The homomorphism `Θ` is surjective. -/
theorem surjective_fixedSpecialization : Function.Surjective (fixedSpecialization K X) :=
  (fixedSpecialization_of_localIso (isCircleLocalIso_fixedSet htaut hfin)).1

/-- The kernel of `Θ` is `(t - 1) H^*(X_{S¹}; K)`. -/
theorem fixedSpecialization_eq_zero_iff (x : CohomologyRing K (TopCat.of (Base X))) :
    fixedSpecialization K X x = 0 ↔ ∃ z, x = (baseClass K X - 1) * z :=
  (fixedSpecialization_of_localIso (isCircleLocalIso_fixedSet htaut hfin)).2 x

end Field

end Fixed

/-! ### Naturality -/

section Natural

variable (K : Type) [CommRing K] {X Y : Type} [TopologicalSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] [TopologicalSpace Y] [MulAction Circle Y] [ContinuousSMul Circle Y]
  (f : EquivariantMap Circle X Y)

/-- The map `X_{S¹} → Y_{S¹}` of an equivariant map. -/
def borelInduced : C(Base X, Base Y) :=
  MilnorJoin.borelMap (G := Circle) f.toContinuousMap f.map_smul'

/-- The map of fixed point sets of an equivariant map. -/
def fixedInduced : C(fixedSetSubMulAction Circle X, fixedSetSubMulAction Circle Y) :=
  ⟨fun x ↦ ⟨f.toContinuousMap x, fun g ↦ by
    rw [← f.map_smul']; exact congrArg f.toContinuousMap (x.2 g)⟩, by fun_prop⟩

omit [ContinuousSMul Circle X] [ContinuousSMul Circle Y] in
/-- The class `t` is natural for equivariant maps. -/
theorem cohomologyRingMap_borelInduced_baseClass :
    cohomologyRingMap (TopCat.ofHom (borelInduced f)) (baseClass K Y) = baseClass K X := by
  rw [baseClass, cohomologyRingMap_of, baseChern, ← cohomologyMap_comp]
  exact congrArg (fun φ ↦ cohomologyOf 2 (cohomologyMap φ 2 (circleChern K)))
    (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

/-- For trivial actions the evaluation at `t = 1` is natural. -/
theorem trivialEvaluation_natural (hX : ∀ (g : Circle) (x : X), g • x = x)
    (hY : ∀ (g : Circle) (y : Y), g • y = y) (z : CohomologyRing K (TopCat.of (Base Y))) :
    trivialEvaluation K hX (cohomologyRingMap (TopCat.ofHom (borelInduced f)) z) =
      cohomologyRingMap (TopCat.ofHom f.toContinuousMap) (trivialEvaluation K hY z) := by
  obtain ⟨P, rfl⟩ := (trivialBaseEquiv K hY).surjective z
  induction P using Polynomial.induction_on with
  | C a =>
    rw [trivialBaseEquiv_C, trivialEvaluation_projection, ← cohomologyRingMap_comp]
    have : TopCat.ofHom (borelInduced f) ≫ TopCat.ofHom (projection hY) =
        TopCat.ofHom (projection hX) ≫ TopCat.ofHom f.toContinuousMap :=
      TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl
    rw [this, cohomologyRingMap_comp, trivialEvaluation_projection]
  | add P Q hP hQ =>
    rw [map_add, map_add, map_add, hP, hQ, map_add, map_add]
  | monomial n a h =>
    have hm := map_mul (trivialBaseEquiv K hY) (Polynomial.C a * Polynomial.X ^ n) Polynomial.X
    have hm' := map_mul (trivialEvaluation K hY)
      (trivialBaseEquiv K hY (Polynomial.C a * Polynomial.X ^ n)) (baseClass K Y)
    rw [pow_succ, ← mul_assoc, hm, trivialBaseEquiv_X, hm', map_mul, map_mul,
      h, cohomologyRingMap_borelInduced_baseClass, trivialEvaluation_baseClass, mul_one,
      trivialEvaluation_baseClass, mul_one]

/-- The equivariant map of fixed point sets of an equivariant map. -/
def fixedEquivariant :
    EquivariantMap Circle (fixedSetSubMulAction Circle X) (fixedSetSubMulAction Circle Y) :=
  ⟨fixedInduced f, fun g x ↦ by rw [fixedSet_smul, fixedSet_smul]⟩

/-- The homomorphism `Θ` is natural for equivariant maps. -/
theorem fixedSpecialization_natural (y : CohomologyRing K (TopCat.of (Base Y))) :
    fixedSpecialization K X (cohomologyRingMap (TopCat.ofHom (borelInduced f)) y) =
      cohomologyRingMap (TopCat.ofHom (fixedInduced f)) (fixedSpecialization K Y y) := by
  rw [fixedSpecialization_apply, fixedSpecialization_apply]
  refine Eq.trans ?_ (trivialEvaluation_natural K (fixedEquivariant f) (fixedSet_smul X)
    (fixedSet_smul Y) _)
  rw [← cohomologyRingMap_comp, ← cohomologyRingMap_comp]
  exact congrArg (fun φ ↦ trivialEvaluation K _ (cohomologyRingMap φ y))
    (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

end Natural

/-! ### The tensor product -/

section Tensor

variable (K : Type) [CommRing K]

/-- The cohomology ring of `BS¹` is commutative. -/
instance circleCohomologyCommRing :
    CommRing (CohomologyRing K (TopCat.of (MilnorJoin.Base Circle))) :=
  { (inferInstance : Ring (CohomologyRing K (TopCat.of (MilnorJoin.Base Circle)))) with
    mul_comm := fun x y ↦ by
      obtain ⟨P, rfl⟩ := (circleRingEquiv K).surjective x
      obtain ⟨Q, rfl⟩ := (circleRingEquiv K).surjective y
      rw [← map_mul, mul_comm, map_mul] }

/-- **The evaluation** `η : H^*(BS¹; K) → K` with `η(c) = 1`. -/
def circleEta : CohomologyRing K (TopCat.of (MilnorJoin.Base Circle)) →ₐ[K] K :=
  (polynomialEvalOne K K).comp (circleRingEquiv K).symm.toAlgHom

/-- The evaluation maps `c` to `1`. -/
@[simp] theorem circleEta_chern : circleEta K (cohomologyOf 2 (circleChern K)) = 1 := by
  rw [← circleRingEquiv_X]
  exact (congrArg (polynomialEvalOne K K) ((circleRingEquiv K).symm_apply_apply _)).trans
    (polynomialEvalOne_X K K)

/-- The evaluation is the unique homomorphism of `K`-algebras that maps `c` to `1`. -/
theorem circleEta_unique
    (φ : CohomologyRing K (TopCat.of (MilnorJoin.Base Circle)) →ₐ[K] K)
    (hφ : φ (cohomologyOf 2 (circleChern K)) = 1) : φ = circleEta K := by
  have h : φ.comp (circleRingEquiv K).toAlgHom = (circleEta K).comp (circleRingEquiv K).toAlgHom :=
    Polynomial.algHom_ext (by
      change φ (circleRingEquiv K _) = circleEta K (circleRingEquiv K _)
      rw [circleRingEquiv_X, hφ, circleEta_chern])
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨P, rfl⟩ := (circleRingEquiv K).surjective x
  exact DFunLike.congr_fun h P

/-- The evaluation vanishes on classes of odd degree. -/
theorem circleEta_of_odd {n : ℕ} (hn : Odd n)
    (x : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) n) :
    circleEta K (cohomologyOf n x) = 0 := by
  have := subsingleton_cohomology_circle_of_odd K hn
  rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- **The module** `K_η`: the ring `K` as an algebra over `H^*(BS¹; K)` along the evaluation `η`. -/
def EtaModule (K : Type) : Type := K

/-- The ring structure of `K_η` is that of `K`. -/
instance : CommRing (EtaModule K) := inferInstanceAs (CommRing K)

/-- The `K`-algebra structure of `K_η` is that of `K`. -/
instance : Algebra K (EtaModule K) := inferInstanceAs (Algebra K K)

/-- The cohomology ring of `BS¹` acts on `K_η` through `η`. -/
instance : Algebra (CohomologyRing K (TopCat.of (MilnorJoin.Base Circle))) (EtaModule K) :=
  (show CohomologyRing K (TopCat.of (MilnorJoin.Base Circle)) →+* EtaModule K from
    (circleEta K).toRingHom).toAlgebra

/-- The identity `K_η → K` as a homomorphism of rings. -/
def etaValue : EtaModule K →+* K := RingHom.id K

/-- The identity `K_η → K` maps `1` to `1`. -/
theorem etaValue_one : etaValue K 1 = 1 := rfl

/-- The action of the cohomology ring of `BS¹` on `K_η` is multiplication by the value of `η`. -/
theorem etaValue_smul (r : CohomologyRing K (TopCat.of (MilnorJoin.Base Circle)))
    (k : EtaModule K) : etaValue K (r • k) = circleEta K r * etaValue K k := by
  rw [Algebra.smul_def, map_mul]
  rfl

variable (X : Type) [TopologicalSpace X] [MulAction Circle X]

/-- The classes pulled back from `BS¹` commute with all classes. -/
theorem commute_baseProj (r : CohomologyRing K (TopCat.of (MilnorJoin.Base Circle)))
    (x : CohomologyRing K (TopCat.of (Base X))) :
    Commute (cohomologyRingMap (TopCat.ofHom (baseProj X)) r) x := by
  obtain ⟨P, rfl⟩ := (circleRingEquiv K).surjective r
  have hX : cohomologyRingMap (TopCat.ofHom (baseProj X)) (circleRingEquiv K Polynomial.X) =
      baseClass K X := by
    rw [circleRingEquiv_X, cohomologyRingMap_of]
    rfl
  induction P using Polynomial.induction_on with
  | C a =>
    rw [← Polynomial.algebraMap_eq, AlgEquiv.commutes, AlgHom.commutes]
    exact Algebra.commutes a x
  | add P Q hP hQ => rw [map_add, map_add]; exact hP.add_left hQ
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul, hX]
    exact h.mul_left (commute_baseClass K x)

/-- **The `H^*(BS¹; K)`-algebra** `H^*(X_{S¹}; K)`, along the pullback of the projection
`X_{S¹} → BS¹`. -/
instance baseAlgebra : Algebra (CohomologyRing K (TopCat.of (MilnorJoin.Base Circle)))
    (CohomologyRing K (TopCat.of (Base X))) :=
  (cohomologyRingMap (TopCat.ofHom (baseProj X))).toRingHom.toAlgebra' (commute_baseProj K X)

/-- The action of `H^*(BS¹; K)` is the product with the pulled back class. -/
theorem baseAlgebra_smul_def (r : CohomologyRing K (TopCat.of (MilnorJoin.Base Circle)))
    (x : CohomologyRing K (TopCat.of (Base X))) :
    r • x = cohomologyRingMap (TopCat.ofHom (baseProj X)) r * x := rfl

/-- The actions of `H^*(BS¹; K)` and of `K` commute. -/
instance : SMulCommClass (CohomologyRing K (TopCat.of (MilnorJoin.Base Circle))) K
    (CohomologyRing K (TopCat.of (Base X))) :=
  ⟨fun r k x ↦ by rw [baseAlgebra_smul_def, baseAlgebra_smul_def, mul_smul_comm]⟩

variable [ContinuousSMul Circle X]

/-- The homomorphism `Θ` is linear along the evaluation `η`. -/
theorem fixedSpecialization_smul (r : CohomologyRing K (TopCat.of (MilnorJoin.Base Circle)))
    (x : CohomologyRing K (TopCat.of (Base X))) :
    fixedSpecialization K X (r • x) = circleEta K r • fixedSpecialization K X x := by
  rw [baseAlgebra_smul_def, map_mul, Algebra.smul_def]
  refine congrArg (· * _) ?_
  obtain ⟨P, rfl⟩ := (circleRingEquiv K).surjective r
  have h : ((fixedSpecialization K X).comp (cohomologyRingMap (TopCat.ofHom (baseProj X)))).comp
      (circleRingEquiv K).toAlgHom = ((Algebra.ofId K _).comp (circleEta K)).comp
        (circleRingEquiv K).toAlgHom := Polynomial.algHom_ext (by
    change fixedSpecialization K X (cohomologyRingMap _ (circleRingEquiv K Polynomial.X)) =
      algebraMap K _ (circleEta K (circleRingEquiv K Polynomial.X))
    rw [circleRingEquiv_X, circleEta_chern, map_one, cohomologyRingMap_of]
    exact fixedSpecialization_baseClass K X)
  exact DFunLike.congr_fun h P

variable {K X}

/-- **Specialization as a tensor product.** If the localization theorem holds for the fixed point
set `F`, there is an isomorphism of `K`-algebras `H^*(X_{S¹}; K) ⊗_{H^*(BS¹; K)} K_η ≅ H^*(F; K)`
that maps `x ⊗ 1` to `Θ(x)`. -/
theorem exists_tensorSpecializationEquiv
    (h : IsCircleLocalIso K (fixedSetSubMulAction Circle X)) :
    ∃ e : (CohomologyRing K (TopCat.of (Base X)) ⊗[CohomologyRing K
        (TopCat.of (MilnorJoin.Base Circle))] EtaModule K) ≃ₐ[K]
          CohomologyRing K (TopCat.of (fixedSetSubMulAction Circle X)),
      ∀ x, e (x ⊗ₜ 1) = fixedSpecialization K X x := by
  let R := CohomologyRing K (TopCat.of (MilnorJoin.Base Circle))
  let A := CohomologyRing K (TopCat.of (Base X))
  let C := CohomologyRing K (TopCat.of (fixedSetSubMulAction Circle X))
  obtain ⟨hsurj, hker⟩ := fixedSpecialization_of_localIso h
  let j : A →ₐ[K] A ⊗[R] EtaModule K := Algebra.TensorProduct.includeLeft
  have hη (r : R) : r • (1 : EtaModule K) = circleEta K r := by
    rw [Algebra.smul_def, mul_one]
    rfl
  have hj : Function.Surjective j := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
    | tmul x k =>
      let r : R := algebraMap K R k
      refine ⟨r • x, ?_⟩
      change (r • x) ⊗ₜ[R] (1 : EtaModule K) = x ⊗ₜ k
      rw [TensorProduct.smul_tmul, hη]
      exact congrArg (x ⊗ₜ[R] ·) ((circleEta K).commutes k)
  refine exists_algEquiv_of_ker_eq j (fixedSpecialization K X) hj hsurj fun x ↦ ⟨fun hx ↦ ?_, ?_⟩
  · let : Module R C := Module.compHom C (circleEta K).toRingHom
    have hsmul (r : R) (c : C) : r • c = circleEta K r • c := rfl
    let φ : A →ₗ[R] EtaModule K →ₗ[R] C := LinearMap.mk₂ R
      (fun x k ↦ etaValue K k • fixedSpecialization K X x)
      (fun x y k ↦ by rw [map_add, smul_add])
      (fun r x k ↦ by rw [fixedSpecialization_smul, hsmul, smul_comm])
      (fun x k l ↦ by rw [map_add, add_smul])
      (fun r x k ↦ by rw [hsmul, etaValue_smul, mul_smul])
    have h₁ := congrArg (TensorProduct.lift φ) hx
    rw [map_zero] at h₁
    exact (one_smul K _).symm.trans h₁
  · intro hx
    obtain ⟨z, rfl⟩ := (hker x).1 hx
    let c : R := cohomologyOf 2 (circleChern K)
    have hc : (baseClass K X - 1) * z = c • z - z := by
      rw [sub_mul, one_mul, baseAlgebra_smul_def, cohomologyRingMap_of]
      rfl
    change ((baseClass K X - 1) * z) ⊗ₜ[R] (1 : EtaModule K) = 0
    rw [hc, TensorProduct.sub_tmul, TensorProduct.smul_tmul, hη, circleEta_chern]
    exact sub_self _

end Tensor

end CircleBorel

end TopComb
