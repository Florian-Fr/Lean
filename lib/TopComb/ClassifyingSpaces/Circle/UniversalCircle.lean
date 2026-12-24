module

public import TopComb.ClassifyingSpaces.Circle.PolynomialCohomology
public import TopComb.TransformationGroups.LashofLog
public import TopComb.TransformationGroups.UniversalTwistedMilnor

/-!
# The cohomology ring of `BS¹`

The classifying space `BS¹` is the quotient of Milnor's countable join `ES¹` by the circle. For
every commutative ring `K` its cohomology ring is the polynomial ring `K[c]` on a class `c` of
degree two, an Euler class of the universal line bundle (T. tom Dieck, *Transformation Groups*, de
Gruyter 1987, III.(2.1), p. 184, for `K = ℤ`). For every `K`-module `M` the product with `c` is an
isomorphism `Hᵖ(BS¹; M) ≅ Hᵖ⁺²(BS¹; M)`.

* `TopComb.contractibleRingEquiv`: the cohomology ring of a contractible space;
* `TopComb.circleChern`: the class `c ∈ H²(BS¹; K)`;
* `TopComb.circleRingEquiv`: `K[T] ≃ H^*(BS¹; K)`, `T ↦ c`;
* `TopComb.bijective_smul_circleChernPow`, `TopComb.subsingleton_cohomology_circle_of_odd`: the
  groups `H²ᵏ(BS¹; K) = K · cᵏ` and `H²ᵏ⁺¹(BS¹; K) = 0`;
* `TopComb.bijective_cup_circleChern`: periodicity for all coefficients.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Set Topology MulAction TauCeti Module DirectSum

namespace TopComb

section Contractible

universe w

variable (K : Type w) [CommRing K] (X : TopCat.{w})

/-- The cohomology of a contractible space vanishes in positive degrees. -/
theorem subsingleton_cohomologyGroup_of_contractible [ContractibleSpace X] {n : ℕ} (hn : n ≠ 0) :
    Subsingleton (CohomologyGroup K X n) :=
  ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_contractibleSpace _ K _ X hn)

/-- On a path-connected space `K → H⁰(X; K)`, `r ↦ r · 1`, is bijective. -/
theorem bijective_cohomologyUnit [PathConnectedSpace X] :
    Function.Bijective (cohomologyUnit : K →+ CohomologyGroup K X 0) := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  constructor
  · intro r s hrs
    have h := congrArg (singularCohomologyZeroEval (k := K) x) hrs
    change singularCohomologyZeroEval x (r • X.singularCohomologyZeroOne (k := K)) =
      singularCohomologyZeroEval x (s • X.singularCohomologyZeroOne (k := K)) at h
    simpa using h
  · exact fun u ↦ ⟨singularCohomologyZeroEval (k := K) x u,
      (eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne x u).symm⟩

/-- **The cohomology ring of a contractible space** is the coefficient ring. -/
def contractibleRingEquiv [ContractibleSpace X] : K ≃ₐ[K] CohomologyRing K X :=
  AlgEquiv.ofBijective (Algebra.ofId K _) (by
    have h (r : K) : Algebra.ofId K (CohomologyRing K X) r =
      cohomologyOf 0 (cohomologyUnit r) := rfl
    constructor
    · intro r s hrs
      rw [h, h] at hrs
      exact (bijective_cohomologyUnit K X).1 (DirectSum.of_injective _ hrs)
    · intro x
      obtain ⟨r, hr⟩ := (bijective_cohomologyUnit K X).2 (x 0)
      refine ⟨r, (h r).trans (DFinsupp.ext fun n ↦ ?_)⟩
      rcases eq_or_ne n 0 with rfl | hn
      · exact (DirectSum.of_eq_same _ _).trans hr
      · have := subsingleton_cohomologyGroup_of_contractible K X hn
        exact Subsingleton.elim _ _)

end Contractible

/-- Every map between contractible spaces is an isomorphism in cohomology. -/
theorem bijective_pullback_of_contractible {K : Type} [CommRing K] (M : ModuleCat.{0} K)
    {S X : Type} [TopologicalSpace S] [TopologicalSpace X] [ContractibleSpace S]
    [ContractibleSpace X] (f : C(S, X)) (n : ℕ) :
    Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
      (TopCat.ofHom f) n) := by
  obtain ⟨a⟩ := ContractibleSpace.hequiv S X
  obtain ⟨x, hx⟩ := id_nullhomotopic X
  have h : a.toFun.Homotopic f :=
    (hx.comp (ContinuousMap.Homotopic.refl a.toFun)).trans
      (hx.comp (ContinuousMap.Homotopic.refl f)).symm
  rw [← TopCat.Homotopy.congr_singularCohomologyMap (f := TopCat.ofHom a.toFun)
    (g := TopCat.ofHom f) h.some (ModuleCat.of K K) K M n]
  exact (homotopyPullback a M n).bijective

section Circle

variable (K : Type) [CommRing K]

/-- The numeration of the universal circle space. -/
def universalNumeration : CircleNumeration (MilnorJoin Circle) :=
  (CircleNumeration.nonempty ⟨ContinuousMap.id _, fun _ _ ↦ rfl⟩).some

/-- **The generator** `c ∈ H²(BS¹; K)`: an Euler class of the universal complex line bundle
`ES¹ ×_{S¹} ℂ → BS¹`. -/
def circleChern : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) 2 :=
  (universalNumeration.exists_isLineEulerClass 1 K).choose

/-- The class `c` is an Euler class of the universal line bundle. -/
theorem isLineEulerClass_circleChern :
    universalNumeration.IsLineEulerClass 1 (circleChern K) :=
  (universalNumeration.exists_isLineEulerClass 1 K).choose_spec

variable {K} in
/-- The map `ES¹ → BS¹ → pt` is an isomorphism in cohomology, since `ES¹` is contractible. -/
theorem bijective_pullback_universal_point (M : ModuleCat.{0} K) (n : ℕ) :
    Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
      (TopCat.ofHom ((ContinuousMap.const (MilnorJoin.Base Circle) PUnit.unit.{1}).comp
        ⟨CircleNumeration.proj (P := MilnorJoin Circle), continuous_quotient_mk'⟩)) n) :=
  have := Lashof.contractible Circle
  bijective_pullback_of_contractible M _ n

/-- **The cohomology ring of `BS¹`** (T. tom Dieck, *Transformation Groups*, III.(2.1), p. 184): the
isomorphism of `K`-algebras `K[T] ≃ H^*(BS¹; K)`, `T ↦ c`, for every commutative ring `K`. -/
def circleRingEquiv : Polynomial K ≃ₐ[K] CohomologyRing K (TopCat.of (MilnorJoin.Base Circle)) :=
  (Polynomial.mapAlgEquiv (contractibleRingEquiv K (TopCat.of PUnit.{1}))).trans
    ((isLineEulerClass_circleChern K).polynomialEquiv (ContinuousMap.const _ PUnit.unit)
      (bijective_pullback_universal_point (ModuleCat.of K K)))

/-- The isomorphism maps the variable to the class `c` in degree two. -/
@[simp] theorem circleRingEquiv_X :
    circleRingEquiv K Polynomial.X = cohomologyOf 2 (circleChern K) := by
  change polynomialMap _ _ (Polynomial.map _ Polynomial.X) = _
  rw [Polynomial.map_X, polynomialMap_X]

/-- The powers `cᵏ ∈ H²ᵏ(BS¹; K)`. -/
def circleChernPow : ∀ k : ℕ, CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) (2 * k)
  | 0 => cohomologyOne
  | k + 1 => cohomologyCup rfl (circleChernPow k) (circleChern K)

/-- The class `cᵏ` is the `k`-th power of `c` in the cohomology ring. -/
theorem cohomologyOf_circleChernPow (k : ℕ) :
    cohomologyOf (2 * k) (circleChernPow K k) = cohomologyOf 2 (circleChern K) ^ k := by
  induction k with
  | zero => rw [pow_zero]; exact cohomologyOf_one
  | succ k ih => rw [pow_succ, ← ih, cohomologyOf_mul rfl]; rfl

/-- **The grading**: the isomorphism maps the monomial `a Tᵏ` to the class `a cᵏ` of degree `2k`. -/
theorem circleRingEquiv_monomial (k : ℕ) (a : K) :
    circleRingEquiv K (Polynomial.monomial k a) =
      cohomologyOf (2 * k) (a • circleChernPow K k) := by
  rw [map_smul, cohomologyOf_circleChernPow, ← circleRingEquiv_X, ← map_pow, ← map_smul,
    Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]

private theorem apply_even (f : Polynomial K) (k : ℕ) :
    circleRingEquiv K f (2 * k) = f.coeff k • circleChernPow K k := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, DirectSum.add_apply, hf, hg, Polynomial.coeff_add, add_smul]
  | monomial j a =>
    rw [circleRingEquiv_monomial]
    by_cases h : j = k
    · subst h
      rw [Polynomial.coeff_monomial_same]
      exact DirectSum.of_eq_same _ _
    · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm h), zero_smul]
      exact DirectSum.of_eq_of_ne _ _ _ (by omega)

/-- `K → H²ᵏ(BS¹; K)`, `a ↦ a cᵏ`, is bijective: the group `H²ᵏ(BS¹; K)` is free of rank one on
`cᵏ`. -/
theorem bijective_smul_circleChernPow (k : ℕ) :
    Function.Bijective fun a : K ↦ a • circleChernPow K k := by
  constructor
  · intro a b hab
    have h : circleRingEquiv K (Polynomial.monomial k a) =
        circleRingEquiv K (Polynomial.monomial k b) := by
      rw [circleRingEquiv_monomial, circleRingEquiv_monomial, show a • circleChernPow K k =
        b • circleChernPow K k from hab]
    exact Polynomial.monomial_injective k ((circleRingEquiv K).injective h)
  · intro x
    obtain ⟨f, hf⟩ := (circleRingEquiv K).surjective (cohomologyOf (2 * k) x)
    refine ⟨f.coeff k, (apply_even K f k).symm.trans ?_⟩
    rw [hf]
    exact DirectSum.of_eq_same _ _

/-- The cohomology of `BS¹` vanishes in odd degrees. -/
theorem subsingleton_cohomology_circle_of_odd {n : ℕ} (hn : Odd n) :
    Subsingleton (CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) n) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨f, hf⟩ := (circleRingEquiv K).surjective (cohomologyOf n x)
  have h : circleRingEquiv K f n = 0 := by
    clear hf
    induction f using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add, DirectSum.add_apply, hf, hg, add_zero]
    | monomial j a =>
      rw [circleRingEquiv_monomial]
      exact DirectSum.of_eq_of_ne _ _ _ (by obtain ⟨m, rfl⟩ := hn; omega)
  rw [hf] at h
  exact (DirectSum.of_eq_same _ _).symm.trans h

variable {K} (M : ModuleCat.{0} K)

/-- **Periodicity with general coefficients** (T. tom Dieck, *Transformation Groups*, III.2, p.
184): multiplication by `c` is an isomorphism `Hᵖ(BS¹; M) ≅ Hᵖ⁺²(BS¹; M)` for every `p ≥ 0` and
every `K`-module `M`. -/
theorem bijective_cup_circleChern (p : ℕ) :
    Function.Bijective (cupRight M (circleChern K) p (p + 2) rfl) := by
  have h := (isLineEulerClass_circleChern K).bijective_split
    (ContinuousMap.const _ PUnit.unit.{1}) M (bijective_pullback_universal_point M) p
  have hs : Subsingleton ((TopCat.of PUnit.{1}).singularCohomology (ModuleCat.of K K) K M
      (p + 2)) :=
    ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_of_contractibleSpace _ K M _ (by omega))
  constructor
  · intro a b hab
    have := h.1 (show _ + cupRight M (circleChern K) p (p + 2) rfl (0, a).2 =
      _ + cupRight M (circleChern K) p (p + 2) rfl (0, b).2 from congrArg (_ + ·) hab)
    exact congrArg Prod.snd this
  · intro y
    obtain ⟨⟨a, b⟩, hab⟩ := h.2 y
    refine ⟨b, Eq.trans ?_ hab⟩
    rw [Subsingleton.elim a 0]
    simp only [map_zero, zero_add]

/-- In degrees zero and one the cohomology of `BS¹` with coefficients in `M` is that of a point. -/
theorem bijective_cohomology_circle_low {n : ℕ} (hn : n < 2) :
    Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
      (TopCat.ofHom (ContinuousMap.const (MilnorJoin.Base Circle) PUnit.unit.{1})) n) :=
  (isLineEulerClass_circleChern K).bijective_low _ M (bijective_pullback_universal_point M) hn

end Circle

end TopComb
