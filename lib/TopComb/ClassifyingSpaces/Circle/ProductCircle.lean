module

public import TopComb.ClassifyingSpaces.Circle.UniversalCircle

/-!
# The cohomology ring of `BS¹ × X`

For every space `X` and every commutative ring `K` the cohomology ring of `BS¹ × X` is the
polynomial ring `H^*(X; K)[c]`, where `c` is the pullback of the generator of `H²(BS¹; K)`. No
finiteness condition on `X` is needed. The proof applies the split Gysin sequence to the circle
bundle `ES¹ × X → BS¹ × X`.

* `TopComb.TrivialCircleSpace`: a space with the trivial circle action;
* `TopComb.trivialOrbitHomeomorph`: `(ES¹ × X)/S¹ ≅ BS¹ × X`;
* `TopComb.circleProductRingEquiv`: `H^*(X; K)[T] ≃ H^*(BS¹ × X; K)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti Module DirectSum

namespace TopComb

/-- The space `X` with the trivial circle action. -/
def TrivialCircleSpace (X : Type*) : Type _ := X

namespace TrivialCircleSpace

variable (X : Type*)

/-- The topology of `X`. -/
instance [TopologicalSpace X] : TopologicalSpace (TrivialCircleSpace X) :=
  inferInstanceAs (TopologicalSpace X)

/-- The trivial action. -/
instance : MulAction Circle (TrivialCircleSpace X) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The trivial action is continuous. -/
instance [TopologicalSpace X] : ContinuousSMul Circle (TrivialCircleSpace X) :=
  ⟨continuous_snd⟩

/-- The identity from the space with trivial action to the space. -/
def toSpace [TopologicalSpace X] : C(TrivialCircleSpace X, X) := ⟨fun x ↦ x, continuous_id⟩

end TrivialCircleSpace

variable (X : Type) [TopologicalSpace X]

/-- The orbit space of `ES¹ × X`, with the trivial action on `X`, is `BS¹ × X`. -/
def trivialOrbitHomeomorph :
    orbitRel.Quotient Circle (MilnorJoin Circle × TrivialCircleSpace X) ≃ₜ
      MilnorJoin.Base Circle × X :=
  let q : MilnorJoin Circle × TrivialCircleSpace X → MilnorJoin.Base Circle × X :=
    Prod.map (Quotient.mk _) id
  have hq : IsOpenQuotientMap q :=
    MulAction.isOpenQuotientMap_quotientMk.prodMap IsOpenQuotientMap.id
  have hr {x y} : q x = q y ↔ orbitRel Circle (MilnorJoin Circle × TrivialCircleSpace X) x y := by
    constructor
    · intro h
      obtain ⟨g, hg⟩ := Quotient.exact (congrArg Prod.fst h)
      exact ⟨g, Prod.ext hg (congrArg Prod.snd h).symm⟩
    · rintro ⟨g, rfl⟩
      exact Prod.ext (Quotient.sound ⟨g, rfl⟩) rfl
  (Equiv.ofBijective (Quotient.lift q fun _ _ h ↦ hr.2 h)
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ h ↦ Quotient.sound (hr.1 h),
      fun y ↦ (hq.surjective y).imp' (Quotient.mk _) fun _ h ↦ h⟩).toHomeomorphOfContinuousOpen
    (hq.continuous.quotient_lift _)
    (IsOpenMap.of_comp
      (f := Quotient.mk (orbitRel Circle (MilnorJoin Circle × TrivialCircleSpace X)))
      continuous_quotient_mk' Quotient.mk_surjective hq.isOpenMap)

variable (K : Type) [CommRing K] {X}

/-- A homeomorphism is bijective on cohomology. -/
theorem bijective_cohomologyMap_homeomorph {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (h : S ≃ₜ T) (n : ℕ) :
    Function.Bijective (cohomologyMap (K := K) (TopCat.ofHom (h : C(S, T))) n) :=
  (homotopyPullback h.toHomotopyEquiv (ModuleCat.of K K) n).bijective

variable (X) in
/-- The projection `(ES¹ × X)/S¹ → X`. -/
def trivialOrbitProjection :
    C(orbitRel.Quotient Circle (MilnorJoin Circle × TrivialCircleSpace X), X) :=
  ContinuousMap.snd.comp (trivialOrbitHomeomorph X : C(_, MilnorJoin.Base Circle × X))

/-- The map `ES¹ × X → X` is an isomorphism in cohomology. -/
theorem bijective_pullback_trivial {K : Type} [CommRing K] (M : ModuleCat.{0} K) (n : ℕ) :
    Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
      (TopCat.ofHom ((trivialOrbitProjection X).comp
        ⟨CircleNumeration.proj (P := MilnorJoin Circle × TrivialCircleSpace X),
          continuous_quotient_mk'⟩)) n) := by
  have := Lashof.contractible Circle
  let a : ContinuousMap.HomotopyEquiv (MilnorJoin Circle × TrivialCircleSpace X) X :=
    (Homeomorph.prodComm (MilnorJoin Circle) X).toHomotopyEquiv.trans
      (ContinuousMap.HomotopyEquiv.prodContractible X (MilnorJoin Circle))
  have h : (trivialOrbitProjection X).comp
      ⟨CircleNumeration.proj (P := MilnorJoin Circle × TrivialCircleSpace X),
        continuous_quotient_mk'⟩ = a.toFun := by
    ext x
    change x.2 = ContinuousMap.HomotopyEquiv.prodContractible X (MilnorJoin Circle) (x.2, x.1)
    exact (ContinuousMap.congr_fun (ContinuousMap.HomotopyEquiv.prodContractible_toFun
      (X := X) (Y := MilnorJoin Circle)) (x.2, x.1)).symm
  rw [h]
  exact (homotopyPullback a M n).bijective

variable (X) in
/-- The pullback of the generator `c` to `(ES¹ × X)/S¹`. -/
def trivialOrbitChern : CohomologyGroup K
    (TopCat.of (orbitRel.Quotient Circle (MilnorJoin Circle × TrivialCircleSpace X))) 2 :=
  cohomologyMap (TopCat.ofHom (MilnorJoin.onOrbits
    (ContinuousMap.fst : C(MilnorJoin Circle × TrivialCircleSpace X, _)) fun (_ : Circle) _ ↦ rfl))
      2 (circleChern K)

variable (X) in
/-- The pullback of the generator `c` to `(ES¹ × X)/S¹` is an Euler class. -/
theorem isLineEulerClass_trivial :
    (CircleNumeration.ofJoin (TrivialCircleSpace X)).IsLineEulerClass 1 (trivialOrbitChern X K) :=
  (isLineEulerClass_circleChern K).pullback _ _ _

variable (X) in
/-- The cohomology ring of `(ES¹ × X)/S¹` as a polynomial ring. -/
def trivialOrbitRingEquiv : Polynomial (CohomologyRing K (TopCat.of X)) ≃ₐ[K] CohomologyRing K
    (TopCat.of (orbitRel.Quotient Circle (MilnorJoin Circle × TrivialCircleSpace X))) :=
  (isLineEulerClass_trivial X K).polynomialEquiv (trivialOrbitProjection X)
    fun n ↦ bijective_pullback_trivial (ModuleCat.of K K) n

variable (X) in
/-- The inverse homeomorphism `BS¹ × X → (ES¹ × X)/S¹` as a continuous map. -/
def trivialOrbitInverse : C(MilnorJoin.Base Circle × X,
    orbitRel.Quotient Circle (MilnorJoin Circle × TrivialCircleSpace X)) :=
  ⟨(trivialOrbitHomeomorph X).symm, (trivialOrbitHomeomorph X).symm.continuous⟩

variable (X) in
/-- The inverse homeomorphism is bijective on cohomology. -/
theorem bijective_trivialOrbitInverse (n : ℕ) : Function.Bijective
    (cohomologyMap (K := K) (TopCat.ofHom (trivialOrbitInverse X)) n) :=
  bijective_cohomologyMap_homeomorph K (trivialOrbitHomeomorph X).symm n

/-- **The cohomology ring of `BS¹ × X`.** For every space `X` and every commutative ring `K` the
map `H^*(X; K)[T] → H^*(BS¹ × X; K)` which is the pullback along the projection on coefficients and
maps `T` to the pullback of `c ∈ H²(BS¹; K)` is an isomorphism of `K`-algebras. -/
def circleProductRingEquiv : Polynomial (CohomologyRing K (TopCat.of X)) ≃ₐ[K]
    CohomologyRing K (TopCat.of (MilnorJoin.Base Circle × X)) :=
  (trivialOrbitRingEquiv X K).trans
    (cohomologyRingEquiv (TopCat.ofHom (trivialOrbitInverse X)) (bijective_trivialOrbitInverse X K))

/-- On coefficients the isomorphism is the pullback along the projection `BS¹ × X → X`. -/
@[simp] theorem circleProductRingEquiv_C (x : CohomologyRing K (TopCat.of X)) :
    circleProductRingEquiv K (Polynomial.C x) =
      cohomologyRingMap (TopCat.ofHom (ContinuousMap.snd : C(MilnorJoin.Base Circle × X, X)))
        x := by
  change cohomologyRingMap (TopCat.ofHom (trivialOrbitInverse X))
    (polynomialMap (TopCat.ofHom (trivialOrbitProjection X)) (trivialOrbitChern X K)
      (Polynomial.C x)) = _
  rw [polynomialMap_C, ← cohomologyRingMap_comp]
  congr 2
  exact TopCat.ext fun y ↦ congrArg Prod.snd ((trivialOrbitHomeomorph X).apply_symm_apply y)

/-- The isomorphism maps the variable to the pullback of the generator `c`. -/
@[simp] theorem circleProductRingEquiv_X :
    circleProductRingEquiv K (X := X) Polynomial.X = cohomologyOf 2
      (cohomologyMap (TopCat.ofHom (ContinuousMap.fst : C(MilnorJoin.Base Circle × X, _))) 2
        (circleChern K)) := by
  change cohomologyRingMap (TopCat.ofHom (trivialOrbitInverse X))
    (polynomialMap (TopCat.ofHom (trivialOrbitProjection X)) (trivialOrbitChern X K)
      Polynomial.X) = _
  rw [polynomialMap_X, cohomologyRingMap_of, trivialOrbitChern, ← cohomologyMap_comp]
  refine congrArg (fun f ↦ cohomologyOf 2 (cohomologyMap f 2 (circleChern K)))
    (TopCat.ext fun y ↦ ?_)
  obtain ⟨z, rfl⟩ := (trivialOrbitHomeomorph X).surjective y
  induction z using Quotient.inductionOn with | _ z
  exact congrArg _ ((trivialOrbitHomeomorph X).symm_apply_apply _)

end TopComb
