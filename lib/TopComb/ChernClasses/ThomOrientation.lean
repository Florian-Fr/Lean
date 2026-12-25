module

public import TopComb.ChernClasses.ThomProduct
public import TauCeti.AlgebraicTopology.Cohomology.Local.Linear
public import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Thom classes and real isomorphisms of the fibres

Let `E` and `E'` be complex vector bundles of rank `r` over `X` and `Y`, given as families of
projections, and `A : E_x → E'_y` a real linear isomorphism of two fibres. The Thom classes restrict
to classes `u_E|_x ∈ H^{2r}(E_x, E_x − 0; K)` and `u_{E'}|_y ∈ H^{2r}(E'_y, E'_y − 0; K)`.

* `HasRank.pullback_fibreThom_of_linear`: a complex linear isomorphism `B : E_x → E'_y` pulls
  `u_{E'}|_y` back to `u_E|_x`;
* `HasRank.pullback_fibreThom`: **a real linear isomorphism** `A : E_x → E'_y` pulls `u_{E'}|_y`
  back to `± u_E|_x`, with the sign of the determinant of `B⁻¹ A` for any complex linear isomorphism
  `B : E_x → E'_y`. The sign is `+` if and only if `A` respects the orientations given by the
  complex structures;
* `HasRank.pullback_fibreThom_of_conj`: a conjugate linear isomorphism gives the sign `(-1)^r`, in
  particular `-1` for line bundles.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology Module Set TauCeti
open scoped ComplexConjugate

namespace TopComb.ComplexProjectionBundle

variable {X V Y W : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [TopologicalSpace Y] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (E : ComplexProjectionBundle X V) {E' : ComplexProjectionBundle Y W} {r : ℕ}

/-- The pair `(E_x, E_x − 0)` of a fibre. -/
abbrev fibrePair (x : X) : TopPair := TopPair.ofSubset (X := TopCat.of (E.fiber x)) {0}ᶜ

/-- The inclusion of a fibre in the total space. -/
def fibreIncl (x : X) : C(E.fiber x, E.Tot) :=
  ⟨fun v ↦ .of x v.1 v.2, Tot.continuous_iff.2 ⟨continuous_const, continuous_subtype_val⟩⟩

/-- The inclusion `(E_x, E_x − 0) → (E, E − 0)`. -/
def fibrePairMap (x : X) : E.fibrePair x ⟶ E.thomPair :=
  pairHom (E.fibreIncl x) fun a ↦ ⟨⟨E.fibreIncl x a.1, fun h ↦ a.2 (Subtype.ext h)⟩, rfl⟩

variable {E} [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (hr : E.HasRank r)
  (hr' : E'.HasRank r) (K : Type) [CommRing K]

/-- **The restriction of the Thom class to a fibre**, `u_E|_x ∈ H^{2r}(E_x, E_x − 0; K)`. -/
def HasRank.fibreThom (x : X) : PairCohomology.Group K (E.fibrePair x) (2 * r) :=
  PairLocalization.rel (ModuleCat.of K K) (E.fibrePairMap x) (2 * r) (hr.thomClass K)

/-- The map of bundles over points given by a complex linear isomorphism of two fibres. -/
def fibreFiberMap {x : X} {y : Y} (B : E.fiber x ≃L[ℂ] E'.fiber y) :
    FiberMap (.const Unit y) (E.pullback (.const Unit x)) E' where
  op := .const _ ((E'.fiber y).subtypeL.comp ((B : E.fiber x →L[ℂ] E'.fiber y).comp
    ((E.pr x).codRestrict (E.fiber x) fun v ↦ E.mem_fiber.2 (E.idem x v))))
  mem _ _ _ := Subtype.property _
  inj _ v hv h := by
    have h₁ := B.map_eq_zero_iff.1 (Subtype.ext h)
    exact (E.mem_fiber.1 hv).symm.trans (congrArg Subtype.val h₁)

theorem rel_comp {P Q S : TopPair.{0}} (f : P ⟶ Q) (g : Q ⟶ S) (n : ℕ)
    (a : PairCohomology.Group K S n) : PairLocalization.rel (ModuleCat.of K K) (f ≫ g) n a =
      PairLocalization.rel (ModuleCat.of K K) f n (PairLocalization.rel (ModuleCat.of K K) g n a) :=
  ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_comp
    (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) f g n) a

/-- **Complex linear isomorphisms of fibres** preserve the restrictions of the Thom classes. -/
theorem HasRank.pullback_fibreThom_of_linear {x : X} {y : Y} (B : E.fiber x ≃L[ℂ] E'.fiber y) :
    PairLocalization.rel (ModuleCat.of K K) B.complZeroPairIso.hom (2 * r) (hr'.fibreThom K y) =
      hr.fibreThom K x := by
  let F := E.pullback (.const Unit x)
  let ι : E.fibrePair x ⟶ F.thomPair :=
    pairHom (P := E.fibrePair x) (Q := F.thomPair) ⟨fun v ↦ .of () v.1 v.2,
      Tot.continuous_iff.2 ⟨continuous_const, continuous_subtype_val⟩⟩
        fun a ↦ ⟨⟨.of () a.1.1 a.1.2, fun h ↦ a.2 (Subtype.ext h)⟩, rfl⟩
  have h₁ : ι ≫ (E.fibreMap x).thomMap = E.fibrePairMap x := pair_hom_ext fun _ ↦ rfl
  have h₂ : ι ≫ (fibreFiberMap B).thomMap = B.complZeroPairIso.hom ≫ E'.fibrePairMap y :=
    pair_hom_ext fun v ↦ by
      refine Eq.trans ?_ (congrArg (E'.fibreIncl y) (B.complZeroPairIso_hom_fst_apply v)).symm
      exact Tot.ext rfl (congrArg (fun w ↦ (B w).1) (Subtype.ext (E.mem_fiber.1 v.2)))
  rw [fibreThom, fibreThom, ← rel_comp, ← h₂, ← h₁, rel_comp, rel_comp,
    (E.fibreMap x).thomMap_thomClass (hr.pullback _) K hr,
    (fibreFiberMap B).thomMap_thomClass (hr.pullback _) K hr']

/-- A complex linear isomorphism as a real linear isomorphism. -/
def realEquiv {M N : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] [NormedAddCommGroup N]
    [NormedSpace ℂ N] (B : M ≃L[ℂ] N) : M ≃L[ℝ] N where
  toFun := B
  invFun := B.symm
  map_add' := map_add B
  map_smul' c v := map_smul B (c : ℂ) v
  left_inv := B.symm_apply_apply
  right_inv := B.apply_symm_apply
  continuous_toFun := B.continuous
  continuous_invFun := B.symm.continuous

variable (E E') in
/-- The real linear automorphism `B⁻¹ A` of the fibre `E_x`, for a real linear isomorphism `A` and a
complex linear isomorphism `B` of `E_x` onto `E'_y`. -/
def fibreAut {x : X} {y : Y} (A : E.fiber x ≃L[ℝ] E'.fiber y) (B : E.fiber x ≃L[ℂ] E'.fiber y) :
    E.fiber x ≃L[ℝ] E.fiber x :=
  A.trans (realEquiv B).symm

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem apply_fibreAut {x : X} {y : Y} (A : E.fiber x ≃L[ℝ] E'.fiber y)
    (B : E.fiber x ≃L[ℂ] E'.fiber y) (v : E.fiber x) : B (fibreAut E E' A B v) = A v :=
  B.apply_symm_apply (A v)

/-- **Real linear isomorphisms of fibres** preserve the restrictions of the Thom classes up to the
sign of the determinant of `B⁻¹ A`, for any complex linear isomorphism `B` of the fibres. -/
theorem HasRank.pullback_fibreThom {x : X} {y : Y} (A : E.fiber x ≃L[ℝ] E'.fiber y)
    (B : E.fiber x ≃L[ℂ] E'.fiber y) :
    PairLocalization.rel (ModuleCat.of K K) A.complZeroPairIso.hom (2 * r) (hr'.fibreThom K y) =
      (SignType.sign (fibreAut E E' A B : E.fiber x →L[ℝ] E.fiber x).det : ℤ) •
        hr.fibreThom K x := by
  let C := fibreAut E E' A B
  have h₁ : A.complZeroPairIso.hom = C.complZeroPairIso.hom ≫ B.complZeroPairIso.hom :=
    pair_hom_ext fun v ↦ by
      refine (A.complZeroPairIso_hom_fst_apply v).trans ((apply_fibreAut A B v).symm.trans ?_)
      refine (congrArg B (C.complZeroPairIso_hom_fst_apply v).symm).trans ?_
      exact (B.complZeroPairIso_hom_fst_apply _).symm
  rw [h₁, rel_comp, hr.pullback_fibreThom_of_linear hr' K B,
    ContinuousLinearEquiv.complZeroPairIso_hom]
  have h := singularCohomologyMap_continuousLinearMap_compl_zero (ModuleCat.of K K)
    (ModuleCat.of K K) (C : E.fiber x →L[ℝ] E.fiber x) C.mapsTo_compl_zero (2 * r)
  refine (ConcreteCategory.congr_hom h _).trans ?_
  exact LinearMap.congr_fun (ModuleCat.hom_zsmul _ _) (hr.fibreThom K x)

/-! ### Conjugate linear isomorphisms -/

/-- The conjugation of `ℂⁿ` as a real linear isomorphism. -/
def conjReal (n : ℕ) : EuclideanSpace ℂ (Fin n) ≃L[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun := conjEuclidean n
  invFun := (conjEuclidean n).symm
  map_add' := map_add _
  map_smul' c v := ((conjEuclidean n).map_smulₛₗ (c : ℂ) v).trans
    (congrArg (· • conjEuclidean n v) (Complex.conj_ofReal c))
  left_inv := (conjEuclidean n).symm_apply_apply
  right_inv := (conjEuclidean n).apply_symm_apply
  continuous_toFun := (conjEuclidean n).continuous
  continuous_invFun := (conjEuclidean n).symm.continuous

/-- The real determinant of the conjugation of `ℂⁿ` is `(-1)ⁿ`. -/
theorem det_conjReal (n : ℕ) :
    LinearMap.det (conjReal n).toLinearEquiv.toLinearMap = (-1) ^ n := by
  let e : EuclideanSpace ℂ (Fin n) ≃ₗ[ℝ] (Fin n → ℂ) := WithLp.linearEquiv 2 ℝ (Fin n → ℂ)
  have h : (e : EuclideanSpace ℂ (Fin n) →ₗ[ℝ] (Fin n → ℂ)) ∘ₗ
      (conjReal n).toLinearEquiv.toLinearMap ∘ₗ (e.symm : (Fin n → ℂ) →ₗ[ℝ] _) =
        LinearMap.pi fun i ↦ Complex.conjAe.toLinearEquiv.toLinearMap ∘ₗ LinearMap.proj i :=
    LinearMap.ext fun _ ↦ rfl
  rw [← LinearMap.det_conj _ e, h, LinearMap.det_pi, Finset.prod_const, Complex.det_conjAe,
    Finset.card_univ, Fintype.card_fin]

/-- **Conjugate linear isomorphisms of fibres** multiply the restrictions of the Thom classes by
`(-1)^r`. For line bundles the sign is `-1`. -/
theorem HasRank.pullback_fibreThom_of_conj {x : X} {y : Y} (A : E.fiber x ≃L[ℝ] E'.fiber y)
    (hA : ∀ (c : ℂ) v, A (c • v) = conj c • A v) :
    PairLocalization.rel (ModuleCat.of K K) A.complZeroPairIso.hom (2 * r) (hr'.fibreThom K y) =
      (-1 : ℤ) ^ r • hr.fibreThom K x := by
  let e : EuclideanSpace ℂ (Fin r) ≃L[ℂ] E.fiber x := (hr.fibreIsometry x).toContinuousLinearEquiv
  let e' : EuclideanSpace ℂ (Fin r) ≃L[ℝ] E.fiber x := realEquiv e
  let J : E.fiber x ≃L[ℝ] E.fiber x := (e'.symm.trans (conjReal r)).trans e'
  have hJ (c : ℂ) (v : E.fiber x) : J (c • v) = conj c • J v := by
    change e (conjEuclidean r (e.symm (c • v))) = conj c • e (conjEuclidean r (e.symm v))
    rw [map_smul, map_smulₛₗ, map_smul]
  let B' : E.fiber x ≃L[ℝ] E'.fiber y := J.trans A
  let B : E.fiber x ≃L[ℂ] E'.fiber y :=
    { B' with
      map_smul' := fun c v ↦ (congrArg A (hJ c v)).trans ((hA _ _).trans
        (congrArg (· • A (J v)) (Complex.conj_conj c))) }
  have hJJ (v : E.fiber x) : J (J v) = v := by
    change e (conjEuclidean r (e.symm (e (conjEuclidean r (e.symm v))))) = v
    rw [e.symm_apply_apply]
    exact (congrArg e ((conjEuclidean r).symm_apply_apply _)).trans (e.apply_symm_apply v)
  have h : fibreAut E E' A B = J := ContinuousLinearEquiv.ext (funext fun v ↦ B.injective
    ((apply_fibreAut A B v).trans (congrArg A (hJJ v)).symm))
  have hd : (J : E.fiber x →L[ℝ] E.fiber x).det = (-1) ^ r := by
    refine Eq.trans ?_ (det_conjReal r)
    exact LinearMap.det_conj (conjReal r).toLinearEquiv.toLinearMap e'.toLinearEquiv
  rw [hr.pullback_fibreThom hr' K A B, h, hd]
  rcases Nat.even_or_odd r with hn | hn
  · rw [hn.neg_one_pow, hn.neg_one_pow, sign_one]
    rfl
  · rw [hn.neg_one_pow, hn.neg_one_pow, Left.sign_neg, sign_one]
    rfl

end TopComb.ComplexProjectionBundle
