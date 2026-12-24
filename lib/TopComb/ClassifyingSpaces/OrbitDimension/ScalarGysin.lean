module

public import TopComb.ClassifyingSpaces.FiniteSkeleta.CoefficientGysin
public import TopComb.ClassifyingSpaces.FiniteSkeleta.ScalarBundle

/-!
# The Gysin sequence of the sphere bundle `P ×_{S¹} S(F) → P/S¹`

Let `P` be a circle space with an equivariant map `l : P → ES¹` and let `F` be a complex vector
space of finite dimension, on which the circle acts by scalar multiplication. A Thom class `u` of
the bundle `ES¹ ×_{S¹} F` over `BS¹` in degree `r = dim_ℝ F` gives by pullback a Thom class of
`P ×_{S¹} F`, and with its Euler class `e` the Gysin sequence

`⋯ → Hᵖ(P/S¹; M) --(∪ e)--> Hᵖ⁺ʳ(P/S¹; M) → Hᵖ⁺ʳ(P ×_{S¹} S(F); M) --ψ--> Hᵖ⁺¹(P/S¹; M) → ⋯`,

which is natural for equivariant maps over `ES¹`. For `F = ℂᵈ` this is the sequence of the fibration
with fibre `S^q`, `q = 2d - 1`, used in T. tom Dieck, *Transformation Groups* (de Gruyter 1987),
III.6, p. 219.

* `TopComb.CircleNumeration.exists_scalarThom`: existence of a Thom class over `BS¹`;
* `TopComb.CircleNumeration.scalarThom`: its pullback;
* `TopComb.CircleNumeration.scalarGysin`: the connecting map `ψ`, with
  `TopComb.CircleNumeration.scalarGysin_natural`;
* `TopComb.CircleNumeration.exact_cup_scalarProj`,
  `TopComb.CircleNumeration.exact_scalarProj_scalarGysin`,
  `TopComb.CircleNumeration.exact_scalarGysin_cup`: exactness.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Set Topology MulAction TauCeti Bundle Module
open TopComb.PairLocalization (H pull)

namespace TopComb.CircleNumeration

variable {P : Type} [TopologicalSpace P] [MulAction Circle P] (N : CircleNumeration P)
  (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]

/-! ### The real structure and Thom classes -/

/-- The real structure of the fibres is the restriction of the complex one. -/
instance scalarFiberTower (b : orbitRel.Quotient Circle P) :
    IsScalarTower ℝ ℂ ((N.scalarBundle F).Fiber b) :=
  inferInstanceAs (IsScalarTower ℝ ℂ F)

/-- The bundle `P ×_{S¹} F` as a real vector bundle. -/
instance scalarBundle_real : VectorBundle ℝ F (N.scalarBundle F).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ F (N.scalarBundle F).Fiber

/-- **Thom classes.** The bundle `P ×_{S¹} F` has a class in degree `r = dim_ℝ F` that restricts to
a generator on every fibre, for every commutative ring of coefficients. -/
theorem exists_scalarThom [FiniteDimensional ℂ F] {r : ℕ} (hr : finrank ℝ F = r)
    (K : Type) [CommRing K] :
    ∃ u : (thomPair F (N.scalarBundle F).Fiber).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) r, GeneratesOnFibers F (N.scalarBundle F).Fiber u := by
  subst hr
  obtain ⟨u, hu⟩ := (VectorBundleOrientation.complex F (N.scalarBundle F).Fiber).exists_isThomClass
    (by rw [Fintype.card_fin, finrank_real_eq_two_mul_finrank_complex]) K
  exact ⟨u, (isThomClass_iff.1 hu).2⟩

variable {F} {K : Type} [CommRing K] {r : ℕ}
  (u : (thomPair F (universalNumeration.scalarBundle F).Fiber).singularCohomology
    (ModuleCat.of K K) K (ModuleCat.of K K) r)
  (l : C(P, MilnorJoin Circle)) (hl : ∀ (g : Circle) x, l (g • x) = g • l x)
  [ContinuousSMul Circle P]

/-- **The pulled back class** of `P ×_{S¹} F`, for a class of the universal bundle
`ES¹ ×_{S¹} F`. -/
def scalarThom : (thomPair F (N.scalarBundle F).Fiber).singularCohomology
    (ModuleCat.of K K) K (ModuleCat.of K K) r :=
  TopPair.singularCohomologyMap (scalarMap N F universalNumeration l hl) r u

/-- The Euler class of the universal bundle for the class `u`. -/
abbrev universalEuler : H (ModuleCat.of K K) (TopCat.of (MilnorJoin.Base Circle)) r :=
  eulerOf F (universalNumeration.scalarBundle F).Fiber u

/-- The Euler class in `Hʳ(P/S¹; K)` for the class `u`. -/
abbrev scalarEuler : H (ModuleCat.of K K) (TopCat.of (orbitRel.Quotient Circle P)) r :=
  pull (ModuleCat.of K K) (TopCat.ofHom (MilnorJoin.onOrbits l hl)) r (universalEuler u)

/-- The Euler class of the pulled back class is the pullback of the Euler class. -/
theorem eulerOf_scalarThom : eulerOf F (N.scalarBundle F).Fiber (N.scalarThom u l hl) =
    scalarEuler u l hl :=
  ConcreteCategory.congr_hom (eulerClass_thomPairMapOfFiberwise (R := ModuleCat.of K K)
    (k := K) (M := ModuleCat.of K K) (continuous_scalarFiberEquiv N universalNumeration l hl) r) u

variable {u} [FiniteDimensional ℂ F] (hr : finrank ℝ F = r) (h2 : 2 ≤ r)
  (hu : GeneratesOnFibers F (universalNumeration.scalarBundle F).Fiber u)

include hu hr in
/-- The pulled back class generates the cohomology of the fibres. -/
theorem generatesOnFibers_scalarThom :
    GeneratesOnFibers F (N.scalarBundle F).Fiber (N.scalarThom u l hl) := by
  subst hr
  exact (isThomClass_iff.1 (IsThomClass.thomPairMapOfFiberwise (F := F) (u := u)
    (isThomClass_iff.2 ⟨inferInstance, hu⟩)
    (continuous_scalarFiberEquiv N universalNumeration l hl))).2

variable (M : ModuleCat.{0} K)

include hr h2 hu in
/-- The Thom map of the pulled back class is bijective, for all coefficients. -/
theorem bijective_thomMap_scalarThom (p m : ℕ) (h : p + r = m) : Function.Bijective
    (thomMap F (N.scalarBundle F).Fiber M r p m h (N.scalarThom u l hl)) :=
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  bijective_thomMap_of_generatesOnFibers M (N.isCountablyNumerable_scalarBundle F) hr h2
    (N.generatesOnFibers_scalarThom l hl hr hu) h

/-! ### The sphere bundle -/

omit [FiniteDimensional ℂ F] in
variable (F) in
/-- The homotopy equivalence `[x, z] ↦ [x, z]` from `P ×_{S¹} S(F)` to the nonzero vectors of
`P ×_{S¹} F`. -/
def scalarPuncturedEquiv : ContinuousMap.HomotopyEquiv
    (orbitRel.Quotient Circle (P × Metric.sphere (0 : F) 1))
    (zeroSectionCompl F (N.scalarBundle F).Fiber) :=
  (N.scalarSphereHomeomorph F).toHomotopyEquiv.trans
    (gaugeSphereBundleHomotopyEquiv (isFiberGauge_norm ContinuousFiberNorm.continuous_norm))

omit [FiniteDimensional ℂ F] in
/-- The value of the homotopy equivalence at a point. -/
theorem coe_scalarPuncturedEquiv (y : P × Metric.sphere (0 : F) 1) :
    (N.scalarPuncturedEquiv F (Quotient.mk _ y) : TotalSpace F (N.scalarBundle F).Fiber) =
      N.toScalar (y.1, y.2.1) :=
  coe_gaugeSphereBundleHomotopyEquiv (isFiberGauge_norm ContinuousFiberNorm.continuous_norm)
    (N.toScalarSphere y)

variable (P F) in
/-- The projection `P ×_{S¹} S(F) → P/S¹`. -/
abbrev scalarProj : C(orbitRel.Quotient Circle (P × Metric.sphere (0 : F) 1),
    orbitRel.Quotient Circle P) :=
  MilnorJoin.onOrbits ContinuousMap.fst fun _ _ ↦ rfl

omit [FiniteDimensional ℂ F] in
/-- The homotopy equivalence lies over the projection to `P/S¹`. -/
theorem scalarPuncturedEquiv_comp_proj :
    TopCat.ofHom (N.scalarPuncturedEquiv F).toFun ≫ puncturedProj F (N.scalarBundle F).Fiber =
      TopCat.ofHom (scalarProj P F) := by
  refine TopCat.ext fun x ↦ ?_
  induction x using Quotient.inductionOn with | _ y
  refine (thomPairProj_apply F (N.scalarBundle F).Fiber _).trans ?_
  exact congrArg TotalSpace.proj (N.coe_scalarPuncturedEquiv y)

omit [FiniteDimensional ℂ F] in
/-- The pullback to the sphere bundle factors through the nonzero vectors. -/
theorem pull_scalarProj_eq (n : ℕ) (x : H M (TopCat.of (orbitRel.Quotient Circle P)) n) :
    pull M (TopCat.ofHom (scalarProj P F)) n x =
      homotopyPullback (N.scalarPuncturedEquiv F) M n
        (TopCat.singularCohomologyMap (puncturedProj F (N.scalarBundle F).Fiber) n x) := by
  rw [← N.scalarPuncturedEquiv_comp_proj]
  exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp
    (TopCat.ofHom (N.scalarPuncturedEquiv F).toFun)
    (puncturedProj F (N.scalarBundle F).Fiber) n) x

/-! ### The exact sequence -/

/-- **The connecting map** `ψ : Hⁿ(P ×_{S¹} S(F); M) → Hᵖ(P/S¹; M)`, `n + 1 = p + r`, of the Gysin
sequence of the sphere bundle. -/
def scalarGysin (n p : ℕ) (h : n + 1 = p + r) :
    H M (TopCat.of (orbitRel.Quotient Circle (P × Metric.sphere (0 : F) 1))) n →ₗ[K]
      H M (TopCat.of (orbitRel.Quotient Circle P)) p :=
  gysinMap (N.bijective_thomMap_scalarThom l hl hr h2 hu M) n p h ∘ₗ
    (homotopyPullback (N.scalarPuncturedEquiv F) M n).symm.toLinearMap

/-- The connecting map on the pullback of a class of the nonzero vectors. -/
theorem scalarGysin_homotopyPullback (n p : ℕ) (h : n + 1 = p + r)
    (z : H M (TopCat.of (zeroSectionCompl F (N.scalarBundle F).Fiber)) n) :
    N.scalarGysin l hl hr h2 hu M n p h (homotopyPullback (N.scalarPuncturedEquiv F) M n z) =
      gysinMap (N.bijective_thomMap_scalarThom l hl hr h2 hu M) n p h z :=
  congrArg (gysinMap (N.bijective_thomMap_scalarThom l hl hr h2 hu M) n p h)
    ((homotopyPullback (N.scalarPuncturedEquiv F) M n).symm_apply_apply z)

include N hr h2 hu in
/-- **Exactness** at `Hᵐ(P/S¹; M)`: the classes that vanish on the sphere bundle are the products
with the Euler class. -/
theorem exact_cup_scalarProj (p m : ℕ) (h : p + r = m) :
    Function.Exact (cupRight M (scalarEuler u l hl) p m h)
      (pull M (TopCat.ofHom (scalarProj P F)) m) := by
  intro y
  rw [← N.eulerOf_scalarThom u l hl, N.pull_scalarProj_eq M, LinearEquiv.map_eq_zero_iff]
  exact exact_eulerCup_puncturedProj (N.bijective_thomMap_scalarThom l hl hr h2 hu M) p m h y

/-- **Exactness** at `Hⁿ(P ×_{S¹} S(F); M)`. -/
theorem exact_scalarProj_scalarGysin (n p : ℕ) (h : n + 1 = p + r) :
    Function.Exact (pull M (TopCat.ofHom (scalarProj P F)) n)
      (N.scalarGysin l hl hr h2 hu M n p h) := by
  intro y
  refine (exact_puncturedProj_gysinMap (N.bijective_thomMap_scalarThom l hl hr h2 hu M) n p h
    ((homotopyPullback (N.scalarPuncturedEquiv F) M n).symm y)).trans ?_
  refine exists_congr fun x ↦ ?_
  rw [N.pull_scalarProj_eq M, LinearEquiv.eq_symm_apply]

/-- **Exactness** at `Hᵖ(P/S¹; M)`: the image of `ψ` consists of the classes whose product with the
Euler class vanishes. -/
theorem exact_scalarGysin_cup (n p : ℕ) (h : n + 1 = p + r) :
    Function.Exact (N.scalarGysin l hl hr h2 hu M n p h)
      (cupRight M (scalarEuler u l hl) p (n + 1) h.symm) := by
  intro y
  rw [← N.eulerOf_scalarThom u l hl]
  refine (exact_gysinMap_eulerCup (N.bijective_thomMap_scalarThom l hl hr h2 hu M) n p h y).trans
    ⟨fun ⟨x, hx⟩ ↦ ⟨homotopyPullback (N.scalarPuncturedEquiv F) M n x, ?_⟩,
      fun ⟨x, hx⟩ ↦ ⟨(homotopyPullback (N.scalarPuncturedEquiv F) M n).symm x, hx⟩⟩
  exact (N.scalarGysin_homotopyPullback l hl hr h2 hu M n p h x).trans hx

/-! ### Naturality -/

section Natural

variable {P' : Type} [TopologicalSpace P'] [MulAction Circle P'] [ContinuousSMul Circle P']
  (N' : CircleNumeration P') (l' : C(P', MilnorJoin Circle))
  (hl' : ∀ (g : Circle) x, l' (g • x) = g • l' x) (f : C(P, P'))
  (hf : ∀ (g : Circle) x, f (g • x) = g • f x) (hlf : ∀ x, l' (f x) = l x)

omit [FiniteDimensional ℂ F] in
include hlf in
/-- The pulled back classes are natural for equivariant maps over `ES¹`. -/
theorem scalarThom_natural :
    TopPair.singularCohomologyMap (scalarMap N F N' f hf) r (N'.scalarThom u l' hl') =
      N.scalarThom u l hl := by
  have h := scalarMap_comp N F N' f hf universalNumeration l' hl' l hl hlf
  have h' := TopPair.singularCohomologyMap_comp (R := ModuleCat.of K K) (k := K)
    (M := ModuleCat.of K K) (scalarMap N F N' f hf) (scalarMap N' F universalNumeration l' hl') r
  rw [h] at h'
  exact (ConcreteCategory.congr_hom h' u).symm

variable (F) in
/-- The map of sphere bundles `[x, z] ↦ [f x, z]` of an equivariant map `f`. -/
abbrev scalarSphereMap : C(orbitRel.Quotient Circle (P × Metric.sphere (0 : F) 1),
    orbitRel.Quotient Circle (P' × Metric.sphere (0 : F) 1)) :=
  MilnorJoin.onOrbits (f.prodMap (ContinuousMap.id _)) fun g x ↦ Prod.ext (hf g x.1) rfl

include hlf in
/-- **Naturality of the connecting map** for equivariant maps over `ES¹`. -/
theorem scalarGysin_natural (n p : ℕ) (h : n + 1 = p + r)
    (y : H M (TopCat.of (orbitRel.Quotient Circle (P' × Metric.sphere (0 : F) 1))) n) :
    N.scalarGysin l hl hr h2 hu M n p h (pull M (TopCat.ofHom (scalarSphereMap F f hf)) n y) =
      pull M (TopCat.ofHom (MilnorJoin.onOrbits f hf)) p
        (N'.scalarGysin l' hl' hr h2 hu M n p h y) := by
  obtain ⟨z, rfl⟩ := (homotopyPullback (N'.scalarPuncturedEquiv F) M n).surjective y
  have hsq : TopCat.ofHom (scalarSphereMap F f hf) ≫
      TopCat.ofHom (N'.scalarPuncturedEquiv F).toFun =
        TopCat.ofHom (N.scalarPuncturedEquiv F).toFun ≫
          TopPair.Hom.snd (scalarMap N F N' f hf) := by
    refine TopCat.ext fun x ↦ Subtype.ext ?_
    induction x using Quotient.inductionOn with | _ x
    refine (N'.coe_scalarPuncturedEquiv (f x.1, x.2)).trans ?_
    refine Eq.trans ?_ (TopPair.Hom.w_apply (scalarMap N F N' f hf)
      (N.scalarPuncturedEquiv F (Quotient.mk _ x))).symm
    refine (scalarMap_toScalar N N' f hf (x.1, x.2.1)).symm.trans ?_
    exact congrArg (TopPair.Hom.fst (scalarMap N F N' f hf)) (N.coe_scalarPuncturedEquiv x).symm
  have h₁ : pull M (TopCat.ofHom (scalarSphereMap F f hf)) n
      (homotopyPullback (N'.scalarPuncturedEquiv F) M n z) =
        homotopyPullback (N.scalarPuncturedEquiv F) M n
          (TopCat.singularCohomologyMap (TopPair.Hom.snd (scalarMap N F N' f hf)) n z) := by
    refine (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp
      (TopCat.ofHom (scalarSphereMap F f hf))
      (TopCat.ofHom (N'.scalarPuncturedEquiv F).toFun) n) z).symm.trans ?_
    rw [hsq]
    exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp
      (TopCat.ofHom (N.scalarPuncturedEquiv F).toFun)
      (TopPair.Hom.snd (scalarMap N F N' f hf)) n) z
  rw [h₁, scalarGysin_homotopyPullback]
  refine (N.scalarGysin_homotopyPullback l hl hr h2 hu M n p h _).trans ?_
  refine (N.bijective_thomMap_scalarThom l hl hr h2 hu M p (n + 1) h.symm).1 ?_
  refine (thomMap_gysinMap (N.bijective_thomMap_scalarThom l hl hr h2 hu M) n p h _).trans ?_
  have h₂ := thomMap_naturality F (N'.scalarBundle F).Fiber (scalarMap N F N' f hf) _
    (scalarMap_fst_comp_proj N F N' f hf) h.symm (N'.scalarThom u l' hl')
    (gysinMap (N'.bijective_thomMap_scalarThom l' hl' hr h2 hu M) n p h z)
  rw [scalarThom_natural N l hl N' l' hl' f hf hlf, thomMap_gysinMap] at h₂
  exact (h₂.trans (ConcreteCategory.congr_hom (TopPair.singularCohomologyδ_naturality
    (R := ModuleCat.of K K) (k := K) (M := M) (scalarMap N F N' f hf) n (n + 1) rfl) z)).symm

end Natural

end TopComb.CircleNumeration
