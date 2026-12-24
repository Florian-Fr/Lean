module

public import TopComb.ClassifyingSpaces.Circle.UniversalCircle

/-!
# A natural Gysin sequence for principal circle bundles

Let `P` be a principal `S¹`-space with an equivariant map to the universal space `ES¹`. The Thom
class of the universal complex line bundle over `BS¹` pulls back to a Thom class of the line bundle
`P ×_{S¹} ℂ`. With these classes the connecting map `ψ : Hⁿ(P; K) → Hⁿ⁻¹(P/S¹; K)` of the Gysin
sequence is natural for equivariant maps over `ES¹`. See T. tom Dieck, *Transformation Groups*,
de Gruyter 1987, III.2, p. 184.

* `TopComb.CircleNumeration.lineMap`: the map of Thom pairs of line bundles of an equivariant map;
* `TopComb.CircleNumeration.lineThom`: the pullback of the universal Thom class;
* `TopComb.CircleNumeration.circleGysin`: the connecting map `ψ`;
* `TopComb.CircleNumeration.exact_proj_circleGysin`,
  `TopComb.CircleNumeration.exact_circleGysin_cup`: exactness;
* `TopComb.CircleNumeration.circleGysin_natural`: naturality;
* `TopComb.CircleNumeration.surjective_cohomologyMap_proj_zero`: degree zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology MulAction TauCeti Bundle Module

namespace TopComb.CircleNumeration

section Lines

variable {P : Type} [TopologicalSpace P] [MulAction Circle P] (N : CircleNumeration P)
  {P' : Type} [TopologicalSpace P'] [MulAction Circle P'] (N' : CircleNumeration P')
  (l : C(P, P')) (hl : ∀ (g : Circle) x, l (g • x) = g • l x)

/-- The quotient of the coordinates of a point and of its image in the chosen charts. -/
def lineRatio (b : orbitRel.Quotient Circle P) : Circle :=
  (N'.c ((N'.powerLine 1).indexAt (MilnorJoin.onOrbits l hl b)) (l b.out))⁻¹ ^ 1 /
    (N.c ((N.powerLine 1).indexAt b) b.out)⁻¹ ^ 1

/-- The isomorphism of the fibres of the lines over `b` and over the image of `b`. -/
def lineFiberEquiv (b : orbitRel.Quotient Circle P) :
    (N.powerLine 1).Fiber b ≃L[ℝ] (N'.powerLine 1).Fiber (MilnorJoin.onOrbits l hl b) :=
  (rotation (lineRatio N N' l hl b)).toContinuousLinearEquiv

/-- The fibre isomorphisms map the vector `[x, z]` to `[l x, z]`. -/
theorem lineFiberEquiv_toLine (x : P) (z : ℂ) :
    TotalSpace.mk' ℂ (MilnorJoin.onOrbits l hl (N.toLine 1 (x, (z : CirclePowerRep 1))).proj)
      (lineFiberEquiv N N' l hl _ (N.toLine 1 (x, (z : CirclePowerRep 1))).2) =
        N'.toLine 1 (l x, (z : CirclePowerRep 1)) := by
  let b : orbitRel.Quotient Circle P := proj x
  let i := (N.powerLine 1).indexAt b
  let j := (N'.powerLine 1).indexAt (MilnorJoin.onOrbits l hl b)
  obtain ⟨g, hg⟩ : ∃ g : Circle, g • x = b.out := Quotient.mk_out (s := orbitRel Circle P) x
  have hi : 0 < N.rho i x := (N.powerLine 1).mem_baseSet_at b
  have hj : 0 < N'.rho j (l x) := (N'.powerLine 1).mem_baseSet_at (MilnorJoin.onOrbits l hl b)
  have hr : lineRatio N N' l hl b = (N'.c j (l x))⁻¹ ^ 1 / (N.c i x)⁻¹ ^ 1 := by
    change (N'.c j (l b.out))⁻¹ ^ 1 / (N.c i b.out)⁻¹ ^ 1 = _
    rw [← hg, hl, N'.c_smul hj, N.c_smul hi, mul_inv, mul_inv, mul_pow, mul_pow,
      mul_div_mul_left_eq_div]
  have hz : ((lineRatio N N' l hl b : Circle) : ℂ) *
      ((((N.c i x)⁻¹ ^ 1 : Circle) : ℂ) * z) = (((N'.c j (l x))⁻¹ ^ 1 : Circle) : ℂ) * z := by
    rw [← mul_assoc, ← Circle.coe_mul, hr, div_mul_cancel]
  refine (((N'.powerLine 1).localTriv j).injOn
    (N'.powerLine 1 |>.mem_baseSet_at (MilnorJoin.onOrbits l hl b)) hj ?_)
  refine Eq.trans ?_ (N'.localTriv_toLine 1 (l x, (z : CirclePowerRep 1)) hj).symm
  refine Prod.ext rfl ?_
  refine Eq.trans ?_ hz
  change (((N'.change j j (MilnorJoin.onOrbits l hl b))⁻¹ ^ 1 : Circle) : ℂ) *
    (((lineRatio N N' l hl b : Circle) : ℂ) * ((((N.c i x)⁻¹ ^ 1 : Circle) : ℂ) * z)) = _
  rw [N'.change_self, inv_one, one_pow, Circle.coe_one, one_mul]

variable [ContinuousSMul Circle P]

/-- The map of total spaces given by the fibre isomorphisms is continuous. -/
theorem continuous_lineFiberEquiv :
    Continuous fun v : TotalSpace ℂ (N.powerLine 1).Fiber ↦
      TotalSpace.mk' ℂ (MilnorJoin.onOrbits l hl v.proj) (lineFiberEquiv N N' l hl v.proj v.2) := by
  have hq : IsQuotientMap (N.toLine 1) :=
    (N.isOpenMap_toLine 1).isQuotientMap (N.continuous_toLine _) (N.toLine_surjective _)
  have hc : Continuous fun y : P × ℂ ↦ N'.toLine 1 (l y.1, (y.2 : CirclePowerRep 1)) :=
    (N'.continuous_toLine 1).comp ((l.continuous.comp continuous_fst).prodMk continuous_snd)
  exact hq.continuous_iff.2 (hc.congr fun y ↦ (lineFiberEquiv_toLine N N' l hl y.1 y.2).symm)

/-- **The map of Thom pairs of line bundles** `P ×_{S¹} ℂ → P' ×_{S¹} ℂ`, `[x, z] ↦ [l x, z]`, of an
equivariant map `l : P → P'`. -/
def lineMap : thomPair ℂ (N.powerLine 1).Fiber ⟶ thomPair ℂ (N'.powerLine 1).Fiber :=
  thomPairMapOfFiberwise (continuous_lineFiberEquiv N N' l hl)

/-- The map of Thom pairs on the vector `[x, z]`. -/
theorem lineMap_toLine (y : P × CirclePowerRep 1) :
    TopPair.Hom.fst (lineMap N N' l hl) (N.toLine 1 y) = N'.toLine 1 (l y.1, y.2) :=
  (thomPairMapOfFiberwise_fst_apply (continuous_lineFiberEquiv N N' l hl) _).trans
    (lineFiberEquiv_toLine N N' l hl y.1 y.2)

/-- The map of Thom pairs lies over the map of orbit spaces. -/
theorem lineMap_fst_comp_proj :
    TopPair.Hom.fst (lineMap N N' l hl) ≫ thomPairProj ℂ (N'.powerLine 1).Fiber =
      thomPairProj ℂ (N.powerLine 1).Fiber ≫ TopCat.ofHom (MilnorJoin.onOrbits l hl) :=
  thomPairMapOfFiberwise_fst_comp_thomPairProj _

/-- The maps of Thom pairs are functorial. -/
theorem lineMap_comp [ContinuousSMul Circle P'] {P'' : Type} [TopologicalSpace P'']
    [MulAction Circle P''] (N'' : CircleNumeration P'') (l' : C(P', P''))
    (hl' : ∀ (g : Circle) x, l' (g • x) = g • l' x) (k : C(P, P''))
    (hk : ∀ (g : Circle) x, k (g • x) = g • k x) (hkl : ∀ x, l' (l x) = k x) :
    lineMap N N' l hl ≫ lineMap N' N'' l' hl' = lineMap N N'' k hk := by
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦ ?_)
  obtain ⟨y, rfl⟩ := N.toLine_surjective 1 v
  refine (congrArg (TopPair.Hom.fst (lineMap N' N'' l' hl')) (lineMap_toLine N N' l hl y)).trans ?_
  refine (lineMap_toLine N' N'' l' hl' _).trans ((lineMap_toLine N N'' k hk y).trans ?_).symm
  rw [hkl]

end Lines

/-! ### The universal Thom class -/

variable (K : Type) [CommRing K]

/-- The Thom class of the universal line bundle over `BS¹` with Euler class `c`. -/
def universalLineThom : (thomPair ℂ (universalNumeration.powerLine 1).Fiber).singularCohomology
    (ModuleCat.of K K) K (ModuleCat.of K K) 2 :=
  (isLineEulerClass_circleChern K).choose

variable {P : Type} [TopologicalSpace P] [MulAction Circle P] [ContinuousSMul Circle P]
  (N : CircleNumeration P) (l : C(P, MilnorJoin Circle))
  (hl : ∀ (g : Circle) x, l (g • x) = g • l x)

/-- **The Thom class of the line bundle** `P ×_{S¹} ℂ` pulled back from the universal one. -/
def lineThom : (thomPair ℂ (N.powerLine 1).Fiber).singularCohomology
    (ModuleCat.of K K) K (ModuleCat.of K K) 2 :=
  TopPair.singularCohomologyMap (lineMap N universalNumeration l hl) 2 (universalLineThom K)

/-- The pulled back class generates the cohomology of the fibres. -/
theorem generatesOnFibers_lineThom :
    GeneratesOnFibers ℂ (N.powerLine 1).Fiber (lineThom K N l hl) := by
  have hφ := continuous_lineFiberEquiv N universalNumeration l hl
  have H : ∀ r, finrank ℝ ℂ = r →
      ∀ u : (thomPair ℂ (universalNumeration.powerLine 1).Fiber).singularCohomology
        (ModuleCat.of K K) K (ModuleCat.of K K) r,
      GeneratesOnFibers ℂ (universalNumeration.powerLine 1).Fiber u →
        GeneratesOnFibers ℂ (N.powerLine 1).Fiber
          (TopPair.singularCohomologyMap (thomPairMapOfFiberwise hφ) _ u) := by
    rintro r rfl u hu
    exact (isThomClass_iff.1 (IsThomClass.thomPairMapOfFiberwise (F := ℂ) (u := u)
      (isThomClass_iff.2 ⟨inferInstance, hu⟩) hφ)).2
  exact H 2 Complex.finrank_real_complex _ (isLineEulerClass_circleChern K).choose_spec.1

/-- The Euler class of the pulled back Thom class is the pullback of `c ∈ H²(BS¹; K)`. -/
theorem eulerOf_lineThom : eulerOf ℂ (N.powerLine 1).Fiber (lineThom K N l hl) =
    TopCat.singularCohomologyMap (TopCat.ofHom (MilnorJoin.onOrbits l hl)) 2 (circleChern K) := by
  have e : eulerOf ℂ (universalNumeration.powerLine 1).Fiber (universalLineThom K) =
      circleChern K := (isLineEulerClass_circleChern K).choose_spec.2
  have h := ConcreteCategory.congr_hom (eulerClass_thomPairMapOfFiberwise (R := ModuleCat.of K K)
    (k := K) (M := ModuleCat.of K K) (continuous_lineFiberEquiv N universalNumeration l hl) 2)
    (universalLineThom K)
  rw [← e]
  exact h

/-- The Thom map of the pulled back Thom class is bijective. -/
theorem bijective_thomMap_lineThom (p m : ℕ) (h : p + 2 = m) : Function.Bijective
    (thomMap ℂ (N.powerLine 1).Fiber (ModuleCat.of K K) 2 p m h (lineThom K N l hl)) :=
  bijective_thomMap_of_generatesOnFibers _ (N.isCountablyNumerable 1) Complex.finrank_real_complex
    le_rfl (generatesOnFibers_lineThom K N l hl) h

/-- The homotopy equivalence `x ↦ [x, 1]` from `P` to the nonzero vectors of `P ×_{S¹} ℂ`. -/
def puncturedEquiv :
    ContinuousMap.HomotopyEquiv P (zeroSectionCompl ℂ (N.powerLine 1).Fiber) :=
  N.sphereHomeomorph.toHomotopyEquiv.trans (N.sphereEquivPunctured 1)

/-- The value of the homotopy equivalence at a point. -/
theorem coe_puncturedEquiv (x : P) : (N.puncturedEquiv x : TotalSpace ℂ (N.powerLine 1).Fiber) =
    N.toLine 1 (x, CirclePowerRep.one 1) :=
  coe_gaugeSphereBundleHomotopyEquiv (isFiberGauge_norm ContinuousFiberNorm.continuous_norm)
    (N.toSphere 1 x)

/-- The homotopy equivalence lies over the orbit projection. -/
theorem puncturedEquiv_comp_proj :
    TopCat.ofHom N.puncturedEquiv.toFun ≫ puncturedProj ℂ (N.powerLine 1).Fiber =
      TopCat.ofHom ⟨proj (P := P), continuous_quotient_mk'⟩ := by
  refine TopCat.ext fun x ↦ ?_
  refine (thomPairProj_apply ℂ (N.powerLine 1).Fiber _).trans ?_
  exact congrArg TotalSpace.proj (N.coe_puncturedEquiv x)

/-- **The connecting map** `ψ : Hⁿ(P; K) → Hᵖ(P/S¹; K)`, `n + 1 = p + 2`, of the Gysin sequence of
`P → P/S¹`, formed with the pullback of the universal Thom class. -/
def circleGysin (n p : ℕ) (h : n + 1 = p + 2) : CohomologyGroup K (TopCat.of P) n →ₗ[K]
    CohomologyGroup K (TopCat.of (orbitRel.Quotient Circle P)) p :=
  gysinMap (bijective_thomMap_lineThom K N l hl) n p h ∘ₗ
    (homotopyPullback N.puncturedEquiv (ModuleCat.of K K) n).symm.toLinearMap

/-- The connecting map on the pullback of a class of the nonzero vectors. -/
theorem circleGysin_homotopyPullback (n p : ℕ) (h : n + 1 = p + 2)
    (z : CohomologyGroup K (TopCat.of (zeroSectionCompl ℂ (N.powerLine 1).Fiber)) n) :
    circleGysin K N l hl n p h (homotopyPullback N.puncturedEquiv (ModuleCat.of K K) n z) =
      gysinMap (bijective_thomMap_lineThom K N l hl) n p h z :=
  congrArg (gysinMap (bijective_thomMap_lineThom K N l hl) n p h)
    ((homotopyPullback N.puncturedEquiv (ModuleCat.of K K) n).symm_apply_apply z)

/-- The pullback to `P` factors through the nonzero vectors. -/
theorem cohomologyMap_proj_eq (n : ℕ)
    (x : CohomologyGroup K (TopCat.of (orbitRel.Quotient Circle P)) n) :
    cohomologyMap (TopCat.ofHom ⟨proj (P := P), continuous_quotient_mk'⟩) n x =
      homotopyPullback N.puncturedEquiv (ModuleCat.of K K) n
        (TopCat.singularCohomologyMap (puncturedProj ℂ (N.powerLine 1).Fiber) n x) := by
  rw [← N.puncturedEquiv_comp_proj]
  exact cohomologyMap_comp _ _ n x

include N in
/-- The pullback to a principal bundle is onto in degree zero. -/
theorem surjective_cohomologyMap_proj_zero : Function.Surjective
    (cohomologyMap (K := K) (TopCat.ofHom ⟨proj (P := P), continuous_quotient_mk'⟩) 0) := by
  intro y
  obtain ⟨z, rfl⟩ := (homotopyPullback N.puncturedEquiv (ModuleCat.of K K) 0).surjective y
  have hz := isZero_singularCohomology_thomPair (F := ℂ) (E := (N.powerLine 1).Fiber)
    (ModuleCat.of K K) (ModuleCat.of K K) (n := 1)
    (by rw [Complex.finrank_real_complex]; exact one_lt_two)
  have := ModuleCat.subsingleton_of_isZero hz
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((thomPair ℂ (N.powerLine 1).Fiber).singularCohomology_exact_subspace
      (ModuleCat.of K K) K (ModuleCat.of K K) 0 1)
  obtain ⟨x, hx⟩ := (hex z).1 (Subsingleton.elim _ _)
  refine ⟨TopCat.singularCohomologyMap (zeroSectionHom ℂ (N.powerLine 1).Fiber) 0 x, ?_⟩
  rw [N.cohomologyMap_proj_eq K, puncturedProj_apply, thomPairProj_zeroSection]
  exact congrArg _ hx

/-- **Exactness of the Gysin sequence at** `Hⁿ(P; K)`. -/
theorem exact_proj_circleGysin (n p : ℕ) (h : n + 1 = p + 2) : Function.Exact
    (cohomologyMap (K := K) (TopCat.ofHom ⟨proj (P := P), continuous_quotient_mk'⟩) n)
      (circleGysin K N l hl n p h) := by
  intro y
  refine (exact_puncturedProj_gysinMap (bijective_thomMap_lineThom K N l hl) n p h
    ((homotopyPullback N.puncturedEquiv (ModuleCat.of K K) n).symm y)).trans ?_
  refine exists_congr fun x ↦ ?_
  rw [N.cohomologyMap_proj_eq K, LinearEquiv.eq_symm_apply]

/-- **Exactness of the Gysin sequence at** `Hᵖ(P/S¹; K)`: the image of `ψ` consists of the classes
whose product with `c` vanishes. -/
theorem exact_circleGysin_cup (n p : ℕ) (h : n + 1 = p + 2) :
    Function.Exact (circleGysin K N l hl n p h) (cupRight (ModuleCat.of K K)
      (TopCat.singularCohomologyMap (TopCat.ofHom (MilnorJoin.onOrbits l hl)) 2 (circleChern K))
        p (n + 1) h.symm) := by
  intro y
  rw [← eulerOf_lineThom K N l hl]
  refine (exact_gysinMap_eulerCup (bijective_thomMap_lineThom K N l hl) n p h y).trans
    ⟨fun ⟨x, hx⟩ ↦ ⟨homotopyPullback N.puncturedEquiv (ModuleCat.of K K) n x, ?_⟩,
      fun ⟨x, hx⟩ ↦ ⟨(homotopyPullback N.puncturedEquiv (ModuleCat.of K K) n).symm x, hx⟩⟩
  exact (circleGysin_homotopyPullback K N l hl n p h x).trans hx

section Natural

variable {P' : Type} [TopologicalSpace P'] [MulAction Circle P'] [ContinuousSMul Circle P']
  (N' : CircleNumeration P') (l' : C(P', MilnorJoin Circle))
  (hl' : ∀ (g : Circle) x, l' (g • x) = g • l' x) (f : C(P, P'))
  (hf : ∀ (g : Circle) x, f (g • x) = g • f x) (hlf : ∀ x, l' (f x) = l x)

include hlf in
/-- The Thom classes are natural for equivariant maps over `ES¹`. -/
theorem lineThom_natural :
    TopPair.singularCohomologyMap (lineMap N N' f hf) 2 (lineThom K N' l' hl') =
      lineThom K N l hl := by
  have h := lineMap_comp N N' f hf universalNumeration l' hl' l hl hlf
  have h' := TopPair.singularCohomologyMap_comp (R := ModuleCat.of K K) (k := K)
    (M := ModuleCat.of K K) (lineMap N N' f hf) (lineMap N' universalNumeration l' hl') 2
  rw [h] at h'
  exact (ConcreteCategory.congr_hom h' (universalLineThom K)).symm

include hlf in
/-- **Naturality of the Gysin map** for equivariant maps over `ES¹`: `ψ(f^* y) = (f/S¹)^* ψ(y)`. -/
theorem circleGysin_natural (n p : ℕ) (h : n + 1 = p + 2)
    (y : CohomologyGroup K (TopCat.of P') n) :
    circleGysin K N l hl n p h (cohomologyMap (TopCat.ofHom f) n y) =
      cohomologyMap (TopCat.ofHom (MilnorJoin.onOrbits f hf)) p
        (circleGysin K N' l' hl' n p h y) := by
  obtain ⟨z, rfl⟩ := (homotopyPullback N'.puncturedEquiv (ModuleCat.of K K) n).surjective y
  have hsq : TopCat.ofHom f ≫ TopCat.ofHom N'.puncturedEquiv.toFun =
      TopCat.ofHom N.puncturedEquiv.toFun ≫ TopPair.Hom.snd (lineMap N N' f hf) := by
    refine TopCat.ext fun x ↦ Subtype.ext ?_
    refine (N'.coe_puncturedEquiv (f x)).trans ?_
    refine Eq.trans ?_ (TopPair.Hom.w_apply (lineMap N N' f hf) (N.puncturedEquiv x)).symm
    refine (lineMap_toLine N N' f hf (x, CirclePowerRep.one 1)).symm.trans ?_
    exact congrArg (TopPair.Hom.fst (lineMap N N' f hf)) (N.coe_puncturedEquiv x).symm
  have h₁ : cohomologyMap (TopCat.ofHom f) n
      (homotopyPullback N'.puncturedEquiv (ModuleCat.of K K) n z) =
        homotopyPullback N.puncturedEquiv (ModuleCat.of K K) n
          (TopCat.singularCohomologyMap (TopPair.Hom.snd (lineMap N N' f hf)) n z) := by
    refine (cohomologyMap_comp _ _ n z).symm.trans ?_
    rw [hsq]
    exact cohomologyMap_comp _ _ n z
  rw [h₁, circleGysin_homotopyPullback]
  refine (circleGysin_homotopyPullback K N l hl n p h _).trans ?_
  refine (bijective_thomMap_lineThom K N l hl p (n + 1) h.symm).1 ?_
  refine (thomMap_gysinMap (bijective_thomMap_lineThom K N l hl) n p h _).trans ?_
  have h₂ := thomMap_naturality ℂ (N'.powerLine 1).Fiber (lineMap N N' f hf) _
    (lineMap_fst_comp_proj N N' f hf) h.symm (lineThom K N' l' hl')
    (gysinMap (bijective_thomMap_lineThom K N' l' hl') n p h z)
  rw [lineThom_natural K N l hl N' l' hl' f hf hlf, thomMap_gysinMap] at h₂
  exact (h₂.trans (ConcreteCategory.congr_hom (TopPair.singularCohomologyδ_naturality
    (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) (lineMap N N' f hf) n (n + 1) rfl)
      z)).symm

end Natural

end TopComb.CircleNumeration
