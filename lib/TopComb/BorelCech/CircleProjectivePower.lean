module

public import TopComb.BorelCech.CircleProjectiveSphere
public import TopComb.Cech.Transfer

/-!
# The power maps of the circle and the class `t`

The homomorphism `φ_m : S¹ → S¹`, `z ↦ zᵐ`, maps `t ∈ H²(BS¹; ℤ)` to a multiple `κ_m t`
(`BorelCech.powCoeff`). If `f : X → Y` satisfies `f(z x) = zᵐ f(x)`, then `f^*(t) = κ_m t`, and the
coefficients of the values at fixed points are multiplied with `κ_m`
(`BorelCech.coeff_valueAt_powMap`).

* `BorelCech.natAbs_powCoeff_pow`: `|κ_q| = q` for the powers `q` of a prime `p`.

For `q = p` the number `κ_p` is divisible by `p`, since `φ_p` is trivial on `C_p` and the
restriction of `t` to `C_p` is not zero. On the other hand, the map `z ↦ zᵖ` of the sphere `ℂ ∪ {∞}`
is `φ_p`-equivariant; comparison of the values at `0` and `∞` shows that `κ_p` is its degree, which
divides `p` by the transfer for the group `C_p`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.CechBorel TopComb.JoinStages
  DirectSum

namespace TopComb.BorelCech

/-- **The power map** `z ↦ zᵐ` of the circle. -/
def circlePowHom (m : ℕ) : Circle →ₜ* Circle := ⟨powMonoidHom m, continuous_pow m⟩

theorem circlePowHom_apply (m : ℕ) (g : Circle) : circlePowHom m g = g ^ m := rfl

/-- The map of the cohomology of the classifying space of a homomorphism. -/
abbrev pointMap {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (φ : G →ₜ* H) : EquivariantRing ℤ H PUnit.{1} →ₐ[ℤ] EquivariantRing ℤ G PUnit.{1} :=
  equivariantRingMap ℤ φ (.const PUnit.{1} PUnit.unit) (const_equivariant φ)

theorem exists_powCoeff (m : ℕ) : ∃ c : ℤ, pointMap (circlePowHom m) (circleElement ℤ PUnit) =
    algebraMap ℤ _ c * circleElement ℤ PUnit := by
  obtain ⟨c, hc⟩ := exists_monomial (R := ℤ) 1 (groupMap (R := ℤ) (assocHom (circlePowHom m)
    (.const PUnit.{1} PUnit.unit) (const_equivariant _)).continuous 2
      (baseEquiv Circle ℤ 2 (circleClass ℤ)))
  refine ⟨c, ?_⟩
  have h : circleElement ℤ PUnit.{1} = of (Cech.CohomologyGroup ℤ _) 2
      (baseEquiv Circle ℤ 2 (circleClass ℤ)) := circleElement_point.trans (circleRingEquiv_X ℤ)
  refine (congrArg _ h).trans ((Cech.cohomologyRingMap_of _ 2 _).trans (hc.symm.trans ?_))
  rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_one, map_mul, circleElement_point,
    ← Polynomial.algebraMap_eq, AlgEquiv.commutes]

/-- **The number** `κ_m` with `φ_m^*(t) = κ_m t` for the power map `φ_m(z) = zᵐ`. -/
def powCoeff (m : ℕ) : ℤ := (exists_powCoeff m).choose

theorem pointMap_circleElement (m : ℕ) : pointMap (circlePowHom m) (circleElement ℤ PUnit) =
    algebraMap ℤ _ (powCoeff m) * circleElement ℤ PUnit := (exists_powCoeff m).choose_spec

section Maps

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [MulAction Circle X]
  [MulAction Circle Y] {m : ℕ}

/-- **The pullback of `t`** along a map `f` with `f(z x) = zᵐ f(x)`. -/
theorem powMap_circleElement (f : C(X, Y)) (hf : ∀ g x, f (g • x) = circlePowHom m g • f x) :
    equivariantRingMap ℤ (circlePowHom m) f hf (circleElement ℤ Y) =
      algebraMap ℤ _ (powCoeff m) * circleElement ℤ X := by
  have h₁ := congrArg (equivariantRingMap ℤ (ContinuousMonoidHom.id Circle)
    (.const X PUnit.unit) (const_equivariant _)) (pointMap_circleElement m)
  rw [map_mul, AlgHom.commutes, equivariantRingMap_circleElement] at h₁
  refine Eq.trans ?_ h₁
  rw [circleElement, circleElement, equivariantRingMap_comp ℤ (χ := circlePowHom m)
    (l := .const X PUnit.unit) hf _ (const_equivariant _) (fun _ => rfl) (fun _ => rfl)]
  refine Eq.trans ?_ (equivariantRingMap_comp ℤ (χ := circlePowHom m) (l := .const X PUnit.unit)
    _ _ (const_equivariant _) (fun _ => rfl) (fun _ => rfl) _).symm
  exact congrArg _ (equivariantRingMap_id ℤ _ _).symm

/-- **The value at a fixed point of a pullback** along a map `f` with `f(z x) = zᵐ f(x)`. -/
theorem valueAt_powMap (f : C(X, Y)) (hf : ∀ g x, f (g • x) = circlePowHom m g • f x) {x : X}
    (hx : ∀ g : Circle, g • x = x) {y : Y} (hy : ∀ g : Circle, g • y = y) (hxy : f x = y)
    (α : EquivariantRing ℤ Circle Y) :
    valueAt ℤ x hx (equivariantRingMap ℤ (circlePowHom m) f hf α) =
      Polynomial.aeval (Polynomial.C (powCoeff m) * Polynomial.X) (valueAt ℤ y hy α) := by
  subst hxy
  rw [valueAt_eq_iff]
  have h₁ : pointRestriction ℤ x hx (equivariantRingMap ℤ (circlePowHom m) f hf α) =
      pointMap (circlePowHom m) (pointRestriction ℤ (f x) hy α) :=
    (equivariantRingMap_comp ℤ (χ := circlePowHom m) (l := .const _ (f x)) _ _
      (fun g _ => (hy _).symm) (fun _ => rfl) (fun _ => rfl) α).trans
        (equivariantRingMap_comp ℤ _ _ _ (fun _ => rfl) (fun _ => rfl) α).symm
  rw [h₁, ← circleRingEquiv_valueAt]
  generalize valueAt ℤ (f x) hy α = P
  have h₂ : (pointMap (circlePowHom m)).comp (circleRingEquiv ℤ).toAlgHom =
      (circleRingEquiv ℤ).toAlgHom.comp
        (Polynomial.aeval (Polynomial.C (powCoeff m) * Polynomial.X)) := by
    refine Polynomial.algHom_ext ?_
    refine (congrArg _ circleElement_point.symm).trans ((pointMap_circleElement m).trans ?_)
    rw [AlgHom.comp_apply, Polynomial.aeval_X]
    refine Eq.trans ?_ (map_mul (circleRingEquiv ℤ) _ _).symm
    rw [circleElement_point, ← Polynomial.algebraMap_eq, AlgEquiv.commutes]
  exact DFunLike.congr_fun h₂ P

/-- **The coefficient at a fixed point of a pullback** of a class of degree `2` along a map `f` with
`f(z x) = zᵐ f(x)` is multiplied with `κ_m`. -/
theorem coeff_valueAt_powMap (f : C(X, Y)) (hf : ∀ g x, f (g • x) = circlePowHom m g • f x) {x : X}
    (hx : ∀ g : Circle, g • x = x) {y : Y} (hy : ∀ g : Circle, g • y = y) (hxy : f x = y)
    (α : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) Y) (2 * 1)) :
    (valueAt ℤ x hx (equivariantRingMap ℤ (circlePowHom m) f hf
      (of (Cech.CohomologyGroup ℤ _) (2 * 1) α))).coeff 1 = powCoeff m * coeffAt y hy α := by
  rw [valueAt_powMap f hf hx hy hxy, valueAt_of, Polynomial.aeval_monomial, pow_one,
    Polynomial.algebraMap_eq, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_one, mul_one, mul_comm]

end Maps

/-! ### The numbers `κ_m` -/

theorem circleRingEquiv_C_mul_X (c : ℤ) :
    circleRingEquiv ℤ (Polynomial.C c * Polynomial.X) =
      algebraMap ℤ _ c * circleElement ℤ PUnit := by
  rw [map_mul, circleElement_point, ← Polynomial.algebraMap_eq, AlgEquiv.commutes]

/-- `κ_{mn} = κ_m κ_n`. -/
theorem powCoeff_mul (m n : ℕ) : powCoeff (m * n) = powCoeff m * powCoeff n := by
  have h₁ : pointMap (circlePowHom m) (pointMap (circlePowHom n) (circleElement ℤ PUnit)) =
      pointMap (circlePowHom (m * n)) (circleElement ℤ PUnit) :=
    equivariantRingMap_comp ℤ _ _ _ (fun g => (pow_mul g m n).symm) (fun _ => rfl) _
  rw [pointMap_circleElement, pointMap_circleElement, map_mul, AlgHom.commutes,
    pointMap_circleElement, ← mul_assoc, ← map_mul, ← circleRingEquiv_C_mul_X,
    ← circleRingEquiv_C_mul_X] at h₁
  have h₂ := congrArg (fun P : Polynomial ℤ => P.coeff 1) ((circleRingEquiv ℤ).injective h₁)
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one] at h₂
  rw [← h₂, mul_comm]

/-- The class `t` restricts to zero for the trivial homomorphism. -/
theorem pointMap_one_circleElement {G : Type} [Group G] [TopologicalSpace G] (φ : G →ₜ* Circle)
    (hφ : ∀ g, φ g = 1) : pointMap φ (circleElement ℤ PUnit) = 0 := by
  have h₂ : Subsingleton (Cech.CohomologyGroup ℤ
      (AssocSpace PUnit.{1} (MilnorJoin PUnit.{1}) PUnit.{1}) 2) := by
    have := Cech.subsingleton_cohomologyGroup_point.{0} ℤ two_ne_zero
    refine (((CechBorel.trivialGroupIso (∅ : Set PUnit.{1}) (Smith.fieldCoeff.{0, 0} ℤ)
      2).toLinearEquiv.symm.trans (comparison (G := PUnit.{1}) isClosed_empty invariant_empty
        (Smith.fieldCoeff.{0, 0} ℤ) 2)).trans (groupEquiv PUnit.{1} PUnit.{1} ℤ 2)).symm.injective
          |>.subsingleton
  let ψ : PUnit.{1} →ₜ* Circle := ⟨1, continuous_const⟩
  let χ : G →ₜ* PUnit.{1} := ⟨1, continuous_const⟩
  have h₃ : pointMap ψ (circleElement ℤ PUnit) = 0 := by
    have h : circleElement ℤ PUnit.{1} = of (Cech.CohomologyGroup ℤ _) 2
        (baseEquiv Circle ℤ 2 (circleClass ℤ)) := circleElement_point.trans (circleRingEquiv_X ℤ)
    refine (congrArg _ h).trans ((Cech.cohomologyRingMap_of _ 2 _).trans ?_)
    exact (congrArg _ (Subsingleton.elim _ 0)).trans (map_zero _)
  refine (equivariantRingMap_comp ℤ (φ := χ) (ψ := ψ) (const_equivariant _) (const_equivariant _)
    (const_equivariant _) (fun g => (hφ g).symm) (fun _ => rfl) _).symm.trans ?_
  exact (congrArg _ h₃).trans (map_zero _)

/-- `p` divides `κ_p`. -/
theorem dvd_powCoeff (p : ℕ) [Fact p.Prime] : (p : ℤ) ∣ powCoeff p := by
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{0} p (card_circleRoots p)
  obtain ⟨u, hu0, hu⟩ := circleToBorel_circleElement p W
  have h₁ : circleToBorel p PUnit (pointMap (circlePowHom p) (circleElement ℤ PUnit)) = 0 := by
    refine Eq.trans (congrArg (toBorelRing p (Cech.circleRoots p) PUnit) ?_) (map_zero _)
    refine (equivariantRingMap_comp ℤ (χ := (circlePowHom p).comp (subgroupHom _))
      (l := .const PUnit.{1} PUnit.unit) _ _ (const_equivariant _) (fun _ => rfl) (fun _ => rfl)
        _).trans (pointMap_one_circleElement _ fun g => ?_)
    exact mem_circleRoots.1 g.2
  rw [pointMap_circleElement, map_mul, hu, eq_intCast, map_intCast, mul_smul_comm,
    ← zsmul_eq_mul, ← Int.cast_smul_eq_zsmul (ZMod p), smul_smul] at h₁
  have h₂ := (smul_eq_zero.1 h₁).resolve_right (pull_point_ne_zero W (card_circleRoots p) 2)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ((mul_eq_zero.1 h₂).resolve_left hu0)

/-! ### Values in degree zero -/

/-- **The values of a class of degree zero** at the fixed points of a connected space agree. -/
theorem coeffAt_zero_eq {X : Type} [TopologicalSpace X] [MulAction Circle X] [T2Space X]
    [ConnectedSpace X] {x y : X} (hx : ∀ g : Circle, g • x = x) (hy : ∀ g : Circle, g • y = y)
    (α : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) X) (2 * 0)) :
    coeffAt x hx α = coeffAt y hy α := by
  let a : EquivariantRing ℤ Circle X := of (Cech.CohomologyGroup ℤ _) (2 * 0) α
  -- the coefficient modulo `p`
  have key : ∀ (p : ℕ) [Fact p.Prime], ∃ r : ZMod p, ∀ (z : X) (hz : ∀ g : Circle, g • z = z),
      ((coeffAt z hz α : ℤ) : ZMod p) = r := by
    intro p _
    obtain ⟨r, hr⟩ := exists_smul_one_eq_of_connectedSpace (k := ZMod p) (reduceHom p ∅ 0
      (groupMap (R := ℤ) (fibreIncl Circle X (vertexPoint 0 (1 : Circle))).continuous 0 α))
    have hr' : reduceRingHom p X (fibreRestriction ℤ Circle X a) = algebraMap (ZMod p) _ r := by
      refine (congrArg _ (Cech.cohomologyRingMap_of _ (2 * 0) α)).trans
        ((reduceRingHom_of p 0 _).trans ((congrArg _ hr.symm).trans ?_))
      exact (DirectSum.algebraMap_apply _ _ r).symm
    refine ⟨r, fun z hz => ?_⟩
    have h₁ := fibreRestriction_equivariantRingMap ℤ (ContinuousMonoidHom.id Circle)
      (.const PUnit.{1} z) (fun g _ => (hz g).symm) a
    have h₂ : equivariantRingMap ℤ (ContinuousMonoidHom.id Circle) (.const PUnit.{1} z)
        (fun g _ => (hz g).symm) a = ((coeffAt z hz α : ℤ) : EquivariantRing ℤ Circle PUnit) := by
      refine (circleRingEquiv_valueAt (hx := hz) a).symm.trans ?_
      rw [valueAt_of, Polynomial.monomial_zero_left, ← Polynomial.algebraMap_eq, eq_intCast,
        map_intCast]
    have h₃ := congrArg (reduceRingHom p PUnit) h₁
    rw [h₂, map_intCast, map_intCast, reduceRingHom_cohomologyRingMap, hr', AlgHom.commutes] at h₃
    have : Nontrivial (Cech.CohomologyRing (ZMod p) PUnit.{1}) :=
      ⟨_, _, fun h => one_ne_zero_of_nonempty (k := ZMod p) (Y := PUnit)
        (DirectSum.of_injective 0 (h.trans (map_zero _).symm))⟩
    exact (algebraMap (ZMod p) (Cech.CohomologyRing (ZMod p) PUnit.{1})).injective
      ((map_intCast (algebraMap (ZMod p) (Cech.CohomologyRing (ZMod p) PUnit.{1})) _).trans h₃)
  obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes ((coeffAt x hx α - coeffAt y hy α).natAbs + 1)
  have : Fact p.Prime := ⟨hpr⟩
  obtain ⟨r, hr⟩ := key p
  have h := (hr x hx).trans (hr y hy).symm
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by simpa using hp))

/-! ### The degree of the power map of the sphere -/

section Degree

open OnePoint

/-- The map `z ↦ zᵐ` of the sphere `ℂ ∪ {∞}`. -/
def spherePow (m : ℕ) (hm : m ≠ 0) : C(OnePoint ℂ, OnePoint ℂ) :=
  ⟨OnePoint.map (· ^ m), OnePoint.continuous_map (continuous_pow m) (by
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    simp only [norm_pow]
    exact (Filter.tendsto_pow_atTop hm).comp tendsto_norm_cobounded_atTop)⟩

theorem spherePow_smul (m : ℕ) (hm : m ≠ 0) (g : Circle) (x : OnePoint ℂ) :
    spherePow m hm (g • x) = circlePowHom m g • spherePow m hm x := by
  cases x with
  | infty => rfl
  | coe z => exact congrArg OnePoint.some ((mul_pow (g : ℂ) z m).trans
      (congrArg (· * z ^ m) (Circle.coe_pow g m).symm))

/-- The fibres of the power map are the orbits of `C_m`. -/
theorem spherePow_eq_iff (m : ℕ) (hm : m ≠ 0) (x y : OnePoint ℂ) :
    spherePow m hm x = spherePow m hm y ↔ ∃ g : Cech.circleRoots m, g • y = x := by
  constructor
  · intro h
    cases x with
    | infty =>
      cases y with
      | infty => exact ⟨1, one_smul _ _⟩
      | coe w => exact absurd h (OnePoint.infty_ne_coe _)
    | coe z =>
      cases y with
      | infty => exact absurd h (OnePoint.coe_ne_infty _)
      | coe w =>
        have h : z ^ m = w ^ m := OnePoint.coe_injective h
        by_cases hw : w = 0
        · subst hw
          have hz : z = 0 := by simpa [zero_pow hm, pow_eq_zero_iff hm] using h
          exact ⟨1, by rw [one_smul, hz]⟩
        · have h1 : (z / w) ^ m = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ hw)]
          have h2 : ‖z / w‖ = 1 := by
            have h2 := congrArg norm h1
            rw [norm_pow, norm_one] at h2
            exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm).1 h2
          let g : Circle := ⟨z / w, mem_sphere_zero_iff_norm.2 h2⟩
          refine ⟨⟨g, mem_circleRoots.2 (Circle.ext ?_)⟩, ?_⟩
          · exact (Circle.coe_pow g m).trans h1
          · exact congrArg OnePoint.some (div_mul_cancel₀ z hw)
  · rintro ⟨g, rfl⟩
    refine (spherePow_smul m hm g y).trans ?_
    have h : circlePowHom m g = 1 := mem_circleRoots.1 g.2
    rw [h, one_smul]

theorem surjective_spherePow (m : ℕ) (hm : m ≠ 0) : Function.Surjective (spherePow m hm) := by
  intro x
  cases x with
  | infty => exact ⟨∞, rfl⟩
  | coe z =>
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z (Nat.pos_of_ne_zero hm)
    exact ⟨w, congrArg OnePoint.some hw⟩

/-- **The orbit space of `C_m`** on the sphere is the sphere, by the power map. -/
def spherePowHomeomorph (m : ℕ) (hm : m ≠ 0) :
    orbitRel.Quotient (Cech.circleRoots m) (OnePoint ℂ) ≃ₜ OnePoint ℂ :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (Quotient.lift (spherePow m hm) fun x y h => (spherePow_eq_iff m hm x y).2 h)
    ⟨fun a b => Quotient.inductionOn₂ a b fun x y h =>
        Quotient.sound ((spherePow_eq_iff m hm x y).1 h),
      fun y => let ⟨x, hx⟩ := surjective_spherePow m hm y; ⟨Quotient.mk _ x, hx⟩⟩)
    ((spherePow m hm).continuous.quotient_lift _)

/-- Scalars of a module over a commutative ring can be interchanged. -/
theorem smul_smul_swap {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M] (a b : S) (x : M) :
    a • b • x = b • a • x :=
  smul_comm a b x

attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul Ring.toIntAlgebra in
/-- **The degree of the power map divides** `m`: the map `z ↦ zᵐ` multiplies `Ȟ²(ℂ ∪ {∞}; ℤ)` with
a divisor `d` of `m`. -/
theorem exists_spherePow_degree (m : ℕ) (hm : m ≠ 0) : ∃ d : ℤ, d ∣ m ∧
    ∀ x : Cech.CohomologyGroup ℤ (OnePoint ℂ) 2,
      groupMap (spherePow m hm).continuous 2 x = d • x := by
  have : NeZero m := ⟨hm⟩
  have : Fintype (Cech.circleRoots m) := Fintype.ofFinite _
  -- the group `Ȟ²` is infinite cyclic
  let e : Cech.CohomologyGroup ℤ (OnePoint ℂ) 2 ≃ₗ[ℤ] ℤ :=
    ((isIntCohomologySphere_onePoint_complex 2).some).trans
      ((LinearEquiv.funCongrLeft ℤ ℤ (finCongr (by simp))).trans
        (LinearEquiv.funUnique (Fin 1) ℤ ℤ))
  let g := e.symm 1
  have hg : ∀ x, x = e x • g := fun x => e.injective (by
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one])
  refine ⟨e (groupMap (spherePow m hm).continuous 2 g), ?_, fun x => ?_⟩
  · -- the transfer
    let S : Set (orbitRel.Quotient (Cech.circleRoots m) (OnePoint ℂ)) :=
      Quotient.mk (orbitRel (Cech.circleRoots m) (OnePoint ℂ)) '' ∅
    have hS : S = ∅ := image_empty _
    let H : Cech.CohomologyGroup ℤ (OnePoint ℂ) 2 →ₗ[ℤ] Cech.cohomology PUnit.{1} _ S
        (Smith.fieldCoeff.{0, 0} ℤ) 2 := (Cech.cohomologyMap .rel _ 2
      (spherePowHomeomorph m hm).continuous (fun _ _ => rfl) hS.subset).hom
    have hH : Function.Bijective H := by
      have h₁ := bijective_groupMap_homeomorph (R := ℤ) (spherePowHomeomorph m hm) 2
      have h₂ := bijective_cohomologyMap_id_of_eq (M := Smith.fieldCoeff.{0, 0} ℤ) (n := 2) hS
        hS.subset
      have h₃ : (H : _ → _) = _ ∘ groupMap (R := ℤ) (spherePowHomeomorph m hm).continuous 2 :=
        funext fun x => (Cech.cohomologyMap_cohomologyMap_apply (M := Smith.fieldCoeff.{0, 0} ℤ) 2
          continuous_id (spherePowHomeomorph m hm).continuous
          (spherePowHomeomorph m hm).continuous (fun _ => rfl) hS.subset (empty_subset _) hS.subset
            x).symm
      rw [h₃]
      exact h₂.comp h₁
    have hπ : ∀ x, (quotientProjCohomologyMap (Cech.circleRoots m) (∅ : Set (OnePoint ℂ))
        (Smith.fieldCoeff.{0, 0} ℤ) 2).hom (H x) = groupMap (spherePow m hm).continuous 2 x :=
      fun x => Cech.cohomologyMap_cohomologyMap_apply (M := Smith.fieldCoeff.{0, 0} ℤ) 2
        continuous_quotient_mk' (spherePowHomeomorph m hm).continuous (spherePow m hm).continuous
        (fun _ => rfl) _ hS.subset (empty_subset _) x
    have hτ := transferCohomology_quotientProjCohomologyMap (G := Cech.circleRoots m)
      (Smith.fieldCoeff.{0, 0} ℤ) 2 invariant_empty (H g)
    rw [hπ, hg (groupMap _ 2 g), map_smul, Fintype.card_eq_nat_card, card_circleRoots] at hτ
    obtain ⟨y, hy⟩ := hH.2 ((transferCohomology (G := Cech.circleRoots m)
      (Smith.fieldCoeff.{0, 0} ℤ) 2 invariant_empty).hom g)
    rw [← hy, ← map_smul, ← map_smul] at hτ
    have h₁ := congrArg e (hH.1 hτ)
    rw [map_smul, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul, mul_one] at h₁
    exact ⟨e y, h₁.symm⟩
  · calc groupMap (spherePow m hm).continuous 2 x
        = groupMap (spherePow m hm).continuous 2 (e x • g) := congrArg _ (hg x)
      _ = e x • e (groupMap (spherePow m hm).continuous 2 g) • g := by rw [map_smul, ← hg]
      _ = e (groupMap (spherePow m hm).continuous 2 g) • e x • g :=
        smul_smul_swap _ _ g
      _ = _ := by rw [← hg]

attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul Ring.toIntAlgebra in
/-- The multiple of a homogeneous class as a product with a constant. -/
theorem of_smul_eq {T : Type} [TopologicalSpace T] {n : ℕ} (d : ℤ)
    (a : Cech.CohomologyGroup ℤ T n) :
    of (Cech.CohomologyGroup ℤ T) n (d • a) =
      algebraMap ℤ (Cech.CohomologyRing ℤ T) d * of (Cech.CohomologyGroup ℤ T) n a :=
  ((DirectSum.lof ℤ ℕ (Cech.CohomologyGroup ℤ T) n).map_smul d a).trans (Algebra.smul_def _ _)

attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul Ring.toIntAlgebra in
/-- **The number** `κ_p` for a prime `p` is `± p`. -/
theorem natAbs_powCoeff_prime (p : ℕ) [Fact p.Prime] : (powCoeff p).natAbs = p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨d, hd, hdeg⟩ := exists_spherePow_degree p hp
  obtain ⟨α, hα⟩ := exists_fixedAt_ne p
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{0} p (card_circleRoots p)
  obtain ⟨u, -, hu⟩ := circleToBorel_circleElement p W
  have hne : coeffAt (k := 1) _ smul_zero_onePoint α ≠
      coeffAt (k := 1) _ onePoint_smul_infty α := by
    intro h
    have h₁ := fixedAt_circleToBorel_of p hu smul_zero_onePoint (k := 1) α
    have h₂ := fixedAt_circleToBorel_of p hu (X := OnePoint ℂ) onePoint_smul_infty (k := 1) α
    exact hα (h₁.trans ((congrArg (fun c : ℤ => ((c : ZMod p) * u ^ 1) • W.pull PUnit 2) h).trans
      h₂.symm))
  -- the pullback of `α` along the power map of the sphere
  let f := spherePow p hp
  have hf := spherePow_smul p hp
  let F := equivariantRingMap ℤ (circlePowHom p) f hf (of (Cech.CohomologyGroup ℤ _) 2 α)
  let β := groupMap (R := ℤ) (assocHom (circlePowHom p) f hf).continuous 2 α
  have hF : F = of (Cech.CohomologyGroup ℤ _) 2 β := Cech.cohomologyRingMap_of _ 2 α
  let D : EquivariantRing ℤ Circle (OnePoint ℂ) := algebraMap ℤ _ d
  have hres : fibreRestriction ℤ Circle _ (of (Cech.CohomologyGroup ℤ _) 2 (β - d • α)) = 0 := by
    have h₁ : fibreRestriction ℤ Circle _ F = algebraMap ℤ _ d * fibreRestriction ℤ Circle _
        (of (Cech.CohomologyGroup ℤ _) 2 α) := by
      refine (fibreRestriction_equivariantRingMap ℤ _ f hf _).trans ?_
      have h₂ : fibreRestriction ℤ Circle (OnePoint ℂ) (of (Cech.CohomologyGroup ℤ _) 2 α) =
          of (Cech.CohomologyGroup ℤ _) 2 (groupMap (R := ℤ) (fibreIncl Circle (OnePoint ℂ)
            (vertexPoint 0 (1 : Circle))).continuous 2 α) := Cech.cohomologyRingMap_of _ 2 α
      rw [h₂, Cech.cohomologyRingMap_of, hdeg, of_smul_eq]
    rw [map_sub, map_sub, of_smul_eq, map_mul, AlgHom.commutes, ← hF, h₁, sub_self]
  obtain ⟨y, hy⟩ : ∃ y : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle)
      (OnePoint ℂ)) (2 * 0), F = D * of (Cech.CohomologyGroup ℤ _) 2 α +
        circleElement ℤ _ * of (Cech.CohomologyGroup ℤ _) (2 * 0) y := by
    have h₁ : F = D * of (Cech.CohomologyGroup ℤ _) 2 α +
        of (Cech.CohomologyGroup ℤ _) 2 (β - d • α) := by
      rw [map_sub, of_smul_eq, ← hF, add_sub_cancel]
    rcases exists_circleElement_mul _ hres with h | ⟨i, hi, y, hy⟩
    · exact ⟨0, by rw [map_zero, mul_zero, h₁, h]⟩
    · obtain rfl : i = 2 * 0 := by omega
      exact ⟨y, by rw [hy, ← h₁]⟩
  have hval : ∀ (x : OnePoint ℂ) (hx : ∀ g : Circle, g • x = x) (_ : f x = x),
      powCoeff p * coeffAt (k := 1) x hx α = d * coeffAt (k := 1) x hx α + coeffAt x hx y := by
    intro x hx hfx
    have h₁ := coeff_valueAt_powMap f hf hx hx hfx α
    have h₂ : valueAt ℤ x hx F = Polynomial.C d * Polynomial.monomial 1 (coeffAt (k := 1) x hx α) +
        Polynomial.X * Polynomial.monomial 0 (coeffAt x hx y) := by
      rw [hy, map_add, map_mul, map_mul, valueAt_circleElement, AlgHom.commutes, valueAt_of,
        ← valueAt_of (k := 1)]
      rfl
    refine h₁.symm.trans ((congrArg (fun P : Polynomial ℤ => P.coeff 1) h₂).trans ?_)
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_monomial_same,
      Polynomial.coeff_X_mul, Polynomial.coeff_monomial_same]
  have h0 := hval _ smul_zero_onePoint (congrArg OnePoint.some (zero_pow hp))
  have h1 := hval _ onePoint_smul_infty rfl
  have h2 := coeffAt_zero_eq smul_zero_onePoint onePoint_smul_infty y
  have h3 : powCoeff p = d := by
    refine mul_right_cancel₀ (sub_ne_zero.2 hne) ?_
    linear_combination h0 - h1 + h2
  refine Nat.dvd_antisymm ?_ ?_
  · rw [h3]
    exact Int.natAbs_dvd_natAbs.2 hd
  · exact Int.natCast_dvd.1 (dvd_powCoeff p)

/-- **The number** `κ_q` for a power `q = pʲ` of a prime is `± q`. -/
theorem natAbs_powCoeff_pow (p : ℕ) [Fact p.Prime] (j : ℕ) : (powCoeff (p ^ j)).natAbs = p ^ j := by
  induction j with
  | zero =>
    have h := powCoeff_mul p (p ^ 0)
    rw [pow_zero, mul_one] at h
    have hp : powCoeff p ≠ 0 := fun h0 => (Fact.out : p.Prime).ne_zero (by
      rw [← natAbs_powCoeff_prime p, h0, Int.natAbs_zero])
    rw [pow_zero, mul_left_cancel₀ hp (h.symm.trans (mul_one _).symm), Int.natAbs_one]
  | succ j ih => rw [pow_succ, powCoeff_mul, Int.natAbs_mul, ih, natAbs_powCoeff_prime]

end Degree

end TopComb.BorelCech
