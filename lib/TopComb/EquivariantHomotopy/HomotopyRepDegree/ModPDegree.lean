module

public import TauCeti.AlgebraicTopology.Cohomology.IntegralComparison
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
public import TopComb.Cohomology.BorelEulerReduced
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.ConeDegree

/-!
# Integral degrees and degrees modulo a prime

Let `X` and `Y` be oriented homotopy `n`-spheres, `n ≥ 0`, and let `p` be a prime number.

* `HomotopySphere.HasIndex.isSphere`: `X` is a cohomology `n`-sphere over `𝔽_p`;
* `HomotopySphere.degree_ne_zero_iff_not_dvd`: for a map `f : X → Y` which is equivariant for
  actions of the cyclic group of order `p`, the degree with coefficients in `𝔽_p` which is used
  in tom Dieck, *Transformation Groups*, III(4.29), is different from zero exactly if the integral
  degree of `f` is prime to `p`.

A self-map of a sphere acts by one integer on the top cohomology with coefficients in every
abelian group, since every class is the image of the integral generator under a homomorphism of
the coefficients.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory TauCeti AlgebraicTopology Limits
open ContinuousMap (HomotopyEquiv)

namespace TopComb

namespace ConeCohomology

/-- If a self-map acts on cohomology by an integer `d`, it does so for every ring of scalars: the
groups for different scalars are computed from the same cochains. -/
theorem singularCohomologyMap_eq_zsmul {k : Type} [Ring k] {R M : ModuleCat.{0} k}
    {k₁ k₂ : Type} [Ring k₁] [Ring k₂] {l₁ : Linear k₁ (ModuleCat.{0} k)}
    {l₂ : Linear k₂ (ModuleCat.{0} k)}
    {S : TopCat.{0}} (f : S ⟶ S) (n : ℕ) (d : ℤ)
    (h : ∀ u : S.singularCohomology R k₁ M (n + 1),
      TopCat.singularCohomologyMap (R := R) (k := k₁) (M := M) f (n + 1) u = d • u)
    (u : S.singularCohomology R k₂ M (n + 1)) :
    TopCat.singularCohomologyMap (R := R) (k := k₂) (M := M) f (n + 1) u = d • u := by
  let K := S.singularCochainComplex R k₂ M
  let L := S.singularCochainComplex R k₁ M
  let φ : K ⟶ K := TopCat.singularCochainComplexMap (R := R) (k := k₂) (M := M) f
  let ψ : L ⟶ L := TopCat.singularCochainComplexMap (R := R) (k := k₁) (M := M) f
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ (n + 1))).mp inferInstance u
  have hx : K.d (n + 1) (n + 2) (K.iCycles (n + 1) z) = 0 :=
    ConcreteCategory.congr_hom (K.iCycles_d (n + 1) (n + 2)) z
  let z' : L.cycles (n + 1) := L.moduleCatCyclesMk (K.iCycles (n + 1) z) (n + 2) (by simp) hx
  have hz' : L.iCycles (n + 1) z' = K.iCycles (n + 1) z := L.iCycles_moduleCatCyclesMk _ _ _ _ _
  have h₁ : L.homologyπ (n + 1) (HomologicalComplex.cyclesMap ψ (n + 1) z' - d • z') = 0 := by
    rw [map_sub, map_zsmul, sub_eq_zero, ← h]
    exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality ψ (n + 1)) z').symm
  obtain ⟨y, hy⟩ := (L.moduleCat_homologyπ_eq_zero_iff (CochainComplex.prev_nat_succ n) _).mp h₁
  have h₂ := congrArg (L.iCycles (n + 1)) hy
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply, map_sub, map_zsmul] at h₂
  have h₄ : L.iCycles (n + 1) (HomologicalComplex.cyclesMap ψ (n + 1) z') =
      K.iCycles (n + 1) (HomologicalComplex.cyclesMap φ (n + 1) z) := by
    refine (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i ψ (n + 1)) z').trans ?_
    refine Eq.trans ?_
      (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ (n + 1)) z).symm
    exact congrArg (ψ.f (n + 1)) hz'
  let y' : K.X n := y
  have h₃ : K.homologyπ (n + 1) (HomologicalComplex.cyclesMap φ (n + 1) z - d • z) = 0 := by
    refine (K.moduleCat_homologyπ_eq_zero_iff (CochainComplex.prev_nat_succ n) _).mpr
      ⟨y', K.moduleCat_iCycles_injective _ ?_⟩
    rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply, map_sub, map_zsmul]
    exact h₂.trans (congrArg₂ (fun a b => a - d • b) h₄ hz')
  rw [map_sub, map_zsmul, sub_eq_zero] at h₃
  exact (ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality φ (n + 1)) z).trans h₃

section Generator

attribute [local instance 2000] ModuleCat.instLinear

/-- A self-map of the sphere `S^{n+1}` acts on the top cohomology with arbitrary coefficients by
one integer. -/
theorem exists_sphere_degree (n : ℕ) (f : TopCat.sphere.{0} (n + 1) ⟶ TopCat.sphere.{0} (n + 1)) :
    ∃ d : ℤ, ∀ (M : ModuleCat.{0} ℤ)
      (u : (TopCat.sphere.{0} (n + 1)).singularCohomology (ModuleCat.of ℤ ℤ) ℤ M (n + 1)),
      TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := M) f (n + 1) u =
        d • u := by
  let e (M : ModuleCat.{0} ℤ) := singularCohomologyTopCatSphereEquiv ℤ M n
  let θ := (e (ModuleCat.of ℤ ℤ)).symm (1 : ℤ)
  let d : ℤ := e (ModuleCat.of ℤ ℤ) (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ)
    (k := ℤ) (M := ModuleCat.of ℤ ℤ) f (n + 1) θ)
  have hθ : TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
      (M := ModuleCat.of ℤ ℤ) f (n + 1) θ = d • θ := by
    apply (e (ModuleCat.of ℤ ℤ)).injective
    rw [map_zsmul, LinearEquiv.apply_symm_apply]
    exact (mul_one d).symm
  refine ⟨d, fun M u => ?_⟩
  -- the class is the image of the generator under a map of coefficients
  let g : ModuleCat.of ℤ ℤ ⟶ M := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ M (e M u))
  let c := HomologicalComplex.homologyMap
    (((TopCat.toSSet.obj (TopCat.sphere.{0} (n + 1))).chainComplex
      (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ g) (n + 1)
  have hu : c θ = u := by
    apply (e M).injective
    refine (singularCohomologyTopCatSphereEquiv_naturality ℤ (ModuleCat.of ℤ ℤ) g n θ).trans ?_
    refine (congrArg g ((e (ModuleCat.of ℤ ℤ)).apply_symm_apply 1)).trans ?_
    exact @one_smul ℤ M _ M.isModule.toMulAction (e M u)
  have hc : TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := M) f (n + 1)
      (c θ) = c (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
        (M := ModuleCat.of ℤ ℤ) f (n + 1) θ) := by
    refine (ConcreteCategory.comp_apply c (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ)
      (k := ℤ) (M := M) f (n + 1)) θ).symm.trans ((ConcreteCategory.congr_hom ?_ θ).trans
        (ConcreteCategory.comp_apply _ c θ))
    refine (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
      (Eq.trans ?_ (HomologicalComplex.homologyMap_comp _ _ _))
    refine congrArg (HomologicalComplex.homologyMap · (n + 1)) ?_
    exact ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map ℤ
      (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of ℤ ℤ)) g
  rw [← hu, hc, hθ, map_zsmul]

/-- If a self-map acts by an integer `d` on the cohomology with coefficients in `ULift ℤ`, computed
with the chains with coefficients in `ℤ`, then `f^*` is the multiplication by `d` on `SpaceH`. -/
theorem spacePull_eq_zsmul {S : TopCat.{0}} {n : ℕ} (f : S ⟶ S) (d : ℤ)
    (hd : ∀ u : S.singularCohomology (ModuleCat.of ℤ ℤ) ℤ Coeff.{0} (n + 1),
      TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := Coeff.{0}) f (n + 1) u =
        d • u) (u : SpaceH S (n + 1)) : spacePull f.hom (n + 1) u = d • u := by
  refine singularCohomologyMap_eq_zsmul (k₁ := ℤ) (l₁ := ModuleCat.instLinear) f n d
    (fun v => ?_) u
  let i : ModuleCat.of ℤ ℤ ≅ Coeff.{0} := ULift.moduleEquiv.symm.toModuleIso
  let e := S.singularCohomologyChainCoefficientIso ℤ Coeff.{0} i (n + 1)
  have he : e.hom = _ := TopCat.singularCohomologyChainCoefficientIso_hom _ ℤ Coeff.{0} i (n + 1)
  apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  rw [map_zsmul, he]
  refine (ConcreteCategory.congr_hom
    (TopCat.singularCohomologyChainCoefficientMap_naturality f ℤ Coeff.{0} i.hom
      (n + 1)) v).trans ?_
  exact hd _

end Generator

open Volovikov.Periodicity (Fp)

/-- Integral and mod `p` cohomology of the sphere: a self-map acts on both by the same integer. -/
theorem exists_sphere_degree_modP (p : ℕ) (n : ℕ)
    (f : TopCat.sphere.{0} (n + 1) ⟶ TopCat.sphere.{0} (n + 1)) :
    ∃ d : ℤ, (∀ u : SpaceH (TopCat.sphere.{0} (n + 1)) (n + 1),
        spacePull f.hom (n + 1) u = d • u) ∧
      ∀ u : BorelCyclicDegrees.H p (TopCat.sphere.{0} (n + 1)) (n + 1),
        TopCat.singularCohomologyMap (R := Fp p) (k := ZMod p) (M := Fp p) f (n + 1) u =
          d • u := by
  obtain ⟨d, hd⟩ := exists_sphere_degree n f
  refine ⟨d, spacePull_eq_zsmul f d (hd Coeff.{0}),
    singularCohomologyMap_eq_zsmul (l₁ := Linear.preadditiveIntLinear) f n d fun u => ?_⟩
  let e := singularCohomologyIntegralIso (ZMod p) (Fp p) (TopCat.sphere.{0} (n + 1)) (n + 1)
  apply e.toLinearEquiv.injective
  refine Eq.trans ?_ (map_zsmul e.toLinearEquiv d u).symm
  refine (ConcreteCategory.congr_hom
    (singularCohomologyIntegralIso_hom_naturality (ZMod p) (Fp p) _ f (n + 1)) u).trans ?_
  exact singularCohomologyMap_eq_zsmul (k₁ := ℤ) f n d (hd (ModuleCat.of ℤ (Fp p))) _

end ConeCohomology

namespace HomotopySphere

open ConeCohomology BorelCyclicDegrees Volovikov.Periodicity BorelEuler

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (p : ℕ) {n : ℕ}

/-- The map `f^*` on cohomology with coefficients in `𝔽_p`. -/
def modPull (f : C(X, Y)) (n : ℕ) : H p (TopCat.of Y) n →ₗ[ZMod p] H p (TopCat.of X) n :=
  (TopCat.singularCohomologyMap (R := Fp p) (k := ZMod p) (M := Fp p) (TopCat.ofHom f) n).hom

/-- Functoriality of the maps `f^*` in cohomology modulo `p`. -/
theorem modPull_comp (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) (u : H p (TopCat.of Z) n) :
    modPull p (g.comp f) n u = modPull p f n (modPull p g n u) :=
  ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp (R := Fp p) (k := ZMod p)
    (M := Fp p) (TopCat.ofHom f) (TopCat.ofHom g) n) u

/-- The identity induces the identity in cohomology modulo `p`. -/
theorem modPull_id (n : ℕ) (u : H p (TopCat.of X) n) :
    modPull p (ContinuousMap.id X) n u = u :=
  ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id (R := Fp p) (k := ZMod p)
    (M := Fp p) (TopCat.of X) n) u

/-- Homotopic maps agree in cohomology modulo `p`. -/
theorem modPull_homotopic {f g : C(X, Y)} (h : f.Homotopic g) (n : ℕ) :
    modPull p f n = modPull p g n := by
  obtain ⟨F⟩ := h
  have F' : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := F
  exact congrArg ModuleCat.Hom.hom
    (F'.congr_singularCohomologyMap (Fp p) (ZMod p) (Fp p) (n := n))

/-- A homotopy equivalence induces isomorphisms on cohomology with coefficients in `𝔽_p`. -/
def modPullEquiv (e : HomotopyEquiv X Y) (n : ℕ) :
    H p (TopCat.of Y) n ≃ₗ[ZMod p] H p (TopCat.of X) n :=
  LinearEquiv.ofLinearMap (modPull p e.toFun n) (modPull p e.invFun n)
    (LinearMap.ext fun u => by
      rw [LinearMap.comp_apply, ← modPull_comp, modPull_homotopic p e.left_inv, modPull_id]; rfl)
    (LinearMap.ext fun u => by
      rw [LinearMap.comp_apply, ← modPull_comp, modPull_homotopic p e.right_inv, modPull_id]; rfl)

/-- Being a cohomology sphere over `𝔽_p` is invariant under homotopy equivalences. -/
theorem isSphere_of_homotopyEquiv [Fact p.Prime] (e : HomotopyEquiv X Y) (h : IsSphere p Y n) :
    IsSphere p X n := by
  refine ⟨?_, fun hn => ?_, fun j hj hjn => ?_⟩
  · rw [← h.1]
    exact (modPullEquiv p e 0).finrank_eq.symm
  · rw [← h.2.1 hn]
    exact (modPullEquiv p e n).finrank_eq.symm
  · have := h.2.2 j hj hjn
    exact (modPullEquiv p e j).symm.injective.subsingleton

/-- The cohomology `H^0` modulo `p` of a space with two points has dimension two. -/
theorem finrank_bool [Fact p.Prime] : Module.finrank (ZMod p) (H p (TopCat.of Bool) 0) = 2 := by
  let ev : H p (TopCat.of Bool) 0 →ₗ[ZMod p] (Bool → ZMod p) :=
    LinearMap.pi fun x => TauCeti.singularCohomologyZeroEval (X := TopCat.of Bool) x
  have h : Function.Bijective ev := by
    refine ⟨fun u v huv => TauCeti.singularCohomologyZero_ext fun x => congrFun huv x,
      fun φ => ?_⟩
    obtain ⟨u, hu⟩ := TauCeti.exists_singularCohomologyZeroEval_eq (X := TopCat.of Bool) φ
      fun x y ⟨γ⟩ => by
        have h1 : ∀ s t, γ s = γ t := fun s t =>
          (isPreconnected_univ.image γ γ.continuous.continuousOn).subsingleton
            (mem_image_of_mem _ (mem_univ s)) (mem_image_of_mem _ (mem_univ t))
        exact congrArg φ (γ.source.symm.trans ((h1 0 1).trans γ.target))
    exact ⟨u, funext hu⟩
  rw [(LinearEquiv.ofBijective ev h).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_bool]

/-- The standard sphere is a cohomology sphere over `𝔽_p`. -/
theorem isSphere_sphere [Fact p.Prime] (n : ℕ) : IsSphere p (TopCat.sphere.{0} n) n := by
  have hz (j : ℕ) (hj : 0 < j) (hjn : j ≠ n) : Subsingleton (H p (TopCat.sphere.{0} n) j) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_topCatSphere_of_ne (ZMod p) (Fp p) n j hjn)
  cases n with
  | zero =>
    refine ⟨?_, fun h => (lt_irrefl _ h).elim, hz⟩
    have e : HomotopyEquiv (TopCat.sphere.{0} 0) Bool :=
      (Homeomorph.ulift.toHomotopyEquiv).trans hasIndex_bool.some.symm
    rw [← (modPullEquiv p e 0).finrank_eq, finrank_bool, ite_eq_left rfl]
  | succ n =>
    refine ⟨?_, fun _ => ?_, hz⟩
    · have : PathConnectedSpace (TopCat.sphere.{0} (n + 1)) :=
        TauCeti.TopCat.pathConnectedSpace_diskBoundary (by omega)
      have x₀ : TopCat.sphere.{0} (n + 1) := Classical.arbitrary _
      rw [ite_eq_right (Nat.succ_ne_zero n)]
      refine finrank_eq_one (TopCat.sphere.{0} (n + 1)).singularCohomologyZeroOne
        (Volovikov.singularCohomologyZeroOne_ne_zero x₀) fun u => ⟨_,
          (TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne x₀ u).symm⟩
    · exact (singularCohomologyTopCatSphereEquiv (ZMod p) (Fp p) n).finrank_eq.trans
        (Module.finrank_self _)

/-- A homotopy `n`-sphere is a cohomology `n`-sphere over `𝔽_p`. -/
theorem HasIndex.isSphere [Fact p.Prime] (h : HasIndex X (n + 1)) : IsSphere p X n :=
  isSphere_of_homotopyEquiv p (h.some.trans Homeomorph.ulift.symm.toHomotopyEquiv)
    (isSphere_sphere p n)

variable {p} [Fact p.Prime]

/-- Orientations of spheres `S`: the degree of a self-map is divisible by `p` exactly if the map
induces zero on the top cohomology with coefficients in `𝔽_p`, in positive dimensions. -/
theorem sphere_dvd_coneDegree_iff (n : ℕ) (s : ConeOrientation (TopCat.sphere.{0} (n + 1)) (n + 2))
    (f : C(TopCat.sphere.{0} (n + 1), TopCat.sphere.{0} (n + 1))) :
    (p : ℤ) ∣ coneDegree s s f ↔ modPull p f (n + 1) = 0 := by
  obtain ⟨d, h₁, h₂⟩ := exists_sphere_degree_modP p n (TopCat.ofHom f)
  have hd : coneDegree s s f = d := by
    obtain ⟨v, hv⟩ := coneBoundary_surjective _ (n + 1) (s.symm 1)
    have h3 : pull f (n + 2) (s.symm 1) = d • s.symm 1 := by
      rw [← hv, pull_coneBoundary]
      exact (congrArg _ (h₁ v)).trans (map_zsmul _ d v)
    rw [coneDegree, h3, map_zsmul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  rw [hd]
  let e := singularCohomologyTopCatSphereEquiv (ZMod p) (Fp p) n
  constructor
  · intro h
    refine LinearMap.ext fun u => (h₂ u).trans ?_
    rw [← Int.cast_smul_eq_zsmul (ZMod p), (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr h, zero_smul]
    rfl
  · intro h
    have h4 := (h₂ (e.symm (1 : ZMod p))).symm.trans (LinearMap.congr_fun h _)
    have h5 := congrArg e h4
    rw [← Int.cast_smul_eq_zsmul (ZMod p), map_smul, LinearEquiv.apply_symm_apply] at h5
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp ?_
    exact (mul_one _).symm.trans (h5.trans (map_zero e))

/-- **Integral degrees and maps in cohomology with coefficients in `𝔽_p`.** For homotopy spheres
of positive dimension, the degree of a map is divisible by `p` exactly if the map induces zero on
the top cohomology with coefficients in `𝔽_p`. -/
theorem dvd_coneDegree_iff (hX : HasIndex X (n + 2)) (hY : HasIndex Y (n + 2))
    (a : ConeOrientation X (n + 2)) (b : ConeOrientation Y (n + 2)) (f : C(X, Y)) :
    (p : ℤ) ∣ coneDegree a b f ↔ modPull p f (n + 1) = 0 := by
  let φ : HomotopyEquiv (TopCat.sphere.{0} (n + 1)) X :=
    (hX.some.trans Homeomorph.ulift.symm.toHomotopyEquiv).symm
  let ψ : HomotopyEquiv Y (TopCat.sphere.{0} (n + 1)) :=
    hY.some.trans Homeomorph.ulift.symm.toHomotopyEquiv
  let s : ConeOrientation (TopCat.sphere.{0} (n + 1)) (n + 2) := a.push φ.symm
  have h1 := sphere_dvd_coneDegree_iff (p := p) n s ((ψ.toFun.comp f).comp φ.toFun)
  have h2 : coneDegree s s ((ψ.toFun.comp f).comp φ.toFun) =
      coneDegree b s ψ.toFun * coneDegree a b f * coneDegree s a φ.toFun := by
    rw [coneDegree_comp s a s, coneDegree_comp a b s]
  rw [h2, IsUnit.dvd_mul_right (isUnit_coneDegree s a φ),
    IsUnit.dvd_mul_left (isUnit_coneDegree b s ψ)] at h1
  rw [h1]
  have h3 (u) : modPull p ((ψ.toFun.comp f).comp φ.toFun) (n + 1) u =
      modPullEquiv p φ (n + 1) (modPull p f (n + 1) (modPullEquiv p ψ (n + 1) u)) := by
    rw [modPull_comp, modPull_comp]
    rfl
  constructor
  · intro h
    refine LinearMap.ext fun v => (modPullEquiv p φ (n + 1)).injective ?_
    have h4 := h3 ((modPullEquiv p ψ (n + 1)).symm v)
    rw [LinearEquiv.apply_symm_apply, h] at h4
    exact h4.symm.trans (map_zero _).symm
  · intro h
    refine LinearMap.ext fun u => ?_
    rw [h3, h, LinearMap.zero_apply, map_zero]
    rfl

/-- A map between homotopy `0`-spheres is homotopic to a constant map or to a homotopy
equivalence. -/
theorem homotopic_const_or_homotopyEquiv (hX : HasIndex X 1) (hY : HasIndex Y 1) (f : C(X, Y)) :
    (∃ y, f.Homotopic (.const X y)) ∨ ∃ e : HomotopyEquiv X Y, f.Homotopic e.toFun := by
  let φ : HomotopyEquiv X Bool := hX.some.trans hasIndex_bool.some.symm
  let ψ : HomotopyEquiv Y Bool := hY.some.trans hasIndex_bool.some.symm
  let g : C(Bool, Bool) := (ψ.toFun.comp f).comp φ.invFun
  have hf : f.Homotopic ((ψ.invFun.comp g).comp φ.toFun) := by
    have h1 := (ψ.left_inv.comp (ContinuousMap.Homotopic.refl f)).comp φ.left_inv
    exact h1.symm
  by_cases hg : Function.Injective g
  · right
    have hb : Function.Bijective g := Finite.injective_iff_bijective.mp hg
    let e : Bool ≃ₜ Bool :=
      { Equiv.ofBijective g hb with
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }
    exact ⟨(φ.trans e.toHomotopyEquiv).trans ψ.symm, hf⟩
  · left
    have hc : ∀ x, g x = g true := by
      have h1 : g false = g true := by
        by_contra h
        refine hg fun x y hxy => ?_
        cases x <;> cases y <;> first | rfl | exact (h hxy).elim | exact (h hxy.symm).elim
      rintro (_ | _)
      exacts [h1, rfl]
    refine ⟨ψ.invFun (g true), hf.trans ?_⟩
    have h2 : (ψ.invFun.comp g).comp φ.toFun = .const X (ψ.invFun (g true)) :=
      ContinuousMap.ext fun x => congrArg ψ.invFun (hc _)
    rw [h2]

variable [MulAction (Cg p) X] [MulAction (Cg p) Y]

/-- **Integral degrees and degrees modulo `p`.** For an equivariant map between homotopy
`n`-spheres with an action of the cyclic group of order `p`, the degree with coefficients in `𝔽_p`
is different from zero exactly if the integral degree is prime to `p`. -/
theorem degree_ne_zero_iff_not_dvd (hX : HasIndex X (n + 1)) (hY : HasIndex Y (n + 1))
    (a : ConeOrientation X (n + 1)) (b : ConeOrientation Y (n + 1)) (hS : IsSphere p X n)
    {x : Reduced p X n} (hx : x ≠ 0) {y : Reduced p Y n} (hy : y ≠ 0)
    (f : EquivariantMap (Cg p) X Y) :
    BorelEuler.degree p hS hx y f ≠ 0 ↔ ¬ (p : ℤ) ∣ coneDegree a b ⟨f, f.continuous_toFun⟩ := by
  have hS' := hY.isSphere p
  have hspec := degree_spec p hS hx y f
  have hz : BorelEuler.degree p hS hx y f = 0 ↔ reducedPull p f n y = 0 := by
    rw [hspec, smul_eq_zero, or_iff_left hx]
  rw [ne_eq, not_iff_not, hz]
  have hall : reducedPull p f n y = 0 ↔ ∀ u, reducedPull p f n (reduce p Y n u) = 0 := by
    refine ⟨fun h u => ?_, fun h => ?_⟩
    · obtain ⟨c, hc⟩ := (hS'.orientation hy).surjective (reduce p Y n u)
      rw [← hc]
      exact ((reducedPull p f n).map_smul c y).trans (by rw [h, smul_zero])
    · obtain ⟨u, rfl⟩ := (constants p Y n).mkQ_surjective y
      exact h u
  rw [hall]
  cases n with
  | succ n =>
    rw [dvd_coneDegree_iff hX hY, LinearMap.ext_iff]
    refine forall_congr' fun u => ?_
    rw [reducedPull_apply]
    exact (Submodule.Quotient.mk_eq_zero _).trans (Submodule.mem_bot _)
  | zero =>
    have hp : (reducedPull p f 0 ∘ₗ reduce p Y 0) =
        reduce p X 0 ∘ₗ modPull p ⟨f, f.continuous_toFun⟩ 0 := rfl
    have hr (u) : reducedPull p f 0 (reduce p Y 0 u) = 0 ↔
        modPull p ⟨f, f.continuous_toFun⟩ 0 u ∈ constants p X 0 :=
      Submodule.Quotient.mk_eq_zero _
    simp only [hr]
    rcases homotopic_const_or_homotopyEquiv hX hY ⟨f, f.continuous_toFun⟩ with ⟨y₀, h⟩ | ⟨e, h⟩
    · rw [coneDegree_homotopic a b h, coneDegree_const, modPull_homotopic p h]
      refine iff_of_true (fun u => ?_) (dvd_zero _)
      have h1 : modPull p (.const X y₀) 0 u = _ :=
        singularCohomologyMap_const_eq_singularCohomologyZeroEval_smul (X := TopCat.of Y)
          (Y := TopCat.of X) y₀ u
      rw [h1, constants]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [coneDegree_homotopic a b h, modPull_homotopic p h]
      refine iff_of_false (fun h1 => ?_) fun h1 => ?_
      · obtain ⟨u, rfl⟩ := (constants p Y 0).mkQ_surjective y
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h1 u)
        have h2 : modPull p e.toFun 0 (unitClass p Y) = unitClass p X :=
          singularCohomologyMap_singularCohomologyZeroOne _
        have h3 : u = c • unitClass p Y := by
          apply (modPullEquiv p e 0).injective
          rw [map_smul]
          exact hc.symm.trans (congrArg (c • ·) h2.symm)
        refine hy ((Submodule.Quotient.mk_eq_zero _).mpr ?_)
        rw [h3]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · exact (Nat.prime_iff_prime_int.mp Fact.out).not_isUnit
          (isUnit_of_dvd_unit h1 (isUnit_coneDegree a b e))

end HomotopySphere

end TopComb
