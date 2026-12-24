module

public import TopComb.TransformationGroups.FixedPointRepresentationsSkeleton
public import TopComb.TransformationGroups.EquivariantJoinMapsFixedDimension
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.RepresentationTheory.Maschke
public import TauCeti.RepresentationTheory.Semisimple
public import TauCeti.AlgebraicTopology.FundamentalGroup.Product
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.Topology.Homotopy.HomotopyGroup.Product

@[expose] public section

/-!
# Representations at the fixed points of actions on products of spheres

* `TopComb.isStablyTrivial_tangentBundleOf`: the tangent bundle of a manifold `M` with a smooth map
  `f : M → W` into a vector space and a continuous family of linear maps `ν_x : ℝᵐ → W`, such that
  `(v, s) ↦ df_x(v) + ν_x(s)` is an isomorphism for all `x`, is stably trivial;
* `TopComb.isStablyTrivial_tangentBundleOf_sphere_prod`: the tangent bundle of a product of two
  spheres is stably trivial;
* `TopComb.two_mul_prime_pow_dvd_finrank_sub_of_dvd`: if `Θ_x - Θ_y` is divisible by `p^q`, `p` an
  odd prime number, then the difference of the dimensions of the fixed point set at `x` and at `y`
  is divisible by `2 p^q`;
* `TopComb.nonempty_tangentRep_iso_of_card_eq_three`: for a group of order 3 the representations at
  two fixed points are equivalent if the dimensions of the fixed point set at these points agree;
* `TopComb.nonempty_tangentRep_iso_sphere_prod`: the representations at the fixed points of a smooth
  action of the group of order 3 on `S⁸ × S⁸` are equivalent.

Reference: G. E. Bredon, *Introduction to Compact Transformation Groups*, Section VI.11 and Exercise
VI.9 (p. 367).
-/

noncomputable section

open Bundle Set Topology CategoryTheory Function MulAction Module
open Algebra (GrothendieckAddGroup)
open Metric (sphere)
open scoped Manifold ContDiff

namespace TopComb

open LinearBundle KTheory EquivariantVectorBundle

/-! ### Stably trivial tangent bundles -/

/-- A stably trivial vector bundle is stably divisible by every natural number `p ≠ 0`. -/
theorem TopVectorBundle.IsStablyTrivial.isStablyDivisible {𝕜 : Type} [RCLike 𝕜] {X : Type}
    [TopologicalSpace X] {D : TopVectorBundle.{0, 0, 0} 𝕜 X} (h : D.IsStablyTrivial) {p : ℕ}
    (hp : p ≠ 0) : D.IsStablyDivisible p := by
  obtain ⟨m, n, i⟩ := h
  have h1 := cls_eq_cls_iff.2 i
  rw [cls_whitneySum, cls_product, cls_product, finrank_fin_fun, finrank_fin_fun] at h1
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hp
  refine ⟨m + q * n, product 𝕜 X (Fin n → 𝕜), ?_⟩
  rw [cls_whitneySum, cls_product, cls_product, finrank_fin_fun, finrank_fin_fun, add_smul,
    ← add_assoc, h1, smul_smul, ← add_smul]
  congr 1
  ring

section Frame

variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Manifolds with a trivial normal bundle**: let `f : M → W` be a smooth map into a vector space,
and let `ν_x : ℝᵐ → W` be linear maps which depend continuously on `x ∈ M`. If the linear map
`(v, s) ↦ df_x(v) + ν_x(s)` is an isomorphism `T_x M ⊕ ℝᵐ → W` for all `x`, then the tangent bundle
of `M` is stably trivial. -/
theorem isStablyTrivial_tangentBundleOf {f : M → W} (hf : ContMDiff IM 𝓘(ℝ, W) ∞ f) {m : ℕ}
    (ν : M → (Fin m → ℝ) →ₗ[ℝ] W) (hν : Continuous fun q : M × (Fin m → ℝ) => ν q.1 q.2)
    (h : ∀ x, Bijective fun w : TangentSpace IM x × (Fin m → ℝ) =>
      (show W from mfderiv IM 𝓘(ℝ, W) f x w.1) + ν x w.2) :
    (tangentBundleOf IM M).IsStablyTrivial := by
  have : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
  let D := tangentBundleOf IM M
  let P := TopVectorBundle.product ℝ M (Fin m → ℝ)
  let φ := TopVectorBundle.productHomeomorph ℝ M (Fin m → ℝ)
  let ψ := TopVectorBundle.productHomeomorph ℝ M W
  let Φ : D.Total ≃ₜ TangentBundle IM M :=
    TopVectorBundle.ofVectorBundleHomeomorph ℝ EM (TangentSpace IM : M → Type)
  let L : ∀ x, D.Fiber x × (Fin m → ℝ) →ₗ[ℝ] W := fun x =>
    (show TangentSpace IM x →ₗ[ℝ] W from (mfderiv IM 𝓘(ℝ, W) f x).toLinearMap).coprod (ν x)
  have hdf : Continuous fun e : TangentBundle IM M =>
      (show W from mfderiv IM 𝓘(ℝ, W) f e.proj e.2) :=
    continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, W)).continuous.comp
      (hf.continuous_tangentMap (by simp)))
  let T : D.whitneySum P ⟶ TopVectorBundle.product ℝ M W :=
    { app := L
      continuous_total := by
        have h1 : Continuous fun e : (D.whitneySum P).Total =>
            (show W from mfderiv IM 𝓘(ℝ, W) f e.proj e.2.1) + ν e.proj e.2.2 :=
          (hdf.comp (Φ.continuous.comp (D.continuous_whitneyFst P))).add
            (hν.comp (φ.continuous.comp (D.continuous_whitneySnd P)))
        exact ψ.symm.continuous.comp ((D.whitneySum P).continuous_proj.prodMk h1) }
  refine ⟨m, finrank ℝ W, ⟨TopVectorBundle.isoOfBijective T h ≪≫
    TopVectorBundle.productIso (.ofFinrankEq (by simp))⟩⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- The tangent space of the sphere at `x` and the vector `x` span the vector space `E`. -/
theorem bijective_mfderiv_sphere_add (x : sphere (0 : E) 1) :
    Bijective fun w : TangentSpace (𝓡 n) x × ℝ =>
      (show E from mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) x w.1) + w.2 • (x : E) := by
  have hx : inner ℝ (x : E) (x : E) = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 x.2, one_pow]
  have ho : ∀ v : TangentSpace (𝓡 n) x,
      inner ℝ (x : E) (TauCeti.sphereTangentEquiv x v : E) = 0 := fun v =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 (TauCeti.sphereTangentEquiv x v).2
  have h : ∀ w : TangentSpace (𝓡 n) x × ℝ,
      (show E from mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) x w.1) + w.2 • (x : E) =
        (TauCeti.sphereTangentEquiv x w.1 : E) + w.2 • (x : E) := fun w =>
    congrArg (· + w.2 • (x : E)) (TauCeti.coe_sphereTangentEquiv_apply x w.1).symm
  constructor
  · rintro ⟨v, s⟩ ⟨v', s'⟩ hv
    have h1 := (h (v, s)).symm.trans (hv.trans (h (v', s')))
    have h2 := congrArg (inner ℝ (x : E)) h1
    simp only [inner_add_right, ho, inner_smul_right, hx, zero_add, mul_one] at h2
    subst h2
    have h3 := add_right_cancel h1
    exact Prod.ext ((TauCeti.sphereTangentEquiv x).injective (Subtype.ext h3)) rfl
  · intro u
    let s := inner ℝ (x : E) u
    have hu : u - s • (x : E) ∈ (ℝ ∙ (x : E))ᗮ :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by
        rw [inner_sub_right, inner_smul_right, hx, mul_one, sub_self])
    refine ⟨((TauCeti.sphereTangentEquiv x).symm ⟨_, hu⟩, s), (h _).trans ?_⟩
    change (TauCeti.sphereTangentEquiv x ((TauCeti.sphereTangentEquiv x).symm ⟨_, hu⟩) : E) + _ = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact sub_add_cancel u _

variable {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {n' : ℕ}
  [Fact (finrank ℝ E' = n' + 1)]

/-- **The tangent bundle of a product of two spheres is stably trivial.** -/
theorem isStablyTrivial_tangentBundleOf_sphere_prod :
    (tangentBundleOf ((𝓡 n).prod (𝓡 n'))
      (sphere (0 : E) 1 × sphere (0 : E') 1)).IsStablyTrivial := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have : FiniteDimensional ℝ E' := .of_fact_finrank_eq_succ n'
  let f : sphere (0 : E) 1 × sphere (0 : E') 1 → E × E' := Prod.map (↑) (↑)
  have hs : ContMDiff (𝓡 n) 𝓘(ℝ, E) ∞ ((↑) : sphere (0 : E) 1 → E) := contMDiff_coe_sphere
  have hs' : ContMDiff (𝓡 n') 𝓘(ℝ, E') ∞ ((↑) : sphere (0 : E') 1 → E') := contMDiff_coe_sphere
  let ν : sphere (0 : E) 1 × sphere (0 : E') 1 → (Fin 2 → ℝ) →ₗ[ℝ] E × E' := fun x =>
    ((LinearMap.proj 0).smulRight (x.1 : E)).prod ((LinearMap.proj 1).smulRight (x.2 : E'))
  refine isStablyTrivial_tangentBundleOf _ (f := f) (m := 2)
    ((hs.comp contMDiff_fst).prodMk_space (hs'.comp contMDiff_snd)) ν ?_ fun x => ?_
  · change Continuous fun q : (sphere (0 : E) 1 × sphere (0 : E') 1) × (Fin 2 → ℝ) =>
      (q.2 0 • (q.1.1 : E), q.2 1 • (q.1.2 : E'))
    fun_prop
  · have hd : ∀ v : TangentSpace ((𝓡 n).prod (𝓡 n')) x,
        (show E × E' from mfderiv ((𝓡 n).prod (𝓡 n')) 𝓘(ℝ, E × E') f x v) =
          (mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) x.1 v.1,
            mfderiv (𝓡 n') 𝓘(ℝ, E') ((↑) : sphere (0 : E') 1 → E') x.2 v.2) := fun v => by
      have hf : MDifferentiableAt ((𝓡 n).prod (𝓡 n')) 𝓘(ℝ, E × E') f x :=
        (((hs.comp contMDiff_fst).prodMk_space (hs'.comp contMDiff_snd)).mdifferentiable
          (by simp)) x
      have h1 := (hs.mdifferentiable (by simp) x.1).hasMFDerivAt.comp x
        (hasMFDerivAt_fst (I := 𝓡 n) (I' := 𝓡 n') x)
      have h2 := (hs'.mdifferentiable (by simp) x.2).hasMFDerivAt.comp x
        (hasMFDerivAt_snd (I := 𝓡 n) (I' := 𝓡 n') x)
      have h3 : HasMFDerivAt ((𝓡 n).prod (𝓡 n')) 𝓘(ℝ, E)
          (((↑) : sphere (0 : E) 1 → E) ∘ Prod.fst) x _ :=
        (ContinuousLinearMap.fst ℝ E E').hasMFDerivAt.comp x hf.hasMFDerivAt
      have h4 : HasMFDerivAt ((𝓡 n).prod (𝓡 n')) 𝓘(ℝ, E')
          (((↑) : sphere (0 : E') 1 → E') ∘ Prod.snd) x _ :=
        (ContinuousLinearMap.snd ℝ E E').hasMFDerivAt.comp x hf.hasMFDerivAt
      exact Prod.ext (DFunLike.congr_fun (hasMFDerivAt_unique h3 h1) v)
        (DFunLike.congr_fun (hasMFDerivAt_unique h4 h2) v)
    have hb := bijective_mfderiv_sphere_add (n := n) x.1
    have hb' := bijective_mfderiv_sphere_add (n := n') x.2
    constructor
    · intro w w' hw
      have hw : (show E × E' from mfderiv ((𝓡 n).prod (𝓡 n')) 𝓘(ℝ, E × E') f x w.1) + ν x w.2 =
        (show E × E' from mfderiv ((𝓡 n).prod (𝓡 n')) 𝓘(ℝ, E × E') f x w'.1) + ν x w'.2 := hw
      rw [hd, hd] at hw
      have h1 := hb.1 (a₁ := (w.1.1, w.2 0)) (a₂ := (w'.1.1, w'.2 0)) (congrArg Prod.fst hw)
      have h2 := hb'.1 (a₁ := (w.1.2, w.2 1)) (a₂ := (w'.1.2, w'.2 1)) (congrArg Prod.snd hw)
      have h3 : w.1 = w'.1 := Prod.ext (congrArg (fun a : TangentSpace (𝓡 n) x.1 × ℝ => a.1) h1)
        (congrArg (fun a : TangentSpace (𝓡 n') x.2 × ℝ => a.1) h2)
      refine Prod.ext h3 (funext fun i => ?_)
      fin_cases i
      exacts [congrArg (fun a : TangentSpace (𝓡 n) x.1 × ℝ => a.2) h1,
        congrArg (fun a : TangentSpace (𝓡 n') x.2 × ℝ => a.2) h2]
    · rintro ⟨u, u'⟩
      obtain ⟨a, ha⟩ := hb.2 u
      obtain ⟨b, hb⟩ := hb'.2 u'
      refine ⟨((a.1, b.1), ![a.2, b.2]), ?_⟩
      exact (congrArg (· + ν x ![a.2, b.2]) (hd (a.1, b.1))).trans (Prod.ext ha hb)

end Frame

/-! ### Characters of cyclic groups -/

/-- The value of the element `a(t⁻¹)` at `z` is the value of `a(t)` at `z⁻¹`. -/
theorem KTheory.CyclicRepRing.charEval_conj_eq {p : ℕ} (hp : p ≠ 0) {z w : ℂ} (hz : z ^ p = 1)
    (hw : w ^ p = 1) (hzw : z * w = 1) (a : CyclicRepRing p) :
    charEval z hz (conj a) = charEval w hw a := by
  have h : (charEval z hz).comp conj = charEval w hw := ringHom_ext (by
    rw [RingHom.comp_apply, conj_gen, map_pow, charEval, charEval, liftPow_gen, liftPow_gen]
    refine mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hzw) ?_
    rw [hzw, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hp), hz])
  exact DFunLike.congr_fun h a

/-- A finite cyclic group with the discrete topology has an injective character. -/
theorem exists_injective_character (G : Type*) [Group G] [Finite G] [IsCyclic G]
    [TopologicalSpace G] [DiscreteTopology G] : ∃ χ : G →ₜ* Circle, Injective χ := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  let e : G ≃* Multiplicative (ZMod (Nat.card G)) := (zmodCyclicMulEquiv ‹_›).symm
  exact ⟨⟨(ZMod.toCircle (N := Nat.card G)).toMonoidHom.comp e.toMonoidHom,
    continuous_of_discreteTopology⟩, ZMod.injective_toCircle.comp e.injective⟩

/-! ### The representations at two fixed points -/

section Tangent

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G]
  {χ : G →ₜ* Circle}
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul J IM ∞ G M] {x y : M}
  (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y)

/-- The character of `Θ_x - Θ_y` has the same value at `g` and at `g⁻¹`. -/
theorem traceHom_inv_tangentDifference [Finite G] (hχ : Injective χ) (g : G) :
    traceHom g⁻¹ (tangentDifference J IM hx hy) = traceHom g (tangentDifference J IM hx hy) := by
  have hz : ∀ g : G, (χ g : ℂ) ^ Nat.card G = 1 := fun g => by
    rw [← Circle.coe_pow, ← map_pow, pow_card_eq_one', map_one, Circle.coe_one]
  have h := fun g => traceHom_cyclicRepEquiv χ hχ g (hz g)
    ((cyclicRepEquiv χ hχ).symm (tangentDifference J IM hx hy))
  simp only [AddEquiv.apply_symm_apply] at h
  rw [h, h, ← CyclicRepRing.charEval_conj_eq Nat.card_pos.ne' (hz g) (hz g⁻¹) (by
    rw [← Circle.coe_mul, ← map_mul, mul_inv_cancel, map_one, Circle.coe_one]),
    conj_tangentDifference J IM hx hy hχ]

/-- Two representations `Θ_x` and `Θ_y` of a finite group are equivalent if the character of
`Θ_x - Θ_y` is zero. -/
theorem nonempty_tangentRep_iso_of_traceHom [Finite G]
    (h : ∀ g : G, traceHom g (tangentDifference J IM hx hy) = 0) :
    Nonempty (tangentRep J IM hx ≅ tangentRep J IM hy) := by
  have hc : (tangentRep J IM hx).pointFiberRep.character =
      (tangentRep J IM hy).pointFiberRep.character := funext fun g => by
    have h1 := h g
    rw [tangentDifference, map_sub, traceHom_complexRep, traceHom_complexRep, sub_eq_zero] at h1
    exact Complex.ofReal_injective h1
  have : NeZero (Nat.card G : ℝ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  obtain ⟨e⟩ := Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation _ _ hc
  have hL : IsContinuousFamily fun _ : PUnit.{1} => e.toLinearEquiv :=
    e.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional.comp continuous_snd
  exact ⟨(tangentRep J IM hx).pointIso.symm ≪≫ trivialIsoOfFamily (G := G) _ hL
    (fun g _ v => LinearMap.congr_fun (e.isIntertwining' g) v) ≪≫ (tangentRep J IM hy).pointIso⟩

/-- **Groups of order 3**: let the group `G` of order 3 act smoothly on `M`. If the dimensions of
the fixed point set at the fixed points `x` and `y` agree, then the representations of `G` on the
tangent spaces at `x` and at `y` are equivalent. -/
theorem nonempty_tangentRep_iso_of_card_eq_three [Finite G] (h3 : Nat.card G = 3)
    (hχ : Injective χ) (h : finrank ℝ (TauCeti.fixedTangentSubspace IM G x) =
      finrank ℝ (TauCeti.fixedTangentSubspace IM G y)) :
    Nonempty (tangentRep J IM hx ≅ tangentRep J IM hy) := by
  classical
  have := Fintype.ofFinite G
  refine nonempty_tangentRep_iso_of_traceHom J IM hx hy fun g => ?_
  have h1 := traceHom_one_tangentDifference J IM hx hy
  rcases eq_or_ne g 1 with rfl | hg
  · exact h1
  have hg3 : g ^ 3 = 1 := h3 ▸ pow_card_eq_one'
  have hg2 : g ≠ g⁻¹ := fun h2 => hg (by
    have h4 : g * g = 1 := (congrArg (g * ·) h2).trans (mul_inv_cancel g)
    rwa [pow_succ, sq, h4, one_mul] at hg3)
  have hu : ({1, g, g⁻¹} : Finset G) = Finset.univ :=
    Finset.eq_univ_of_card _ (by
      rw [← Nat.card_eq_fintype_card, h3]
      exact Finset.card_eq_three.2 ⟨1, g, g⁻¹, hg.symm, (inv_ne_one.2 hg).symm, hg2, rfl⟩)
  have hs := sum_traceHom_tangentDifference J IM hx hy
  rw [← hu, h, sub_self, Int.cast_zero, mul_zero, Finset.sum_insert (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hg.symm, (inv_ne_one.2 hg).symm⟩), Finset.sum_pair hg2, h1,
    traceHom_inv_tangentDifference J IM hx hy hχ, zero_add, ← two_mul] at hs
  exact (mul_eq_zero.1 hs).resolve_left two_ne_zero

/-- **Divisibility of the difference of the dimensions of the fixed point set**: let `p` be an odd
prime number and `Θ_x - Θ_y` be divisible by `p^q` in `R(G) = ℤ[t]/(1 - tᵖ)`. Then the difference of
the dimensions of the fixed point set at `x` and at `y` is divisible by `2 p^q` (cf. G. E. Bredon,
*Introduction to Compact Transformation Groups*, Remarks after Corollary VI.10.4 (p. 358)). -/
theorem two_mul_prime_pow_dvd_finrank_sub_of_dvd [Finite G] (hp : (Nat.card G).Prime)
    (hp2 : Nat.card G ≠ 2) (hχ : Injective χ) (q : ℕ)
    (h : (Nat.card G : CyclicRepRing (Nat.card G)) ^ q ∣
      (cyclicRepEquiv χ hχ).symm (tangentDifference J IM hx hy)) :
    2 * (Nat.card G : ℤ) ^ q ∣
      (finrank ℝ (TauCeti.fixedTangentSubspace IM G x) : ℤ) -
        finrank ℝ (TauCeti.fixedTangentSubspace IM G y) := by
  have := Fintype.ofFinite G
  have hodd := hp.odd_of_ne_two hp2
  have : IsCyclic G := have : Fact (Nat.card G).Prime := ⟨hp⟩
    isCyclic_of_prime_card (p := Nat.card G) rfl
  refine IsCoprime.mul_dvd ?_ ?_ ?_
  · exact (Nat.isCoprime_iff_coprime.2 (Nat.coprime_two_left.2 hodd)).pow_right
  · have h : ∀ {z : M} (hz : ∀ g : G, g • z = z), Even ((finrank ℝ EM : ℤ) -
        finrank ℝ (TauCeti.fixedTangentSubspace IM G z)) := fun hz => by
      rw [← finrank_invariants_tangentRep J IM hz]
      exact even_finrank_sub_finrank_invariants (tangentRep J IM hz).pointFiberRep hodd
    have h1 := (h hy).sub (h hx)
    rw [sub_sub_sub_cancel_left] at h1
    exact h1.two_dvd
  · obtain ⟨b, hb⟩ := h
    obtain ⟨m, hm⟩ := exists_sum_traceHom_eq (cyclicRepEquiv χ hχ b)
    have h1 : tangentDifference J IM hx hy = (Nat.card G ^ q) • cyclicRepEquiv χ hχ b := by
      rw [← map_nsmul, nsmul_eq_mul, Nat.cast_pow, ← hb, AddEquiv.apply_symm_apply]
    have h2 := sum_traceHom_tangentDifference J IM hx hy
    rw [h1] at h2
    simp only [map_nsmul] at h2
    rw [← Finset.smul_sum, hm, nsmul_eq_mul, mul_left_comm] at h2
    have h3 := mul_left_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne') h2
    exact ⟨m, by exact_mod_cast h3.symm⟩

variable [Finite G] [SimplyConnectedSpace M] [ContinuousConstSMul G M]

omit [TopologicalSpace G] [Finite G] [FiniteDimensional ℝ EM] [IsManifold IM ∞ M]
  [LieGroup J ∞ G] [ChartedSpace HG G] [ContMDiffSMul J IM ∞ G M] [SimplyConnectedSpace M] in
/-- `Hⁱ(G; π_i(M)) = 0` if `π_i(M) = 0`, `i ≥ 2`. -/
theorem subsingleton_groupCohomology_homotopyRep {i : ℕ}
    [h : Subsingleton (HomotopyGroup (Fin (i + 2)) M x)] :
    Subsingleton (groupCohomology (homotopyRep hx i) (i + 2)) := by
  have h : Limits.IsZero (homotopyRep hx i) :=
    (Rep.isZero_iff _).2 (Additive.toMul.injective.subsingleton (β := HomotopyGroup _ M x))
  exact ModuleCat.subsingleton_of_isZero ((groupCohomology.functor ℤ G (i + 2)).map_isZero h)

/-- **Actions of the group of order 3 with equivalent representations at the fixed points**: let the
group `G` of order 3 act smoothly on the simply connected manifold `M` with fixed points `x` and
`y`, let `H^i(G; π_i(M)) = 0` for `1 ≤ i ≤ 2n - 1`, and let the pull-back of the tangent bundle
along every map `S S(n) → M` be stably divisible by 3. If the dimension of `M` is less than
`2 · 3^[n/2]`, then the representations of `G` on the tangent spaces at `x` and at `y` are
equivalent. -/
theorem nonempty_tangentRep_iso_of_isStablyDivisible (h3 : Nat.card G = 3) (hχ : Injective χ)
    {n : ℕ} (hn : n ≠ 0)
    (hM : ∀ i, i + 2 ≤ 2 * n - 1 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2)))
    (hT : ∀ ψ : C(Suspension (CSphere n), M),
      ((tangentBundleOf IM M).pullback ψ).IsStablyDivisible (Nat.card G))
    (hd : finrank ℝ EM < 2 * 3 ^ (n / 2)) :
    Nonempty (tangentRep J IM hx ≅ tangentRep J IM hy) := by
  have hp : (Nat.card G).Prime := h3 ▸ Nat.prime_three
  have hp2 : Nat.card G ≠ 2 := by omega
  have : Fact (Nat.card G).Prime := ⟨hp⟩
  have h1 := prime_pow_dvd_of_one_sub_pow_dvd (CyclicRepRing.gen_pow _)
    (one_sub_pow_dvd_of_pullback_isStablyDivisible IM J hx hy (hp.odd_of_ne_two hp2) hχ hn hM hT)
  have h2 := two_mul_prime_pow_dvd_finrank_sub_of_dvd J IM hx hy hp hp2 hχ (n / 2)
    ((pow_dvd_pow _ (by rw [h3]; omega)).trans h1)
  have h4 : ∀ z : M, finrank ℝ (TauCeti.fixedTangentSubspace IM G z) ≤ finrank ℝ EM := fun z =>
    have : FiniteDimensional ℝ (TangentSpace IM z) := inferInstanceAs (FiniteDimensional ℝ EM)
    Submodule.finrank_le _
  have h5 := h4 x
  have h6 := h4 y
  have h7 := Int.eq_zero_of_abs_lt_dvd h2 (by
    rw [h3, abs_lt]
    constructor <;> push_cast <;> zify at hd h5 h6 <;> linarith)
  exact nonempty_tangentRep_iso_of_card_eq_three J IM hx hy h3 hχ (by omega)

end Tangent

/-! ### Products of two spheres -/

section Spheres

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [ChartedSpace HG G]
  [LieGroup J ∞ G]
  {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [Fact (finrank ℝ E = 8 + 1)] [Fact (finrank ℝ E' = 8 + 1)]
  [MulAction G (sphere (0 : E) 1 × sphere (0 : E') 1)]
  [ContMDiffSMul J ((𝓡 8).prod (𝓡 8)) ∞ G (sphere (0 : E) 1 × sphere (0 : E') 1)]
  {x y : sphere (0 : E) 1 × sphere (0 : E') 1}

/-- **Actions of the group of order 3 on `S⁸ × S⁸`**: the representations of the group `G` of order
3 at any two fixed points of a smooth action on `S⁸ × S⁸` are equivalent (G. E. Bredon,
*Introduction to Compact Transformation Groups*, Exercise VI.9 (p. 367)). -/
theorem nonempty_tangentRep_iso_sphere_prod (h3 : Nat.card G = 3)
    (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) :
    Nonempty (tangentRep J ((𝓡 8).prod (𝓡 8)) hx ≅ tangentRep J ((𝓡 8).prod (𝓡 8)) hy) := by
  have hf : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : IsCyclic G := have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    isCyclic_of_prime_card h3
  obtain ⟨χ, hχ⟩ := exists_injective_character G
  have hE : finrank ℝ E = 8 + 1 := Fact.out
  have hE' : finrank ℝ E' = 8 + 1 := Fact.out
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ 8
  have : FiniteDimensional ℝ E' := .of_fact_finrank_eq_succ 8
  have : SimplyConnectedSpace (sphere (0 : E) 1) :=
    TauCeti.simplyConnectedSpace_sphere (by
    rw [← finrank_eq_rank, hE]; exact_mod_cast (by norm_num : 2 < 8 + 1)) 0 zero_le_one
  have : SimplyConnectedSpace (sphere (0 : E') 1) :=
    TauCeti.simplyConnectedSpace_sphere (by
    rw [← finrank_eq_rank, hE']; exact_mod_cast (by norm_num : 2 < 8 + 1)) 0 zero_le_one
  have : ContinuousSMul G (sphere (0 : E) 1 × sphere (0 : E') 1) :=
    ContMDiffSMul.continuousSMul («I» := J) (I' := (𝓡 8).prod (𝓡 8)) ∞
  refine nonempty_tangentRep_iso_of_isStablyDivisible J _ hx hy h3 hχ (n := 4) (by norm_num)
    (fun i hi => ?_) (fun ψ => ?_) ?_
  · have h1 : Subsingleton (HomotopyGroup (Fin (i + 2)) (sphere (0 : E) 1) x.1) :=
      TauCeti.subsingleton_homotopyGroup_sphere_of_lt hE (by rw [Nat.card_fin]; omega) _
    have h2 : Subsingleton (HomotopyGroup (Fin (i + 2)) (sphere (0 : E') 1) x.2) :=
      TauCeti.subsingleton_homotopyGroup_sphere_of_lt hE' (by rw [Nat.card_fin]; omega) _
    have : Subsingleton (HomotopyGroup (Fin (i + 2)) (sphere (0 : E) 1 × sphere (0 : E') 1) x) :=
      (HomotopyGroup.prodEquiv x.1 x.2).subsingleton
    exact subsingleton_groupCohomology_homotopyRep hx
  · rw [h3]
    exact (isStablyTrivial_tangentBundleOf_sphere_prod.isStablyDivisible three_ne_zero).pullback ψ
  · rw [finrank_prod, finrank_euclideanSpace_fin]
    norm_num

end Spheres

end TopComb
