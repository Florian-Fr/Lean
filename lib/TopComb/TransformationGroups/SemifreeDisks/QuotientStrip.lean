module

public import TopComb.TransformationGroups.SemifreeDisks.InvariantField
public import DifferentialGeometry.Topology.Cobordism.HCobordism
public import TauCeti.Geometry.Manifold.GroupAction.Quotient
public import TauCeti.Geometry.Manifold.Submersion.Split
public import TauCeti.Topology.Algebra.ProperAction.Basic
public import TopComb.TransformationGroups.OrbitSpace
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The h-cobordism theorem for free circle actions

Let the circle act freely and smoothly on a boundaryless manifold `P` of dimension at least `7`, and
let `f : P → ℝ` be a smooth invariant function. The orbit space `P/S¹` is a smooth manifold, to
which `f` descends.

* `tameStrip_of_submersion`: a complete field on the source of a surjective submersion that is
  related to a field of the target makes a strip of the target tame.
* `exists_invariant_modification`: if the strip `f⁻¹[a, b]/S¹` is tame and satisfies the assumptions
  of the h-cobordism theorem, there is a smooth invariant function without critical points in the
  strip which agrees with `f` off a compact subset of the open strip.
-/

@[expose] public section

noncomputable section

open Set Filter Function Bundle Manifold MulAction
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.Strip
open DifferentialGeometry.Topology

namespace TopComb.SemifreeDisks

/-- **Tame strips from submersions.** Let `p : P → Q` be a surjective submersion and `Y` a complete
smooth field on `P` whose values are determined by the points of `Q`. If `f ∘ p` changes along `Y`
at a rate in `[-1, 0]` off the compact set `K`, and at the rate `-1` at the points of the strip off
`K`, then the strip of `f` over `[a, b]` is tame. -/
theorem tameStrip_of_submersion {EP HP P EQ HQ Q : Type*}
    [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP] [TopologicalSpace HP]
    {J : ModelWithCorners ℝ EP HP} [J.Boundaryless] [TopologicalSpace P] [ChartedSpace HP P]
    [IsManifold J ∞ P] [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [FiniteDimensional ℝ EQ]
    [TopologicalSpace HQ] {I : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q]
    [ChartedSpace HQ Q] [IsManifold I ∞ Q] [T2Space Q]
    {p : P → Q} (hp : ContMDiff J I ∞ p) (hps : ∀ x, Surjective (mfderiv J I p x))
    (hsurj : Surjective p) {f : Q → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a b : ℝ}
    {Y : (x : P) → TangentSpace J x}
    (hY : ContMDiff J J.tangent ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle J P)))
    (hYc : ∀ x : P, ∃ γ : ℝ → P, γ 0 = x ∧ IsMIntegralCurve γ Y)
    (hYp : ∀ x y, p x = p y →
      (⟨p x, mfderiv J I p x (Y x)⟩ : TangentBundle I Q) = ⟨p y, mfderiv J I p y (Y y)⟩)
    {K : Set P} (hK : IsCompact K)
    (hr : ∀ x ∉ K, mvfderiv J (f ∘ p) x (Y x) ∈ Icc (-1 : ℝ) 0 ∧
      (f (p x) ∈ Icc a b → mvfderiv J (f ∘ p) x (Y x) = -1)) :
    TameStrip I f a b := by
  have hsub : IsSubmersion J I ∞ p :=
    (hp.isSubmersionOfComplement_of_surjective_mfderiv (by simp) hps).isSubmersion
  -- The field on `Q`.
  let s : Q → P := surjInv hsurj
  have hs (y : Q) : p (s y) = y := surjInv_eq hsurj y
  let V₀ : Q → TangentBundle I Q := fun y ↦ ⟨p (s y), mfderiv J I p (s y) (Y (s y))⟩
  let V : (y : Q) → TangentSpace I y := fun y ↦ (mfderiv J I p (s y) (Y (s y)) : EQ)
  have hVV₀ (y : Q) : (⟨y, V y⟩ : TangentBundle I Q) = V₀ y := by
    have key : ∀ {z : Q} (_ : z = y) (v : EQ),
        (⟨y, v⟩ : TangentBundle I Q) = ⟨z, v⟩ := by
      rintro z rfl v
      rfl
    exact key (hs y) _
  have hV₀ (x : P) : V₀ (p x) = ⟨p x, mfderiv J I p x (Y x)⟩ := hYp _ _ (hs (p x))
  have hVx (x : P) : V (p x) = mfderiv J I p x (Y x) := by
    have h := (hVV₀ (p x)).trans (hV₀ x)
    exact eq_of_heq (TotalSpace.mk.inj h).2
  have hV : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, V y⟩ : TangentBundle I Q)) := by
    refine (hsub.contMDiff_comp_iff hsurj le_rfl).1 ?_
    have h := (hp.contMDiff_tangentMap (m := ∞) (by simp)).comp hY
    refine h.congr fun x ↦ ?_
    exact (hVV₀ (p x)).trans (hV₀ x)
  have hrate (x : P) : (NormedSpace.fromTangentSpace (f (p x)))
      ((mfderiv I 𝓘(ℝ, ℝ) f (p x)) (V (p x))) = mvfderiv J (f ∘ p) x (Y x) := by
    rw [hVx]
    exact congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) (f (p x)))
      (mfderiv_comp_apply x (hf.mdifferentiable (by simp) (p x))
        (hp.mdifferentiable (by simp) x) (Y x)).symm
  refine ⟨V, p '' K, hV, fun y ↦ ?_, hK.image hp.continuous, (hK.image hp.continuous).isClosed,
    fun y hy ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨γ, h0, hγ⟩ := hYc x
    refine ⟨p ∘ γ, congrArg p h0, fun t ↦ ?_⟩
    have h2 := (hp.mdifferentiable (by simp) (γ t)).hasMFDerivAt.comp t (hγ t)
    refine h2.congr_mfderiv ?_
    ext
    change mfderiv J I p (γ t) ((1 : ℝ) • Y (γ t)) = (1 : ℝ) • V (p (γ t))
    rw [one_smul, one_smul, hVx]
  · obtain ⟨x, rfl⟩ := hsurj y
    have hx : x ∉ K := fun h ↦ hy ⟨x, h, rfl⟩
    obtain ⟨h1, h2⟩ := hr x hx
    rw [hrate]
    exact ⟨h1, h2⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold J ∞ P] [T2Space P]
  [SigmaCompactSpace P] [MulAction Circle P] [ContMDiffSMul (𝓡 1) J ∞ Circle P]

/-- The function on the orbit space induced by an invariant function. -/
def orbitFun (f : P → ℝ) (hfG : ∀ (g : Circle) x, f (g • x) = f x) :
    orbitRel.Quotient Circle P → ℝ :=
  Quotient.lift f fun x y h ↦ by
    obtain ⟨g, rfl⟩ := h
    exact hfG g y

/-- **The h-cobordism theorem for free circle actions.** Let the circle act freely on the manifold
`P` of dimension at least `7`, let `f` be a smooth invariant function that is regular on the levels
`a < b`, and let `Y` be a complete invariant field along which `f` changes at a rate in `[-1, 0]`,
and at the rate `-1` in the strip, off a compact set. If the orbit spaces of the strip and of both
levels are simply connected and the homology of the orbit space of the strip relative to the lower
level vanishes, there is a smooth invariant function without critical points in the strip that
agrees with `f` off a compact subset of the open strip. -/
theorem exists_invariant_modification (h7 : 7 ≤ Module.finrank ℝ E)
    (hfree : ∀ (g : Circle) (x : P), g • x = x → g = 1)
    {f : P → ℝ} (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f) (hfG : ∀ (g : Circle) x, f (g • x) = f x)
    {a b : ℝ} (hab : a < b) {Y : (x : P) → TangentSpace J x}
    (hY : ContMDiff J J.tangent ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle J P)))
    (hYc : ∀ x : P, ∃ γ : ℝ → P, γ 0 = x ∧ IsMIntegralCurve γ Y)
    (hYG : ∀ (g : Circle) x, mfderiv J J (fun y : P ↦ g • y) x (Y x) = Y (g • x))
    {K : Set P} (hK : IsCompact K)
    (hr : ∀ x ∉ K, mvfderiv J f x (Y x) ∈ Icc (-1 : ℝ) 0 ∧
      (f x ∈ Icc a b → mvfderiv J f x (Y x) = -1))
    (hreg : ∀ x, f x = a ∨ f x = b → ¬ IsCriticalPointAt J f x)
    (hW : SimplyConnectedSpace (orbitFun f hfG ⁻¹' Icc a b))
    (hV₀ : SimplyConnectedSpace (orbitFun f hfG ⁻¹' {a}))
    (hV₁ : SimplyConnectedSpace (orbitFun f hfG ⁻¹' {b}))
    (hH : relHomologyVanishes (orbitFun f hfG ⁻¹' Icc a b)
      (Subtype.val ⁻¹' (orbitFun f hfG ⁻¹' {a}))) :
    ∃ g : P → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ g ∧ (∀ (c : Circle) x, g (c • x) = g x) ∧
      ModifiedWithin f a b g ∧ ∀ x ∈ g ⁻¹' Icc a b, ¬ IsCriticalPointAt J g x := by
  have hcont : ContinuousSMul Circle P :=
    ⟨(contMDiff_smul (I := 𝓡 1) (I' := J) (n := ∞)).continuous⟩
  have : ProperSMul Circle P := TauCeti.properSMul_of_compactSpace Circle P
  have : IsCancelSMul Circle P := ⟨fun g h x hgh ↦ by
    have : (h⁻¹ * g) • x = x := by rw [mul_smul, hgh, inv_smul_smul]
    exact (inv_mul_eq_one.1 (hfree _ _ this)).symm⟩
  let Q := orbitRel.Quotient Circle P
  let mk : P → Q := Quotient.mk (orbitRel Circle P)
  have hmk : Surjective mk := Quotient.mk_surjective
  let _ := ProperSMul.orbitRelQuotientChartedSpace (𝓡 1) Circle J P
  have := ProperSMul.instIsManifoldOrbitRelQuotient (I := 𝓡 1) (G := Circle) (I' := J) (M := P)
  have hπ₀ : ContMDiff J 𝓘(ℝ, ProperSMul.QuotientModelSpace (EuclideanSpace ℝ (Fin 1)) E) ∞ mk :=
    ProperSMul.contMDiff_quotientMk (I := 𝓡 1) (G := Circle)
  have hsub₀ := ProperSMul.isSubmersion_quotientMk (I := 𝓡 1) (G := Circle) (I' := J) (M := P)
  -- The model space of the orbit space as a space of functions.
  let n : ℕ := Module.finrank ℝ E - Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))
  have hn : 6 ≤ n := by
    have : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
    omega
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let I₀ := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
  let I := I₀.transContinuousLinearEquiv L
  have : I.Boundaryless := ModelWithCorners.boundaryless_transContinuousLinearEquiv I₀ L
  have : IsManifold I ∞ Q := inferInstance
  let D : Q ≃ₘ^∞⟮I₀, I⟯ Q := ContinuousLinearEquiv.toTransContinuousLinearEquiv I₀ Q L
  have hπ : ContMDiff J I ∞ mk := D.contMDiff.comp hπ₀
  have hπs (x : P) : Surjective (mfderiv J I mk x) := by
    have h1 : mfderiv J I mk x = (mfderiv I₀ I D (mk x)).comp (mfderiv J I₀ mk x) :=
      mfderiv_comp x (D.contMDiff.mdifferentiable (by simp) _) (hπ₀.mdifferentiable (by simp) x)
    rw [h1]
    have h2 : Surjective (mfderiv I₀ I D (mk x)) := by
      rw [← D.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact (D.mfderivToContinuousLinearEquiv (by simp) (mk x)).surjective
    exact h2.comp (hsub₀.surjective_mfderiv (by simp) x)
  have hsub : IsSubmersion J I ∞ mk :=
    (hπ.isSubmersionOfComplement_of_surjective_mfderiv (by simp) hπs).isSubmersion
  let F : Q → ℝ := orbitFun f hfG
  have hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F := (hsub.contMDiff_comp_iff hmk le_rfl).1 hf
  have hcrit {g : Q → ℝ} (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) (x : P) :
      IsCriticalPointAt J (g ∘ mk) x ↔ IsCriticalPointAt I g (mk x) := by
    have h1 : mfderiv J 𝓘(ℝ, ℝ) (g ∘ mk) x = (mfderiv I 𝓘(ℝ, ℝ) g (mk x)).comp
        (mfderiv J I mk x) :=
      mfderiv_comp x (hg.mdifferentiable (by simp) _) (hπ.mdifferentiable (by simp) x)
    constructor
    · intro h
      refine ContinuousLinearMap.ext fun v ↦ ?_
      obtain ⟨w, rfl⟩ := hπs x v
      have h2 := h1.symm.trans h
      exact congrArg (fun A : E →L[ℝ] ℝ ↦ A w) h2
    · intro h
      refine h1.trans ?_
      rw [show mfderiv I 𝓘(ℝ, ℝ) g (mk x) = 0 from h]
      exact ContinuousLinearMap.zero_comp _
  have htame : TameStrip I F a b := by
    refine tameStrip_of_submersion hπ hπs hmk hF hY hYc (fun x y hxy ↦ ?_) hK hr
    obtain ⟨g, rfl⟩ := Quotient.exact hxy
    -- `mk ∘ g = mk` on tangent vectors.
    have hg : MDifferentiableAt J J (fun z : P ↦ g • z) y :=
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) (n := ∞) g).mdifferentiable (by simp) y
    have h1 : mk ∘ (fun z : P ↦ g • z) = mk := funext fun z ↦ Quotient.sound ⟨g, rfl⟩
    have h2 : tangentMap J I mk (tangentMap J J (fun z : P ↦ g • z) ⟨y, Y y⟩) =
        tangentMap J I mk ⟨y, Y y⟩ := by
      rw [← tangentMap_comp_at _ (hπ.mdifferentiable (by simp) _) hg, h1]
    have h3 : tangentMap J J (fun z : P ↦ g • z) ⟨y, Y y⟩ = ⟨g • y, Y (g • y)⟩ :=
      congrArg (TotalSpace.mk (g • y)) (hYG g y)
    rw [h3] at h2
    exact h2
  have : SigmaCompactSpace Q := by
    refine isSigmaCompact_univ_iff.1 ?_
    rw [← hmk.range_eq, ← image_univ]
    exact isSigmaCompact_univ.image hπ.continuous
  obtain ⟨g, hg, hmod, -, hno⟩ := hcobordism_strip_of_tame I hn F hF hab htame
    (fun q hq hc ↦ by
      obtain ⟨x, rfl⟩ := hmk q
      exact hreg x hq ((hcrit hF x).2 hc)) hW hV₀ hV₁ hH
  obtain ⟨K', hK', hK'c, hgK'⟩ := hmod.eqOff
  refine ⟨g ∘ mk, hg.comp hπ, fun c x ↦ congrArg g (Quotient.sound ⟨c, rfl⟩),
    ⟨fun x hx ↦ hmod.eqOn hx, fun x hx ↦ hmod.mapsTo hx, mk ⁻¹' K', ?_,
      hK'c.preimage hπ.continuous, fun x hx ↦ hgK' hx⟩,
    fun x hx h ↦ hno (mk x) hx ((hcrit hg x).1 h)⟩
  exact (isProperMap_orbitRel_mk (G := Circle) (X := P)).isCompact_preimage hK'

end TopComb.SemifreeDisks
