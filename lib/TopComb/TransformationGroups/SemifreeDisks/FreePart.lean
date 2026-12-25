module

public import TopComb.TransformationGroups.SemifreeDisks.QuotientStrip
public import TopComb.TransformationGroups.SemifreeDisks.FixedPointFlow
public import TopComb.TransformationGroups.SemifreeDisks.RelativeVanishing
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Semifree circle actions and the h-cobordism theorem

Let the circle act smoothly and semifreely on a boundaryless manifold `N`, and let `ψ : N → ℝ` be a
smooth invariant function whose strip `ψ⁻¹[a, b]` is compact, with no critical points on the two
levels and on the fixed point set in the strip. Let `X` be the strip as a circle space and
`O ⊆ X` the complement of the fixed point set.

`exists_equivariant_diffeomorph_of_orbit_strip`: if the orbit spaces of `O` and of its two levels
are simply connected and the homology of the orbit space of `O` relative to the lower level
vanishes, there is an equivariant diffeomorphism of `N` that carries the sublevel set of `a` onto
that of `b`. The orbit space of `O` is not compact if the strip contains fixed points; near these
points it is controlled by an invariant field along which `ψ` decreases at the rate one.
-/

@[expose] public section

noncomputable section

open Set Filter Function Bundle Manifold MulAction TopologicalSpace Topology
open scoped ContDiff Manifold
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.Strip
open DifferentialGeometry.Topology
open TopComb.RelativeDouble (orbitSet mk_mem_orbitSet)

namespace TopComb.SemifreeDisks

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace N] [MulAction Circle N] [ContMDiffSMul (𝓡 1) J ∞ Circle N]

section FreePart

variable (N) [ContinuousConstSMul Circle N]

/-- The open submanifold of the points that are not fixed. -/
def freePart : Opens N := ⟨freeSub N, isOpen_freeSub N⟩

instance : MulAction Circle (freePart N) := inferInstanceAs (MulAction Circle (freeSub N))

end FreePart

/-- **The equivariant h-cobordism theorem for semifree circle actions.** Let the circle act smoothly
and semifreely on the manifold `N` of dimension at least `7`. Let the smooth invariant function `ψ`
have a compact strip over `[a, b]`, and no critical points on the levels `a` and `b` and on the
fixed point set in the strip. Let `O` be the complement of the fixed point set in the strip. If the
orbit spaces of `O` and of its two levels are simply connected and the integral homology of the
orbit space of `O` relative to the lower level vanishes, then an equivariant diffeomorphism of `N`
carries the sublevel set of `a` onto that of `b`. -/
theorem exists_equivariant_diffeomorph_of_orbit_strip (h7 : 7 ≤ Module.finrank ℝ E)
    (hsemi : ∀ x : N, (∀ g : Circle, g • x = x) ∨ ∀ g : Circle, g • x = x → g = 1)
    {ψ : N → ℝ} (hψ : ContMDiff J 𝓘(ℝ, ℝ) ∞ ψ) (hψG : ∀ (g : Circle) x, ψ (g • x) = ψ x)
    {a b : ℝ} (hab : a < b) (hX : IsCompact (ψ ⁻¹' Icc a b))
    (hreg : ∀ x, ψ x = a ∨ ψ x = b → ¬ IsCriticalPointAt J ψ x)
    (hfix : ∀ x, ψ x ∈ Icc a b → (∀ g : Circle, g • x = x) → ¬ IsCriticalPointAt J ψ x)
    (X : SubMulAction Circle N) (hXψ : ∀ x, x ∈ X ↔ ψ x ∈ Icc a b)
    (La Lb : SubMulAction Circle X) (hLa : ∀ x, x ∈ La ↔ ψ x = a) (hLb : ∀ x, x ∈ Lb ↔ ψ x = b)
    (hW : SimplyConnectedSpace (orbitRel.Quotient Circle (freeSub X)))
    (hV₀ : SimplyConnectedSpace (orbitRel.Quotient Circle (restrictSub (freeSub X) La)))
    (hV₁ : SimplyConnectedSpace (orbitRel.Quotient Circle (restrictSub (freeSub X) Lb)))
    (La' : SubMulAction Circle (freeSub X)) (hLa' : ∀ x, x ∈ La' ↔ ψ x = a)
    (hH : relHomologyVanishes (orbitRel.Quotient Circle (freeSub X)) (orbitSet La')) :
    ∃ Φ : N ≃ₘ^∞⟮J, J⟯ N, (∀ (g : Circle) x, Φ (g • x) = g • Φ x) ∧
      ∀ x, ψ (Φ x) ≤ b ↔ ψ x ≤ a := by
  have hcont : ContinuousSMul Circle N :=
    ⟨(contMDiff_smul (I := 𝓡 1) (I' := J) (n := ∞)).continuous⟩
  let P := freePart N
  have hsm : ContMDiff ((𝓡 1).prod J) J ∞ (fun p : Circle × P ↦ p.1 • (p.2 : N)) :=
    (contMDiff_smul (I := 𝓡 1) (I' := J) (n := ∞)).comp
      (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd))
  have : ContMDiffSMul (𝓡 1) J ∞ Circle P :=
    ⟨(TauCeti.ContMDiff.subtypeVal_comp_iff P (fun p : Circle × P ↦ p.1 • p.2)).1 hsm⟩
  have hcontP : ContinuousSMul Circle P :=
    ⟨(contMDiff_smul (I := 𝓡 1) (I' := J) (n := ∞)).continuous⟩
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional J
  have : SecondCountableTopology H := J.secondCountableTopology
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact H N
  have : SigmaCompactSpace P := by
    have : LocallyCompactSpace P := P.isOpen.locallyCompactSpace
    infer_instance
  let ι : P → N := Subtype.val
  have hι : ContMDiff J J ∞ ι := contMDiff_subtype_val
  have hιd (x : P) : (mfderiv J J ι x).IsInvertible :=
    (TauCeti.isLocalDiffeomorph_subtype_val (I := J) (n := ∞) x).isInvertible_mfderiv (by simp)
  have hfreeP (g : Circle) (x : P) (hgx : g • x = x) : g = 1 := by
    obtain ⟨c, hc⟩ := x.2
    exact (hsemi x).resolve_left (fun h ↦ hc (h c)) g (congrArg Subtype.val hgx)
  -- The invariant field, which has rate `-1` near the fixed points of the strip.
  obtain ⟨Y, O, hY, hYc, hO, -, hFO, hYr, hYO, hYG⟩ := exists_field_near_fixedPoints hψ hψG hX hfix
  obtain ⟨Θ, hΘ, hΘ0, hΘadd, hΘG, hΘY⟩ :=
    exists_equivariant_flow_of_invariant (I := 𝓡 1) hY hYc hYG
  have hΘP (t : ℝ) (x : P) : Θ t x ∈ P := by
    obtain ⟨g, hg⟩ := x.2
    refine ⟨g, fun h ↦ hg ?_⟩
    have h1 : Θ (-t) (Θ t (g • (x : N))) = Θ (-t) (Θ t x) := by rw [hΘG, h]
    rwa [← hΘadd, ← hΘadd, neg_add_cancel, hΘ0, hΘ0] at h1
  -- The field and its flow on the free part.
  let Y' : (x : P) → TangentSpace J x := VectorField.mpullback J J ι Y
  have hYY' (x : P) : mfderiv J J ι x (Y' x) = Y x := by
    change mfderiv J J ι x ((mfderiv J J ι x).inverse (Y (ι x))) = Y (ι x)
    obtain ⟨e, he⟩ := hιd x
    rw [← he]
    simp
  have hιinj (x : P) : Injective (mfderiv J J ι x) := (hιd x).injective
  have hY' : ContMDiff J J.tangent ∞ (fun x ↦ (⟨x, Y' x⟩ : TangentBundle J P)) :=
    ContMDiff.mpullback_vectorField (n := ∞) hY hι hιd (by simp)
  let Θ' : ℝ → P → P := fun t x ↦ ⟨Θ t x, hΘP t x⟩
  have hΘ' : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (uncurry Θ') :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff P (uncurry Θ')).1
      (hΘ.comp (contMDiff_fst.prodMk (hι.comp contMDiff_snd)))
  have hint (x : P) : IsMIntegralCurve (fun t ↦ Θ' t x) Y' := fun t ↦ by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) J (fun t ↦ Θ' t x) t :=
      (hΘ'.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) t
    refine h1.hasMFDerivAt.congr_mfderiv ?_
    have h2 := hasMFDerivAt_unique ((hι.mdifferentiable (by simp) (Θ' t x)).hasMFDerivAt.comp t
      h1.hasMFDerivAt) (hΘY x t)
    refine ContinuousLinearMap.ext_ring (hιinj _ ?_)
    refine (congrArg (fun A : ℝ →L[ℝ] E ↦ A 1) h2).trans ?_
    change (1 : ℝ) • Y (Θ t x) = mfderiv J J ι (Θ' t x) ((1 : ℝ) • Y' (Θ' t x))
    rw [one_smul, one_smul, hYY']
  have hY'G (g : Circle) (x : P) :
      mfderiv J J (fun y : P ↦ g • y) x (Y' x) = Y' (g • x) := by
    refine hιinj _ ?_
    have hg : MDifferentiableAt J J (fun y : P ↦ g • y) x :=
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) (n := ∞) g).mdifferentiable (by simp) x
    have hg' : MDifferentiableAt J J (fun y : N ↦ g • y) x :=
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) (n := ∞) g).mdifferentiable (by simp) _
    refine (mfderiv_comp_apply x (hι.mdifferentiable (by simp) (g • x)) hg (Y' x)).symm.trans ?_
    refine (mfderiv_comp_apply x hg' (hι.mdifferentiable (by simp) x) (Y' x)).trans ?_
    rw [hYY', hYY']
    exact hYG g x
  let f : P → ℝ := ψ ∘ ι
  have hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f := hψ.comp hι
  have hfd (x : P) (v : TangentSpace J x) :
      mvfderiv J f x v = mvfderiv J ψ x (mfderiv J J ι x v) :=
    congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) (ψ x)) (mfderiv_comp_apply x
      (hψ.mdifferentiable (by simp) _) (hι.mdifferentiable (by simp) x) v)
  have hcrit {g : N → ℝ} (hg : MDifferentiable J 𝓘(ℝ, ℝ) g) (x : P)
      (h : IsCriticalPointAt J (g ∘ ι) x) : IsCriticalPointAt J g x := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    obtain ⟨w, rfl⟩ := (hιd x).surjective v
    have h1 := mfderiv_comp_apply x (hg (ι x)) (hι.mdifferentiable (by simp) x) w
    exact h1.symm.trans (congrArg (fun A : E →L[ℝ] ℝ ↦ A w) h)
  -- The orbit spaces of the strip and its levels inside the orbit space of the free part.
  let i : C(freeSub X, P) := ⟨fun x ↦ ⟨x.1.1, by
    obtain ⟨g, hg⟩ := x.2
    exact ⟨g, fun h ↦ hg (Subtype.ext h)⟩⟩, by fun_prop⟩
  have hie : IsEmbedding i := by
    have h : IsEmbedding (fun x : freeSub X ↦ (x.1.1 : N)) :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    exact .of_comp i.continuous continuous_subtype_val h
  have hmemi (x : P) (hx : ψ x ∈ Icc a b) : ∃ y : freeSub X, i y = x := by
    refine ⟨⟨⟨x, (hXψ x).2 hx⟩, ?_⟩, rfl⟩
    obtain ⟨g, hg⟩ := x.2
    exact ⟨g, fun h ↦ hg (congrArg Subtype.val h)⟩
  have hfG (g : Circle) (x : P) : f (g • x) = f x := hψG g x
  have hhomeo (L : SubMulAction Circle X) (c : ℝ) (hc : c ∈ Icc a b)
      (hL : ∀ x, x ∈ L ↔ ψ x = c)
      (h : SimplyConnectedSpace (orbitRel.Quotient Circle (restrictSub (freeSub X) L))) :
      SimplyConnectedSpace (orbitFun f hfG ⁻¹' {c}) := by
    let k : C(restrictSub (freeSub X) L, P) := ⟨fun x ↦ i ⟨x.1.1, x.2⟩, by fun_prop⟩
    have hke : IsEmbedding k := by
      have h : IsEmbedding (fun x : restrictSub (freeSub X) L ↦ (x.1.1.1 : N)) :=
        IsEmbedding.subtypeVal.comp
          ((IsEmbedding.subtypeVal (p := (· ∈ L))).comp IsEmbedding.subtypeVal)
      exact .of_comp k.continuous continuous_subtype_val h
    obtain ⟨e, -⟩ := exists_orbitHomeo_of_isEmbedding (G := Circle) k (fun _ _ ↦ rfl) hke
      (orbitFun f hfG ⁻¹' {c}) fun x ↦ ⟨fun hx ↦ by
        obtain ⟨y, rfl⟩ := hmemi x (by rw [show ψ x = c from hx]; exact hc)
        exact ⟨⟨⟨y.1, (hL _).2 hx⟩, y.2⟩, rfl⟩, by
        rintro ⟨y, rfl⟩
        exact (hL _).1 y.1.2⟩
    exact e.symm.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨e, he⟩ := exists_orbitHomeo_of_isEmbedding (G := Circle) i (fun _ _ ↦ rfl) hie
    (orbitFun f hfG ⁻¹' Icc a b) fun x ↦ ⟨fun hx ↦ hmemi x hx, by
      rintro ⟨y, rfl⟩
      exact (hXψ _).1 y.1.2⟩
  have hKc : IsCompact (ι ⁻¹' (ψ ⁻¹' Icc a b \ O)) := by
    refine (IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff ?_).2
      (hX.diff hO)
    intro x hx
    rw [Subtype.range_coe]
    by_contra h
    refine hx.2 (hFO x hx.1 fun g ↦ ?_)
    by_contra hg
    exact h ⟨g, hg⟩
  obtain ⟨g, hg, hgG, hmod, hno⟩ := exists_invariant_modification (P := P) h7 hfreeP hf hfG hab hY'
    (fun x ↦ ⟨fun t ↦ Θ' t x, Subtype.ext (hΘ0 x), hint x⟩) hY'G hKc
    (fun x hx ↦ by
      rw [hfd, hYY']
      refine ⟨hYr _, fun hx' ↦ hYO _ ?_⟩
      by_contra h
      exact hx ⟨hx', h⟩)
    (fun x hx hc ↦ hreg x hx (hcrit (hψ.mdifferentiable (by simp)) x hc))
    e.symm.toHomotopyEquiv.simplyConnectedSpace (hhomeo La a (left_mem_Icc.2 hab.le) hLa hV₀)
    (hhomeo Lb b (right_mem_Icc.2 hab.le) hLb hV₁)
    (relHomologyVanishes_of_homeomorph e.symm (fun q ↦ by
      obtain ⟨q, rfl⟩ := e.surjective q
      rw [e.symm_apply_apply]
      induction q using Quotient.inductionOn with | _ y
      rw [mk_mem_orbitSet, hLa']
      change orbitFun f hfG (e (Quotient.mk _ y)) = a ↔ _
      rw [he]
      rfl) hH)
  -- The function on `N`.
  obtain ⟨K, hK, -, hgK⟩ := hmod.eqOff
  let G : N → ℝ := ι.extend g ψ
  have hGP (x : P) : G x = g x := Subtype.val_injective.extend_apply g ψ x
  have hGF {x : N} (hx : x ∉ P) : G x = ψ x :=
    extend_apply' g ψ x (by rintro ⟨y, rfl⟩; exact hx y.2)
  have hGψ {x : N} (hx : x ∉ P) : G =ᶠ[𝓝 x] ψ := by
    have hK' : IsCompact (ι '' K) := hK.image continuous_subtype_val
    have hx' : x ∉ ι '' K := by rintro ⟨y, -, rfl⟩; exact hx y.2
    filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds hx'] with y hy
    by_cases hyP : y ∈ P
    · exact (hGP ⟨y, hyP⟩).trans (hgK fun h ↦ hy ⟨⟨y, hyP⟩, h, rfl⟩)
    · exact hGF hyP
  have hGs : ContMDiff J 𝓘(ℝ, ℝ) ∞ G := by
    intro x
    by_cases hx : x ∈ P
    · exact ContMDiffAt.extend_subtypeVal (x := ⟨x, hx⟩) (hg _) ψ
    · exact (hψ x).congr_of_eventuallyEq (hGψ hx)
  have hGG (c : Circle) (x : N) : G (c • x) = G x := by
    by_cases hx : x ∈ P
    · exact (hGP (c • ⟨x, hx⟩)).trans ((hgG c ⟨x, hx⟩).trans (hGP ⟨x, hx⟩).symm)
    · have hx' : c • x = x := by
        by_contra h
        exact hx ⟨c, h⟩
      rw [hx']
  have hlev {A : Set ℝ} (hA : g ⁻¹' A = f ⁻¹' A) (x : N) : G x ∈ A ↔ ψ x ∈ A := by
    by_cases hx : x ∈ P
    · rw [show G x = g ⟨x, hx⟩ from hGP ⟨x, hx⟩]
      exact Set.ext_iff.1 hA ⟨x, hx⟩
    · rw [hGF hx]
  have hGX : G ⁻¹' Icc a b = ψ ⁻¹' Icc a b := Set.ext (hlev hmod.preimage_Icc)
  obtain ⟨Φ, hΦG, hΦ⟩ := exists_equivariant_sublevel_diffeomorph (I := 𝓡 1) hGs hGG hab.le
    (hGX ▸ hX) fun x hx hc ↦ by
      by_cases hxP : x ∈ P
      · refine hno ⟨x, hxP⟩ (by rw [mem_preimage, ← hGP]; exact hx) ?_
        have h1 : G ∘ ι = g := funext hGP
        rw [← h1]
        refine (mfderiv_comp (⟨x, hxP⟩ : P) (hGs.mdifferentiable (by simp) x)
          (hι.mdifferentiable (by simp) _)).trans ?_
        rw [show mfderiv J 𝓘(ℝ, ℝ) G (ι ⟨x, hxP⟩) = 0 from hc]
        exact ContinuousLinearMap.zero_comp _
      · refine hfix x ((Set.ext_iff.1 hGX x).1 hx) (fun c ↦ ?_) ((hGψ hxP).mfderiv_eq.symm.trans hc)
        by_contra h
        exact hxP ⟨c, h⟩
  refine ⟨Φ, hΦG, fun x ↦ ?_⟩
  exact (hlev hmod.preimage_Iic_right (Φ x)).symm.trans
    ((hΦ x).trans (hlev hmod.preimage_Iic_left x))

end TopComb.SemifreeDisks
