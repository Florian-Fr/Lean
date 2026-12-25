module

public import TopComb.TransformationGroups.HomotopySphereInvolutions.FlowProduct
public import TopComb.TransformationGroups.SemifreeDisks.QuotientStrip

/-!
# Equivariant h-cobordisms are `L`-equivalences

* `TopComb.exists_modification_without_critical_points`: the h-cobordism theorem for the compact
  strip of a function on a manifold of finite dimension at least `6`;
* `TopComb.SmoothInvolution.lEquivalent_of_strip`: two objects of dimension at least `5` that are
  the ends of an invariant h-cobordism are `L`-equivalent;
* `TopComb.SmoothInvolution.lEquivalent_of_isHomotopyEquivInclusion`: the same with the inclusion
  of an end as a homotopy equivalence.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module Function

open scoped Manifold ContDiff

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
  DifferentialGeometry.Topology.Morse.Strip

namespace TopComb

section Functions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]

/-- **The h-cobordism theorem as a statement on functions.** Let the function `f` on a manifold of
dimension at least `6` have a compact strip `f⁻¹[a, b]`, and let it be regular on the levels of `a`
and `b`. If the strip and both levels are simply connected and the homology of the strip relative to
the lower level vanishes, then `f` can be changed inside the strip to a function without critical
points in the strip. -/
theorem exists_modification_without_critical_points [FiniteDimensional ℝ E] [I.Boundaryless]
    [T2Space W] [SigmaCompactSpace W] (h6 : 6 ≤ finrank ℝ E) {f : W → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a b : ℝ} (hab : a < b) (hC : IsCompact (f ⁻¹' Icc a b))
    (hreg : ∀ x, f x = a ∨ f x = b → ¬ IsCriticalPointAt I f x)
    (hW : SimplyConnectedSpace (f ⁻¹' Icc a b))
    (hV₀ : SimplyConnectedSpace (f ⁻¹' {a})) (hV₁ : SimplyConnectedSpace (f ⁻¹' {b}))
    (hH : relHomologyVanishes (f ⁻¹' Icc a b) (Subtype.val ⁻¹' (f ⁻¹' {a}))) :
    ∃ g : W → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ ModifiedWithin f a b g ∧
      ∀ x ∈ g ⁻¹' Icc a b, ¬ IsCriticalPointAt I g x := by
  let L : E ≃L[ℝ] (Fin (finrank ℝ E) → ℝ) := (finBasis ℝ E).equivFunL
  let I' := I.transContinuousLinearEquiv L
  have : I'.Boundaryless := ModelWithCorners.boundaryless_transContinuousLinearEquiv I L
  have : IsManifold I' ∞ W := inferInstance
  let D : W ≃ₘ^∞⟮I, I'⟯ W := ContinuousLinearEquiv.toTransContinuousLinearEquiv I W L
  have hD : ∀ x, D x = x := fun x => rfl
  have hD' : ∀ x, D.symm x = x := fun x => rfl
  have hto : ∀ {g : W → ℝ}, ContMDiff I 𝓘(ℝ, ℝ) ∞ g → ContMDiff I' 𝓘(ℝ, ℝ) ∞ g := fun hg =>
    hg.comp D.symm.contMDiff
  have hof : ∀ {g : W → ℝ}, ContMDiff I' 𝓘(ℝ, ℝ) ∞ g → ContMDiff I 𝓘(ℝ, ℝ) ∞ g := fun hg =>
    hg.comp D.contMDiff
  have hcrit : ∀ {g : W → ℝ}, ContMDiff I 𝓘(ℝ, ℝ) ∞ g → ∀ x,
      (IsCriticalPointAt I' g x ↔ IsCriticalPointAt I g x) := fun {g} hg x => by
    have h1 : mfderiv I 𝓘(ℝ, ℝ) (g ∘ D) x =
        (mfderiv I' 𝓘(ℝ, ℝ) g (D x)).comp (mfderiv I I' D x) :=
      mfderiv_comp x ((hto hg).mdifferentiable (by simp) _)
        (D.contMDiff.mdifferentiable (by simp) x)
    have h2 : mfderiv I' 𝓘(ℝ, ℝ) (g ∘ D.symm) x =
        (mfderiv I 𝓘(ℝ, ℝ) g (D.symm x)).comp (mfderiv I' I D.symm x) :=
      mfderiv_comp x (hg.mdifferentiable (by simp) _)
        (D.symm.contMDiff.mdifferentiable (by simp) x)
    constructor
    · intro h
      refine h1.trans ?_
      rw [show mfderiv I' 𝓘(ℝ, ℝ) g (D x) = 0 from h]
      exact ContinuousLinearMap.zero_comp _
    · intro h
      refine h2.trans ?_
      rw [show mfderiv I 𝓘(ℝ, ℝ) g (D.symm x) = 0 from h]
      exact ContinuousLinearMap.zero_comp _
  obtain ⟨g, hg, hmod, -, hno⟩ := hcobordism_strip_of_tame I' h6 f (hto hf) hab
    (.of_isCompact hf.continuous hC) (fun x hx h => hreg x hx ((hcrit hf x).1 h)) hW hV₀ hV₁ hH
  exact ⟨g, hof hg, hmod, fun x hx h => hno x hx ((hcrit (hof hg) x).2 h)⟩

theorem deriv_nonneg_of_lt_imp_le {φ ψ : ℝ → ℝ} {p q c : ℝ} (hφ : HasDerivAt φ p 0)
    (hψ : HasDerivAt ψ q 0) (hφ0 : φ 0 = c) (hψ0 : ψ 0 = c) (h : ∀ t, c < φ t → c ≤ ψ t)
    (hp : 0 < p) : 0 ≤ q := by
  have h1 := (hasDerivAt_iff_tendsto_slope_left_right.1 hφ).2
  have h2 := (hasDerivAt_iff_tendsto_slope_left_right.1 hψ).2
  refine ge_of_tendsto h2 ?_
  filter_upwards [h1.eventually (lt_mem_nhds hp), self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  rw [slope_def_field, sub_zero, hφ0] at ht
  rw [slope_def_field, sub_zero, hψ0]
  exact div_nonneg (sub_nonneg.2 (h t (sub_pos.1 ((div_pos_iff_of_pos_right ht0).1 ht)))) ht0.le

omit [IsManifold I ∞ W] in
/-- Every tangent vector is the velocity of a curve along which differentiable functions have the
derivative given by their differentials. -/
theorem exists_curve_hasDerivAt [I.Boundaryless] (w : W) (ν : E) :
    ∃ γ : ℝ → W, γ 0 = w ∧ ∀ f : W → ℝ, MDifferentiableAt I 𝓘(ℝ, ℝ) f w →
      HasDerivAt (fun t => f (γ t)) (mvfderiv I f w ν) 0 := by
  let φ := extChartAt I w
  refine ⟨fun t => φ.symm (φ w + t • ν), by simp [φ], fun f hf => ?_⟩
  have h1 : HasFDerivAt (fun y => f (φ.symm y)) (mvfderiv I f w : E →L[ℝ] ℝ) (φ w) := by
    have h2 := hf.hasMFDerivAt.2
    rw [I.range_eq_univ, hasFDerivWithinAt_univ] at h2
    exact h2
  have h3 : HasDerivAt (fun t : ℝ => φ w + t • ν) ν 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add (φ w)
  exact (show HasFDerivAt (fun y => f (φ.symm y)) (mvfderiv I f w : E →L[ℝ] ℝ)
    (φ w + (0 : ℝ) • ν) by rwa [zero_smul, add_zero]).comp_hasDerivAt (0 : ℝ) h3

omit [IsManifold I ∞ W] in
/-- **Two functions with a common level increase in the same directions.** If `f` and `g` have the
value `c` at `w`, if `f ≥ c` where `g > c`, and if `w` is a regular point of `f`, then `f` increases
in every direction in which `g` increases. -/
theorem mvfderiv_pos_of_lt_imp_le [I.Boundaryless] {f g : W → ℝ} {w : W} {c : ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f w) (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g w)
    (hfw : f w = c) (hgw : g w = c) (h : ∀ y, c < g y → c ≤ f y) (hreg : ¬ IsCriticalPointAt I f w)
    {ν : TangentSpace I w} (hν : 0 < mvfderiv I g w ν) : 0 < mvfderiv I f w ν := by
  let F : E →L[ℝ] ℝ := mvfderiv I f w
  let G : E →L[ℝ] ℝ := mvfderiv I g w
  have key : ∀ v : E, 0 < G v → 0 ≤ F v := fun v hv => by
    obtain ⟨γ, h0, hγ⟩ := exists_curve_hasDerivAt (I := I) w v
    exact deriv_nonneg_of_lt_imp_le (hγ g hg) (hγ f hf) (by rw [h0, hgw]) (by rw [h0, hfw])
      (fun t => h (γ t)) hv
  obtain ⟨μ, hμ⟩ : ∃ μ, F μ < 0 := by
    by_contra hno
    push Not at hno
    refine hreg (ContinuousLinearMap.ext fun (v : E) => ?_)
    have h1 : 0 ≤ -F v := (hno (-v)).trans_eq (F.map_neg v)
    exact (le_antisymm (neg_nonneg.1 h1) (hno v) : F v = 0)
  let v : E := ν
  change 0 < G v at hν
  refine (key v hν).lt_of_ne fun h0 => ?_
  -- A small change of `ν` gives a direction in which `g` increases and `f` decreases.
  have hG : ∃ ε > 0, 0 < G v + ε * G μ := by
    refine ⟨G v / (2 * (|G μ| + 1)), by positivity, ?_⟩
    have h1 : 0 < 2 * (|G μ| + 1) := by positivity
    have h2 : G v / (2 * (|G μ| + 1)) * |G μ| < G v := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ h1]
      nlinarith [abs_nonneg (G μ)]
    have h3 := mul_le_mul_of_nonneg_left (neg_abs_le (G μ)) (div_pos hν h1).le
    linarith
  obtain ⟨ε, hε, h1⟩ := hG
  have h2 := key (v + ε • μ) (by rwa [map_add, map_smul, smul_eq_mul])
  rw [map_add, map_smul, ← h0, zero_add, smul_eq_mul] at h2
  exact absurd h2 (not_le.2 (mul_neg_of_pos_of_neg hε hμ))

end Functions

namespace SmoothInvolution

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
  {J : W → W} {o : FixedOrientation I (id : W → W) (n + 1)} {o' : FixedOrientation I J (k + 1)}
  {f : W → ℝ} {a b : ℝ}

/-- A level of `f` at regular points of `f` is a level of every function with the same level and the
same upper side. -/
theorem IsLevel.congr_fun [I.Boundaryless] {A : SmoothInvolution n k M} {i : M → W} {g : W → ℝ}
    (hA : A.IsLevel o o' f a i) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, f x = a → ¬ IsCriticalPointAt I f x) (hfg : g ⁻¹' {a} = f ⁻¹' {a})
    (h : ∀ y, a < g y → a ≤ f y) : A.IsLevel o o' g a i := by
  have hpos : ∀ x (ν : TangentSpace I (i x)), 0 < mvfderiv I g (i x) ν →
      0 < mvfderiv I f (i x) ν := fun x ν hν =>
    mvfderiv_pos_of_lt_imp_le (hf.mdifferentiable (by simp) _) (hg.mdifferentiable (by simp) _)
      (hA.apply_mem x) (hfg.symm ▸ hA.apply_mem x : i x ∈ g ⁻¹' {a}) h
      (hreg _ (hA.apply_mem x)) hν
  exact ⟨hA.contMDiff, hA.injective, hA.injective_mfderiv, hA.range_eq.trans hfg.symm, hA.apply_eq,
    fun x b hb ν hν => hA.positive x b hb ν (hpos x ν hν),
    fun x b hb ν hν hν' => hA.fixedPositive x b hb ν (hpos x ν hν) hν'⟩

/-- **Equivariant h-cobordisms are `L`-equivalences.** Let `W` be a manifold of dimension `n + 1`
with `n ≥ 5`, with a smooth involution `J` and with orientations of `W` and of the fixed set. Let
the objects `A` and `B` be the levels `f⁻¹(a)` and `f⁻¹(b)` of a smooth function `f` that is regular
there, and let the strip `f⁻¹[a, b]` be compact and invariant. If the strip and both levels are
simply connected and the homology of the strip relative to the lower level vanishes, then `A` and
`B` are `L`-equivalent. -/
theorem lEquivalent_of_strip [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space W]
    [SigmaCompactSpace W] [CompactSpace M] (h5 : 5 ≤ n) (hdim : finrank ℝ E = n + 1)
    {A : SmoothInvolution n k M} {B : SmoothInvolution n k N} {i₀ : M → W} {i₁ : N → W}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hJ : ContMDiff I I ∞ J) (hJi : Involutive J) (hab : a < b)
    (hA : A.IsLevel o o' f a i₀) (hB : B.IsLevel o o' f b i₁) (hC : IsCompact (f ⁻¹' Icc a b))
    (hreg : ∀ x, f x = a ∨ f x = b → ¬ IsCriticalPointAt I f x)
    (hJf : ∀ w, f w ∈ Icc a b → f (J w) ∈ Icc a b) (hW : SimplyConnectedSpace (f ⁻¹' Icc a b))
    (hV₀ : SimplyConnectedSpace (f ⁻¹' {a})) (hV₁ : SimplyConnectedSpace (f ⁻¹' {b}))
    (hH : relHomologyVanishes (f ⁻¹' Icc a b) (Subtype.val ⁻¹' (f ⁻¹' {a}))) :
    A.LEquivalent B := by
  obtain ⟨g, hg, hmod, hno⟩ := exists_modification_without_critical_points (by omega) hf hab hC
    hreg hW hV₀ hV₁ hH
  have hstrip : ∀ w, g w ∈ Icc a b ↔ f w ∈ Icc a b := fun w => Set.ext_iff.1 hmod.preimage_Icc w
  have hA' := hA.congr_fun hf hg (fun x hx => hreg x (.inl hx)) hmod.preimage_singleton_left
    fun y hy => by
      by_contra hlt
      exact absurd ((Set.ext_iff.1 hmod.preimage_Iic_left y).2 (not_le.1 hlt).le) (not_le.2 hy)
  have hB' := hB.congr_fun hf hg (fun x hx => hreg x (.inr hx)) hmod.preimage_singleton_right
    fun y hy => by
      by_contra hlt
      exact absurd ((Set.ext_iff.1 hmod.preimage_Iic_right y).2 (not_le.1 hlt).le) (not_le.2 hy)
  obtain ⟨Ψ, hΨ, hΨ₀, hgΨ, hinj, himg⟩ := exists_product_strip hdim hg hab.le
    (by rwa [hmod.preimage_Icc]) hno hA.contMDiff hA.injective hA.injective_mfderiv hA'.range_eq
  exact lEquivalent_of_product hg hJ hJi hab hA' hB' hΨ hΨ₀ hgΨ hinj himg fun w hw =>
    (hstrip _).2 (hJf w ((hstrip w).1 hw))

/-- **Equivariant h-cobordisms are `L`-equivalences**, with the inclusion of the lower end as a
homotopy equivalence. -/
theorem lEquivalent_of_isHomotopyEquivInclusion [FiniteDimensional ℝ E] [I.Boundaryless]
    [T2Space W] [SigmaCompactSpace W] [CompactSpace M] (h5 : 5 ≤ n)
    (hdim : finrank ℝ E = n + 1) {A : SmoothInvolution n k M} {B : SmoothInvolution n k N}
    {i₀ : M → W} {i₁ : N → W} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hJ : ContMDiff I I ∞ J)
    (hJi : Involutive J) (hab : a < b) (hA : A.IsLevel o o' f a i₀) (hB : B.IsLevel o o' f b i₁)
    (hC : IsCompact (f ⁻¹' Icc a b)) (hreg : ∀ x, f x = a ∨ f x = b → ¬ IsCriticalPointAt I f x)
    (hJf : ∀ w, f w ∈ Icc a b → f (J w) ∈ Icc a b) (hV₀ : SimplyConnectedSpace (f ⁻¹' {a}))
    (hV₁ : SimplyConnectedSpace (f ⁻¹' {b}))
    (he : isHomotopyEquivInclusion (f ⁻¹' {a}) (f ⁻¹' Icc a b)) : A.LEquivalent B := by
  have hW : SimplyConnectedSpace (f ⁻¹' Icc a b) := by
    obtain ⟨e, -⟩ := he
    exact e.symm.simplyConnectedSpace
  exact lEquivalent_of_strip h5 hdim hf hJ hJi hab hA hB hC hreg hJf hW hV₀ hV₁
    he.relHomologyVanishes

end SmoothInvolution

end TopComb
