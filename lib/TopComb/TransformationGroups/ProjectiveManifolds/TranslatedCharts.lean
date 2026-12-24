module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import TauCeti.Geometry.Manifold.Submersion.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Manifold structures from the translates of one chart

Let a Lie group `G` over `𝕜` act on a topological space `X`, and let `e` be a chart of `X`, a
homeomorphism from an open subset of `X` to an open subset of a normed space `F`. If the translates
of the domain of `e` cover `X`, and if the map `(g, z) ↦ e (g • e⁻¹ z)` is of class `C^n` where it
is defined, then the charts `x ↦ e (g⁻¹ • x)`, `g ∈ G`, form an atlas of a `C^n` manifold, and `G`
acts on it by a `C^n` action. Compare the examples in T. tom Dieck, *Transformation Groups*,
I(2.13).

The second part concerns uniqueness: two `C^n` structures on a space `Y` for which a given map
`M → Y` is a surjective submersion (for instance, a surjective local diffeomorphism) have the same
maximal atlas.

## Main results

* `TopComb.IsTranslatableChart`: the condition on `e`.
* `TopComb.translatedChartedSpace`, `TopComb.IsTranslatableChart.isManifold`,
  `TopComb.IsTranslatableChart.contMDiffSMul`: the manifold structure and the action.
* `TopComb.maximalAtlas_eq_of_isSubmersion`, `TopComb.maximalAtlas_eq_of_isLocalDiffeomorph`:
  uniqueness.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Manifold IsManifold

open scoped Manifold ContDiff

namespace TopComb

section Translated

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- The translate of a chart `e` by a group element `g`: the chart `x ↦ e (g⁻¹ • x)`, whose domain
is the translate by `g` of the domain of `e`. -/
def translatedChart (e : OpenPartialHomeomorph X F) (g : G) : OpenPartialHomeomorph X F :=
  (Homeomorph.smul g⁻¹).transOpenPartialHomeomorph e

/-- The translated chart is `x ↦ e (g⁻¹ • x)`. -/
theorem translatedChart_apply (e : OpenPartialHomeomorph X F) (g : G) (x : X) :
    translatedChart e g x = e (g⁻¹ • x) :=
  rfl

/-- The inverse of the translated chart is `z ↦ g • e⁻¹ z`. -/
theorem translatedChart_symm_apply (e : OpenPartialHomeomorph X F) (g : G) (z : F) :
    (translatedChart e g).symm z = g • e.symm z :=
  congrArg (· • e.symm z) (inv_inv g)

/-- A point `x` lies in the domain of the translated chart if and only if `g⁻¹ • x` lies in the
domain of `e`. -/
theorem mem_translatedChart_source {e : OpenPartialHomeomorph X F} {g : G} {x : X} :
    x ∈ (translatedChart e g).source ↔ g⁻¹ • x ∈ e.source :=
  Iff.rfl

/-- A translated chart has the same image as the chart. -/
theorem translatedChart_target (e : OpenPartialHomeomorph X F) (g : G) :
    (translatedChart e g).target = e.target :=
  rfl

/-- The charted space structure on `X` whose charts are the translates of a chart `e`, provided that
these cover `X`. -/
@[instance_reducible]
def translatedChartedSpace (e : OpenPartialHomeomorph X F)
    (h : ∀ x : X, ∃ g : G, g⁻¹ • x ∈ e.source) : ChartedSpace F X where
  atlas := range (translatedChart e : G → _)
  chartAt := fun x => translatedChart e (h x).choose
  mem_chart_source x := (h x).choose_spec
  chart_mem_atlas _ := ⟨_, rfl⟩

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] {HG : Type*}
  [TopologicalSpace HG] (IG : ModelWithCorners 𝕜 EG HG) (n : ℕ∞ω) [TopologicalSpace G]
  [ChartedSpace HG G]

variable (G) in
/-- A chart `e` of a `G`-space `X` with values in the normed space `F` is translatable of class
`C^n` if the translates of its domain cover `X`, and if `(g, z) ↦ e (g • e⁻¹ z)` is a `C^n` map on
the open set of `G × F` where it is defined. -/
structure IsTranslatableChart (e : OpenPartialHomeomorph X F) : Prop where
  /-- The translates of the domain cover `X`. -/
  cover : ∀ x : X, ∃ g : G, g⁻¹ • x ∈ e.source
  /-- The action is of class `C^n` in the coordinates given by the chart. -/
  contMDiffOn : ContMDiffOn (IG.prod 𝓘(𝕜, F)) 𝓘(𝕜, F) n (fun p : G × F => e (p.1 • e.symm p.2))
    {p | p.2 ∈ e.target ∧ p.1 • e.symm p.2 ∈ e.source}

namespace IsTranslatableChart

variable {IG n} {e : OpenPartialHomeomorph X F}

omit [ContinuousConstSMul G X] in
/-- The action in the coordinates of a translatable chart is of class `C^n` at every point at which
it is defined. -/
theorem contMDiffAt [ContinuousSMul G X] (h : IsTranslatableChart G IG n e) {g : G} {z : F}
    (hz : z ∈ e.target) (hg : g • e.symm z ∈ e.source) :
    ContMDiffAt (IG.prod 𝓘(𝕜, F)) 𝓘(𝕜, F) n (fun p : G × F => e (p.1 • e.symm p.2)) (g, z) := by
  refine h.contMDiffOn.contMDiffAt ?_
  have h1 : ∀ᶠ p : G × F in 𝓝 (g, z), p.2 ∈ e.target :=
    continuous_snd.continuousAt.eventually_mem (e.open_target.mem_nhds hz)
  have h2 : ContinuousAt (fun p : G × F => p.1 • e.symm p.2) (g, z) :=
    continuous_fst.continuousAt.smul
      (ContinuousAt.comp (f := Prod.snd) (e.symm.continuousAt hz) continuous_snd.continuousAt)
  filter_upwards [h1, h2.eventually_mem (e.open_source.mem_nhds hg)] with p hp hp' using ⟨hp, hp'⟩

/-- The translates of a translatable chart form the atlas of a `C^n` manifold. -/
theorem isManifold [ContinuousSMul G X] (h : IsTranslatableChart G IG n e) :
    letI := translatedChartedSpace e h.cover
    IsManifold 𝓘(𝕜, F) n X := by
  let _ := translatedChartedSpace e h.cover
  refine isManifold_of_contDiffOn 𝓘(𝕜, F) n X ?_
  rintro _ _ ⟨g, rfl⟩ ⟨g', rfl⟩ z hz
  obtain ⟨hz1, hz2⟩ : z ∈ e.target ∧ g'⁻¹ • (translatedChart e g).symm z ∈ e.source := hz.1
  rw [translatedChart_symm_apply, smul_smul] at hz2
  have h1 : ContMDiffAt 𝓘(𝕜, F) 𝓘(𝕜, F) n (fun z => e ((g'⁻¹ * g) • e.symm z)) z :=
    (h.contMDiffAt hz1 hz2).comp z (contMDiffAt_const.prodMk contMDiffAt_id)
  refine (contMDiffAt_iff_contDiffAt.1 h1).contDiffWithinAt.congr (fun y _ => ?_) ?_
  · change e (g'⁻¹ • (translatedChart e g).symm y) = _
    rw [translatedChart_symm_apply, smul_smul]
  · change e (g'⁻¹ • (translatedChart e g).symm z) = _
    rw [translatedChart_symm_apply, smul_smul]

/-- The translates of `e` belong to the maximal atlas. -/
theorem translatedChart_mem_maximalAtlas [ContinuousSMul G X] (h : IsTranslatableChart G IG n e)
    (g : G) :
    letI := translatedChartedSpace e h.cover
    translatedChart e g ∈ maximalAtlas 𝓘(𝕜, F) n X :=
  letI := translatedChartedSpace e h.cover
  haveI := h.isManifold
  subset_maximalAtlas ⟨g, rfl⟩

/-- The chart `e` itself belongs to the maximal atlas. -/
theorem mem_maximalAtlas [ContinuousSMul G X] (h : IsTranslatableChart G IG n e) :
    letI := translatedChartedSpace e h.cover
    e ∈ maximalAtlas 𝓘(𝕜, F) n X := by
  let _ := translatedChartedSpace e h.cover
  have h1 : translatedChart e (1 : G) = e := by
    refine OpenPartialHomeomorph.ext _ _ (fun x => ?_) (fun z => ?_) ?_
    · rw [translatedChart_apply, inv_one, one_smul]
    · rw [translatedChart_symm_apply, one_smul]
    · ext x
      rw [mem_translatedChart_source, inv_one, one_smul]
  have h2 := h.translatedChart_mem_maximalAtlas (1 : G)
  rwa [h1] at h2

/-- The group `G` acts on the manifold with the translated charts by a `C^n` action. -/
theorem contMDiffSMul [ContinuousSMul G X] [ContMDiffMul IG n G]
    (h : IsTranslatableChart G IG n e) :
    letI := translatedChartedSpace e h.cover
    ContMDiffSMul IG 𝓘(𝕜, F) n G X := by
  let _ := translatedChartedSpace e h.cover
  have := h.isManifold
  refine ⟨fun ⟨g, x⟩ => ?_⟩
  obtain ⟨a, ha⟩ := h.cover x
  obtain ⟨b, hb⟩ := h.cover (g • x)
  -- The action in the charts translated by `a` and `b`.
  have hx : x ∈ (translatedChart e a).source := ha
  have h1 : ContMDiffAt (IG.prod 𝓘(𝕜, F)) (IG.prod 𝓘(𝕜, F)) n
      (fun p : G × X => (b⁻¹ * p.1 * a, translatedChart e a p.2)) (g, x) := by
    refine ContMDiffAt.prodMk ?_ ?_
    · exact (contMDiffAt_const.mul contMDiffAt_fst).mul contMDiffAt_const
    · exact (contMDiffAt_of_mem_maximalAtlas (h.translatedChart_mem_maximalAtlas a) hx).comp (g, x)
        contMDiffAt_snd
  have h2 : (b⁻¹ * g * a) • e.symm (translatedChart e a x) ∈ e.source := by
    rw [translatedChart_apply, e.left_inv ha, smul_smul, mul_inv_cancel_right, mul_smul]
    exact hb
  have h3 := (h.contMDiffAt ((translatedChart e a).map_source hx) h2).comp (g, x) h1
  have h4 := (contMDiffAt_symm_of_mem_maximalAtlas (h.translatedChart_mem_maximalAtlas b)
    (e.map_source h2)).comp (g, x) h3
  refine h4.congr_of_eventuallyEq ?_
  have hU : ∀ᶠ p : G × X in 𝓝 (g, x), p.2 ∈ (translatedChart e a).source :=
    continuous_snd.continuousAt.eventually_mem ((translatedChart e a).open_source.mem_nhds hx)
  have hV : ∀ᶠ p : G × X in 𝓝 (g, x), p.1 • p.2 ∈ (translatedChart e b).source :=
    (continuous_smul (M := G) (X := X)).continuousAt.eventually_mem
      ((translatedChart e b).open_source.mem_nhds hb)
  filter_upwards [hU, hV] with p hp hp'
  change p.1 • p.2 = (translatedChart e b).symm (e ((b⁻¹ * p.1 * a) •
    e.symm (translatedChart e a p.2)))
  have hp1 : a⁻¹ • p.2 ∈ e.source := hp
  rw [translatedChart_apply, e.left_inv hp1, smul_smul, mul_inv_cancel_right, mul_smul]
  exact ((translatedChart e b).left_inv hp').symm

end IsTranslatableChart

end Translated

section Unique

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {Y : Type*} [TopologicalSpace Y]

/-- If the identity is a `C^n` map in both directions between two `C^n` structures on `Y`, then the
two structures have the same maximal atlas. -/
theorem maximalAtlas_eq_of_contMDiff_id (c₁ c₂ : ChartedSpace H' Y)
    (h₁ : @IsManifold 𝕜 _ E' _ _ H' _ J n Y _ c₁) (h₂ : @IsManifold 𝕜 _ E' _ _ H' _ J n Y _ c₂)
    (h₁₂ : @ContMDiff 𝕜 _ E' _ _ H' _ J Y _ c₁ E' _ _ H' _ J Y _ c₂ n id)
    (h₂₁ : @ContMDiff 𝕜 _ E' _ _ H' _ J Y _ c₂ E' _ _ H' _ J Y _ c₁ n id) :
    @maximalAtlas 𝕜 _ E' _ _ H' _ J n Y _ c₁ = @maximalAtlas 𝕜 _ E' _ _ H' _ J n Y _ c₂ := by
  have key : ∀ (c c' : ChartedSpace H' Y), @IsManifold 𝕜 _ E' _ _ H' _ J n Y _ c →
      @IsManifold 𝕜 _ E' _ _ H' _ J n Y _ c' →
      @ContMDiff 𝕜 _ E' _ _ H' _ J Y _ c E' _ _ H' _ J Y _ c' n id →
      @ContMDiff 𝕜 _ E' _ _ H' _ J Y _ c' E' _ _ H' _ J Y _ c n id →
      ∀ e, e ∈ @maximalAtlas 𝕜 _ E' _ _ H' _ J n Y _ c →
        e ∈ @maximalAtlas 𝕜 _ E' _ _ H' _ J n Y _ c' := by
    intro c c' h h' hcc' hc'c e he
    have he' := (@mem_maximalAtlas_iff_contMDiffOn 𝕜 _ E' _ _ H' _ J Y _ c n h e).1 he
    refine (@mem_maximalAtlas_iff_contMDiffOn 𝕜 _ E' _ _ H' _ J Y _ c' n h' e).2 ⟨?_, ?_⟩
    · exact @ContMDiffOn.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c' c _ _ _ _ _ _
        he'.1 (@ContMDiff.contMDiffOn _ _ _ _ _ _ _ _ _ _ c' _ _ _ _ _ _ _ _ c _ _ _ hc'c)
          fun _ hx => hx
    · exact @ContMDiffOn.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c c' _ _ _ _ _
        (@ContMDiff.contMDiffOn _ _ _ _ _ _ _ _ _ _ c _ _ _ _ _ _ _ _ c' _ univ _ hcc') he'.2
          fun _ _ => mem_univ _
  exact Set.ext fun e => ⟨key c₁ c₂ h₁ h₂ h₁₂ h₂₁ e, key c₂ c₁ h₂ h₁ h₂₁ h₁₂ e⟩

/-- **Uniqueness of quotient structures.** Let `f : M → Y` be a surjective map from a `C^n` manifold
without boundary to a space `Y`. Two `C^n` structures on `Y`, with the same model, for which `f` is
a submersion have the same maximal atlas. -/
theorem maximalAtlas_eq_of_isSubmersion [I.Boundaryless] {f : M → Y} (hf : Function.Surjective f)
    (c₁ c₂ : ChartedSpace H' Y)
    (h₁ : @IsManifold 𝕜 _ E' _ _ H' _ J n Y _ c₁) (h₂ : @IsManifold 𝕜 _ E' _ _ H' _ J n Y _ c₂)
    (hf₁ : letI := c₁; IsSubmersion I J n f) (hf₂ : letI := c₂; IsSubmersion I J n f) :
    @maximalAtlas 𝕜 _ E' _ _ H' _ J n Y _ c₁ = @maximalAtlas 𝕜 _ E' _ _ H' _ J n Y _ c₂ := by
  have h₁' : @ContMDiff 𝕜 _ E _ _ H _ I M _ _ E' _ _ H' _ J Y _ c₁ n f :=
    letI := c₁; hf₁.contMDiff
  have h₂' : @ContMDiff 𝕜 _ E _ _ H _ I M _ _ E' _ _ H' _ J Y _ c₂ n f :=
    letI := c₂; hf₂.contMDiff
  exact maximalAtlas_eq_of_contMDiff_id c₁ c₂ h₁ h₂
    ((@IsSubmersion.contMDiff_comp_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c₁ _ _ _ _ _ _
      _ _ _ _ c₂ _ _ _ hf₁ hf le_rfl).1 h₂')
    ((@IsSubmersion.contMDiff_comp_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c₂ _ _ _ _ _ _
      _ _ _ _ c₁ _ _ _ hf₂ hf le_rfl).1 h₁')

/-- Let `f : M → Y` be a surjective local diffeomorphism of class `C^n`. The charts in the maximal
atlas of `Y` are the charts `e` of the space `Y` for which `e ∘ f` is a local diffeomorphism of
class `C^n` where it is defined. -/
theorem mem_maximalAtlas_iff_of_isLocalDiffeomorph [ChartedSpace H' Y] [IsManifold J n Y]
    {f : M → Y} (hf : Function.Surjective f) (hd : IsLocalDiffeomorph I J n f)
    (e : OpenPartialHomeomorph Y H') :
    e ∈ maximalAtlas J n Y ↔ ∀ x, f x ∈ e.source → IsLocalDiffeomorphAt I J n (e ∘ f) x := by
  rw [mem_maximalAtlas_iff_forall_isLocalDiffeomorphAt]
  refine ⟨fun h x hx => (hd x).comp _ _ (h _ hx), fun h y hy => ?_⟩
  obtain ⟨x, rfl⟩ := hf y
  exact (h x hy).of_comp_right (hd x)

/-- **Uniqueness of the structure on the base of a local diffeomorphism.** Two `C^n` structures on
`Y`, with the same model, for which a given surjective map `f : M → Y` is a local diffeomorphism of
class `C^n` have the same maximal atlas. -/
theorem maximalAtlas_eq_of_isLocalDiffeomorph {f : M → Y} (hf : Function.Surjective f)
    (c₁ c₂ : ChartedSpace H' Y)
    (h₁ : @IsManifold 𝕜 _ E' _ _ H' _ J n Y _ c₁) (h₂ : @IsManifold 𝕜 _ E' _ _ H' _ J n Y _ c₂)
    (hf₁ : letI := c₁; IsLocalDiffeomorph I J n f)
    (hf₂ : letI := c₂; IsLocalDiffeomorph I J n f) :
    @maximalAtlas 𝕜 _ E' _ _ H' _ J n Y _ c₁ = @maximalAtlas 𝕜 _ E' _ _ H' _ J n Y _ c₂ :=
  Set.ext fun e => ((letI := c₁; mem_maximalAtlas_iff_of_isLocalDiffeomorph hf hf₁ e).trans
    (letI := c₂; mem_maximalAtlas_iff_of_isLocalDiffeomorph hf hf₂ e).symm)

end Unique

end TopComb
