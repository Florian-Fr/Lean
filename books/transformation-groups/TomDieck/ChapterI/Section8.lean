module

public import TopComb.TransformationGroups.PrincipalBundleMaps

/-!
# Chapter I, Section 8: bundles (the point-set part)

Statements (8.1)–(8.6) of Section 8 of Chapter I of T. tom Dieck, *Transformation Groups*
(pp. 54–56). The book writes the action of the structure group on a principal bundle from the
right; here it acts from the left (a right action `e g` is the left action `g⁻¹ e`). A
`G`-principal bundle `p : E → B` ((8.1), (8.2)) is `TopComb.HasEquivariantCharts G p`: `p` is
continuous and every point of `B` lies in the domain `U` of a chart `G × U ≅ p⁻¹(U)` over `U` with
`φ(g k, u) = g φ(k, u)`. Surjectivity of `p`, freeness of the action, `p(g e) = p(e)` and the
homeomorphism `E/G ≅ B` of p. 55 (`TopComb.HasEquivariantCharts.orbitHomeomorph`) follow.

The set `C(E) = {(x, g x)}` of p. 55 is `TopComb.translationDomain G E` and the translation function
`τ_E : C(E) → G`, `(x, g x) ↦ g`, is `TopComb.translationFunction`. The induced bundle of (8.5) is
`TopComb.InducedBundle p f = {(c, x) | f c = p x}` with projection `TopComb.InducedBundle.proj`.
-/

@[expose] public section

open Set Topology MulAction TopComb

namespace TomDieck

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Proposition I.(8.3)** (p. 55). The translation function `τ_E : C(E) → G` of the total space
of a locally trivial principal bundle is continuous. -/
theorem proposition_I_8_3 {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
    {p : E → B} (hp : HasEquivariantCharts G p) :
    Continuous (translationFunction (G := G) (E := E)) :=
  hp.continuous_translationFunction

/-- **Proposition I.(8.4)** (pp. 55–56). Let `X` and `Y` be free `G`-spaces with maps `p : X → B`
and `q : Y → B` inducing homeomorphisms `X/G ≅ B ≅ Y/G`, and let `f : X → Y` be a `G`-map with
`q ∘ f = p`. If the translation function `τ_Y` is continuous, then `f` is a `G`-homeomorphism. -/
theorem proposition_I_8_4 {X Y B : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] [MulAction G X] [MulAction G Y] [ContinuousSMul G X] {p : X → B}
    {q : Y → B} (hp : ∃ e : orbitRel.Quotient G X ≃ₜ B, ∀ x, e (Quotient.mk _ x) = p x)
    (hq : ∃ e : orbitRel.Quotient G Y ≃ₜ B, ∀ y, e (Quotient.mk _ y) = q y)
    (hY : ∀ (g : G) (y : Y), g • y = y → g = 1) (f : EquivariantMap G X Y)
    (hf : ∀ x, q (f x) = p x) (hτ : Continuous (translationFunction (G := G) (E := Y))) :
    IsHomeomorph f :=
  isHomeomorph_of_continuous_translationFunction hp hq hY f hf hτ

omit [IsTopologicalGroup G] in
/-- **Display I.(8.5)** (p. 56). For a principal bundle `p : X → B` and a map `f : C → B`, the
induced bundle `Y = {(c, x) | f c = p x} → C` is a principal bundle. -/
theorem display_I_8_5 {X B C : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace C] [MulAction G X] {p : X → B} (hp : HasEquivariantCharts G p) {f : C → B}
    (hf : Continuous f) :
    letI := InducedBundle.mulAction (f := f) hp.proj_smul
    HasEquivariantCharts G (InducedBundle.proj : InducedBundle p f → C) :=
  hp.inducedBundle hf

/-- **Proposition I.(8.6)** (p. 56). Let `q : Y → C` and `p : X → B` be principal bundles and
`F : Y → X` a bundle map over `f : C → B`. Then `Y` is canonically isomorphic to the induced
bundle `X* = f*X`: the map `y ↦ (q y, F y)` is a `G`-homeomorphism `Y → X*`. -/
theorem proposition_I_8_6 {X B Y C : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace Y] [TopologicalSpace C] [MulAction G X] [MulAction G Y] {p : X → B}
    (hp : HasEquivariantCharts G p) {q : Y → C} (hq : HasEquivariantCharts G q) {f : C → B}
    (hf : Continuous f) (F : EquivariantMap G Y X) (hF : ∀ y, p (F y) = f (q y)) :
    letI := InducedBundle.mulAction (f := f) hp.proj_smul
    ∃ Φ : EquivariantMap G Y (InducedBundle p f), (∀ y, InducedBundle.proj (Φ y) = q y ∧
      InducedBundle.toTotal (Φ y) = F y) ∧ IsHomeomorph Φ :=
  hp.isHomeomorph_toInducedBundle hq hf F hF

end TomDieck
