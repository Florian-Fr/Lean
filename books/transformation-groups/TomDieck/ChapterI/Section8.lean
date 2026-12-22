module

public import TopComb.TransformationGroups.PrincipalBundleMaps
public import TopComb.TransformationGroups.TwistedRealBundles
public import TopComb.TransformationGroups.TwistedBundleNumerable

/-!
# Chapter I, Section 8: principal bundles and twisted bundles

Statements (8.1)–(8.10) of Section 8 of Chapter I of T. tom Dieck, *Transformation Groups*
(pp. 54–58). The book writes the action of the structure group on a principal bundle from the
right; here it acts from the left (a right action `e g` is the left action `g⁻¹ e`). A
`G`-principal bundle `p : E → B` ((8.1), (8.2)) is `TopComb.HasEquivariantCharts G p`: `p` is
continuous and every point of `B` lies in the domain `U` of a chart `G × U ≅ p⁻¹(U)` over `U` with
`φ(g k, u) = g φ(k, u)`. Surjectivity of `p`, freeness of the action, `p(g e) = p(e)` and the
homeomorphism `E/G ≅ B` of p. 55 (`TopComb.HasEquivariantCharts.orbitHomeomorph`) follow.

The set `C(E) = {(x, g x)}` of p. 55 is `TopComb.translationDomain G E` and the translation function
`τ_E : C(E) → G`, `(x, g x) ↦ g`, is `TopComb.translationFunction`. The induced bundle of (8.5) is
`TopComb.InducedBundle p f = {(c, x) | f c = p x}` with projection `TopComb.InducedBundle.proj`.

For a continuous action by automorphisms `α : Γ →* MulAut G`, `TopComb.IsTwistedBundle α p` is a
`(Γ, α, G)`-bundle. Mathlib writes the semidirect product in the order `G ⋊[α] Γ`. With the
left action convention, a stabilizer is the graph `{(t(λ)⁻¹, λ)}` for a continuous crossed map
`t` (`TopComb.TwistedCocycle`). On p. 58 local triviality is
`TopComb.IsTwistedBundle.IsLocallyTrivial`, using bundle maps to local objects over invariant
open sets. The countable version of numerability uses a locally finite invariant partition
of unity and maps to the disjoint union of the local objects
(`TopComb.IsTwistedBundle.IsNumerable`).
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

open TopComb.TwistedBundle

section Twisted

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {α : Γ →* MulAut G}

/-- **Definition I.(8.7)** (pp. 56–57). On a twisted bundle the semidirect product is a
topological group acting continuously by `(g,γ) x = g • (γ • x)`. The projection intertwines
this action with the action through `Γ`. -/
theorem definition_I_8_7 {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [MulAction G X] [MulAction Γ X] [MulAction Γ B] {p : X → B} (h : IsTwistedBundle α p) :
    letI := h.action
    IsTopologicalGroup (G ⋊[α] Γ) ∧ ContinuousSMul (G ⋊[α] Γ) X ∧
      ∀ (a : G ⋊[α] Γ) (x : X), a • x = a.left • (a.right • x) ∧ p (a • x) = a.right • p x :=
  ⟨TwistedBundle.isTopologicalGroup h.continuous_aut, h.continuousSMul_action,
    fun a x => ⟨rfl, h.proj_action a x⟩⟩

/-- **Example I.(8.8)** (p. 57). A unitary principal bundle with involutions is twisted for
complex conjugation precisely when the associated bundle admits the Real structure
`[v,x] ↦ [conj(v),τ x]` over the base involution. -/
theorem example_I_8_8 {n : ℕ} {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [MulAction (Matrix.unitaryGroup (Fin n) ℂ) X]
    [MulAction (Multiplicative (ZMod 2)) X] [MulAction (Multiplicative (ZMod 2)) B]
    [ContinuousSMul (Multiplicative (ZMod 2)) X] [ContinuousSMul (Multiplicative (ZMod 2)) B]
    {p : X → B} (hp : HasEquivariantCharts (Matrix.unitaryGroup (Fin n) ℂ) p) :
    letI := unitaryAction n
    let τ := Multiplicative.ofAdd (1 : ZMod 2)
    let A := TauCeti.BalancedProduct (Matrix.unitaryGroup (Fin n) ℂ) (Fin n → ℂ) X
    let q := balancedProj (Matrix.unitaryGroup (Fin n) ℂ) (Fin n → ℂ) p
    IsTwistedBundle (conjAction n) p ↔
      ∃ F : C(A, A), Function.Involutive F ∧ (∀ z, q (F z) = τ • q z) ∧
        ∀ (v : Fin n → ℂ) (x : X),
          F (TauCeti.BalancedProduct.mk (Matrix.unitaryGroup (Fin n) ℂ) v x) =
            TauCeti.BalancedProduct.mk (Matrix.unitaryGroup (Fin n) ℂ) (star v) (τ • x) :=
  isTwistedBundle_iff_realAssociated hp

/-- **Local objects** (p. 57). The stabilizer of a point over the identity coset is the
graph of a crossed map. Sending the identity coset to the chosen point identifies the graph
model with the given bundle by an equivariant homeomorphism over the orbit. -/
theorem localObject_graph {Λ : Subgroup Γ} {X : Type*} [TopologicalSpace X] [MulAction G X]
    [MulAction Γ X] {p : X → Γ ⧸ Λ} (h : IsTwistedBundle α p) {x : X}
    (hx : p x = ((1 : Γ) : Γ ⧸ Λ)) :
    letI := h.action
    ∃ t : TwistedCocycle α Λ, stabilizer (G ⋊[α] Γ) x = t.graph ∧
      ∃ e : ((G ⋊[α] Γ) ⧸ t.graph) ≃ₜ X,
        (∀ a : G ⋊[α] Γ, e (a : (G ⋊[α] Γ) ⧸ t.graph) = a • x) ∧
        (∀ z, p (e z) = t.proj z) ∧ (∀ (a : G ⋊[α] Γ) z, e (a • z) = a • e z) :=
  h.exists_graphHomeomorph hx

omit [IsTopologicalGroup Γ] in
/-- **Lemma I.(8.9)** (p. 57). For `Γ` compact Lie, `Λ` closed and `t : Λ → G` a continuous
crossed map with closed graph, the projection from the graph quotient to `Γ/Λ` is a locally
trivial principal `G`-bundle and defines a local object. -/
theorem lemma_I_8_9 [CompactSpace Γ] (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hα : Continuous fun z : Γ × G => α z.1 z.2)
    {Λ : Subgroup Γ} (hΛ : IsClosed (Λ : Set Γ)) (t : TwistedCocycle α Λ)
    (ht : IsClosed (t.graph : Set (G ⋊[α] Γ))) : t.IsLocalObject :=
  t.isLocalObject_of_isClosed_graph hΓ hα hΛ ht

/-- **Proposition I.(8.10)** (p. 58). For compact Lie `Γ` and `G` and completely regular
Hausdorff total space, the twisted bundle is locally trivial as a `(Γ,α,G)`-bundle. -/
theorem proposition_I_8_10 [CompactSpace Γ] [CompactSpace G]
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] [CompletelyRegularSpace X] [T2Space X]
    [MulAction G X] [MulAction Γ X] [MulAction Γ B] {p : X → B} (h : IsTwistedBundle α p) :
    h.IsLocallyTrivial :=
  h.isLocallyTrivial hΓ hG

end Twisted

end TomDieck
