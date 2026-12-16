module

public import TopComb.TransformationGroups.CoveringHomotopy
public import TopComb.TransformationGroups.OrbitStructure
public import TopComb.CompactLie.LieBridge

/-!
# Chapter II, Section 7: the covering homotopy theorem

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Chapter II, Section 7: Theorem II.7.1 on `G`-spaces whose orbit space is a product with
the unit interval, Lemma II.7.2 on extending equivariant maps over fixed points, and the covering
homotopy theorem of Palais (Theorems II.7.3 and II.7.4).

Encodings. A Lie group is, as in Section 0.6, a group with a smooth structure `LieGroup I ∞ G`
modelled on a finite-dimensional real space `E`. `G`-spaces are Hausdorff spaces with a continuous
action, orbit spaces are `MulAction.orbitRel.Quotient` and `π : X → X/G` is
`Quotient.mk (orbitRel G X)`. A space "every open subspace of which is paracompact" is
`TopComb.HereditarilyParacompact`; the bare space `B` of Theorem II.7.4 is also Hausdorff, as
paracompact spaces are in the book. The set `𝒪_G` of orbit types is `OrbitType G`, the
orbit structure of a `G`-space is `TopComb.orbitStructure G`, and an orbit structure on a space
`Y` is a function `Y → OrbitType G` (see `ChapterI.lean`). The map
`X/G → Y/G` induced by an equivariant `f` is `TopComb.orbitSpaceMap f f.map_smul`, and the
pull-back `h*X` of `X` along `h : B → X/G` is `TopComb.Pullback h`, with projections
`Pullback.fst h : h*X → B` and `Pullback.snd h : h*X → X`.

Products with the unit interval `I` are written out, with `G` acting on the first factor only:
an equivalence `W ≈ X × I` of `G`-spaces is a homeomorphism `φ : W ≃ₜ X × unitInterval` with
`φ(g w) = (g φ(w)₁, φ(w)₂)`, and an equivariant homotopy is a map `F : X × I → Y` with
`F(g x, t) = g F(x, t)`. `F` covers `F' : X/G × I → Y/G` when `π(F(x, t)) = F'(π(x), t)`, and a
homotopy `F'` preserves the orbit structure when each `F'(·, t)` does. In Theorem II.7.1,
`π⁻¹(Y × {0})` is the invariant set `TopComb.levelZero e = {w | (e(π(w)))₂ = 0}` for the
homeomorphism `e : W/G ≃ₜ Y × I`. In Lemma II.7.2, `G` is any compact group, the fixed point set
`X^G` is `MulAction.fixedPoints G X`, and `X − X^G` is the subspace
`{x : X // x ∉ fixedPoints G X}`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopComb

open scoped ContDiff

universe u v w

namespace CompactTransformationGroups

section LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  {G : Type u} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]

include I

/-- **Theorem II.7.1** (p. 93). Let `Y` be a space every open subspace of which is paracompact,
and let `G` be a compact Lie group. Let `W` be a `G`-space with orbit space `W/G ≈ Y × I` such
that the orbit structure is the composition of the projection `Y × I → Y` with an orbit structure
`τ : Y → 𝒪_G` (that is, the orbit types are constant on each `{y} × I`). Then there are a
`G`-space `X` with `X/G ≈ Y`, with orbit structure `τ`, and an equivalence `φ : W → X × I` of
`G`-spaces (`G` acting trivially on `I`) commuting with the maps to `Y × I`. Moreover, `X` can be
taken to be `π⁻¹(Y × {0})` and `φ` restricted to it the inclusion `x ↦ (x, 0)`. -/
theorem theorem_II_7_1 [CompactSpace G] {W : Type v} [TopologicalSpace W] [T2Space W]
    [MulAction G W] [ContinuousSMul G W] {Y : Type w} [TopologicalSpace Y]
    (hY : HereditarilyParacompact Y) (e : orbitRel.Quotient G W ≃ₜ Y × unitInterval)
    (τ : Y → OrbitType G) (hτ : ∀ q, orbitStructure G q = τ (e q).1) :
    (∃ (X : Type v) (_ : TopologicalSpace X) (_ : T2Space X) (_ : MulAction G X)
      (_ : ContinuousSMul G X) (eX : orbitRel.Quotient G X ≃ₜ Y)
      (φ : W ≃ₜ X × unitInterval), (∀ q, orbitStructure G q = τ (eX q)) ∧
        (∀ (g : G) w, φ (g • w) = (g • (φ w).1, (φ w).2)) ∧
        ∀ w, e (Quotient.mk _ w) = (eX (Quotient.mk _ (φ w).1), (φ w).2)) ∧
    ∃ (eX : orbitRel.Quotient G (levelZero e) ≃ₜ Y) (φ : W ≃ₜ levelZero e × unitInterval),
      (∀ q, orbitStructure G q = τ (eX q)) ∧
      (∀ (g : G) w, φ (g • w) = (g • (φ w).1, (φ w).2)) ∧
      (∀ w, e (Quotient.mk _ w) = (eX (Quotient.mk _ (φ w).1), (φ w).2)) ∧
      ∀ x : levelZero e, φ x = (x, 0) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  obtain ⟨φ, hφG, hφe, hφ0⟩ := exists_homeomorph_levelZero_prod hG hY e fun x x' h => by
    rw [← orbitStructure_mk, ← orbitStructure_mk, hτ, hτ]
    exact congrArg τ h
  let eX := levelZeroOrbitHomeomorph e (fun w => (φ w).1) (continuous_fst.comp φ.continuous)
    (fun g w => by rw [hφG]) (fun x => by rw [hφ0]) fun w => (congrArg Prod.fst (hφe w)).symm
  have hstr : ∀ q, orbitStructure G q = τ (eX q) := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
    rw [orbitStructure_mk, orbitTypeOf, SubMulAction.stabilizer_of_subMul, ← orbitTypeOf,
      ← orbitStructure_mk, hτ]
    rfl
  have hcomm : ∀ w, e (Quotient.mk _ w) = (eX (Quotient.mk _ (φ w).1), (φ w).2) := hφe
  exact ⟨⟨levelZero e, inferInstance, inferInstance, inferInstance, inferInstance, eX, φ, hstr,
    hφG, hcomm⟩, eX, φ, hstr, hφG, hcomm, hφ0⟩

end LieGroup

section Lemma

/-- **Lemma II.7.2** (p. 96). Let `G` be compact, `X`, `Y` `G`-spaces, `φ : X − X^G → Y` an
equivariant map and `ψ : X/G → Y/G` a map with `ψ(X^G/G) ⊆ Y^G/G` and `π_Y ∘ φ = ψ ∘ π_X` on
`X − X^G`. Extend `φ` to `X` by `φ(x) = π_Y⁻¹ ψ π_X(x)` for `x ∈ X^G` (the unique point of `Y^G`
over `ψ(π_X(x))`). Then this extension is continuous. -/
theorem lemma_II_7_2 {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] [IsTopologicalGroup G] [T2Space G] [T2Space X] [ContinuousSMul G X]
    [CompactSpace G] {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MulAction G Y]
    [ContinuousSMul G Y] (φ : C({x : X // x ∉ fixedPoints G X}, Y))
    (_hφ : ∀ (g : G) (x y : {x : X // x ∉ fixedPoints G X}), (y : X) = g • (x : X) → φ y = g • φ x)
    (ψ : C(orbitRel.Quotient G X, orbitRel.Quotient G Y))
    (hψ : ψ '' (Quotient.mk (orbitRel G X) '' fixedPoints G X) ⊆
      Quotient.mk (orbitRel G Y) '' fixedPoints G Y)
    (hcomm : ∀ x : {x : X // x ∉ fixedPoints G X},
      Quotient.mk (orbitRel G Y) (φ x) = ψ (Quotient.mk (orbitRel G X) (x : X))) :
    (∃! Φ : X → Y, (∀ x : {x : X // x ∉ fixedPoints G X}, Φ x = φ x) ∧
        ∀ x ∈ fixedPoints G X, Φ x ∈ fixedPoints G Y ∧
          Quotient.mk (orbitRel G Y) (Φ x) = ψ (Quotient.mk (orbitRel G X) x)) ∧
      ∀ Φ : X → Y, (∀ x : {x : X // x ∉ fixedPoints G X}, Φ x = φ x) →
        (∀ x ∈ fixedPoints G X, Φ x ∈ fixedPoints G Y ∧
          Quotient.mk (orbitRel G Y) (Φ x) = ψ (Quotient.mk (orbitRel G X) x)) →
        Continuous Φ := by
  classical
  refine ⟨?_, fun Φ hΦ hfix => ?_⟩
  · -- Over a fixed orbit there is a point of `Y^G`, and only one.
    have hex : ∀ x ∈ fixedPoints G X, ∃ y ∈ fixedPoints G Y,
        Quotient.mk (orbitRel G Y) y = ψ (Quotient.mk (orbitRel G X) x) := fun x hx =>
      hψ (mem_image_of_mem _ (mem_image_of_mem _ hx))
    have huniq : ∀ y ∈ fixedPoints G Y, ∀ y' ∈ fixedPoints G Y,
        Quotient.mk (orbitRel G Y) y = Quotient.mk (orbitRel G Y) y' → y = y' := by
      intro y hy y' _ hyy'
      obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hyy'.symm))
      exact (hy g).symm
    refine ⟨fun x => if hx : x ∈ fixedPoints G X then (hex x hx).choose else φ ⟨x, hx⟩,
      ⟨fun x => by simp only [x.2, ↓reduceDIte], fun x hx => by
        simp only [hx, ↓reduceDIte]
        exact (hex x hx).choose_spec⟩, fun Φ ⟨hΦ, hfix⟩ => funext fun x => ?_⟩
    by_cases hx : x ∈ fixedPoints G X
    · simp only [hx, ↓reduceDIte]
      exact huniq _ (hfix x hx).1 _ (hex x hx).choose_spec.1
        ((hfix x hx).2.trans (hex x hx).choose_spec.2.symm)
    · simp only [hx, ↓reduceDIte]
      exact hΦ ⟨x, hx⟩
  · have hcont : ContinuousOn Φ (fixedPoints G X)ᶜ := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact φ.continuous.congr fun x => (hΦ x).symm
    refine continuous_of_fixedPoints hcont ψ.continuous (fun x => ?_) fun x hx => (hfix x hx).1
    by_cases hx : x ∈ fixedPoints G X
    · exact (hfix x hx).2
    · rw [hΦ ⟨x, hx⟩]
      exact hcomm ⟨x, hx⟩

end Lemma

section LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  {G : Type u} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]

include I

/-- **Theorem II.7.3** (p. 97), the covering homotopy theorem of Palais. Let `G` be a compact Lie
group and let `X` and `Y` be `G`-spaces. Assume that every open subspace of `X/G` is paracompact.
Let `f : X → Y` be equivariant and let `f' : X/G → Y/G` be the induced map. Let
`F' : X/G × I → Y/G` be a homotopy which preserves the orbit structure and starts at `f'`. Then
there exists an equivariant homotopy `F : X × I → Y` covering `F'` and starting at `f`. Moreover,
any two such liftings of `F'` differ by composition with a self-equivalence of `X × I` covering
the identity on `X/G × I` and equal to the identity on `X × {0}`. -/
theorem theorem_II_7_3 [CompactSpace G] {X : Type*} [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [MulAction G Y] [ContinuousSMul G Y] (hX : HereditarilyParacompact (orbitRel.Quotient G X))
    (f : EquivariantMap G X Y)
    (F' : C(orbitRel.Quotient G X × unitInterval, orbitRel.Quotient G Y))
    (hF' : ∀ q t, orbitStructure G (F' (q, t)) = orbitStructure G q)
    (hF'0 : ∀ q, F' (q, 0) = orbitSpaceMap f f.map_smul q) :
    (∃ F : C(X × unitInterval, Y), (∀ (g : G) x t, F (g • x, t) = g • F (x, t)) ∧
      (∀ x t, Quotient.mk (orbitRel G Y) (F (x, t)) = F' (Quotient.mk _ x, t)) ∧
      ∀ x, F (x, 0) = f x) ∧
    ∀ F₁ F₂ : C(X × unitInterval, Y), (∀ (g : G) x t, F₁ (g • x, t) = g • F₁ (x, t)) →
      (∀ x t, Quotient.mk (orbitRel G Y) (F₁ (x, t)) = F' (Quotient.mk _ x, t)) →
      (∀ x, F₁ (x, 0) = f x) → (∀ (g : G) x t, F₂ (g • x, t) = g • F₂ (x, t)) →
      (∀ x t, Quotient.mk (orbitRel G Y) (F₂ (x, t)) = F' (Quotient.mk _ x, t)) →
      (∀ x, F₂ (x, 0) = f x) →
      ∃ ψ : X × unitInterval ≃ₜ X × unitInterval,
        (∀ (g : G) x t, ψ (g • x, t) = (g • (ψ (x, t)).1, (ψ (x, t)).2)) ∧
        (∀ x t, Quotient.mk (orbitRel G X) (ψ (x, t)).1 = Quotient.mk _ x ∧ (ψ (x, t)).2 = t) ∧
        (∀ x, ψ (x, 0) = (x, 0)) ∧ ∀ p, F₂ p = F₁ (ψ p) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  exact ⟨exists_covering_homotopy hG hX f F' hF' hF'0,
    fun F₁ F₂ => exists_homeomorph_of_covering_homotopy hG hX f F' hF' hF'0 F₁ F₂⟩

/-- **Theorem II.7.4** (p. 98). Let `G` be a compact Lie group and let `Y` be a `G`-space. Let
`B` be a space, every open subspace of which is paracompact, with a given orbit structure
`τ : B → 𝒪_G`. If `f₀` and `f₁` are homotopic maps of `B` into `Y/G`, by a homotopy which
preserves the orbit structure, then the pull-backs `f₀*Y` and `f₁*Y` are equivalent by an
equivalence which preserves the orbit map onto `B`. -/
theorem theorem_II_7_4 [CompactSpace G] {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [MulAction G Y] [ContinuousSMul G Y] {B : Type*} [TopologicalSpace B] [T2Space B]
    (hB : HereditarilyParacompact B) (τ : B → OrbitType G)
    {f₀ f₁ : C(B, orbitRel.Quotient G Y)} (H : ContinuousMap.Homotopy f₀ f₁)
    (hH : ∀ t b, orbitStructure G (H (t, b)) = τ b) :
    ∃ Θ : EquivariantHomeomorph G (Pullback f₀) (Pullback f₁),
      ∀ p, Pullback.fst f₁ (Θ p) = Pullback.fst f₀ p :=
  exists_equivariantHomeomorph_pullback_of_homotopy (isFiniteDimRealLieGroup_of_lieGroup I G) hB
    τ H hH

end LieGroup

end CompactTransformationGroups
