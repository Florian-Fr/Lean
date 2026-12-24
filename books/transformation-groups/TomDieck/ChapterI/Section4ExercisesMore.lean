module

public import TopComb.TransformationGroups.FoundationExercises.PointedExponential

/-!
# Chapter I, Section 4: exercises on mapping spaces

Exercises 7 and 12 of (4.14) in Chapter I of T. tom Dieck, *Transformation Groups* (pp. 36–37).

* For `G`-spaces `Y`, `Z` the space `C(Y, Z)` is `TopComb.ConjugationMaps G Y Z`, the continuous
  maps with the compact-open topology and the action `(g f)(y) = g f(g⁻¹ y)`. For pointed `G`-spaces
  `(Y, y₀)`, `(Z, z₀)`, given with proofs `hy₀`, `hz₀` that the base points are fixed, the space
  `C⁰(Y, Z)` of the pointed maps is `TopComb.PointedMaps hy₀ hz₀`; its base point is the constant
  map `TopComb.PointedMaps.const`.
* The space `C_G(X, Y)` is `EquivariantMap G X Y` with the subspace topology of the compact-open
  topology. The notation for induction, smash products and homotopy sets is that of
  `TomDieck.ChapterI.Section4`.
-/

@[expose] public section

open Set Topology MulAction TopComb TopComb.TwistedProduct

namespace TomDieck

section Homotopy

variable {G X Y Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G X] [MulAction G Y] [MulAction G Z] [ContinuousSMul G X] [ContinuousSMul G Y]
  [ContinuousSMul G Z] [LocallyCompactSpace Y]

/-- **Exercise I.(4.14).7** (pp. 36–37). Let `(X, x₀)`, `(Y, y₀)`, `(Z, z₀)` be pointed `G`-spaces,
where `G` and `Y` are locally compact. Then `X ∧ Y` and the space `C⁰(Y, Z)` of the pointed maps,
with the action `(g f)(y) = g f(g⁻¹ y)`, are `G`-spaces, and there is a bijection
`[X ∧ Y, Z]⁰_G ≅ [X, C⁰(Y, Z)]⁰_G`. It sends the class of `F` to the class of
`x ↦ (y ↦ F(x ∧ y))`, and every pointed `G`-map `X → C⁰(Y, Z)` arises in this way from a unique
pointed `G`-map `F`. (The book also assumes `X` and `Y` to be Hausdorff spaces.) -/
theorem exercise_I_4_14_7 {x₀ : X} {y₀ : Y} {z₀ : Z} (hx₀ : ∀ g : G, g • x₀ = x₀)
    (hy₀ : ∀ g : G, g • y₀ = y₀) (hz₀ : ∀ g : G, g • z₀ = z₀) :
    ContinuousSMul G (Smash hx₀ hy₀) ∧ ContinuousSMul G (PointedMaps hy₀ hz₀) ∧
      (∀ (g : G) (f : PointedMaps hy₀ hz₀) (y : Y), (g • f) y = g • f (g⁻¹ • y)) ∧
      ∃ (Φ : PointedEquivariantMap G (Smash hx₀ hy₀) Z Smash.base z₀ ≃
          PointedEquivariantMap G X (PointedMaps hy₀ hz₀) x₀ PointedMaps.const)
        (e : PointedEquivariantHomotopyClasses G (Smash hx₀ hy₀) Z Smash.base z₀ ≃
          PointedEquivariantHomotopyClasses G X (PointedMaps hy₀ hz₀) x₀ PointedMaps.const),
        (∀ F x y, (Φ F).1 x y = F.1 (Smash.mk x y)) ∧
          ∀ F, e (PointedEquivariantHomotopyClasses.mk F) =
            PointedEquivariantHomotopyClasses.mk (Φ F) :=
  ⟨inferInstance, inferInstance, fun _ _ _ => rfl, pointedExpEquiv hx₀ hy₀ hz₀,
    pointedExpClasses hx₀ hy₀ hz₀, fun _ _ _ => rfl, fun _ => rfl⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [ContinuousSMul G X]
  [ContinuousSMul G Y] [ContinuousSMul G Z] in
/-- **Exercise I.(4.14).7**, naturality (p. 37). The bijection of `exercise_I_4_14_7` is
`TopComb.pointedExpClasses`. For pointed `G`-maps `f : X' → X`, `u : Y' → Y` and `h : Z → Z'` it
takes the map `[X ∧ Y, Z]⁰_G → [X' ∧ Y', Z']⁰_G`, `F ↦ h ∘ F ∘ (f ∧ u)`, to the map
`[X, C⁰(Y, Z)]⁰_G → [X', C⁰(Y', Z')]⁰_G`, `φ ↦ C⁰(u, h) ∘ φ ∘ f`, where
`C⁰(u, h)(w) = h ∘ w ∘ u`. -/
theorem exercise_I_4_14_7_natural {X' Y' Z' : Type*} [TopologicalSpace X'] [TopologicalSpace Y']
    [TopologicalSpace Z'] [MulAction G X'] [MulAction G Y'] [MulAction G Z']
    [ContinuousConstSMul G Y] [ContinuousConstSMul G Z] [ContinuousConstSMul G Y']
    [ContinuousConstSMul G Z'] [LocallyCompactSpace Y'] {x₀ : X} {y₀ : Y} {z₀ : Z} {x₀' : X'}
    {y₀' : Y'} {z₀' : Z'} (hx₀ : ∀ g : G, g • x₀ = x₀) (hy₀ : ∀ g : G, g • y₀ = y₀)
    (hz₀ : ∀ g : G, g • z₀ = z₀) (hx₀' : ∀ g : G, g • x₀' = x₀') (hy₀' : ∀ g : G, g • y₀' = y₀')
    (hz₀' : ∀ g : G, g • z₀' = z₀') (f : PointedEquivariantMap G X' X x₀' x₀)
    (u : PointedEquivariantMap G Y' Y y₀' y₀) (h : PointedEquivariantMap G Z Z' z₀ z₀')
    (c : PointedEquivariantHomotopyClasses G (Smash hx₀ hy₀) Z Smash.base z₀) :
    pointedExpClasses hx₀' hy₀' hz₀'
          (pointedPostcomp h (pointedPrecomp (smashPair hx₀ hx₀' hy₀ hy₀' f u) c)) =
        pointedPostcomp (PointedMaps.map hy₀ hy₀' hz₀ hz₀' u h)
          (pointedPrecomp f (pointedExpClasses hx₀ hy₀ hz₀ c)) ∧
      (∀ x y, (smashPair hx₀ hx₀' hy₀ hy₀' f u).1 (Smash.mk x y) = Smash.mk (f.1 x) (u.1 y)) ∧
      ∀ w y, (PointedMaps.map hy₀ hy₀' hz₀ hz₀' u h).1 w y = h.1 (w (u.1 y)) :=
  ⟨pointedExpClasses_natural hx₀ hx₀' hy₀ hy₀' hz₀ hz₀' f u h c, fun _ _ => rfl, fun _ _ => rfl⟩

omit [LocallyCompactSpace G] [ContinuousSMul G X] in
/-- **Exercise I.(4.14).7**, the statement for unpointed spaces (p. 37). Let `X`, `Y`, `Z` be
`G`-spaces, where `Y` is locally compact. Then `C(Y, Z)` with the action `(g f)(y) = g f(g⁻¹ y)` is
a `G`-space, and there is a bijection `[X × Y, Z]_G ≅ [X, C(Y, Z)]_G`, which sends the class of `F`
to the class of `x ↦ (y ↦ F(x, y))`. It is natural: for `G`-maps `f : X' → X`, `u : Y' → Y` and
`h : Z → Z'` the class of `h ∘ F ∘ (f × u)` corresponds to the class of
`x' ↦ h ∘ F(f(x'), -) ∘ u`. -/
theorem exercise_I_4_14_7_unpointed :
    ContinuousSMul G (ConjugationMaps G Y Z) ∧
      (∀ (g : G) (f : ConjugationMaps G Y Z) (y : Y), (g • f) y = g • f (g⁻¹ • y)) ∧
      ∃ e : EquivariantHomotopyClasses G (X × Y) Z ≃
          EquivariantHomotopyClasses G X (ConjugationMaps G Y Z),
        (∀ F, e (EquivariantHomotopyClasses.mk F) =
          EquivariantHomotopyClasses.mk (curryEquivariant F)) ∧
        (∀ (F : EquivariantMap G (X × Y) Z) x y, curryEquivariant F x y = F (x, y)) ∧
        ∀ {X' Y' Z' : Type*} [TopologicalSpace X'] [TopologicalSpace Y'] [TopologicalSpace Z']
          [MulAction G X'] [MulAction G Y'] [MulAction G Z'] [ContinuousSMul G Y']
          [ContinuousSMul G Z'] [LocallyCompactSpace Y'] (f : EquivariantMap G X' X)
          (u : EquivariantMap G Y' Y) (h : EquivariantMap G Z Z') c,
          curryHomotopyClasses ((c.precomp (prodEquivariant f u)).postcomp h) =
            ((e c).precomp f).postcomp (ConjugationMaps.map u h) :=
  ⟨inferInstance, fun _ _ _ => rfl, curryHomotopyClasses, fun _ => rfl, fun _ _ _ => rfl,
    fun f u h c => curryHomotopyClasses_natural f u h c⟩

end Homotopy

section MappingSpaces

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}

/-- **Exercise I.(4.14).12** (p. 37), the bijection (4.3). Let `X` be an `H`-space and `Y` a
`G`-space. The bijection `C_G(G ×_H X, Y) → C_H(X, res Y)`, `F ↦ (x ↦ F [e, x])`, is continuous for
the compact-open topologies. It is a homeomorphism in each of the following cases:

* `X` is locally compact;
* `X` is a Hausdorff space and `H` is compact;
* `X` is a Hausdorff space, and `G → G/H` has a local section at `eH` (for instance, `G` is a
  compact Lie group and `H` is closed) or `H` is open. -/
theorem exercise_I_4_14_12_induction {X : Type*} [TopologicalSpace X] [MulAction H X]
    [ContinuousSMul H X] {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] :
    ∃ e : EquivariantMap G (TwistedProduct H X) Y ≃ EquivariantMap H X Y,
      (∀ F x, e F x = F (mk 1 x)) ∧ Continuous e ∧
        (LocallyCompactSpace X → IsHomeomorph e) ∧
        (T2Space X → IsCompact (H : Set G) → IsHomeomorph e) ∧
        (T2Space X → HasLocalSection H ∨ IsOpen (H : Set G) → IsHomeomorph e) := by
  refine ⟨inductionEquiv, fun _ _ => rfl, continuous_restrictInduction, fun _ => ?_, fun _ hH => ?_,
    fun _ hs => ?_⟩
  · exact inductionHomeomorphOfLocallyCompact.isHomeomorph
  · have : CompactSpace H := isCompact_iff_compactSpace.1 hH
    exact inductionHomeomorphOfCompactSubgroup.isHomeomorph
  · exact (inductionHomeomorphOfLocalSection (hs.elim id hasLocalSection_of_isOpen)).isHomeomorph

omit [IsTopologicalGroup G] in
/-- **Exercise I.(4.14).12** (p. 37), the bijection (4.11). Let `X` be an `H`-space and `Y` a
`G`-space, and let `m_H^G X = Top_H(G, X)` have the topology of pointwise convergence, which for a
subgroup `H` of finite index is the topology of (4.10). The bijection
`C_G(Y, m_H^G X) → C_H(res Y, X)`, `F ↦ (y ↦ F(y)(e))`, is a homeomorphism for the compact-open
topologies, if `Y` is a Hausdorff space or locally compact. -/
theorem exercise_I_4_14_12_coinduction {X : Type*} [TopologicalSpace X] [MulAction H X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (hY : T2Space Y ∨ LocallyCompactSpace Y) :
    ∃ e : EquivariantMap G Y (Coinduced H X) ≃ₜ EquivariantMap H Y X,
      (∀ F y, e F y = F y 1) ∧ ∀ f y g, e.symm f y g = f (g • y) :=
  ⟨Coinduced.coinductionHomeomorph (hY.imp_left fun (_ : T2Space Y) => inferInstance),
    fun _ _ => rfl, fun _ _ _ => rfl⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **Exercise I.(4.14).12** (p. 37), the exponential law. Let `X`, `Y`, `Z` be `G`-spaces. The map
`Top_G(X × Y, Z) → Top_G(X, C(Y, Z))`, `F ↦ (x ↦ (y ↦ F(x, y)))`, is injective, and its image
consists of the `G`-maps `f` for which `(x, y) ↦ f(x)(y)` is continuous. It is bijective if

* `Y` is locally compact, or
* `Y` is a Hausdorff space and the topology of `X × Y` is determined by the compact subsets, for
  instance if `X` and `Y` are metrizable.

If moreover `X` and `Y` are Hausdorff spaces, or `X` and `Y` are locally compact, it is a
homeomorphism `C_G(X × Y, Z) ≅ C_G(X, C(Y, Z))` for the compact-open topologies. -/
theorem exercise_I_4_14_12_exponential {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [MulAction G X] [MulAction G Y] [MulAction G Z] [ContinuousConstSMul G Y]
    [ContinuousConstSMul G Z] :
    ∃ c : EquivariantMap G (X × Y) Z → EquivariantMap G X (ConjugationMaps G Y Z),
      (∀ F x y, c F x y = F (x, y)) ∧ Function.Injective c ∧
        (∀ f, f ∈ range c ↔ Continuous fun p : X × Y => f p.1 p.2) ∧
        (LocallyCompactSpace Y ∨ T2Space Y ∧ CompactlyCoherentSpace (X × Y) →
          Function.Bijective c) ∧
        (T2Space X → T2Space Y → LocallyCompactSpace Y ∨ CompactlyCoherentSpace (X × Y) →
          IsHomeomorph c) ∧
        (LocallyCompactSpace X → LocallyCompactSpace Y → IsHomeomorph c) :=
  ⟨curryEquivariant, fun _ _ _ => rfl, curryEquivariant_injective,
    fun _ => mem_range_curryEquivariant_iff, fun h => (curryEquivariantEquiv h).bijective,
    fun _ _ h => (curryEquivariantHomeomorph h).isHomeomorph,
    fun _ _ => curryEquivariantHomeomorphOfLocallyCompact.isHomeomorph⟩

end MappingSpaces

end TomDieck
