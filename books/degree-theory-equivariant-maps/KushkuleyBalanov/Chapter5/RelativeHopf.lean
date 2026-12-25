module

public import TopComb.EquivariantHopf.ExtensionClasses.RelativeDegrees
public import TopComb.EquivariantHopf.ExtensionClasses.RelativeDimension

/-!
# Chapter 5, Remark 5.5. The relative form of the equivariant Hopf theorem

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
pp. 105–107. Remark 5.5 (p. 106) says that Theorem 5.4 has a relative form which is compatible with
Theorem 3.2′ (p. 54). This file contains the relative form for a relative `G`-complex `(X, A)`, for
example a `G`-complex `X` with a `G`-subcomplex `A`. The assumptions are those of Theorem 5.4 for
the points of `X ∖ A` (`RelativeHopfData`): only the isotropy groups `H` of the points of `X ∖ A`
occur, and `X^H ∖ A` has dimension at most `n(H) = m(H) + 1 ≥ 1`. The set `Φ(G, X ∖ A, Y)` consists
of those `H` with finite `W(H)` and `π_{n(H)}(Y^H) ≠ 0`; for them `O_H` is a generator of
`H^{n(H)}(Y^H; ℤ)`, and `ω_H = Σ_w e_H(w⁻¹) w` as in Theorem 5.4. Nothing is assumed on the
dimension or the isotropy groups of `A`. For a subcomplex `A` of a `G`-complex the relative complex
is `RelGCWComplex.IsSubcomplex.rel`, and by `CellExtensionAssumptions.relative` in the library the
assumptions of Theorem 5.4 for the cells of `X` imply those for the cells of `(X, A)`.

* `remark_5_5_relative_a`: every `G`-map `A → Y` extends to `X`; `remark_5_5_relative_a_of_dim` is
  the version in which `Y^H` is `k`-connected only for `k ≤ dim (X^H ∖ A) - dim W(H) - 1`.
* `remark_5_5_relative_b`: for `W(H)`-maps `f₁, f₂ : X^H → Y^H` which agree on `A^H` and are
  homotopic on `X^{>H} ∪ A^H` relative to `A^H`, the class `(f₁ - f₂)^* O_H ∈ H^{n(H)}(X^H, A^H; ℤ)`
  belongs to `ω_H · H^{n(H)}(X^H, A^H; ℤ)`.
* `remark_5_5_relative_c`, `remark_5_5_relative_c_maps`: realization of the elements of
  `ω_H · H^{n(H)}(X^H, A^H; ℤ)`, if `dim (X^{>H} ∖ A) < n(H)`; `remark_5_5_relative_c_pair` is the
  form without this condition, for the images of the classes in `H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ)`.
* `remark_5_5_relative_d`: the classification of the extensions of a `G`-map `A → Y` up to
  `G`-homotopy relative to `A`; `remark_5_5_relative_d_iff`: the equivalence for each `H`.
* `remark_5_5_relative_classes`: the extensions `X^H → Y^H` of a `W(H)`-map on `X^{>H} ∪ A^H` and
  the classes in the cohomology of the pair `(X^H, X^{>H} ∪ A^H)`.

## The condition (5.25)

The formalization uses for the relative form of (5.25) that the homomorphism
`𝔥^{n(H)}_{W(H)}(X^H, X^{>H} ∪ A^H; π_{n(H)} Y^H) → H^{n(H)}(X^H, A^H; ℤ)` is injective
(`RelativeHopfData.Condition`). For `A = ∅` this is the form of (5.25) in the file
`Chapter5/EquivariantHopf.lean`, by `TopComb.relativeOrbitInjective_empty_iff`. It holds if and only
if the map to `H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ)` is injective and
`Ker j^* | ω_H · H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ) = 0` for
`j^* : H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ) → H^{n(H)}(X^H, A^H; ℤ)`
(`remark_5_5_relative_condition_iff`).

## Theorem 3.2′

Theorem 3.2′ compares equivariant maps `Φ, Ψ` that are equivariantly homotopic over `A`, and only
the orbit types of `M ∖ A` contribute to `deg Φ - deg Ψ`. In this form, for `G`-maps `f₁, f₂` which
are `G`-homotopic on `A`, the statements are `remark_5_5_relative_over`, which reduces such maps to
maps that agree on `A` and compares the classes in `H^{n(H)}(X^H; ℤ)`, and
`remark_5_5_relative_b_absolute`: `f₁^* O_H - f₂^* O_H = ω_H · j^* u` with a class
`u ∈ H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ)`.

Theorem 3.2′ and Theorem 5.5 compare maps by their degrees on the sets `M^H`, that is, by classes in
`H^{n(H)}(X^H; ℤ)` and not in `H^{n(H)}(X^H, A^H; ℤ)`. These classes decide whether a `G`-homotopy
on `A` extends to `X` if the homomorphism
`𝔥^{n(H)}_{W(H)}(X^H, X^{>H} ∪ A^H; π_{n(H)} Y^H) → H^{n(H)}(X^H; ℤ)` is injective
(`RelativeHopfData.DegreeCondition`, `remark_5_5_relative_degrees`,
`remark_5_5_relative_degrees_iff`). For `A = ∅` this is again (5.25), by
`TopComb.relativeOrbitDegreeInjective_empty_iff`; in general it is stronger than
`RelativeHopfData.Condition`.
-/

@[expose] public section

noncomputable section

open Set TauCeti TopComb TopComb.RelGCWComplex MulAction

namespace KushkuleyBalanov

variable {G X Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {A : Set X}

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space X] [ContinuousSMul G X]
  [ContinuousSMul G Y] in
variable (G Y) in
/-- **The assumptions (i)–(iii)** of Theorem 5.4 (pp. 105–106) relative to a subspace `A` of `X`,
for a compact group `G`, a `G`-space `Y` and the dimensions `n(H) = m(H) + 1`. The conditions
concern the isotropy groups `H` of the points of `X ∖ A` and the sets `X^H ∖ A`. -/
structure RelativeHopfData (A : Set X) (m : Subgroup G → ℕ) : Prop where
  /-- (i) The group `G` is a Lie group. -/
  lie : TopologicalGroup.IsFiniteDimRealLieGroup G
  /-- (i) The space `X ∖ A` has finite orbit type. -/
  finite_orbitTypes : (orbitTypeOf G '' Aᶜ : Set (OrbitType G)).Finite
  /-- (ii) The dimension of `X^H ∖ A` is at most `n(H)`. -/
  dim_le : ∀ H ∈ isotropyTypesOff G A,
    HasCoveringDimLE (MulAction.fixedPoints H X \ A : Set X) (m H + 1)
  /-- (ii) The set `Y^H` is not empty. -/
  nonempty : ∀ H ∈ isotropyTypesOff G A, Nonempty (MulAction.fixedPoints H Y)
  /-- (ii) If `W(H)` is finite, `Y^H` is `k`-connected for `k ≤ n(H) - 1`. -/
  connected : ∀ H ∈ isotropyTypesOff G A, Finite (NormalizerQuotient H) → ∀ k ≤ m H,
    ∀ y : MulAction.fixedPoints H Y,
      Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints H Y) y)
  /-- (ii) If `W(H)` is infinite of dimension `d`, `Y^H` is `k`-connected for `k ≤ n(H) - d`. -/
  connected_infinite : ∀ H ∈ isotropyTypesOff G A, Infinite (NormalizerQuotient H) → ∀ d,
    IsLocallyEuclideanAt (1 : NormalizerQuotient H) d → ∀ k, k + d ≤ m H + 1 →
      ∀ y : MulAction.fixedPoints H Y,
        Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints H Y) y)
  /-- (iii) For `H` in `Φ(G, X ∖ A, Y)` the group `π_{n(H)}(Y^H)` is infinite cyclic. -/
  cyclic : ∀ H ∈ relativeWeylSupport A Y (fun H ↦ m H + 1), ∀ y : MulAction.fixedPoints H Y,
    Nonempty (HomotopyGroup (Fin (m H + 1)) (MulAction.fixedPoints H Y) y ≃* Multiplicative ℤ)

namespace RelativeHopfData

variable {m : Subgroup G → ℕ} (D : RelativeHopfData G Y A m)

include D

/-- The assumptions (i)–(iii) in terms of the cells of a relative `G`-complex `(X, A)`. -/
theorem cellular (K : RelGCWComplex.{0, 0} G (univ : Set X) A) :
    RelativeExtensionAssumptions K Y m :=
  .of_hasCoveringDimLE D.lie K D.nonempty D.dim_le D.connected D.connected_infinite D.cyclic

omit [CompactSpace G] [ContinuousSMul G X] [T2Space X] [ContinuousSMul G Y]
  [IsTopologicalGroup G] in
theorem t2Space : T2Space G := D.lie.1

omit [ContinuousSMul G X] [T2Space X] [ContinuousSMul G Y] [IsTopologicalGroup G] in
theorem finiteFixedOrbits : FiniteFixedOrbits G := .of_isFiniteDimRealLieGroup D.lie

omit D in
/-- **The relative form of the condition (5.25)** (p. 106) for `H` in `Φ(G, X ∖ A, Y)`: the
homomorphism `𝔥^{n(H)}_{W(H)}(X^H, X^{>H} ∪ A^H; π_{n(H)} Y^H) → H^{n(H)}(X^H, A^H; ℤ)` is
injective. -/
def Condition (D : RelativeHopfData G Y A m) (K : RelGCWComplex.{0, 0} G (univ : Set X) A)
    (O : RelativeOrientations A Y m) (H : relativeWeylSupport A Y (fun H ↦ m H + 1)) : Prop :=
  haveI := D.t2Space
  haveI := D.finiteFixedOrbits
  RelativeOrbitInjective K (isClosed_of_mem_isotropyTypesOff H.2.1) H.2.2.2
    ((D.cellular K).dim_le H H.2.1 H.2.2.2) (O H)

omit D in
/-- **The condition (5.25) for the classes on `X^H`**, for `H` in `Φ(G, X ∖ A, Y)`: the homomorphism
`𝔥^{n(H)}_{W(H)}(X^H, X^{>H} ∪ A^H; π_{n(H)} Y^H) → H^{n(H)}(X^H; ℤ)` is injective. -/
def DegreeCondition (D : RelativeHopfData G Y A m) (K : RelGCWComplex.{0, 0} G (univ : Set X) A)
    (O : RelativeOrientations A Y m) (H : relativeWeylSupport A Y (fun H ↦ m H + 1)) : Prop :=
  haveI := D.t2Space
  haveI := D.finiteFixedOrbits
  RelativeOrbitDegreeInjective K (isClosed_of_mem_isotropyTypesOff H.2.1) H.2.2.2
    ((D.cellular K).dim_le H H.2.1 H.2.2.2) (O H)

omit D in
/-- The condition (5.25) for the classes on `X^H` implies the relative form of (5.25). -/
theorem DegreeCondition.condition {D : RelativeHopfData G Y A m}
    {K : RelGCWComplex.{0, 0} G (univ : Set X) A} {O : RelativeOrientations A Y m}
    {H : relativeWeylSupport A Y (fun H ↦ m H + 1)} (h : D.DegreeCondition K O H) :
    D.Condition K O H :=
  have := D.t2Space
  have := D.finiteFixedOrbits
  RelativeOrbitDegreeInjective.relativeOrbitInjective h

end RelativeHopfData

/-- **Remark 5.5** (p. 106), relative form of Theorem 5.4(a) under the connectivity that the
extension requires. Let `(X, A)` be a relative `G`-complex for a compact Lie group `G`. For the
isotropy groups `H` of the points of `X ∖ A` let `X^H ∖ A` have dimension at most `n(H)`, let `Y^H`
be nonempty and `k`-connected for `k ≤ n(H) - dim W(H) - 1`. Then every `G`-map `A → Y` extends to a
`G`-map `X → Y`. If `dim W(H) > 0` this is weaker than the assumption (ii) of Theorem 5.4. -/
theorem remark_5_5_relative_a_of_dim (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (K : RelGCWComplex.{0, 0} G (univ : Set X) A) {n : Subgroup G → ℕ}
    (hne : ∀ H ∈ isotropyTypesOff G A, Nonempty (MulAction.fixedPoints H Y))
    (hdim : ∀ H ∈ isotropyTypesOff G A,
      HasCoveringDimLE (MulAction.fixedPoints H X \ A : Set X) (n H))
    (hfin : ∀ H ∈ isotropyTypesOff G A, Finite (NormalizerQuotient H) → ∀ k < n H,
      ∀ y : MulAction.fixedPoints H Y,
        Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints H Y) y))
    (hinf : ∀ H ∈ isotropyTypesOff G A, Infinite (NormalizerQuotient H) → ∀ d,
      IsLocallyEuclideanAt (1 : NormalizerQuotient H) d → ∀ k, k + d < n H →
        ∀ y : MulAction.fixedPoints H Y,
          Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints H Y) y))
    (κ : X → Y) (hκ : ContinuousOn κ A) (hκG : ∀ (g : G), ∀ x ∈ A, κ (g • x) = g • κ x) :
    ∃ f : GMap G X Y, ∀ x ∈ A, f.1 x = κ x :=
  exists_gMap_extension_of_hasCoveringDimLE_diff hG K hne hdim hfin hinf κ hκ hκG

variable {m : Subgroup G → ℕ} (D : RelativeHopfData G Y A m)
  (K : RelGCWComplex.{0, 0} G (univ : Set X) A) (O : RelativeOrientations A Y m)

include D K

/-- **Remark 5.5** (p. 106), relative form of Theorem 5.4(a). Every `G`-map `A → Y` extends to a
`G`-map `X → Y`. -/
theorem remark_5_5_relative_a (κ : X → Y) (hκ : ContinuousOn κ A)
    (hκG : ∀ (g : G), ∀ x ∈ A, κ (g • x) = g • κ x) : ∃ f : GMap G X Y, ∀ x ∈ A, f.1 x = κ x :=
  (D.cellular K).exists_extension κ hκ hκG

/-- **Remark 5.5** (p. 106), relative form of Theorem 5.4(b). Let `H` be in `Φ(G, X ∖ A, Y)`, and
let `f₁, f₂ : X^H → Y^H` be `W(H)`-maps which agree on `A^H` and whose restrictions to
`X^{>H} ∪ A^H` are `W(H)`-homotopic relative to `A^H`, by the homotopy `h`. Then the class
`(f₁ - f₂)^* O_H ∈ H^{n(H)}(X^H, A^H; ℤ)` belongs to `ω_H · H^{n(H)}(X^H, A^H; ℤ)`. -/
theorem remark_5_5_relative_b (H : relativeWeylSupport A Y (fun H ↦ m H + 1))
    [Fintype (NormalizerQuotient H.1)]
    {f₁ f₂ : C(MulAction.fixedPoints H.1 X, MulAction.fixedPoints H.1 Y)}
    (hf₁ : ∀ (w : NormalizerQuotient H.1) x, f₁ (w • x) = w • f₁ x)
    (hf₂ : ∀ (w : NormalizerQuotient H.1) x, f₂ (w • x) = w • f₂ x)
    (he : EqOn f₁ f₂ (fixedTrace A H.1))
    (h : unitInterval × MulAction.fixedPoints H.1 X → MulAction.fixedPoints H.1 Y)
    (hc : ContinuousOn h (univ ×ˢ fixedTrace (A ∪ fixedAbove H.1 X) H.1))
    (hG : ∀ (w : NormalizerQuotient H.1) t, ∀ x ∈ fixedTrace (A ∪ fixedAbove H.1 X) H.1,
      h (t, w • x) = w • h (t, x))
    (h0 : ∀ x ∈ fixedTrace (A ∪ fixedAbove H.1 X) H.1, h (0, x) = f₁ x)
    (h1 : ∀ x ∈ fixedTrace (A ∪ fixedAbove H.1 X) H.1, h (1, x) = f₂ x)
    (hr : ∀ t, ∀ x ∈ fixedTrace A H.1, h (t, x) = f₁ x) :
    ∃ β : integralPairCohomology (fixedTrace A H.1) (m H + 1),
      differenceClass he (O H).generator =
        weightedNorm (mapsTo_translation_fixedTrace (fun g _ hx ↦ K.smul_mem_base g hx) H.1)
          (orientationSign (G := NormalizerQuotient H.1) (O H)) (m H + 1) β :=
  have := D.t2Space
  have := D.finiteFixedOrbits
  have ⟨_, hu⟩ := (D.cellular K).exists_weightedNorm_eq O H
    (mapsTo_translation_fixedTrace (fun g _ hx ↦ K.smul_mem_base g hx) H.1)
    hf₁ hf₂ he h hc hG h0 h1 hr
  ⟨_, hu⟩

/-- **Remark 5.5** (p. 106), Theorem 5.4(b) for maps that are homotopic on `X^{>H} ∪ A^H`, as in
Theorem 3.2′. Let `H` be in `Φ(G, X ∖ A, Y)`, and let `f₁, f₂ : X^H → Y^H` be `W(H)`-maps whose
restrictions to `X^{>H} ∪ A^H` are `W(H)`-homotopic. Then `f₁^* O_H - f₂^* O_H = ω_H · j^* u` for
some `u ∈ H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ)`. -/
theorem remark_5_5_relative_b_absolute (H : relativeWeylSupport A Y (fun H ↦ m H + 1))
    [Fintype (NormalizerQuotient H.1)]
    {f₁ f₂ : C(MulAction.fixedPoints H.1 X, MulAction.fixedPoints H.1 Y)}
    (hf₁ : ∀ (w : NormalizerQuotient H.1) x, f₁ (w • x) = w • f₁ x)
    (hf₂ : ∀ (w : NormalizerQuotient H.1) x, f₂ (w • x) = w • f₂ x)
    (h : unitInterval × MulAction.fixedPoints H.1 X → MulAction.fixedPoints H.1 Y)
    (hc : ContinuousOn h (univ ×ˢ fixedTrace (A ∪ fixedAbove H.1 X) H.1))
    (hG : ∀ (w : NormalizerQuotient H.1) t, ∀ x ∈ fixedTrace (A ∪ fixedAbove H.1 X) H.1,
      h (t, w • x) = w • h (t, x))
    (h0 : ∀ x ∈ fixedTrace (A ∪ fixedAbove H.1 X) H.1, h (0, x) = f₁ x)
    (h1 : ∀ x ∈ fixedTrace (A ∪ fixedAbove H.1 X) H.1, h (1, x) = f₂ x) :
    ∃ u : integralPairCohomology (fixedTrace (A ∪ fixedAbove H.1 X) H.1) (m H + 1),
      integralPullback f₁ (m H + 1) (O H).generator -
          integralPullback f₂ (m H + 1) (O H).generator =
        absoluteWeightedNorm (MulAction.fixedPoints H.1 X)
          (orientationSign (G := NormalizerQuotient H.1) (O H)) (m H + 1)
            (pairToSpace _ (m H + 1) u) :=
  have := D.t2Space
  have := D.finiteFixedOrbits
  (D.cellular K).exists_absoluteWeightedNorm_eq_pairToSpace O H hf₁ hf₂ h hc hG h0 h1

/-- **Remark 5.5** (p. 106), relative form of Theorem 5.4(c) without a condition on `X^{>H}`. Let
`H` be in `Φ(G, X ∖ A, Y)`, let `f₂ : X → Y` be a `G`-map, and let `β` be the image of a class
`u ∈ H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ)` in `H^{n(H)}(X^H, A^H; ℤ)`. There is a `G`-map `f₁ : X → Y`
which agrees with `f₂` on `A` and on `X^{>H}` and satisfies
`(f₁|X^H - f₂|X^H)^* O_H = ω_H · β`. -/
theorem remark_5_5_relative_c_pair (H : relativeWeylSupport A Y (fun H ↦ m H + 1))
    [Fintype (NormalizerQuotient H.1)] (f₂ : GMap G X Y)
    (u : integralPairCohomology (fixedTrace (A ∪ fixedAbove H.1 X) H.1) (m H + 1)) :
    ∃ (f₁ : GMap G X Y) (h : EqOn f₁.1 f₂.1 A), EqOn f₁.1 f₂.1 (fixedAbove H.1 X) ∧
      fixedDifference h H.1 (O H).generator =
        weightedNorm (mapsTo_translation_fixedTrace (fun g _ hx ↦ K.smul_mem_base g hx) H.1)
          (orientationSign (G := NormalizerQuotient H.1) (O H)) (m H + 1)
            (pairToPair (fixedTrace_subset A H.1) (m H + 1) u) :=
  have := D.t2Space
  have := D.finiteFixedOrbits
  (D.cellular K).exists_fixedDifference_eq O H _ f₂ u

omit [ContinuousSMul G Y] in
/-- If `dim (X^{>H} ∖ A) < n(H)`, every class in `H^{n(H)}(X^H, A^H; ℤ)` is the image of a class in
`H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ)`. -/
theorem remark_5_5_relative_surjective (H : relativeWeylSupport A Y (fun H ↦ m H + 1))
    (hdim : HasCoveringDimLE (fixedAbove H.1 X \ A : Set X) (m H)) :
    Function.Surjective (pairToPair (fixedTrace_subset A H.1) (m H + 1)) :=
  have := D.t2Space
  have := D.finiteFixedOrbits
  have := H.2.2.2
  RelativeExtensionAssumptions.pairToPair_surjective K (isClosed_of_mem_isotropyTypesOff H.2.1)
    (K.fixedAbove_subset_of_hasCoveringDimLE_diff hdim)

/-- **Remark 5.5** (p. 106), relative form of Theorem 5.4(c) for `G`-maps. Let `H` be in
`Φ(G, X ∖ A, Y)` with `dim (X^{>H} ∖ A) < n(H)`, let `f₂ : X → Y` be a `G`-map and
`β ∈ H^{n(H)}(X^H, A^H; ℤ)`. There is a `G`-map `f₁ : X → Y` which agrees with `f₂` on `A` and on
`X^{>H}` and satisfies `(f₁|X^H - f₂|X^H)^* O_H = ω_H · β`. -/
theorem remark_5_5_relative_c (H : relativeWeylSupport A Y (fun H ↦ m H + 1))
    [Fintype (NormalizerQuotient H.1)]
    (hdim : HasCoveringDimLE (fixedAbove H.1 X \ A : Set X) (m H)) (f₂ : GMap G X Y)
    (β : integralPairCohomology (fixedTrace A H.1) (m H + 1)) :
    ∃ (f₁ : GMap G X Y) (h : EqOn f₁.1 f₂.1 A), EqOn f₁.1 f₂.1 (fixedAbove H.1 X) ∧
      fixedDifference h H.1 (O H).generator =
        weightedNorm (mapsTo_translation_fixedTrace (fun g _ hx ↦ K.smul_mem_base g hx) H.1)
          (orientationSign (G := NormalizerQuotient H.1) (O H)) (m H + 1) β := by
  obtain ⟨u, rfl⟩ := remark_5_5_relative_surjective D K H hdim β
  exact remark_5_5_relative_c_pair D K O H f₂ u

/-- **Remark 5.5** (p. 106), relative form of Theorem 5.4(c) for `W(H)`-maps. Let `H` be in
`Φ(G, X ∖ A, Y)` with `dim (X^{>H} ∖ A) < n(H)`, let `f : X^{>H} ∪ A^H → Y^H` be a `W(H)`-map and
`β ∈ H^{n(H)}(X^H, A^H; ℤ)`. Then `f` has extensions to `W(H)`-maps `f₁, f₂ : X^H → Y^H` with
`(f₁ - f₂)^* O_H = ω_H · β`. -/
theorem remark_5_5_relative_c_maps (H : relativeWeylSupport A Y (fun H ↦ m H + 1))
    [Fintype (NormalizerQuotient H.1)]
    (hdim : HasCoveringDimLE (fixedAbove H.1 X \ A : Set X) (m H))
    (f : C(fixedTrace (A ∪ fixedAbove H.1 X) H.1, MulAction.fixedPoints H.1 Y))
    (hf : ∀ (w : NormalizerQuotient H.1) (x x' : fixedTrace (A ∪ fixedAbove H.1 X) H.1),
      x'.1 = w • x.1 → f x' = w • f x)
    (β : integralPairCohomology (fixedTrace A H.1) (m H + 1)) :
    ∃ (f₁ f₂ : C(MulAction.fixedPoints H.1 X, MulAction.fixedPoints H.1 Y))
      (h : EqOn f₁ f₂ (fixedTrace A H.1)),
      (∀ (w : NormalizerQuotient H.1) x, f₁ (w • x) = w • f₁ x) ∧
      (∀ (w : NormalizerQuotient H.1) x, f₂ (w • x) = w • f₂ x) ∧
      (∀ x : fixedTrace (A ∪ fixedAbove H.1 X) H.1, f₁ x = f x) ∧
      (∀ x : fixedTrace (A ∪ fixedAbove H.1 X) H.1, f₂ x = f x) ∧
      differenceClass h (O H).generator =
        weightedNorm (mapsTo_translation_fixedTrace (fun g _ hx ↦ K.smul_mem_base g hx) H.1)
          (orientationSign (G := NormalizerQuotient H.1) (O H)) (m H + 1) β := by
  have := D.t2Space
  have := D.finiteFixedOrbits
  obtain ⟨u, rfl⟩ := remark_5_5_relative_surjective D K H hdim β
  exact (D.cellular K).exists_pair_weightedNorm O H _ f hf u

/-- **Remark 5.5** (p. 106), relative form of Theorem 5.4(d). Let the relative form of the condition
(5.25) hold for every `H` in `Φ(G, X ∖ A, Y)`. Two `G`-maps `f₁, f₂ : X → Y` which agree on `A` are
`G`-homotopic relative to `A` if and only if `(f₁|X^H - f₂|X^H)^* O_H = 0` in
`H^{n(H)}(X^H, A^H; ℤ)` for every `H` in `Φ(G, X ∖ A, Y)`. -/
theorem remark_5_5_relative_d (h : ∀ H, D.Condition K O H) {f₁ f₂ : GMap G X Y}
    (he : EqOn f₁.1 f₂.1 A) : EquivariantHomotopicRel G f₁.1 f₂.1 A ↔
      ∀ H : relativeWeylSupport A Y (fun H ↦ m H + 1),
        fixedDifference he H.1 (O H).generator = 0 :=
  have := D.t2Space
  have := D.finiteFixedOrbits
  (D.cellular K).equivariantHomotopicRel_iff O D.finite_orbitTypes h he

/-- **Remark 5.5** (p. 106), relative form of Theorem 5.4(d), the equivalence for one subgroup.
Suppose that there is a `G`-map `f : X → Y`. For `H` in `Φ(G, X ∖ A, Y)` the relative form of the
condition (5.25) holds if and only if any two `W(H)`-maps `f₁, f₂ : X^H → Y^H` which agree on
`X^{>H} ∪ A^H` and satisfy `(f₁ - f₂)^* O_H = 0` in `H^{n(H)}(X^H, A^H; ℤ)` are `W(H)`-homotopic
relative to `X^{>H} ∪ A^H`. -/
theorem remark_5_5_relative_d_iff (f : GMap G X Y)
    (H : relativeWeylSupport A Y (fun H ↦ m H + 1)) : D.Condition K O H ↔
      ∀ f₁ f₂ : C(MulAction.fixedPoints H.1 X, MulAction.fixedPoints H.1 Y),
        (∀ (w : NormalizerQuotient H.1) x, f₁ (w • x) = w • f₁ x) →
        (∀ (w : NormalizerQuotient H.1) x, f₂ (w • x) = w • f₂ x) →
        EqOn f₁ f₂ (fixedTrace (A ∪ fixedAbove H.1 X) H.1) →
        (∀ h : EqOn f₁ f₂ (fixedTrace A H.1), differenceClass h (O H).generator = 0) →
        EquivariantHomotopicRel (NormalizerQuotient H.1) f₁ f₂
          (fixedTrace (A ∪ fixedAbove H.1 X) H.1) :=
  have := D.t2Space
  have := D.finiteFixedOrbits
  (D.cellular K).relativeOrbitInjective_iff O f H

/-- **The relative form of (5.25)** (p. 106) in terms of ordinary cohomology groups. The condition
for `H` holds if and only if the forgetful map from
`𝔥^{n(H)}_{W(H)}(X^H, X^{>H} ∪ A^H; π_{n(H)} Y^H)` to `H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ)` is injective
and the kernel of `j^* : H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ) → H^{n(H)}(X^H, A^H; ℤ)` meets
`ω_H · H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ)` only in `0`. -/
theorem remark_5_5_relative_condition_iff (H : relativeWeylSupport A Y (fun H ↦ m H + 1))
    [Fintype (NormalizerQuotient H.1)] :
    haveI := D.t2Space
    haveI := D.finiteFixedOrbits
    haveI := discreteTopology_normalizerQuotient (isClosed_of_mem_isotropyTypesOff H.2.1)
    D.Condition K O H ↔
      Function.Injective
        ((relativeOrbitComplex K (isClosed_of_mem_isotropyTypesOff H.2.1)).forgetClass
          (univ_subset_relativeOrbitComplex K _ ((D.cellular K).dim_le H H.2.1 H.2.2.2))
          (repEvaluation (NormalizerQuotient H.1) (O H))) ∧
      ∀ u : integralPairCohomology (fixedTrace (A ∪ fixedAbove H.1 X) H.1) (m H + 1),
        pairToPair (fixedTrace_subset A H.1) (m H + 1) (weightedNorm
          (mapsTo_translation_union_fixedAbove (fun g _ hx ↦ K.smul_mem_base g hx) H.1)
          (orientationSign (G := NormalizerQuotient H.1) (O H)) (m H + 1) u) = 0 →
        weightedNorm (mapsTo_translation_union_fixedAbove (fun g _ hx ↦ K.smul_mem_base g hx) H.1)
          (orientationSign (G := NormalizerQuotient H.1) (O H)) (m H + 1) u = 0 :=
  have := D.t2Space
  have := D.finiteFixedOrbits
  (D.cellular K).relativeOrbitInjective_iff_kernel O H _

/-- **The extensions over one orbit type and the classes of the pair `(X^H, X^{>H} ∪ A^H)`**
(Remark 5.5, p. 106, and Corollary 5.2, p. 105). Let `H` be in `Φ(G, X ∖ A, Y)`, and let `f₁` be an
extension of a `W(H)`-map `f : X^{>H} ∪ A^H → Y^H` to `X^H`. The map `g ↦ (g - f₁)^* O_H` from the
`W(H)`-homotopy classes, relative to `X^{>H} ∪ A^H`, of the equivariant extensions of `f` to
`H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ)` has the image `ω_H · H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ)`. It is
injective if and only if the forgetful map
`𝔥^{n(H)}_{W(H)}(X^H, X^{>H} ∪ A^H; π_{n(H)} Y^H) → H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ)` is injective. -/
theorem remark_5_5_relative_classes (H : relativeWeylSupport A Y (fun H ↦ m H + 1))
    [Fintype (NormalizerQuotient H.1)]
    {f : C(fixedTrace (A ∪ fixedAbove H.1 X) H.1, MulAction.fixedPoints H.1 Y)}
    {f₁ : C(MulAction.fixedPoints H.1 X, MulAction.fixedPoints H.1 Y)}
    (hf₁ : ∀ (w : NormalizerQuotient H.1) x, f₁ (w • x) = w • f₁ x)
    (h₁ : ∀ x : fixedTrace (A ∪ fixedAbove H.1 X) H.1, f₁ x = f x) :
    haveI := D.t2Space
    haveI := D.finiteFixedOrbits
    haveI := discreteTopology_normalizerQuotient (isClosed_of_mem_isotropyTypesOff H.2.1)
    ∃ Θ : EquivariantExtensionClasses (U := MulAction.fixedPoints H.1 X)
          (NormalizerQuotient H.1) f →
        integralPairCohomology (fixedTrace (A ∪ fixedAbove H.1 X) H.1) (m H + 1),
      (∀ g : {g : C(MulAction.fixedPoints H.1 X, MulAction.fixedPoints H.1 Y) //
          (∀ (w : NormalizerQuotient H.1) x, g (w • x) = w • g x) ∧
            ∀ x : fixedTrace (A ∪ fixedAbove H.1 X) H.1, g x = f x},
        Θ (Quotient.mk (equivariantExtensionSetoid _ f) g) =
          differenceClass (eqOn_of_extends g.2.2 h₁) (O H).generator) ∧
      range Θ = range (weightedNorm
        (mapsTo_translation_union_fixedAbove (fun g _ hx ↦ K.smul_mem_base g hx) H.1)
        (orientationSign (G := NormalizerQuotient H.1) (O H)) (m H + 1)) ∧
      (Function.Injective Θ ↔ Function.Injective
        ((relativeOrbitComplex K (isClosed_of_mem_isotropyTypesOff H.2.1)).forgetClass
          (univ_subset_relativeOrbitComplex K _ ((D.cellular K).dim_le H H.2.1 H.2.2.2))
          (repEvaluation (NormalizerQuotient H.1) (O H)))) :=
  have := D.t2Space
  have := D.finiteFixedOrbits
  (D.cellular K).exists_relativeClasses_map O H _ hf₁ h₁

/-- **Remark 5.5** (p. 106), maps that are homotopic over `A`, as in Theorem 3.2′. Let the
restrictions of the `G`-maps `f₁, f₂ : X → Y` to `A` be `G`-homotopic by `h`. There is a `G`-map
`f₁'` which is `G`-homotopic to `f₁` by an extension of `h` and agrees with `f₂` on `A`. For every
`H` and `v ∈ Hⁿ(Y^H; ℤ)` the class `(f₁'|X^H - f₂|X^H)^* v ∈ Hⁿ(X^H, A^H; ℤ)` is mapped to
`(f₁|X^H)^* v - (f₂|X^H)^* v ∈ Hⁿ(X^H; ℤ)`. If the relative form of (5.25) holds for every `H` in
`Φ(G, X ∖ A, Y)` and the classes for `v = O_H` vanish, then `f₁` and `f₂` are `G`-homotopic. -/
theorem remark_5_5_relative_over {f₁ f₂ : GMap G X Y} {h : unitInterval × X → Y}
    (hh : IsGHomotopyOnSet f₁ f₂ A h) :
    ∃ (f₁' : GMap G X Y) (F : f₁.1.Homotopy f₁'.1) (he : EqOn f₁'.1 f₂.1 A),
      (∀ (g : G) t x, F (t, g • x) = g • F (t, x)) ∧ (∀ t, ∀ x ∈ A, F (t, x) = h (t, x)) ∧
      (∀ (H : Subgroup G) (n : ℕ) (v : integralCohomology (MulAction.fixedPoints H Y) n),
        pairToSpace (fixedTrace A H) n (fixedDifference he H v) =
          integralPullback (f₁.fixed H) n v - integralPullback (f₂.fixed H) n v) ∧
      ((∀ H, D.Condition K O H) →
        (∀ H : relativeWeylSupport A Y (fun H ↦ m H + 1),
          fixedDifference he H.1 (O H).generator = 0) → IsGHomotopic G f₁.1 f₂.1) :=
  have := D.t2Space
  have := D.finiteFixedOrbits
  have ⟨f₁', F, he, h1, h2, h3, h4⟩ := (D.cellular K).isGHomotopic_of_homotopy O hh
  ⟨f₁', F, he, h1, h2, h3, h4 D.finite_orbitTypes⟩

/-- **Remark 5.5** (p. 106), the classification by the classes on `X^H`, in the setting of Theorem
3.2′. Let the condition (5.25) for the classes on `X^H` hold for every `H` in `Φ(G, X ∖ A, Y)`, and
let the restrictions of the `G`-maps `f₁, f₂ : X → Y` to `A` be `G`-homotopic by `h`. The homotopy
`h` extends to a `G`-homotopy between `f₁` and `f₂` if and only if
`(f₁|X^H)^* O_H = (f₂|X^H)^* O_H` for every `H` in `Φ(G, X ∖ A, Y)`. -/
theorem remark_5_5_relative_degrees (hcond : ∀ H, D.DegreeCondition K O H) {f₁ f₂ : GMap G X Y}
    {h : unitInterval × X → Y} (hh : IsGHomotopyOnSet f₁ f₂ A h) :
    (∃ F : f₁.1.Homotopy f₂.1, (∀ (g : G) t x, F (t, g • x) = g • F (t, x)) ∧
      ∀ t, ∀ x ∈ A, F (t, x) = h (t, x)) ↔
      ∀ H : relativeWeylSupport A Y (fun H ↦ m H + 1),
        integralPullback (f₁.fixed H.1) (m H + 1) (O H).generator =
          integralPullback (f₂.fixed H.1) (m H + 1) (O H).generator :=
  have := D.t2Space
  have := D.finiteFixedOrbits
  (D.cellular K).exists_homotopy_extension_iff O D.finite_orbitTypes hcond hh

/-- **Remark 5.5** (p. 106), the classification by the classes on `X^H`, the equivalence for one
subgroup. Suppose that there is a `G`-map `f : X → Y`. For `H` in `Φ(G, X ∖ A, Y)` the condition
(5.25) for the classes on `X^H` holds if and only if any two `W(H)`-maps `f₁, f₂ : X^H → Y^H` which
agree on `X^{>H} ∪ A^H` and satisfy `f₁^* O_H = f₂^* O_H` are `W(H)`-homotopic relative to
`X^{>H} ∪ A^H`. -/
theorem remark_5_5_relative_degrees_iff (f : GMap G X Y)
    (H : relativeWeylSupport A Y (fun H ↦ m H + 1)) : D.DegreeCondition K O H ↔
      ∀ f₁ f₂ : C(MulAction.fixedPoints H.1 X, MulAction.fixedPoints H.1 Y),
        (∀ (w : NormalizerQuotient H.1) x, f₁ (w • x) = w • f₁ x) →
        (∀ (w : NormalizerQuotient H.1) x, f₂ (w • x) = w • f₂ x) →
        EqOn f₁ f₂ (fixedTrace (A ∪ fixedAbove H.1 X) H.1) →
        integralPullback f₁ (m H + 1) (O H).generator =
          integralPullback f₂ (m H + 1) (O H).generator →
        EquivariantHomotopicRel (NormalizerQuotient H.1) f₁ f₂
          (fixedTrace (A ∪ fixedAbove H.1 X) H.1) :=
  have := D.t2Space
  have := D.finiteFixedOrbits
  (D.cellular K).relativeOrbitDegreeInjective_iff O f H

/-- **Remark 5.5** (p. 106), relative form of Theorem 5.4(c) for the classes on `X^H`. Let `H` be in
`Φ(G, X ∖ A, Y)`, let `f₂ : X → Y` be a `G`-map and `u ∈ H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ)`. There is a
`G`-map `f₁ : X → Y` which agrees with `f₂` on `A` and on `X^{>H}` and satisfies
`(f₁|X^H)^* O_H - (f₂|X^H)^* O_H = ω_H · j^* u`. -/
theorem remark_5_5_relative_degrees_realization (H : relativeWeylSupport A Y (fun H ↦ m H + 1))
    [Fintype (NormalizerQuotient H.1)] (f₂ : GMap G X Y)
    (u : integralPairCohomology (fixedTrace (A ∪ fixedAbove H.1 X) H.1) (m H + 1)) :
    ∃ f₁ : GMap G X Y, EqOn f₁.1 f₂.1 A ∧ EqOn f₁.1 f₂.1 (fixedAbove H.1 X) ∧
      integralPullback (f₁.fixed H.1) (m H + 1) (O H).generator -
          integralPullback (f₂.fixed H.1) (m H + 1) (O H).generator =
        absoluteWeightedNorm (MulAction.fixedPoints H.1 X)
          (orientationSign (G := NormalizerQuotient H.1) (O H)) (m H + 1)
            (pairToSpace _ (m H + 1) u) :=
  have := D.t2Space
  have := D.finiteFixedOrbits
  (D.cellular K).exists_integralPullback_sub_eq O H f₂ u

end KushkuleyBalanov
