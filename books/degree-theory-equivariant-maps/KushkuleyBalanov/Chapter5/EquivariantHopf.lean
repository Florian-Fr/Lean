module

public import TopComb.EquivariantHopf.ExtensionClasses.CodimensionOne
public import TopComb.EquivariantHopf.ExtensionClasses.InfiniteGroups

/-!
# Chapter 5, §5.3.3. The equivariant Hopf theorem

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
pp. 105–107. Let `G` be a compact Lie group, `X` a `G`-complex of finite orbit type and `Y` a
`G`-space. For an isotropy group `H` of `X` let `X^H` have dimension at most `n(H) = m(H) + 1 ≥ 1`,
and let `Y^H` be `(n(H) - dim W(H))`-connected if the group `W(H) = N(H)/H` is infinite and
`(n(H) - 1)`-connected if it is finite. The set `Φ(G, X, Y)` consists of the isotropy groups `H`
with finite `W(H)` and `π_{n(H)}(Y^H) ≠ 0`. For these `H` let `π_{n(H)}(Y^H) ≅ ℤ`, and let `O_H` be
a generator of `H^{n(H)}(Y^H; ℤ)`. The group `W(H)` acts on `H^{n(H)}(Y^H; ℤ)` by
`e_H : W(H) → {1, -1}`, and `ω_H = Σ_w e_H(w⁻¹) w`. These are the assumptions (i)–(iii) on
pp. 105–106 (`HopfData`). The assumption on local connectivity is not used, and the spaces `X^H` may
have smaller dimension than `n(H)`.

* `theorem_5_4_a`, `theorem_5_4_b`, `theorem_5_4_c`: the parts (a), (b), (c) of Theorem 5.4. Part
  (b) does not use the condition `dim X^{>H} < n(H)`.
* `theorem_5_4_d`: the classification of the `G`-maps `X → Y` by their classes on the fixed point
  sets; `theorem_5_4_d_iff`: the equivalence for one subgroup `H`.
* `remark_5_5_extension`, `remark_5_5_homotopy`: the relative form of Theorem 5.4;
  `remark_5_5_infinite`: infinite compact Lie groups.
* `remark_5_6`, `remark_5_6_connected`, `remark_5_6_classification`, `remark_5_6_nilpotent`:
  actions on smooth manifolds.

## The condition (5.25) and Theorem 5.4(d)

Printed Theorem 5.4(d) reads that the classification of `G`-maps by the classes `(f|X^H)^* O_H` is
equivalent to the condition (5.25), `Ker j^* | ω_H · H^{n(H)}(X^H, X^{>H}) = 0` for every `H` in
`Φ(G, X, Y)`. The formalization uses for (5.25) that the homomorphism
`𝔥^{n(H)}_{W(H)}(X^H, X^{>H}; π_{n(H)} Y^H) → H^{n(H)}(X^H; ℤ)` is injective
(`HopfData.Condition`). This implies the printed condition
(`HopfData.Condition.kernel`) and the classification (`theorem_5_4_d`). In the other direction, for
each `H` in `Φ(G, X, Y)` it is equivalent to the classification of the `W(H)`-maps `X^H → Y^H` by
homotopies relative to `X^{>H}` (`theorem_5_4_d_iff`). The file `Chapter5/Examples.lean` contains
two examples which explain this form.

## Remark 5.6

The orientation of `X^H` enters through the classes of points in `H^{n(H)}(X^H; ℤ)`, so that `X^H`
may have several components; `remark_5_6_connected` is the form for connected `X^H`, with the
condition that `w ∈ W(H)` acts on `H^{n(H)}(X^H; ℤ)` as on `H^{n(H)}(Y^H; ℤ)`. The condition (5.25')
is `TopComb.CodimensionOneCondition`: the codimension of `X^K` in `X^H` is that at a point with the
isotropy group `K`.
-/

@[expose] public section

noncomputable section

open Set TauCeti TopComb TopComb.RelGCWComplex MulAction Module
open scoped ContDiff Manifold

namespace KushkuleyBalanov

variable {G X Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space X] [ContinuousSMul G X]
  [ContinuousSMul G Y] in
/-- **The assumptions (i)–(iii)** of Theorem 5.4 (pp. 105–106) for a compact group `G`, a
`G`-complex `X`, a `G`-space `Y` and the dimensions `n(H) = m(H) + 1`. The connectivity of `Y^H` is
expressed by its homotopy groups. -/
structure HopfData (G X Y : Type) [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] [TopologicalSpace Y] [MulAction G Y] (m : Subgroup G → ℕ) : Prop where
  /-- (i) The group `G` is a Lie group. -/
  lie : TopologicalGroup.IsFiniteDimRealLieGroup G
  /-- (i) The space `X` has finite orbit type. -/
  finite_orbitTypes : (range (orbitTypeOf G : X → OrbitType G)).Finite
  /-- (ii) The dimension of `X^H` is at most `n(H)`. -/
  dim_le : ∀ H ∈ isotropyTypes G X, HasCoveringDimLE (fixedPoints H X) (m H + 1)
  /-- (ii) The set `Y^H` is not empty. -/
  nonempty : ∀ H ∈ isotropyTypes G X, Nonempty (fixedPoints H Y)
  /-- (ii) If `W(H)` is finite, `Y^H` is `k`-connected for `k ≤ n(H) - 1`. -/
  connected : ∀ H ∈ isotropyTypes G X, Finite (NormalizerQuotient H) → ∀ k ≤ m H,
    ∀ y : fixedPoints H Y, Subsingleton (HomotopyGroup (Fin k) (fixedPoints H Y) y)
  /-- (ii) If `W(H)` is infinite of dimension `d`, `Y^H` is `k`-connected for `k ≤ n(H) - d`. -/
  connected_infinite : ∀ H ∈ isotropyTypes G X, Infinite (NormalizerQuotient H) → ∀ d,
    IsLocallyEuclideanAt (1 : NormalizerQuotient H) d → ∀ k, k + d ≤ m H + 1 →
      ∀ y : fixedPoints H Y, Subsingleton (HomotopyGroup (Fin k) (fixedPoints H Y) y)
  /-- (iii) For `H` in `Φ(G, X, Y)` the group `π_{n(H)}(Y^H)` is infinite cyclic. -/
  cyclic : ∀ H ∈ weylSupport X Y (fun H ↦ m H + 1), ∀ y : fixedPoints H Y,
    Nonempty (HomotopyGroup (Fin (m H + 1)) (fixedPoints H Y) y ≃* Multiplicative ℤ)

namespace HopfData

variable {m : Subgroup G → ℕ} (A : HopfData G X Y m)

include A

/-- The assumptions (i)–(iii) in terms of the cells of a `G`-complex. -/
theorem cellular (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅) : CellExtensionAssumptions K Y m :=
  .of_hasCoveringDimLE A.lie K A.nonempty A.dim_le A.connected A.connected_infinite A.cyclic

omit [CompactSpace G] [ContinuousSMul G X] [T2Space X] [ContinuousSMul G Y]
  [IsTopologicalGroup G] in
theorem t2Space : T2Space G := A.lie.1

omit [ContinuousSMul G X] [T2Space X] [ContinuousSMul G Y] [IsTopologicalGroup G] in
theorem finiteFixedOrbits : FiniteFixedOrbits G := .of_isFiniteDimRealLieGroup A.lie

omit A in
/-- **The condition (5.25)** (p. 106) for `H` in `Φ(G, X, Y)`: the homomorphism
`𝔥^{n(H)}_{W(H)}(X^H, X^{>H}; π_{n(H)} Y^H) → H^{n(H)}(X^H; ℤ)` is injective. -/
def Condition (A : HopfData G X Y m) (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅)
    (O : TargetOrientations X Y m) (H : weylSupport X Y (fun H ↦ m H + 1)) : Prop :=
  haveI := A.t2Space
  haveI := A.finiteFixedOrbits
  OrbitInjective K (CellExtensionAssumptions.isClosed_of_mem H) H.2.2
    ((A.cellular K).dim_le H H.2.1.1 H.2.2) (O H)

end HopfData

variable {m : Subgroup G → ℕ} (A : HopfData G X Y m)
  (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅) (O : TargetOrientations X Y m)

/-- **The condition (5.25) as printed** (p. 106): the kernel of
`j^* : H^{n(H)}(X^H, X^{>H}; ℤ) → H^{n(H)}(X^H; ℤ)` meets `ω_H · H^{n(H)}(X^H, X^{>H}; ℤ)` only
in `0`. -/
theorem HopfData.Condition.kernel {A : HopfData G X Y m}
    {K : RelGCWComplex.{0, 0} G (univ : Set X) ∅} {O : TargetOrientations X Y m}
    {H : weylSupport X Y (fun H ↦ m H + 1)} (h : A.Condition K O H)
    [Fintype (NormalizerQuotient H.1)]
    (hB : ∀ w : NormalizerQuotient H.1, MapsTo (translation (fixedPoints H.1 X) w)
      ((↑) ⁻¹' fixedAbove H.1 X) ((↑) ⁻¹' fixedAbove H.1 X))
    (u : integralPairCohomology ((↑) ⁻¹' fixedAbove H.1 X : Set (fixedPoints H.1 X)) (m H + 1))
    (hu : pairToSpace _ (m H + 1) (weightedNorm hB
      (orientationSign (G := NormalizerQuotient H.1) (O H)) (m H + 1) u) = 0) :
    weightedNorm hB (orientationSign (G := NormalizerQuotient H.1) (O H)) (m H + 1) u = 0 := by
  have := A.t2Space
  have := A.finiteFixedOrbits
  have hHc := CellExtensionAssumptions.isClosed_of_mem H
  have := discreteTopology_normalizerQuotient hHc
  exact (((closedOrbitComplex K hHc).absoluteForgetClass_injective_iff
    (univ_subset_closedOrbitComplex K hHc ((A.cellular K).dim_le H H.2.1.1 H.2.2))
    ((A.cellular K).cyclicTarget H) (O H)
    (CellExtensionAssumptions.stabilizer_closedOrbitComplex H.1)).1 h).2 u hu

include A K

/-- **Theorem 5.4(a)** (p. 106). The set `[X; Y]_G` of the equivariant homotopy classes is not
empty. -/
theorem theorem_5_4_a : Nonempty (GHomotopySet G X Y) := (A.cellular K).nonempty_gHomotopySet

/-- **Theorem 5.4(b)** (p. 106). Let `H` be in `Φ(G, X, Y)`, and let `f₁, f₂ : X^H → Y^H` be
`W(H)`-maps whose restrictions to `X^{>H}` are `W(H)`-homotopic, by the homotopy `h`. Then
`f₁^* O_H - f₂^* O_H` belongs to `ω_H · H^{n(H)}(X^H; ℤ)`. -/
theorem theorem_5_4_b (H : weylSupport X Y (fun H ↦ m H + 1)) [Fintype (NormalizerQuotient H.1)]
    {f₁ f₂ : C(fixedPoints H.1 X, fixedPoints H.1 Y)}
    (hf₁ : ∀ (w : NormalizerQuotient H.1) x, f₁ (w • x) = w • f₁ x)
    (hf₂ : ∀ (w : NormalizerQuotient H.1) x, f₂ (w • x) = w • f₂ x)
    (h : unitInterval × fixedPoints H.1 X → fixedPoints H.1 Y)
    (hc : ContinuousOn h (univ ×ˢ ((↑) ⁻¹' fixedAbove H.1 X)))
    (hG : ∀ (w : NormalizerQuotient H.1) t, ∀ x : fixedPoints H.1 X,
      (x : X) ∈ fixedAbove H.1 X → h (t, w • x) = w • h (t, x))
    (h0 : ∀ x : fixedPoints H.1 X, (x : X) ∈ fixedAbove H.1 X → h (0, x) = f₁ x)
    (h1 : ∀ x : fixedPoints H.1 X, (x : X) ∈ fixedAbove H.1 X → h (1, x) = f₂ x) :
    ∃ β : integralCohomology (fixedPoints H.1 X) (m H + 1),
      integralPullback f₁ (m H + 1) (O H).generator -
          integralPullback f₂ (m H + 1) (O H).generator =
        absoluteWeightedNorm (fixedPoints H.1 X)
          (orientationSign (G := NormalizerQuotient H.1) (O H)) (m H + 1) β :=
  have := A.t2Space
  have := A.finiteFixedOrbits
  (A.cellular K).exists_absoluteWeightedNorm_eq O H hf₁ hf₂ h hc hG h0 h1

/-- **Theorem 5.4(c)** (p. 106). Let `H` be in `Φ(G, X, Y)` with `dim X^{>H} < n(H)`, let
`f : X^{>H} → Y^H` be a `W(H)`-map and `β ∈ H^{n(H)}(X^H; ℤ)`. Then `f` has extensions to
`W(H)`-maps `f₁, f₂ : X^H → Y^H` with `f₁^* O_H = f₂^* O_H + ω_H · β`. -/
theorem theorem_5_4_c (H : weylSupport X Y (fun H ↦ m H + 1)) [Fintype (NormalizerQuotient H.1)]
    (hdim : HasCoveringDimLE (fixedAbove H.1 X) (m H))
    (f : C(((↑) ⁻¹' fixedAbove H.1 X : Set (fixedPoints H.1 X)), fixedPoints H.1 Y))
    (hf : ∀ (w : NormalizerQuotient H.1)
      (x x' : ((↑) ⁻¹' fixedAbove H.1 X : Set (fixedPoints H.1 X))),
      x'.1 = w • x.1 → f x' = w • f x)
    (β : integralCohomology (fixedPoints H.1 X) (m H + 1)) :
    ∃ f₁ f₂ : C(fixedPoints H.1 X, fixedPoints H.1 Y),
      (∀ (w : NormalizerQuotient H.1) x, f₁ (w • x) = w • f₁ x) ∧
      (∀ (w : NormalizerQuotient H.1) x, f₂ (w • x) = w • f₂ x) ∧
      (∀ x : ((↑) ⁻¹' fixedAbove H.1 X : Set (fixedPoints H.1 X)), f₁ x = f x) ∧
      (∀ x : ((↑) ⁻¹' fixedAbove H.1 X : Set (fixedPoints H.1 X)), f₂ x = f x) ∧
      integralPullback f₁ (m H + 1) (O H).generator =
        integralPullback f₂ (m H + 1) (O H).generator +
          absoluteWeightedNorm (fixedPoints H.1 X)
            (orientationSign (G := NormalizerQuotient H.1) (O H)) (m H + 1) β := by
  have := A.t2Space
  have := A.finiteFixedOrbits
  refine (A.cellular K).exists_pair_absoluteWeightedNorm O H (fun x hx ↦ ?_) f
    (fun w x ↦ hf w x _ rfl) β
  -- the fixed point set of the isotropy group of `x` is a closed subset of `X^{>H}`
  have hHx : H.1 ≤ stabilizer G x := fun a ha ↦ hx.1 ⟨a, ha⟩
  have hsub : fixedPoints (stabilizer G x) X ⊆ fixedAbove H.1 X := fun y hy ↦
    ⟨fun a ↦ hy ⟨a, hHx a.2⟩, fun h ↦ hx.2 (le_antisymm
      (fun a ha ↦ h.le (hy ⟨a, ha⟩)) hHx)⟩
  have hcl : Topology.IsClosedEmbedding (inclusion hsub) :=
    ⟨.inclusion hsub, by
      rw [range_inclusion]
      exact (isClosed_fixedPoints_of_subgroup (stabilizer G x)).preimage continuous_subtype_val⟩
  exact (K.fixedPoints_subset_of_hasCoveringDimLE (hcl.hasCoveringDimLE hdim)
    (fun a ↦ a.2)).resolve_left (notMem_empty x)

/-- **Theorem 5.4(d)** (p. 106), classification. Let the condition (5.25) hold for every `H` in
`Φ(G, X, Y)`. Two `G`-maps `f₁, f₂ : X → Y` are `G`-homotopic if and only if
`(f₁|X^H)^* O_H = (f₂|X^H)^* O_H` for every `H` in `Φ(G, X, Y)`. -/
theorem theorem_5_4_d (h : ∀ H, A.Condition K O H) (f₁ f₂ : GMap G X Y) :
    IsGHomotopic G f₁.1 f₂.1 ↔ ∀ H : weylSupport X Y (fun H ↦ m H + 1),
      integralPullback (f₁.fixed H.1) (m H + 1) (O H).generator =
        integralPullback (f₂.fixed H.1) (m H + 1) (O H).generator :=
  have := A.t2Space
  have := A.finiteFixedOrbits
  (A.cellular K).isGHomotopic_iff O A.finite_orbitTypes h f₁ f₂

/-- **Theorem 5.4(d)** (p. 106), the equivalence for one subgroup. For `H` in `Φ(G, X, Y)` the
condition (5.25) holds if and only if any two `W(H)`-maps `f₁, f₂ : X^H → Y^H` which agree on
`X^{>H}` and satisfy `f₁^* O_H = f₂^* O_H` are `W(H)`-homotopic relative to `X^{>H}`. -/
theorem theorem_5_4_d_iff (H : weylSupport X Y (fun H ↦ m H + 1)) :
    A.Condition K O H ↔ ∀ f₁ f₂ : C(fixedPoints H.1 X, fixedPoints H.1 Y),
      (∀ (w : NormalizerQuotient H.1) x, f₁ (w • x) = w • f₁ x) →
      (∀ (w : NormalizerQuotient H.1) x, f₂ (w • x) = w • f₂ x) →
      EqOn f₁ f₂ ((↑) ⁻¹' fixedAbove H.1 X) →
      integralPullback f₁ (m H + 1) (O H).generator =
        integralPullback f₂ (m H + 1) (O H).generator →
      EquivariantHomotopicRel (NormalizerQuotient H.1) f₁ f₂ ((↑) ⁻¹' fixedAbove H.1 X) :=
  have := A.t2Space
  have := A.finiteFixedOrbits
  (A.cellular K).orbitInjective_iff O H

/-! ### Remark 5.5 -/

/-- **Remark 5.5** (p. 106), relative form of Theorem 5.4(a). Let `𝔉` be a closed family of
subgroups and let `X(𝔉)` be the set of the points whose isotropy group belongs to `𝔉`. Every
`G`-map `X(𝔉) → Y` extends to a `G`-map `X → Y`. -/
theorem remark_5_5_extension {𝔉 : Set (Subgroup G)} (h𝔉 : IsClosedFamily 𝔉) (κ : X → Y)
    (hκ : ContinuousOn κ (isotropyIn 𝔉))
    (hκG : ∀ (g : G), ∀ x ∈ isotropyIn (X := X) 𝔉, κ (g • x) = g • κ x) :
    ∃ f : GMap G X Y, ∀ x ∈ isotropyIn (X := X) 𝔉, f.1 x = κ x :=
  (A.cellular K).exists_extension h𝔉 κ hκ hκG

/-- **Remark 5.5** (p. 106), relative form of Theorem 5.4(d). Let `𝔉` be a closed family of
subgroups, and let `f₁, f₂ : X → Y` be `G`-maps. Suppose that the condition (5.25) and
`(f₁|X^H)^* O_H = (f₂|X^H)^* O_H` hold for all `H` in `Φ(G, X, Y)` which do not belong to `𝔉`. Then
every `G`-homotopy between the restrictions of `f₁` and `f₂` to `X(𝔉)` extends to a `G`-homotopy
between `f₁` and `f₂`. -/
theorem remark_5_5_homotopy {𝔉 : Set (Subgroup G)} (h𝔉 : IsClosedFamily 𝔉)
    (h : ∀ H : weylSupport X Y (fun H ↦ m H + 1), H.1 ∉ 𝔉 → A.Condition K O H) {f₁ f₂ : GMap G X Y}
    (hd : ∀ H : weylSupport X Y (fun H ↦ m H + 1), H.1 ∉ 𝔉 →
      integralPullback (f₁.fixed H.1) (m H + 1) (O H).generator =
        integralPullback (f₂.fixed H.1) (m H + 1) (O H).generator) {h₀ : unitInterval × X → Y}
    (hh₀ : IsGHomotopyOn f₁ f₂ 𝔉 h₀) :
    ∃ F : C(unitInterval × X, Y), (∀ (g : G) t x, F (t, g • x) = g • F (t, x)) ∧
      (∀ x, F (0, x) = f₁.1 x) ∧ (∀ x, F (1, x) = f₂.1 x) ∧
        ∀ t, ∀ x ∈ isotropyIn (X := X) 𝔉, F (t, x) = h₀ (t, x) :=
  have := A.t2Space
  have := A.finiteFixedOrbits
  (A.cellular K).exists_isGHomotopyOn O A.finite_orbitTypes h𝔉 h hd hh₀

omit A K

omit [ContinuousSMul G Y] [T2Space X] in
/-- **Remark 5.5** (p. 106), the Basic Lemma for infinite compact Lie groups. Let the infinite
compact Lie group `G` act freely on the cells of `(X, L)`, let `X` have dimension at most
`n = m + 1`, and let `Y` be `(n - 1)`-connected. Two equivariant maps `f, g : X → Y` which agree on
`L` are equivariantly homotopic relative to `L`, and `ωⁿ(f, g) = 0`. So the Basic Lemma holds with
`ω = 0`. -/
theorem remark_5_5_infinite [T2Space X] [ContinuousSMul G Y] [Nonempty Y] [Infinite G] {L : Set X}
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (K : RelGCWComplex.{0, 0} G (univ : Set X) L) (hfree : ∀ x ∉ L, stabilizer G x = ⊥) {m : ℕ}
    (hdim : HasCoveringDimLE X (m + 1))
    (hY : ∀ k < m + 1, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y)) {f g : C(X, Y)}
    (hf : ∀ (a : G) x, f (a • x) = a • f x) (hg : ∀ (a : G) x, g (a • x) = a • g x)
    (h : EqOn f g L) :
    EquivariantHomotopicRel G f g L ∧
      ∀ v : integralCohomology Y (m + 1), differenceClass h v = 0 :=
  ⟨K.equivariantHomotopicRel_of_infinite hfree hG hdim hY hf hg h,
    K.differenceClass_eq_zero_of_infinite hfree hG hdim hY hf hg h⟩

/-! ### Remark 5.6 -/

section Smooth

attribute [local instance] compactSpace_fixedPoints_of_subgroup

omit [IsTopologicalGroup G] [ContinuousSMul G X]

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG) [ChartedSpace HG G]
  [LieGroup IG ∞ G]
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type*} [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX) [IX.Boundaryless]
  [ChartedSpace HX X] [IsManifold IX ∞ X] [CompactSpace X] [SecondCountableTopology X]
  [ContMDiffSMul IG IX ∞ G X]

include IG IX

/-- **Remark 5.6** (p. 107). Let the compact Lie group `G` act smoothly on the closed manifold `X`,
and let the assumptions of Theorem 5.4 hold. For `H` in `Φ(G, X, Y)` let `X^H` be an oriented
manifold of dimension `n(H)` on whose orientation `W(H)` acts by `e_H`, as on `H^{n(H)}(Y^H; ℤ)`:
for `w ∈ W(H)` the class of the point `w x` in `H^{n(H)}(X^H; ℤ)` is mapped by `w^*` to `e_H(w)`
times the class of `x`. If `H` satisfies the condition (5.25'), it satisfies the condition (5.25),
and so also the printed form of this condition (`HopfData.Condition.kernel`). -/
theorem remark_5_6 [IsTopologicalGroup G] [ContinuousSMul G X] (A : HopfData G X Y m)
    (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅) (O : TargetOrientations X Y m)
    (H : weylSupport X Y (fun H ↦ m H + 1))
    [ChartedSpace (EuclideanSpace ℝ (Fin (m H + 1))) (fixedPoints H.1 X)]
    (OX : HomologicalOrientation (fixedPoints H.1 X) (EuclideanSpace ℝ (Fin (m H + 1))) (m H + 1))
    (hε : ∀ (w : NormalizerQuotient H.1) (x : fixedPoints H.1 X),
      integralPullback (translation (fixedPoints H.1 X) w) (m H + 1)
        (pointCohomologyClass OX finrank_euclideanSpace_fin (w • x)) =
          ((orientationSign (G := NormalizerQuotient H.1) (O H) w : ℤˣ) : ℤ) •
            pointCohomologyClass OX finrank_euclideanSpace_fin x)
    (hcod : CodimensionOneCondition X H.1) : A.Condition K O H :=
  have := A.t2Space
  have := A.finiteFixedOrbits
  have := compactSpace_fixedPoints_of_subgroup (X := X) H.1
  (A.cellular K).orbitInjective_of_codimensionOne O A.lie
    (isLocallySmooth_of_contMDiffSMul IG IX G X) H OX finrank_euclideanSpace_fin hε hcod

/-- **Remark 5.6** (p. 107) for connected `X^H`. The condition on the orientations is that
`w ∈ W(H)` acts on `H^{n(H)}(X^H; ℤ)` by the multiplication with `e_H(w)`, as on
`H^{n(H)}(Y^H; ℤ)`. -/
theorem remark_5_6_connected [IsTopologicalGroup G] [ContinuousSMul G X] (A : HopfData G X Y m)
    (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅) (O : TargetOrientations X Y m)
    (H : weylSupport X Y (fun H ↦ m H + 1))
    [ChartedSpace (EuclideanSpace ℝ (Fin (m H + 1))) (fixedPoints H.1 X)]
    [ConnectedSpace (fixedPoints H.1 X)]
    (OX : HomologicalOrientation (fixedPoints H.1 X) (EuclideanSpace ℝ (Fin (m H + 1))) (m H + 1))
    (hε : ∀ (w : NormalizerQuotient H.1) (v : integralCohomology (fixedPoints H.1 X) (m H + 1)),
      integralPullback (translation (fixedPoints H.1 X) w) (m H + 1) v =
        ((orientationSign (G := NormalizerQuotient H.1) (O H) w : ℤˣ) : ℤ) • v)
    (hcod : CodimensionOneCondition X H.1) : A.Condition K O H :=
  have := compactSpace_fixedPoints_of_subgroup (X := X) H.1
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (m H + 1)))
    (fixedPoints H.1 X)
  have := pathConnectedSpace_iff_connectedSpace.2 ‹ConnectedSpace (fixedPoints H.1 X)›
  remark_5_6 IG IX A K O H OX (fun w x ↦
    integralPullback_pointCohomologyClass OX finrank_euclideanSpace_fin (hε w) x (w • x)) hcod

/-- **Remark 5.6** (p. 107), the conclusion of Theorem 5.4(d). Let the assumptions of `remark_5_6`
hold for every `H` in `Φ(G, X, Y)`. Two `G`-maps `f₁, f₂ : X → Y` are `G`-homotopic if and only if
`(f₁|X^H)^* O_H = (f₂|X^H)^* O_H` for every `H` in `Φ(G, X, Y)`. -/
theorem remark_5_6_classification [IsTopologicalGroup G] [ContinuousSMul G X]
    (A : HopfData G X Y m) (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅)
    (O : TargetOrientations X Y m)
    [∀ H : weylSupport X Y (fun H ↦ m H + 1),
      ChartedSpace (EuclideanSpace ℝ (Fin (m H + 1))) (fixedPoints H.1 X)]
    (OX : ∀ H : weylSupport X Y (fun H ↦ m H + 1),
      HomologicalOrientation (fixedPoints H.1 X) (EuclideanSpace ℝ (Fin (m H + 1))) (m H + 1))
    (hε : ∀ (H : weylSupport X Y (fun H ↦ m H + 1)) (w : NormalizerQuotient H.1)
      (x : fixedPoints H.1 X), integralPullback (translation (fixedPoints H.1 X) w) (m H + 1)
        (pointCohomologyClass (OX H) finrank_euclideanSpace_fin (w • x)) =
          ((orientationSign (G := NormalizerQuotient H.1) (O H) w : ℤˣ) : ℤ) •
            pointCohomologyClass (OX H) finrank_euclideanSpace_fin x)
    (hcod : ∀ H : weylSupport X Y (fun H ↦ m H + 1), CodimensionOneCondition X H.1)
    (f₁ f₂ : GMap G X Y) : IsGHomotopic G f₁.1 f₂.1 ↔
      ∀ H : weylSupport X Y (fun H ↦ m H + 1),
        integralPullback (f₁.fixed H.1) (m H + 1) (O H).generator =
          integralPullback (f₂.fixed H.1) (m H + 1) (O H).generator :=
  theorem_5_4_d A K O (fun H ↦ remark_5_6 IG IX A K O H (OX H) (hε H) (hcod H)) f₁ f₂

end Smooth

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space X]
  [ContinuousSMul G X] in
/-- **Remark 5.6** (p. 107), nilpotent groups. The condition (5.25') holds for every action of a
nilpotent group: for isotropy groups `H < K` one has `N(H) ∩ K ≠ H`. -/
theorem remark_5_6_nilpotent [Group.IsNilpotent G] (H : Subgroup G) :
    CodimensionOneCondition X H :=
  .of_isNilpotent H

end KushkuleyBalanov
