module

public import TopComb.TransformationGroups.ConicalOrbit
public import TopComb.TransformationGroups.ConicalNeighborhood
public import TopComb.TransformationGroups.LinearCone
public import TopComb.TransformationGroups.OrbitStructure
public import TopComb.CompactLie.LieBridge

/-!
# Chapter II, Section 8: conical orbit structures

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Chapter II, Section 8: conical orbit structures (Definition II.8.1) and the extension of a
homeomorphism near the vertex to a homeomorphism of conical orbit structures (Theorem II.8.2), and
the equivalence of a `G`-space with a neighborhood of a closed invariant set when both have
conical orbit structures (Theorem II.8.3), and its consequence for manifolds with a linear
coordinate system about a stationary point (Corollary II.8.4) or a linear slice (Corollary
II.8.5).

Encodings. The open cone `C°B = (B × ℝ₊)/(B × {0})` is `TopComb.OpenCone B`, the quotient of
`B × ℝ≥0` collapsing `B × {0}` to one point, with the quotient topology. The class of `(b, s)` is
`TopComb.OpenCone.mk b s`; the vertex `b₀`, the point corresponding to `B × {0}`, is
`OpenCone.mk b 0` for any `b`. The ray coordinate `pr : C°B − {b₀} → B` is read off the
representatives `mk b s` with `s ≠ 0`.

An orbit structure on a space `Y` is a function `tY : Y → α` to the set `α` of orbit types (no
continuity is assumed); the statements hold for an arbitrary type `α` of labels, as the remark at
the end of the section allows (any structure constant along the rays). An orbit structure
preserving map `f` satisfies `tY ∘ f = tW`. A homeomorphism of `W` onto an open neighborhood `U`
of `y₀` is a homeomorphism `W ≃ₜ U` onto the subspace `U`, with `U` open and `y₀ ∈ U`. Paracompact
spaces are Hausdorff (`[ParacompactSpace B] [T2Space B]`), as in Dugundji's *Topology*, which the
book cites (p. 102). No Hausdorff hypothesis on `Y` and `W` is needed: they are homeomorphic to
cones on paracompact Hausdorff spaces.

In Theorem II.8.3, a Lie group is, as in Section 0.6, a group with a smooth structure
`LieGroup I ∞ G` modelled on a finite-dimensional real space `E`; `G`-spaces are Hausdorff spaces
with a continuous action, orbit spaces are `MulAction.orbitRel.Quotient`, and the equivalence of
`G`-spaces is `EquivariantHomeomorph` (see `ChapterI.lean`). An invariant open set `U ⊆ X` is a
`SubMulAction G X` whose carrier is open, a `G`-space with the restricted action. The space
`X/A` with `A` collapsed to the point `{A}` has orbit space `(X/A)/G`, the orbit space `X/G` with
the image `A/G` of `A` collapsed to the point `{A}*`. A conical structure on it with vertex `{A}*`
and base `(B, tB)` is read through `X/G`: a map `c : X/G → C°B` with
`TopComb.IsConicalCollapse G A tB c` (`isConicalCollapse_iff`), that is, a quotient map sending
exactly `A/G` to the vertex, injective off `A/G`, and carrying the orbit type of each `x ∉ A` to
the label of the ray through `c(G x)`; it induces a homeomorphism `(X/A)/G ≅ C°B` taking `{A}*` to
the vertex. A "completely paracompact" space, every open subspace of which is paracompact
(p. 102), is a Hausdorff space with `TopComb.HereditarilyParacompact`.

In Corollary II.8.4, a manifold is a Hausdorff, second countable space `M` with charts in
`ℝⁿ = EuclideanSpace ℝ (Fin n)` (`ChartedSpace`). A coordinate system about `x₀` in which `G`
acts linearly is a homeomorphism `φ : OpenPartialHomeomorph M ℝⁿ` of an invariant open
neighborhood `φ.source` of `x₀` onto an open subset of `ℝⁿ` with `φ(g x) = π(g) φ(x)` on
`φ.source`, for a continuous representation `π : ContRepresentation ℝ G ℝⁿ`. Euclidean space with
this linear action is `ℝⁿ` with `g v = π(g) v`, and an equivalence with it is a homeomorphism
`Ψ : M ≃ₜ ℝⁿ` with `Ψ(g x) = π(g) Ψ(x)`. In Corollary II.8.5, a `G`-manifold is such a manifold
with a continuous action of `G`, and a slice `V` at `x₀` is a `SubMulAction` of `H = G_{x₀}` with
`TopComb.IsSlice G x₀ V` (Definition II.4.1). It has the form of euclidean space with linear
`H`-action when there are a continuous representation `π` of `H` on `ℝᵐ` and a homeomorphism
`ψ : V ≃ₜ ℝᵐ` with `ψ(h v) = π(h) ψ(v)`. The twisted product `G ×_H V` is
`TopComb.TwistedProduct H V` (see `ChapterII.lean`).
-/

@[expose] public section

noncomputable section

open Set Topology TopComb TopComb.OpenCone

open scoped ContDiff

namespace CompactTransformationGroups

/-- **Definition II.8.1** (p. 99). Let `tY : Y → α` and `tB : B → α` be orbit structures and let
`y₀ ∈ Y`. Then `(Y, tY)` is conical with base `(B, tB)` and vertex `y₀` if there is a
homeomorphism `h : C°B → Y` with `h(b₀) = y₀` such that `tY ∘ h = tB ∘ pr` on `C°B − {b₀}`. -/
theorem isConical_iff {Y B α : Type*} [TopologicalSpace Y] [TopologicalSpace B] (tY : Y → α)
    (tB : B → α) (y₀ : Y) :
    IsConical tY tB y₀ ↔ ∃ h : OpenCone B ≃ₜ Y, (∀ b, h (OpenCone.mk b 0) = y₀) ∧
      ∀ b s, s ≠ 0 → tY (h (OpenCone.mk b s)) = tB b :=
  Iff.rfl

/-- **Theorem II.8.2** (p. 99). Suppose that `(Y, tY)` and `(W, tW)` are conical orbit
structures with vertices `y₀` and `w₀` and paracompact bases `B` and `D`, respectively. Let
`f : W → Y` be an orbit structure preserving homeomorphism onto an open neighborhood `U` of `y₀`
and taking `w₀` to `y₀`. Then there is an orbit structure preserving homeomorphism of `W` onto
`Y` coinciding with `f` on some neighborhood of `w₀`. -/
theorem theorem_II_8_2 {Y W B D α : Type*} [TopologicalSpace Y] [TopologicalSpace W]
    [TopologicalSpace B] [TopologicalSpace D] [ParacompactSpace B] [T2Space B]
    [ParacompactSpace D] [T2Space D] {tY : Y → α} {tW : W → α} {tB : B → α} {tD : D → α}
    {y₀ : Y} {w₀ : W} (hY : IsConical tY tB y₀) (hW : IsConical tW tD w₀) (U : Set Y)
    (hU : IsOpen U) (_hyU : y₀ ∈ U) (f : W ≃ₜ U) (hf : ∀ w, tY (f w) = tW w)
    (hfw : (f w₀ : Y) = y₀) :
    ∃ g : W ≃ₜ Y, (∀ w, tY (g w) = tW w) ∧ ∀ᶠ w in 𝓝 w₀, g w = f w :=
  hY.exists_homeomorph_eventuallyEq hW (hU.isOpenEmbedding_subtypeVal.comp f.isOpenEmbedding)
    hfw hf

/-- **Theorem II.8.2** (p. 99), for orbit structures with values in the set `OrbitType G` of
orbit types of a group `G`, with orbit structure preservation as `PreservesOrbitStructure`. -/
theorem theorem_II_8_2_orbitType {G Y W B D : Type*} [Group G] [TopologicalSpace Y]
    [TopologicalSpace W] [TopologicalSpace B] [TopologicalSpace D] [ParacompactSpace B]
    [T2Space B] [ParacompactSpace D] [T2Space D] {tY : Y → OrbitType G} {tW : W → OrbitType G}
    {tB : B → OrbitType G} {tD : D → OrbitType G} {y₀ : Y} {w₀ : W} (hY : IsConical tY tB y₀)
    (hW : IsConical tW tD w₀) (U : Set Y) (hU : IsOpen U) (hyU : y₀ ∈ U) (f : W ≃ₜ U)
    (hf : PreservesOrbitStructure G tW tY fun w => (f w : Y)) (hfw : (f w₀ : Y) = y₀) :
    ∃ g : W ≃ₜ Y, PreservesOrbitStructure G tW tY g ∧ ∀ᶠ w in 𝓝 w₀, g w = f w :=
  theorem_II_8_2 hY hW U hU hyU f hf hfw

/-- **Conical orbit structures on `(X/A)/G`.** The orbit structure on `(X/A)/G` is conical with
vertex `{A}*` and base `(B, tB)`, read through the orbit space `X/G`, when `c : X/G → C°B` is a
quotient map, the points `G x` sent to the vertex are those with `x ∈ A`, `c` is injective off the
vertex, and the orbit type of each `x ∉ A` is the label `tB b` of the point `[b, s]`, `s ≠ 0`,
of `C°B` that `c` sends `G x` to. -/
theorem isConicalCollapse_iff {G X B : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    [TopologicalSpace B] (A : Set X) (tB : B → OrbitType G)
    (c : MulAction.orbitRel.Quotient G X → OpenCone B) :
    IsConicalCollapse G A tB c ↔ IsQuotientMap c ∧
      (∀ x, radius (c (Quotient.mk _ x)) = 0 ↔ x ∈ A) ∧
      (∀ q q', c q = c q' → radius (c q) ≠ 0 → q = q') ∧
      ∀ x, x ∉ A → ∀ b s, s ≠ 0 → c (Quotient.mk _ x) = OpenCone.mk b s →
        orbitTypeOf G x = tB b := by
  refine ⟨fun h => ⟨h.isQuotientMap, h.radius_eq_zero_iff, h.injective, fun x hx b s hs hbs => ?_⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, fun x hx => ?_⟩⟩
  · have := h.label_eq x hx
    rw [hbs, label_mk_of_ne_zero tB b hs] at this
    exact (Option.some_injective _ this).symm
  · obtain ⟨b, s, hbs⟩ := exists_eq_mk (c (Quotient.mk _ x))
    have hs : s ≠ 0 := fun hs => hx ((h₂ x).1 (by rw [hbs, radius_mk, hs]))
    rw [hbs, label_mk_of_ne_zero tB b hs, h₄ x hx b s hs hbs]

section LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

include I

/-- **Theorem II.8.3** (p. 103). Let `X` be a `G`-space, with `G` compact Lie, and let `A ⊆ X`
be a closed invariant subspace. Suppose that the orbit structure on `(X/A)/G` is conical with
vertex `{A}*` and paracompact base. Suppose that `U ⊆ X` is an invariant open neighborhood of `A`
and that the orbit structure on `(U/A)/G` is also conical with vertex `{A}*` and completely
paracompact base (unrelated to the cone structure of `(X/A)/G`). Then `U` and `X` are equivalent
as `G`-spaces via an equivalence which is the identity in some neighborhood of `A`. -/
theorem theorem_II_8_3 [CompactSpace G] {X : Type*} [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] (A : Set X) (_hA : IsClosed A)
    (_hAG : ∀ g : G, ∀ x ∈ A, g • x ∈ A) {B : Type*} [TopologicalSpace B] [ParacompactSpace B]
    [T2Space B] {tB : B → OrbitType G} {c : MulAction.orbitRel.Quotient G X → OpenCone B}
    (hc : IsConicalCollapse G A tB c) (U : SubMulAction G X) (hU : IsOpen (U : Set X))
    (hAU : A ⊆ U) {D : Type*} [TopologicalSpace D] [T2Space D] (hD : HereditarilyParacompact D)
    {tD : D → OrbitType G} {cU : MulAction.orbitRel.Quotient G U → OpenCone D}
    (hcU : IsConicalCollapse G {u : U | (u : X) ∈ A} tD cU) :
    ∃ Φ : EquivariantHomeomorph G U X, ∃ V : Set X, IsOpen V ∧ A ⊆ V ∧ V ⊆ U ∧
      ∀ u : U, (u : X) ∈ V → Φ u = u := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have hι := hU.isOpenEmbedding_subtypeVal
  obtain ⟨Φ, W, hW, hAW, hΦW⟩ := exists_equivariantHomeomorph_of_isConicalCollapse hG hD hc hι
    (fun _ _ => rfl) (fun x hx => ⟨⟨x, hAU hx⟩, rfl⟩) hcU
  refine ⟨Φ, Subtype.val '' W, hι.isOpenMap W hW, fun x hx => ⟨⟨x, hAU hx⟩, hAW hx, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨u, -, rfl⟩
    exact u.2
  · rintro u ⟨u', hu', hu'u⟩
    rw [← Subtype.ext hu'u]
    exact hΦW u' hu'

/-- **Corollary II.8.4** (p. 103). Let `M` be a manifold which is a `G`-space with `G` compact
Lie. Suppose that `x₀` is a stationary point and that the orbit structure on `M/G` is conical with
vertex `x₀*`. If there is a coordinate system about `x₀` in which `G` acts linearly, then the
`G`-space `M` is equivalent to euclidean space with this linear action. -/
theorem corollary_II_8_4 [CompactSpace G] {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] [ContinuousSMul G M] {x₀ : M} (hx₀ : ∀ g : G, g • x₀ = x₀)
    {B : Type*} [TopologicalSpace B] {tB : B → OrbitType G}
    (hM : IsConical (orbitStructure G) tB (Quotient.mk (MulAction.orbitRel G M) x₀))
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (hx₀φ : x₀ ∈ φ.source)
    (hφG : ∀ g : G, ∀ x ∈ φ.source, g • x ∈ φ.source)
    (π : ContRepresentation ℝ G (EuclideanSpace ℝ (Fin n))) (hπ : Continuous π)
    (hφπ : ∀ g : G, ∀ x ∈ φ.source, φ (g • x) = π g (φ x)) :
    ∃ Ψ : M ≃ₜ EuclideanSpace ℝ (Fin n), ∀ (g : G) x, Ψ (g • x) = π g (Ψ x) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  let U : SubMulAction G M := ⟨φ.source, fun g _ hx => hφG g _ hx⟩
  obtain ⟨Ψ, hΨ, -⟩ := exists_homeomorph_of_isConical_of_contRepresentation hG π hπ hx₀ hM U
    φ.open_source hx₀φ (φ := φ.source.domRestrict φ) φ.isOpenEmbedding_restrict
    fun g u => hφπ g u u.2
  exact ⟨Ψ, hΨ⟩

/-- **Corollary II.8.5** (p. 103). Let `M` be a `G`-manifold, `G` compact Lie. Suppose that the
orbit structure is conical with vertex `x₀*` and that there is a slice `V` at `x₀` which has the
form of euclidean space with linear `G_{x₀}`-action. Then `M` is equivalent, as a `G`-space, to
`G ×_H V`, where `H = G_{x₀}`. -/
theorem corollary_II_8_5 [CompactSpace G] {n m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] [ContinuousSMul G M] {x₀ : M} {B : Type*} [TopologicalSpace B]
    {tB : B → OrbitType G}
    (hM : IsConical (orbitStructure G) tB (Quotient.mk (MulAction.orbitRel G M) x₀))
    (V : SubMulAction (MulAction.stabilizer G x₀) M) (hV : IsSlice G x₀ (V : Set M))
    (π : ContRepresentation ℝ (MulAction.stabilizer G x₀) (EuclideanSpace ℝ (Fin m)))
    (hπ : Continuous π) (ψ : V ≃ₜ EuclideanSpace ℝ (Fin m))
    (hψ : ∀ (h : MulAction.stabilizer G x₀) v, ψ (h • v) = π h (ψ v)) :
    Nonempty (EquivariantHomeomorph G (TwistedProduct (MulAction.stabilizer G x₀) V) M) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  exact nonempty_equivariantHomeomorph_twistedProduct_of_isConical hG hM V hV π hπ ψ hψ

end LieGroup

end CompactTransformationGroups
