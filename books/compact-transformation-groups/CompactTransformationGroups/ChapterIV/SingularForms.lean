module

public import CompactTransformationGroups.ChapterIV.ToralOrbitTypes
public import CompactTransformationGroups.ChapterIV.TopDegree
public import CompactTransformationGroups.ChapterIV.NonprincipalOrbits
public import TopComb.Cech.ManifoldSingularAcyclic
public import TopComb.Cech.ManifoldSingularFixed

/-!
# Singular forms of Corollary IV.1.5 and Theorems IV.2.6 and IV.7.2

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972): Corollary IV.1.5 (p. 174), Theorem IV.2.6 (p. 179) and Theorem IV.7.2 (p. 201), with the
cohomological hypotheses and conclusions in singular cohomology. They follow from the Čech forms
(`corollary_IV_1_5`, `corollary_IV_1_5_mod`, `theorem_IV_2_6`, `theorem_IV_7_2`) because Čech and
singular cohomology agree on Hausdorff, second countable topological manifolds
(`TopComb.Cech.isIso_cechToSingular_of_chartedSpace`), on the fixed sets of locally smooth actions
on them (`TopComb.Cech.isIso_cechToSingular_fixedPoints`) and on their retracts.

Encodings. Singular cohomology `Hⁱ(X; M)` is `TopComb.Cech.singularCohomologyOf (TopCat.of X) R M i`
(TauCeti's `TopCat.singularCohomology`). "Acyclic over the integers" is
`TopComb.Cech.IsSingularAcyclic`: `X` is nonempty and `X → pt` induces isomorphisms in integral
singular cohomology. "Acyclic mod `p`" is `TopComb.Cech.IsSingularModCohomologyDisk p X 0`, and an
integral cohomology `n`-sphere is `TopComb.Cech.IsSingularIntCohomologySphere X n`
(`Hⁱ(X; ℤ) ≅ ℤ^{[i = 0] + [i = n]}`). The manifolds are Hausdorff and second countable, with
charts to `ℝⁿ`, in the universe `Type`; the other encodings are those of
`ChapterIV/ToralOrbitTypes.lean`, `ChapterIV/TopDegree.lean` and
`ChapterIV/NonprincipalOrbits.lean`.
-/

@[expose] public section

open Set MulAction TopComb TauCeti.Lie CategoryTheory

open scoped ContDiff

namespace CompactTransformationGroups

section Toral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [CompactSpace G]
  {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M]

include I n

/-- **Corollary IV.1.5, singular form** (p. 174). If `M` is a manifold which is acyclic over the
integers in singular cohomology and the toral group `G` acts locally smoothly on `M`, then `M^G`
is also acyclic over the integers in singular cohomology. -/
theorem corollary_IV_1_5_singular [ConnectedSpace G] (hM : IsLocallySmooth G M)
    (h : Cech.IsSingularAcyclic M) : Cech.IsSingularAcyclic (fixedPoints G M) := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  refine (Cech.isAcyclic_iff_isSingularAcyclic fun q =>
    Cech.isIso_cechToSingular_fixedPoints ℤ _ n hM q).1 (corollary_IV_1_5 I (n := n) hM ?_)
  exact (Cech.isAcyclic_iff_isSingularAcyclic_of_chartedSpace (EuclideanSpace ℝ (Fin n))).2 h

/-- **Corollary IV.1.5, mod `p` singular form** (p. 174). If `M` is a manifold with acyclic mod
`p` singular cohomology and the toral group `G` acts locally smoothly on `M`, then `M^G` also has
acyclic mod `p` singular cohomology. -/
theorem corollary_IV_1_5_mod_singular [ConnectedSpace G] (hM : IsLocallySmooth G M) {p : ℕ}
    [Fact p.Prime] (h : Cech.IsSingularModCohomologyDisk p M 0) :
    Cech.IsSingularModCohomologyDisk p (fixedPoints G M) 0 := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  refine (Cech.isModCohomologyDisk_iff_isSingularModCohomologyDisk p 0 fun q =>
    Cech.isIso_cechToSingular_fixedPoints (ZMod p) _ n hM q).1
      (corollary_IV_1_5_mod I (n := n) hM ?_)
  exact (Cech.isModCohomologyDisk_iff_isSingularModCohomologyDisk_of_chartedSpace
    (EuclideanSpace ℝ (Fin n)) p 0).2 h

end Toral

/-- **Theorem IV.2.6, singular form** (p. 179). Let `G ≈ ℤ₂` act locally smoothly on a compact
integral singular cohomology `n`-sphere `Σ` (an `n`-manifold) with `Σ^G` of dimension `n − 1`.
Then `Σ^G` is an integral singular cohomology `(n − 1)`-sphere, and `Σ*` is acyclic over the
integers in singular cohomology and has a global cross section in `Σ`. Stated for `n > 0`. -/
theorem theorem_IV_2_6_singular {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] {G : Type*} [Group G] [TopologicalSpace G] [MulAction G M]
    [ContinuousSMul G M] (hG : Nat.card G = 2) (hn : 0 < n) (hM : IsLocallySmooth G M)
    (hS : Cech.IsSingularIntCohomologySphere M n)
    (hF : Cech.IsLocallyEuclidean (n - 1) (fixedPoints G M)) (hFne : (fixedPoints G M).Nonempty) :
    Cech.IsSingularIntCohomologySphere (fixedPoints G M) (n - 1) ∧
      Cech.IsSingularAcyclic (orbitRel.Quotient G M) ∧
      ∃ s : orbitRel.Quotient G M → M, Continuous s ∧
        ∀ q, Quotient.mk (orbitRel G M) (s q) = q := by
  have hc := Cech.isIso_cechToSingular_of_chartedSpace ℤ Cech.intCoeff.{0} (X := M)
    (EuclideanSpace ℝ (Fin n))
  obtain ⟨h1, h2, s, hs, hsq⟩ := theorem_IV_2_6 hG hn hM
    ((Cech.isIntCohomologySphere_iff_isSingularIntCohomologySphere n hc).2 hS) hF hFne
  refine ⟨(Cech.isIntCohomologySphere_iff_isSingularIntCohomologySphere (n - 1) fun q =>
    Cech.isIso_cechToSingular_fixedPoints ℤ _ n hM q).1 h1, ?_, s, hs, hsq⟩
  -- `Σ*` is a retract of `Σ`
  refine (Cech.isAcyclic_iff_isSingularAcyclic fun q => ?_).1 h2
  have := hc q
  exact Cech.isIso_cechToSingular_of_comp_eq_id ℤ _ q
    (TopCat.ofHom ⟨s, hs⟩ : TopCat.of (orbitRel.Quotient G M) ⟶ TopCat.of M)
    (TopCat.ofHom ⟨Quotient.mk (orbitRel G M), continuous_quotient_mk'⟩)
    (by ext q; exact hsq q)

section Nonprincipal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]

include I in
/-- **Theorem IV.7.2, singular form** (p. 201). Let the compact Lie group `G` act locally
smoothly on the `n`-manifold `M`. Let `M` be acyclic over the integers in singular cohomology
(e.g., `M = ℝⁿ`) and assume either that a stationary point exists for `G` on `M` or that the
principal isotropy subgroup has nonmaximal rank in `G`. Then `B ∪ E` is connected. -/
theorem theorem_IV_7_2_singular {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
    (hacyc : Cech.IsSingularAcyclic M)
    (h : (∃ x₀ : M, ∀ g : G, g • x₀ = x₀) ∨
      ∃ x : M, IsPrincipalOrbit G x ∧ lieRank (stabilizer G x) < lieRank (⊤ : Subgroup G)) :
    IsPreconnected {x : M | IsSingularOrbit G x ∨ IsExceptionalOrbit G x} :=
  theorem_IV_7_2 I (n := n) hM
    ((Cech.isAcyclic_iff_isSingularAcyclic_of_chartedSpace (EuclideanSpace ℝ (Fin n))).2 hacyc) h

end Nonprincipal

end CompactTransformationGroups
