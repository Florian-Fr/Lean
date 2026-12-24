module

public import TopComb.EquivariantRetracts.FiniteComplex

/-!
# Chapter II, Section 8: Euclidean neighbourhood retracts and `G`-ENRs

T. tom Dieck, *Transformation Groups*, II (8.8)–(8.12), pp. 158–159.

* An ENR is `TopComb.IsENR X`: `X` is empty or embeds in some `ℝⁿ` as a retract of an open
  neighbourhood. A `G`-ENR is `TopComb.IsGENR G X`: `X` is empty or embeds equivariantly in an
  orthogonal representation of `G` as an equivariant retract of an invariant open neighbourhood.
* A space is locally `(n - 1)`-connected (p. 159) if it satisfies `TopComb.IsLocallyConnBelow n`.
* `G` is a compact Lie group: a compact group with `TopologicalGroup.IsFiniteDimRealLieGroup G`.
* "Separable metric" is read as separable and metrizable, and "finite-dimensional" as finite
  covering dimension.
-/

@[expose] public section

open TopComb MulAction Topology TopologicalSpace

namespace TomDieck

/-- **Proposition (8.8)** (p. 159). If `X ⊆ ℝⁿ` is locally `(n - 1)`-connected and locally compact,
then `X` is an ENR. -/
theorem proposition_II_8_8 {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) [LocallyCompactSpace X]
    (hX : IsLocallyConnBelow n X) : IsENR X := by
  rcases isEmpty_or_nonempty X with h | h
  · exact Or.inl h
  · exact Or.inr (hX.isEuclideanNeighborhoodRetract IsEmbedding.subtypeVal)

/-- **Local contractibility of ENRs** (p. 159). An ENR is locally contractible in the sense of the
book: every neighbourhood `V` of a point `x` contains a neighbourhood `W` of `x` with a homotopy
in `V` from the inclusion of `W` to the constant map `x` which fixes `x`. -/
theorem enr_locallyContractible {X : Type*} [TopologicalSpace X] (hX : IsENR X) (x : X)
    {V : Set X} (hV : V ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, W ⊆ V ∧ ∃ H : X × unitInterval → X, ContinuousOn H (W ×ˢ Set.univ) ∧
      (∀ w ∈ W, ∀ t, H (w, t) ∈ V) ∧ (∀ w ∈ W, H (w, 0) = w) ∧ (∀ w ∈ W, H (w, 1) = x) ∧
        ∀ t, H (x, t) = x :=
  hX.exists_contraction hV

/-- **Characterization of ENRs** (p. 159, after (8.8)). A space is an ENR if and only if it is
locally compact, separable metric, finite-dimensional, and locally contractible. -/
theorem enr_iff {X : Type*} [TopologicalSpace X] :
    IsENR X ↔ MetrizableSpace X ∧ SeparableSpace X ∧ LocallyCompactSpace X ∧
      (∃ n, HasCoveringDimLE X n) ∧ LocallyContractibleSpace X :=
  isENR_iff

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  {X : Type*} [TopologicalSpace X] [MulAction G X]

/-- **Proposition (8.9)** (p. 159). Let `X` be a `G`-ENR. Then the orbit space `X/G` is an ENR. -/
theorem proposition_II_8_9 (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsGENR G X) :
    IsENR (orbitRel.Quotient G X) :=
  hX.isENR_orbitSpace hG

/-- **Proposition (8.10)** (Jaworowski; p. 159). Let `X` be a `G`-space which is separable metric
and finite-dimensional. Then `X` is a `G`-ENR if and only if `X` is locally compact, has a finite
number of orbit types, and, for every isotropy group `H ⊆ G` of `X`, the fixed point set `X^H` is
an ENR. -/
theorem proposition_II_8_10 (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [ContinuousSMul G X] [MetrizableSpace X] [SeparableSpace X] {n : ℕ}
    (hdim : HasCoveringDimLE X n) :
    IsGENR G X ↔ LocallyCompactSpace X ∧ (Set.range (orbitTypeOf G : X → OrbitType G)).Finite ∧
      ∀ x : X, IsENR (fixedSubMulAction (stabilizer G x) X) := by
  rw [isGENR_iff hG]
  exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨inferInstance, inferInstance, ⟨n, hdim⟩, h⟩⟩

/-- **Corollary (8.11)** (p. 159). If `X` is a `G`-ENR, then the subspace `X_(H)` of the points
whose isotropy group is conjugate to `H` is a `G`-ENR for every (closed) subgroup `H ⊆ G`. -/
theorem corollary_II_8_11 (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsGENR G X)
    {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    IsGENR G (⟨pointsOfType G H, fun g _ ↦ smul_mem_pointsOfType g⟩ : SubMulAction G X) :=
  hX.pointsOfType hG hH

universe u

/-- **Proposition (8.12)** (p. 159). A finite `G`-complex `X` is a `G`-ENR. -/
theorem proposition_II_8_12 {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (X : FiniteGComplex G) :
    IsGENR G X.space :=
  X.isGENR hG

end TomDieck
