module

public import TopComb.TransformationGroups.KnotSpaceHalfBallTheorem

/-!
# Knot spaces: Sections V.10 and V.11

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Theorems V.10.2 and V.10.3 (p. 285), Theorem V.10.4 (p. 286) and Theorem V.11.1 (p. 287).

Encodings. The compact contractible `m`-manifold `X` with boundary `B` is given by a collar
`c : TopComb.BoundaryCollar B X` of the closed `(m - 1)`-manifold `B`, such that `X - B`, the
complement of `range c.bottom`, is an `m`-manifold. With `m = k + 3` the condition `m ≥ 4` is
`k ≠ 0`. The submanifold `A ⊆ B` is a closed subset which is a `k`-manifold in the induced topology;
it need not be locally flat. The orientations of `B` and `A` are homological orientations
`TauCeti.HomologicalOrientation`: a generator of the local homology at every point, compatible with
transport along paths.

The orbit structure is `TopComb.knotStructure n B A`: `O(n)/O(n)` on `A`, `O(n)/O(n - 1)` on
`B - A` and `O(n)/O(n - 2)` on `X - B`, with `O(n - k)` as in
`CompactTransformationGroups/ChapterV/OrthogonalSpaces.lean`, and an `O(n)`-space over `X` is
`s : TopComb.SpaceOver (TopComb.knotStructure n B A) W`.

The invariants `γ_α = ±1` of an amenable action. The `O(n)`-spaces over `X` are the spaces
`TopComb.GramSpace hn S = {(x, u, v) | u, v ∈ ℝⁿ, (|u|² + |v|², |u|² - |v|² + 2i⟨u, v⟩) = S(x)}` of
the maps `S = (r, w) : X → ℝ × ℂ` with `r = 0` on `A`, `|w| = r > 0` on `B - A` and `|w| < r` on
`X - B` (`TopComb.exists_gramSpaceOver_equivalent`). The map `w/r : B - A → S¹` is the element of
`[B - A, S¹] = H¹(B - A)` classifying the space, up to sign, and its value on the meridian of `A` at
`a ∈ A`, the class of `H₁(B - A)` dual to `a` under Alexander duality, is
`TopComb.BoundaryCollar.knotDegree`; it is constant on the components of `A`. The action is amenable
(`TopComb.BoundaryCollar.IsAmenable`) if these integers are `±1`.

"Locally flat at `a`" is `TopComb.IsLocallyFlatAt k A a`: there is an open embedding
`e : ℝᵏ × ℂ → B` with `e(0, 0) = a` and `e⁻¹(A) = ℝᵏ × 0`. "Locally smooth at `w`" is the existence
of a linear slice at `w`.

* Theorem V.10.2: `theorem_V_10_2` (local smoothness), `theorem_V_10_2_count` (the number of
  equivalence classes).
* Theorem V.10.3: `theorem_V_10_3_count` (the number of equivalence classes over `X`),
  `theorem_V_10_3_equivalent` (all are equivalent as `O(n)`-spaces, by an equivalence over a
  homeomorphism of `X`). Here `k = 0`, the submanifold `A` is a finite set of points, and its
  orientation is a sign at each point.
* Theorem V.10.4: `theorem_V_10_4`, for spaces over the half ball.
* Theorem V.11.1: `theorem_V_11_1`, for `D^{k+3}` with the collar `(x, t) ↦ (1 - t/4) x` of
  `S^{k+2}`, and `theorem_V_11_1_general`, for compact contractible manifolds `X`. The set `W` of
  wild points is `TopComb.wildPoints k A`, and `M - W` is the set of the points of `M` which are not
  over a point of `W`; over a point of `A` there is one point of `M`.

Manifolds with boundary. The theorems named `…_manifold` are the statements for a compact
contractible second countable Hausdorff `(k + 3)`-manifold with boundary `X` in the sense of
`TopComb.IsManifoldWithBoundaryOfDim X (k + 2)`, with `B = TopComb.manifoldBoundary X (k + 2)`. No
collar occurs in them: `X` has a collar
(`TopComb.IsManifoldWithBoundaryOfDim.exists_collar_and_charts`), and amenability is
`TopComb.IsAmenableOverManifold`, defined by the map `w/r : B - A → S¹` alone. The charts of `B` in
the statements are arbitrary; there are charts by
`TopComb.IsManifoldWithBoundaryOfDim.nonempty_chartedSpace_boundary`.

The half ball. `D³₊` is `TopComb.HalfBall`, the set of the `(x, z) ∈ ℂ × ℝ` with `|x|² + z² ≤ 1` and
`z ≥ 0`. The disk `B²` is `TopComb.HalfBall.cap`, the part with `|x|² + z² = 1`, its interior is the
part with `z > 0`, and `D²` is `TopComb.HalfBall.flat`, the part with `z = 0`. The part of an
`O(n)`-space `s` over `D²` is `s.part flat`. "Locally smooth" is
`TopComb.IsLocallySmoothWithBoundary` for this part: there is a linear slice `≅ ℝᵐ` at each point
which is not over `D²`, and a linear slice `≅ ℝᵐ × [0, ∞)`, with the points over `D²` corresponding
to `ℝᵐ × 0`, at each point over `D²`. The `O(n)`-space `Σ_δ^{2n-1}` is `TopComb.SigmaSpace n δ`
(`CompactTransformationGroups/ChapterISigmaSpaces.lean`).
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix Metric TopComb TauCeti

namespace CompactTransformationGroups

/-- **Theorem V.10.2** (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.10.2
(p. 285)), local smoothness. Let `X` be a compact contractible `m`-manifold, `m = k + 3 ≥ 4`, with
oriented boundary `B`, let `A ⊂ B` be a closed oriented `(m - 3)`-manifold, and let `M` be an
`O(n)`-space over `X`, `n ≥ 2`, with orbit types `O(n)/O(n)` on `A`, `O(n)/O(n - 1)` on `B - A` and
`O(n)/O(n - 2)` on `X - B`. Then `M` is locally smooth if and only if `A` is locally flat in `B` and
the action is amenable. If the action is amenable, then `M` is locally smooth exactly at the points
which are not over a point of `A` at which `A` is wild. -/
theorem theorem_V_10_2 {B X : Type} [TopologicalSpace B] [TopologicalSpace X]
    (c : BoundaryCollar B X) [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    [ContractibleSpace X] {k : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin (k + 3))) ↥(range c.bottom)ᶜ]
    [T2Space B] [SecondCountableTopology B] [CompactSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) B]
    (oB : HomologicalOrientation B (EuclideanSpace ℝ (Fin (k + 2))) (k + 2))
    {A : Set B} (hA : IsClosed A) [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
    (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k) (_hk : k ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) {M : Type} [TopologicalSpace M] [T2Space M]
    [MulAction (orthogonalGroup (Fin n) ℝ) M] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
    (s : SpaceOver (knotStructure n (range c.bottom) (c.bottom '' A)) M) :
    (IsLocallySmooth (orthogonalGroup (Fin n) ℝ) M ↔
      (∀ a : A, IsLocallyFlatAt k A (a : B)) ∧ c.IsAmenable hA oB oA hn s) ∧
    (c.IsAmenable hA oB oA hn s → ∀ w : M,
      (∃ F : Set M, IsLinearSlice (orthogonalGroup (Fin n) ℝ) w F) ↔
        ∀ a : A, s.proj w = c.bottom a → IsLocallyFlatAt k A (a : B)) :=
  ⟨c.isLocallySmooth_iff oB hA oA hn s, fun hs => c.exists_isLinearSlice_iff oB hA oA hn s hs⟩

/-- **Theorem V.10.2** (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.10.2
(p. 285)), the number of classes. In the situation of `theorem_V_10_2` let `A` be nonempty with `r`
components. There are exactly `2^{r-1}` equivalence classes over `X` of amenable `O(n)`-spaces:
there are `2^{r-1}` amenable `O(n)`-spaces over `X` such that each amenable `O(n)`-space over `X` is
equivalent over `X` to exactly one of them. If `A` is locally flat, then there are exactly `2^{r-1}`
equivalence classes over `X` of locally smooth `O(n)`-spaces, in the same sense. -/
theorem theorem_V_10_2_count {B X : Type} [TopologicalSpace B] [TopologicalSpace X]
    (c : BoundaryCollar B X) [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    [ContractibleSpace X] {k : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin (k + 3))) ↥(range c.bottom)ᶜ]
    [T2Space B] [SecondCountableTopology B] [CompactSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) B]
    (oB : HomologicalOrientation B (EuclideanSpace ℝ (Fin (k + 2))) (k + 2))
    {A : Set B} (hA : IsClosed A) [Nonempty A] [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
    (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k) (hk : k ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) :
    Finite (ConnectedComponents A) ∧
    (∃ (S : Fin (2 ^ (Nat.card (ConnectedComponents A) - 1)) → C(X, gramCone))
      (h : ∀ i, IsGramFamily (range c.bottom) (c.bottom '' A) (S i)),
      (∀ i, c.IsAmenable hA oB oA hn (gramSpaceOver hn (S i) ((h i).knotStructure_eq (n := n)))) ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
        [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
        (s : SpaceOver (knotStructure n (range c.bottom) (c.bottom '' A)) M),
        c.IsAmenable hA oB oA hn s →
          ∃! i, s.Equivalent (gramSpaceOver hn (S i) ((h i).knotStructure_eq (n := n)))) ∧
    ((∀ a : A, IsLocallyFlatAt k A (a : B)) →
      ∃ (S : Fin (2 ^ (Nat.card (ConnectedComponents A) - 1)) → C(X, gramCone))
        (h : ∀ i, IsGramFamily (range c.bottom) (c.bottom '' A) (S i)),
        (∀ i, IsLocallySmooth (orthogonalGroup (Fin n) ℝ) (GramSpace hn (S i))) ∧
        ∀ (M : Type) [TopologicalSpace M] [T2Space M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
          [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
          (s : SpaceOver (knotStructure n (range c.bottom) (c.bottom '' A)) M),
          IsLocallySmooth (orthogonalGroup (Fin n) ℝ) M →
            ∃! i, s.Equivalent (gramSpaceOver hn (S i) ((h i).knotStructure_eq (n := n)))) := by
  obtain ⟨h₁, h₂⟩ := c.exists_amenable_classes hA oB oA hn hk
  exact ⟨h₁, h₂, fun hf => (c.exists_locallySmooth_classes oB hA oA hn hk hf).2⟩

/-- **Theorem V.10.3** (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.10.3
(p. 285)), the number of classes. Let `X` be a compact contractible 3-manifold with boundary `B` and
let `A` be a set of `r > 0` points of `B`; let `n ≥ 2` and consider the `O(n)`-orbit structure of
`theorem_V_10_2`. If `r` is even, then there are exactly `(r - 1 choose r/2)` equivalence classes
over `X` of locally smooth `O(n)`-spaces: there are that many locally smooth `O(n)`-spaces over `X`
such that each locally smooth `O(n)`-space over `X` is equivalent over `X` to exactly one of them.
If `r` is odd, there are no locally smooth `O(n)`-spaces over `X`. -/
theorem theorem_V_10_3_count {B X : Type} [TopologicalSpace B] [TopologicalSpace X]
    (c : BoundaryCollar B X) [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    [ContractibleSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin (0 + 3))) ↥(range c.bottom)ᶜ]
    [T2Space B] [SecondCountableTopology B] [CompactSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin (0 + 2))) B]
    (oB : HomologicalOrientation B (EuclideanSpace ℝ (Fin (0 + 2))) (0 + 2))
    {A : Set B} (hA : IsClosed A) [Fintype A] [Nonempty A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) A]
    (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin 0)) 0) {n : ℕ} (hn : 2 ≤ n) :
    (Even (Fintype.card A) →
      ∃ (S : Fin ((Fintype.card A - 1).choose (Fintype.card A / 2)) → C(X, gramCone))
        (h : ∀ i, IsGramFamily (range c.bottom) (c.bottom '' A) (S i)),
        (∀ i, IsLocallySmooth (orthogonalGroup (Fin n) ℝ) (GramSpace hn (S i))) ∧
        ∀ (M : Type) [TopologicalSpace M] [T2Space M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
          [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
          (s : SpaceOver (knotStructure n (range c.bottom) (c.bottom '' A)) M),
          IsLocallySmooth (orthogonalGroup (Fin n) ℝ) M →
            ∃! i, s.Equivalent (gramSpaceOver hn (S i) ((h i).knotStructure_eq (n := n)))) ∧
    (Odd (Fintype.card A) →
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
        [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M],
        SpaceOver (knotStructure n (range c.bottom) (c.bottom '' A)) M →
          ¬ IsLocallySmooth (orthogonalGroup (Fin n) ℝ) M) :=
  c.exists_locallySmooth_classes_points oB hA oA hn

/-- **Theorem V.10.3** (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.10.3
(p. 285)), last assertion. In the situation of `theorem_V_10_3_count` all locally smooth
`O(n)`-spaces over `X` are equivalent as `O(n)`-spaces (not over `X`): for any two there is an
equivariant homeomorphism, and it can be chosen over a homeomorphism of `X`. -/
theorem theorem_V_10_3_equivalent {B X : Type} [TopologicalSpace B] [TopologicalSpace X]
    (c : BoundaryCollar B X) [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    [ContractibleSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin (0 + 3))) ↥(range c.bottom)ᶜ]
    [T2Space B] [SecondCountableTopology B] [CompactSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin (0 + 2))) B]
    (oB : HomologicalOrientation B (EuclideanSpace ℝ (Fin (0 + 2))) (0 + 2))
    {A : Set B} (hA : IsClosed A) [Finite A] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) A]
    (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin 0)) 0)
    {n : ℕ} (hn : 2 ≤ n)
    {M : Type} [TopologicalSpace M] [T2Space M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
    (s : SpaceOver (knotStructure n (range c.bottom) (c.bottom '' A)) M)
    (hs : IsLocallySmooth (orthogonalGroup (Fin n) ℝ) M)
    {M' : Type} [TopologicalSpace M'] [T2Space M'] [MulAction (orthogonalGroup (Fin n) ℝ) M']
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M']
    (s' : SpaceOver (knotStructure n (range c.bottom) (c.bottom '' A)) M')
    (hs' : IsLocallySmooth (orthogonalGroup (Fin n) ℝ) M') :
    ∃ (Φ : X ≃ₜ X) (θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) M M'),
      ∀ w, s'.proj (θ w) = Φ (s.proj w) :=
  c.exists_equivariantHomeomorph_points hA oB oA hn s hs s' hs'

/-- **Theorem V.11.1** (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.11.1
(p. 287)). Let `Σ ⊂ S^{k+2}` be a closed oriented `k`-manifold, possibly wild, let `n ≥ 2` and let
`M` be the amenable `O(n)`-space over `D^{k+3}` with orbit types `O(n)/O(n)` on `Σ`, `O(n)/O(n - 1)`
on `S^{k+2} - Σ` and `O(n)/O(n - 2)` on the interior of `D^{k+3}`. Let `W ⊆ Σ` be the set of wild
points. If `W ≠ Σ`, then `M - W` is simply connected. As remarked in the proof there, `Σ` need not
be connected. -/
theorem theorem_V_11_1 {k : ℕ}
    (oB : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1)
      (EuclideanSpace ℝ (Fin (k + 2))) (k + 2))
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1)} (hA : IsClosed A)
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
    (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k) {n : ℕ} (hn : 2 ≤ n)
    {M : Type} [TopologicalSpace M] [T2Space M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
    (s : SpaceOver (knotStructure n (range (closedBallCollar (EuclideanSpace ℝ
      (Fin (k + 2 + 1)))).bottom) ((closedBallCollar _).bottom '' A)) M)
    (hs : (closedBallCollar _).IsAmenable hA oB oA hn s) (hw : wildPoints k A ≠ A) :
    SimplyConnectedSpace {m : M | s.proj m ∉ (closedBallCollar _).bottom '' wildPoints k A} :=
  simplyConnectedSpace_knotSpace_compl_wildPoints oB hA oA hn s hs hw

/-- **Theorem V.11.1 over contractible manifolds** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem V.11.1 (p. 287)). In the situation of `theorem_V_10_2` let `M` be amenable and let
`W ⊆ A` be the set of the points at which `A` is wild. If `W ≠ A`, then `M - W` is simply
connected. -/
theorem theorem_V_11_1_general {B X : Type} [TopologicalSpace B] [TopologicalSpace X]
    (c : BoundaryCollar B X) [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    [ContractibleSpace X] {k : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin (k + 3))) ↥(range c.bottom)ᶜ]
    [T2Space B] [SecondCountableTopology B] [CompactSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) B]
    (oB : HomologicalOrientation B (EuclideanSpace ℝ (Fin (k + 2))) (k + 2))
    {A : Set B} (hA : IsClosed A) [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
    (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k)
    {n : ℕ} (hn : 2 ≤ n) {M : Type} [TopologicalSpace M] [T2Space M]
    [MulAction (orthogonalGroup (Fin n) ℝ) M] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
    (s : SpaceOver (knotStructure n (range c.bottom) (c.bottom '' A)) M)
    (hs : c.IsAmenable hA oB oA hn s) (hw : wildPoints k A ≠ A) :
    SimplyConnectedSpace {m : M | s.proj m ∉ c.bottom '' wildPoints k A} :=
  c.simplyConnectedSpace_compl_wildPoints oB hA oA hn s hs hw

/-! ### Manifolds with boundary -/

/-- **Theorem V.10.2 for manifolds with boundary** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem V.10.2 (p. 285)), local smoothness: `theorem_V_10_2` for a compact contractible
manifold with boundary `X` of dimension `k + 3` and `B = ∂X`. -/
theorem theorem_V_10_2_manifold {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [SecondCountableTopology X] [ContractibleSpace X] {k : ℕ}
    (hX : IsManifoldWithBoundaryOfDim X (k + 2))
    [ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) (manifoldBoundary X (k + 2))]
    (oB : HomologicalOrientation (manifoldBoundary X (k + 2)) (EuclideanSpace ℝ (Fin (k + 2)))
      (k + 2))
    {A : Set (manifoldBoundary X (k + 2))} (hA : IsClosed A)
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
    (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k) (_hk : k ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) {M : Type} [TopologicalSpace M] [T2Space M]
    [MulAction (orthogonalGroup (Fin n) ℝ) M] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
    (s : SpaceOver (knotStructure n (manifoldBoundary X (k + 2)) (Subtype.val '' A)) M) :
    (IsLocallySmooth (orthogonalGroup (Fin n) ℝ) M ↔
      (∀ a : A, IsLocallyFlatAt k A (a : manifoldBoundary X (k + 2))) ∧
        IsAmenableOverManifold hX hA oB oA hn s) ∧
    (IsAmenableOverManifold hX hA oB oA hn s → ∀ w : M,
      (∃ F : Set M, IsLinearSlice (orthogonalGroup (Fin n) ℝ) w F) ↔
        ∀ a : A, s.proj w = (a : manifoldBoundary X (k + 2)) →
          IsLocallyFlatAt k A (a : manifoldBoundary X (k + 2))) := by
  have := isCompact_iff_compactSpace.1 (isClosed_manifoldBoundary hX).isCompact
  obtain ⟨c, hc, ⟨_⟩⟩ := hX.exists_collar_and_charts
  exact ⟨c.isLocallySmooth_iff_along hA hc Subtype.range_coe rfl _ oB oA hn s,
    c.exists_isLinearSlice_iff_along hA hc Subtype.range_coe rfl _ oB oA hn s⟩

/-- **Theorem V.10.2 for manifolds with boundary** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem V.10.2 (p. 285)), the number of classes: `theorem_V_10_2_count` for a compact
contractible manifold with boundary `X` of dimension `k + 3` and `B = ∂X`. -/
theorem theorem_V_10_2_count_manifold {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [SecondCountableTopology X] [ContractibleSpace X] {k : ℕ}
    (hX : IsManifoldWithBoundaryOfDim X (k + 2))
    [ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) (manifoldBoundary X (k + 2))]
    (oB : HomologicalOrientation (manifoldBoundary X (k + 2)) (EuclideanSpace ℝ (Fin (k + 2)))
      (k + 2))
    {A : Set (manifoldBoundary X (k + 2))} (hA : IsClosed A) [Nonempty A]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
    (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k) (hk : k ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) :
    Finite (ConnectedComponents A) ∧
    (∃ (S : Fin (2 ^ (Nat.card (ConnectedComponents A) - 1)) → C(X, gramCone))
      (h : ∀ i, IsGramFamily (manifoldBoundary X (k + 2)) (Subtype.val '' A) (S i)),
      (∀ i, IsAmenableOverManifold hX hA oB oA hn
        (gramSpaceOver hn (S i) ((h i).knotStructure_eq (n := n)))) ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
        [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
        (s : SpaceOver (knotStructure n (manifoldBoundary X (k + 2))
            (Subtype.val '' A)) M),
        IsAmenableOverManifold hX hA oB oA hn s →
          ∃! i, s.Equivalent (gramSpaceOver hn (S i) ((h i).knotStructure_eq (n := n)))) ∧
    ((∀ a : A, IsLocallyFlatAt k A (a : manifoldBoundary X (k + 2))) →
      ∃ (S : Fin (2 ^ (Nat.card (ConnectedComponents A) - 1)) → C(X, gramCone))
        (h : ∀ i, IsGramFamily (manifoldBoundary X (k + 2)) (Subtype.val '' A) (S i)),
        (∀ i, IsLocallySmooth (orthogonalGroup (Fin n) ℝ) (GramSpace hn (S i))) ∧
        ∀ (M : Type) [TopologicalSpace M] [T2Space M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
          [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
          (s : SpaceOver (knotStructure n (manifoldBoundary X (k + 2))
            (Subtype.val '' A)) M),
          IsLocallySmooth (orthogonalGroup (Fin n) ℝ) M →
            ∃! i, s.Equivalent (gramSpaceOver hn (S i) ((h i).knotStructure_eq (n := n)))) := by
  have := isCompact_iff_compactSpace.1 (isClosed_manifoldBoundary hX).isCompact
  obtain ⟨c, hc, ⟨_⟩⟩ := hX.exists_collar_and_charts
  obtain ⟨h₁, h₂⟩ := c.exists_amenable_classes_along hA hc Subtype.range_coe rfl
    coe_mem_boundary_diff oB oA hn hk
  exact ⟨h₁, h₂, c.exists_locallySmooth_classes_along hA hc Subtype.range_coe rfl oB oA hn hk⟩

/-- **Theorem V.10.3 for manifolds with boundary** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem V.10.3 (p. 285)), the number of classes: `theorem_V_10_3_count` for a compact
contractible 3-manifold with boundary `X` and `B = ∂X`. -/
theorem theorem_V_10_3_count_manifold {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [SecondCountableTopology X] [ContractibleSpace X]
    (hX : IsManifoldWithBoundaryOfDim X 2)
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) (manifoldBoundary X 2)]
    (oB : HomologicalOrientation (manifoldBoundary X 2) (EuclideanSpace ℝ (Fin 2)) 2)
    {A : Set (manifoldBoundary X 2)} (hA : IsClosed A) [Fintype A] [Nonempty A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) A]
    (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin 0)) 0) {n : ℕ} (hn : 2 ≤ n) :
    (Even (Fintype.card A) →
      ∃ (S : Fin ((Fintype.card A - 1).choose (Fintype.card A / 2)) → C(X, gramCone))
        (h : ∀ i, IsGramFamily (manifoldBoundary X 2) (Subtype.val '' A) (S i)),
        (∀ i, IsLocallySmooth (orthogonalGroup (Fin n) ℝ) (GramSpace hn (S i))) ∧
        ∀ (M : Type) [TopologicalSpace M] [T2Space M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
          [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
          (s : SpaceOver (knotStructure n (manifoldBoundary X 2) (Subtype.val '' A)) M),
          IsLocallySmooth (orthogonalGroup (Fin n) ℝ) M →
            ∃! i, s.Equivalent (gramSpaceOver hn (S i) ((h i).knotStructure_eq (n := n)))) ∧
    (Odd (Fintype.card A) →
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
        [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M],
        SpaceOver (knotStructure n (manifoldBoundary X 2) (Subtype.val '' A)) M →
          ¬ IsLocallySmooth (orthogonalGroup (Fin n) ℝ) M) := by
  have := isCompact_iff_compactSpace.1 (isClosed_manifoldBoundary hX).isCompact
  obtain ⟨c, hc, ⟨_⟩⟩ := hX.exists_collar_and_charts
  exact c.exists_locallySmooth_classes_points_along hA hc Subtype.range_coe rfl oB oA hn

/-- **Theorem V.10.3 for manifolds with boundary** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem V.10.3 (p. 285)), last assertion: `theorem_V_10_3_equivalent` for a compact
contractible 3-manifold with boundary `X` and `B = ∂X`. -/
theorem theorem_V_10_3_equivalent_manifold {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [SecondCountableTopology X] [ContractibleSpace X]
    (hX : IsManifoldWithBoundaryOfDim X 2)
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) (manifoldBoundary X 2)]
    (oB : HomologicalOrientation (manifoldBoundary X 2) (EuclideanSpace ℝ (Fin 2)) 2)
    {A : Set (manifoldBoundary X 2)} (hA : IsClosed A) [Finite A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) A]
    (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin 0)) 0)
    {n : ℕ} (hn : 2 ≤ n)
    {M : Type} [TopologicalSpace M] [T2Space M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
    (s : SpaceOver (knotStructure n (manifoldBoundary X 2) (Subtype.val '' A)) M)
    (hs : IsLocallySmooth (orthogonalGroup (Fin n) ℝ) M)
    {M' : Type} [TopologicalSpace M'] [T2Space M'] [MulAction (orthogonalGroup (Fin n) ℝ) M']
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M']
    (s' : SpaceOver (knotStructure n (manifoldBoundary X 2) (Subtype.val '' A)) M')
    (hs' : IsLocallySmooth (orthogonalGroup (Fin n) ℝ) M') :
    ∃ (Φ : X ≃ₜ X) (θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) M M'),
      ∀ w, s'.proj (θ w) = Φ (s.proj w) := by
  have := isCompact_iff_compactSpace.1 (isClosed_manifoldBoundary hX).isCompact
  obtain ⟨c, hc, ⟨_⟩⟩ := hX.exists_collar_and_charts
  exact c.exists_equivariantHomeomorph_points_along hA oB oA hn hc Subtype.range_coe rfl s hs s' hs'

/-- **Theorem V.11.1 for manifolds with boundary** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem V.11.1 (p. 287)): `theorem_V_11_1_general` for a compact contractible manifold
with boundary `X` of dimension `k + 3` and `B = ∂X`. -/
theorem theorem_V_11_1_manifold {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [SecondCountableTopology X] [ContractibleSpace X] {k : ℕ}
    (hX : IsManifoldWithBoundaryOfDim X (k + 2))
    [ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) (manifoldBoundary X (k + 2))]
    (oB : HomologicalOrientation (manifoldBoundary X (k + 2)) (EuclideanSpace ℝ (Fin (k + 2)))
      (k + 2))
    {A : Set (manifoldBoundary X (k + 2))} (hA : IsClosed A)
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
    (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k)
    {n : ℕ} (hn : 2 ≤ n) {M : Type} [TopologicalSpace M] [T2Space M]
    [MulAction (orthogonalGroup (Fin n) ℝ) M] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
    (s : SpaceOver (knotStructure n (manifoldBoundary X (k + 2)) (Subtype.val '' A)) M)
    (hs : IsAmenableOverManifold hX hA oB oA hn s) (hw : wildPoints k A ≠ A) :
    SimplyConnectedSpace {m : M | s.proj m ∉
      (Subtype.val : manifoldBoundary X (k + 2) → X) '' wildPoints k A} := by
  have := isCompact_iff_compactSpace.1 (isClosed_manifoldBoundary hX).isCompact
  obtain ⟨c, hc, ⟨_⟩⟩ := hX.exists_collar_and_charts
  exact c.simplyConnectedSpace_compl_wildPoints_along hA hc Subtype.range_coe rfl
    coe_mem_boundary_diff oB oA hn s hs hw

/-- **Theorem V.10.4** (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.10.4
(p. 286)). Let `A` be a set of `k ≥ 0` points in the interior of the disk `B² = D³₊ ∩ S²`, let
`n ≥ 2`, and consider `O(n)`-spaces over `D³₊` with orbit types `O(n)/O(n)` on `A`,
`O(n)/O(n - 1)` on `B² - A` and `O(n)/O(n - 2)` on `D³₊ - B²`. Let `δ ≥ 0` be an integer.

If `k ≥ δ` and `k - δ` is even, then there is a locally smooth `O(n)`-space over `D³₊` with
boundary, the part over `D²`, equivalent to the `O(n)`-space `Σ_δ^{2n-1}`, and it is unique: each
other one is equivalent to it as an `O(n)`-space, by an equivalence over a homeomorphism of `D³₊`.
If `k < δ`, or if `k - δ` is odd, then there is no such locally smooth `O(n)`-space. -/
theorem theorem_V_10_4 {A : Set HalfBall} (hfin : A.Finite) (hA : A ⊆ HalfBall.cap)
    (hint : ∀ a ∈ A, 0 < (a : HalfBall).1.2) {n : ℕ} (hn : 2 ≤ n) (δ : ℕ) :
    (δ ≤ A.ncard → Even (A.ncard - δ) →
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
        (_ : MulAction (orthogonalGroup (Fin n) ℝ) M)
        (_ : ContinuousSMul (orthogonalGroup (Fin n) ℝ) M)
        (s : SpaceOver (knotStructure n HalfBall.cap A) M),
        (IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) M (s.proj ⁻¹' HalfBall.flat) ∧
          Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (s.part HalfBall.flat)
            (SigmaSpace n δ))) ∧
        ∀ (M' : Type) [TopologicalSpace M'] [T2Space M'] [MulAction (orthogonalGroup (Fin n) ℝ) M']
          [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M']
          (s' : SpaceOver (knotStructure n HalfBall.cap A) M'),
          IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) M' (s'.proj ⁻¹' HalfBall.flat) →
          Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (s'.part HalfBall.flat)
            (SigmaSpace n δ)) →
          ∃ (Φ : HalfBall ≃ₜ HalfBall)
            (θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) M' M),
            ∀ w, s.proj (θ w) = Φ (s'.proj w)) ∧
    (A.ncard < δ ∨ Odd (A.ncard - δ) →
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
        [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
        (s : SpaceOver (knotStructure n HalfBall.cap A) M),
        ¬ (IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) M (s.proj ⁻¹' HalfBall.flat) ∧
          Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (s.part HalfBall.flat)
            (SigmaSpace n δ)))) := by
  constructor
  · intro hδ he
    obtain ⟨M, _, _, _, _, s, hs, hb⟩ := HalfBall.exists_locallySmooth hn hint hfin hA hδ he
    exact ⟨M, _, inferInstance, _, inferInstance, s, ⟨hs, hb⟩, fun M' _ _ _ _ s' hs' hb' =>
      HalfBall.exists_equivariantHomeomorph hn hint hfin hA s' hs' hb' s hs hb⟩
  · intro h M _ _ _ _ s ⟨hs, hb⟩
    obtain ⟨h₁, h₂⟩ := HalfBall.le_and_even_of_locallySmooth hn hint hfin hA s hs hb
    exact h.elim (fun h => absurd h₁ (not_le.2 h)) fun h => (Nat.not_even_iff_odd.2 h) h₂

end CompactTransformationGroups
