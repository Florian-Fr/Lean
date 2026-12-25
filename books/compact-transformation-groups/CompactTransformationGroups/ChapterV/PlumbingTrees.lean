module

public import TopComb.TransformationGroups.PlumbingTree.EEight
public import TopComb.TransformationGroups.PlumbingTree.Fixed
public import TopComb.TransformationGroups.PlumbingTree.SimplyConnected

/-!
# Section V.8: equivariant plumbing according to a tree

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Section V.8 (pp. 266–272), on the plumbing `P^{2n}(T)` of copies of the tangent disk bundle of `Sⁿ`
according to a tree `T`, and on its boundary.

Encodings.
* `n = m + 1`, and `O(n - 1)` is `Matrix.orthogonalGroup (Fin m) ℝ`. It acts on
  `ℝⁿ⁺¹ = ℝ × ℝ × ℝⁿ⁻¹` through the last factor, that is, through the inclusion
  `TopComb.orthogonalSucc m` into the group `O(n)` that acts on `ℝⁿ⁺¹ = ℝ × ℝⁿ`. Its fixed points on
  `Sⁿ` are the points `(cos θ, sin θ, 0)` of a circle.
* The tangent disk bundle `E(τ_n)` of `Sⁿ` is `TopComb.TangentDisk n`, the space of pairs `(u, v)`,
  `u ∈ Sⁿ`, `v ∈ ℝⁿ⁺¹`, `|v| ≤ 1`, `v ⊥ u`.
* `T` is a graph with the vertices `0, …, k - 1`, a `SimpleGraph (Fin k)`; it is a tree if
  `T.IsTree`. A tree with `k` vertices becomes such a graph by a numbering of its vertices, and the
  theorems are stated for all `T`, that is, for every numbering.
* The plumbing `P^{2n}(T)` is `TopComb.GraphPlumbing m T`, a quotient of `k` disjoint copies of
  `E(τ_n)`. The copies `v` and `w` of the end points of an edge are plumbed together over the disk
  about the `w`-th centre in the copy `v` and the disk about the `v`-th centre in the copy `w`; the
  `j`-th centre is `(cos (πj/k), sin (πj/k), 0)`. Thus the order in which the disks of the copy `v`
  follow each other along the circle of fixed points, which has to be specified (p. 269), is the
  order of the numbers of the vertices adjacent to `v`.
* Its boundary `∂P^{2n}(T)` is `TopComb.GraphPlumbingBoundary m T`: the points of the plumbing all
  of whose representatives in the copies of `E(τ_n)` are unit tangent vectors.
* Manifolds are topological manifolds; no smooth structure is constructed. The groups `Hⁱ( ; ℤ)`
  are integral Čech cohomology groups `TopComb.Coh X A i`, with `A = ∅` for the absolute groups.
* The matrix of p. 271 is `TopComb.plumbingMatrix m T`. It is the matrix of the map
  `Hⁿ(P, ∂P) → Hⁿ(P)` in bases with one element for each vertex. That its entries are intersection
  numbers of the zero sections is not part of the statements.
* The graph `E₈` is `TopComb.eEight`: the path `0, 2, 3, 4, 5, 6, 7` and the vertex `1` joined
  to `3`.

Contents.
* The construction and the action of `O(n - 1)` (pp. 267–269), for every finite graph:
  `plumbing_tree`, `plumbing_tree_manifold`, `plumbing_tree_boundary`.
* The fixed point set of a reflection, for every finite graph and `n ≥ 2`:
  `plumbing_tree_fixedPoints`.
* `P^{2n}(T)` is simply connected for a tree and `n ≥ 2` (p. 269):
  `plumbing_tree_simplyConnectedSpace`.
* The simply connected boundary, for a tree and `n ≥ 3` (used on p. 272):
  `plumbing_tree_simplyConnected`.
* The cohomology of `P^{2n}(T)`, for a tree and `n ≥ 1` (p. 269): `plumbing_tree_cohomology`.
* The matrix, for a tree and `n ≥ 2` (p. 271): `plumbing_tree_matrix`.
* The cohomology of `∂P^{2n}(T)`, for a tree and `n ≥ 2` (pp. 270–271):
  `plumbing_tree_boundary_cohomology`, `plumbing_tree_determinant`.
* The graph `E₈` (pp. 271–272): `plumbing_eEight`, `plumbing_eEight_sphere`.
-/

@[expose] public section

noncomputable section

open Metric MulAction Matrix TopComb

namespace CompactTransformationGroups

variable {k : ℕ}

/-- **The plumbing according to a graph** (Bredon, *Introduction to Compact Transformation Groups*,
pp. 267–269). `P^{2n}(T)` is a compact Hausdorff `O(n - 1)`-space with the quotient topology of `k`
disjoint copies of `E(τ_n)`; two points of the copies give the same point exactly when they are
equal or are `φ_w(x, y)` in the copy `v` and `φ_v(y, x)` in the copy `w` for an edge `(v, w)`.
Each copy of `E(τ_n)` is embedded. The trivializations `φ_j : ℝⁿ × Dⁿ → E(τ_n)` over the
neighborhoods of the centres `(cos (πj/k), sin (πj/k), 0)` are equivariant open embeddings that
carry `ℝⁿ × S^{n-1}` to the unit vectors, and the disks `|x| ≤ 2` about different centres are
disjoint. -/
theorem plumbing_tree (m : ℕ) (T : SimpleGraph (Fin k)) :
    CompactSpace (GraphPlumbing m T) ∧ T2Space (GraphPlumbing m T) ∧
    Topology.IsQuotientMap
      (GraphPlumbing.mk : Fin k × TangentDisk (m + 1) → GraphPlumbing m T) ∧
    (∀ p q : Fin k × TangentDisk (m + 1),
      GraphPlumbing.mk (T := T) p = GraphPlumbing.mk q ↔ p = q ∨ T.Adj p.1 q.1 ∧
        ∃ x y : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
          p.2 = TangentDisk.nodeChart k q.1 (x.1, y) ∧
            q.2 = TangentDisk.nodeChart k p.1 (y.1, x)) ∧
    (∀ v : Fin k, Topology.IsClosedEmbedding
      fun p : TangentDisk (m + 1) => GraphPlumbing.mk (T := T) (v, p)) ∧
    ContinuousSMul (orthogonalGroup (Fin m) ℝ) (GraphPlumbing m T) ∧
    (∀ (B : orthogonalGroup (Fin m) ℝ) (p : Fin k × TangentDisk (m + 1)),
      B • GraphPlumbing.mk (T := T) p = GraphPlumbing.mk (p.1, orthogonalSucc m B • p.2)) ∧
    (∀ j : Fin k, Topology.IsOpenEmbedding (TangentDisk.nodeChart (m := m) k j)) ∧
    (∀ (j : Fin k) (y : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1),
      (TangentDisk.nodeChart k j (0, y)).val.1 =
        (Real.cos (Real.pi * j / k), Real.sin (Real.pi * j / k) • sphereBasePoint m)) ∧
    (∀ (j : Fin k) (B : orthogonalGroup (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin (m + 1)))
      (y : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1),
        TangentDisk.nodeChart k j
          (orthogonalSucc m B • x, TangentDisk.ballSmul (orthogonalSucc m B) y) =
            orthogonalSucc m B • TangentDisk.nodeChart k j (x, y)) ∧
    (∀ (j : Fin k) (x : EuclideanSpace ℝ (Fin (m + 1)))
      (y : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1),
        (TangentDisk.nodeChart k j (x, y)).IsUnit ↔ ‖y.1‖ = 1) ∧
    ∀ (i j : Fin k) (x x' : EuclideanSpace ℝ (Fin (m + 1)))
      (y y' : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1), ‖x‖ ≤ 2 → ‖x'‖ ≤ 2 →
        TangentDisk.nodeChart k i (x, y) = TangentDisk.nodeChart k j (x', y') → i = j := by
  refine ⟨inferInstance, inferInstance, GraphPlumbing.isQuotientMap_mk,
    fun _ _ => GraphPlumbing.mk_eq_iff, GraphPlumbing.isClosedEmbedding_piece, inferInstance,
    fun _ _ => rfl, TangentDisk.isOpenEmbedding_nodeChart, fun j y => ?_,
    fun j B x y => TangentDisk.nodeChart_smul j B (x, y),
    fun j x y => TangentDisk.isUnit_nodeChart_iff j (x, y),
    fun _ _ _ _ _ _ hx hx' h => TangentDisk.nodeChart_disjoint hx hx' h⟩
  exact TangentDisk.nodeChart_zero_base j y

/-- **The plumbing according to a graph is a manifold with boundary** (Bredon, *Introduction to
Compact Transformation Groups*, p. 267): `P^{2n}(T)` is a compact topological manifold with boundary
of dimension `2n`, `n = m + 1`, and its boundary is the set `∂P^{2n}(T)` of the points all of whose
representatives in the copies of `E(τ_n)` are unit tangent vectors. In the copy `v` these are the
unit vectors that do not lie over the interior `|x| < 1` of one of the disks used for the plumbing
with the adjacent copies. -/
theorem plumbing_tree_manifold (m : ℕ) (T : SimpleGraph (Fin k)) :
    IsManifoldWithBoundaryOfDim (GraphPlumbing m T) (m + (m + 1)) ∧
    manifoldBoundary (GraphPlumbing m T) (m + (m + 1)) = graphPlumbingBoundary m T ∧
    (∀ z : GraphPlumbing m T, z ∈ graphPlumbingBoundary m T ↔
      ∀ (v : Fin k) (p : TangentDisk (m + 1)), GraphPlumbing.mk (v, p) = z → p.IsUnit) ∧
    ∀ (v : Fin k) (p : TangentDisk (m + 1)),
      GraphPlumbing.mk (v, p) ∈ graphPlumbingBoundary m T ↔ p.IsUnit ∧ ∀ w, T.Adj v w →
        ∀ (x : EuclideanSpace ℝ (Fin (m + 1)))
          (y : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1),
            ‖x‖ < 1 → TangentDisk.nodeChart k w (x, y) ≠ p :=
  ⟨(GraphPlumbing.isBordered m T).1, (GraphPlumbing.isBordered m T).2, fun _ => Iff.rfl,
    fun _ _ => GraphPlumbing.piece_mem_boundary_iff.trans (and_congr_right fun _ =>
      forall₂_congr fun _ _ => ⟨fun h x y hx hp => h ⟨(x, y), hx, hp⟩,
        fun h ⟨q, hq, hp⟩ => h q.1 q.2 hq hp⟩)⟩

/-- **The boundary of the plumbing according to a graph** (Bredon, *Introduction to Compact
Transformation Groups*, pp. 267–269): `∂P^{2n}(T)` is a closed manifold of dimension `2n - 1`,
`n = m + 1`, that is, a compact Hausdorff space that is locally Euclidean of dimension `2n - 1`, and
an invariant subspace of the `O(n - 1)`-space `P^{2n}(T)`. -/
theorem plumbing_tree_boundary (m : ℕ) (T : SimpleGraph (Fin k)) :
    CompactSpace (GraphPlumbingBoundary m T) ∧ T2Space (GraphPlumbingBoundary m T) ∧
    Cech.IsLocallyEuclidean (m + (m + 1)) (GraphPlumbingBoundary m T) ∧
    Topology.IsEmbedding (GraphPlumbingBoundary.val : GraphPlumbingBoundary m T → _) ∧
    Set.range (GraphPlumbingBoundary.val : GraphPlumbingBoundary m T → _) =
      graphPlumbingBoundary m T ∧
    ContinuousSMul (orthogonalGroup (Fin m) ℝ) (GraphPlumbingBoundary m T) ∧
    ∀ (B : orthogonalGroup (Fin m) ℝ) (z : GraphPlumbingBoundary m T),
      (B • z).val = B • z.val :=
  ⟨inferInstance, inferInstance, GraphPlumbingBoundary.isLocallyEuclidean m T,
    Topology.IsEmbedding.subtypeVal, Subtype.range_coe, inferInstance, fun _ _ => rfl⟩

/-- **The fixed point set of a reflection** (Bredon, *Introduction to Compact Transformation
Groups*, p. 272, for the tree `A_k`). For `n = m + 2`, the points of `P^{2n}(T)` fixed by the
reflection of `O(n - 1)` in the last coordinate form the subspace `P^{2(n-1)}(T)`, and the points of
`∂P^{2n}(T)` fixed by it form `∂P^{2(n-1)}(T)`. -/
theorem plumbing_tree_fixedPoints (m : ℕ) (T : SimpleGraph (Fin k)) :
    ∃ i : GraphPlumbing m T → GraphPlumbing (m + 1) T, Topology.IsClosedEmbedding i ∧
      Set.range i = {z | lastReflection m • z = z} ∧
      ∀ z, i z ∈ graphPlumbingBoundary (m + 1) T ↔ z ∈ graphPlumbingBoundary m T :=
  ⟨GraphPlumbing.extend,
    GraphPlumbing.continuous_extend.isClosedEmbedding GraphPlumbing.extend_injective,
    GraphPlumbing.range_extend, fun _ => GraphPlumbing.extend_mem_boundary_iff⟩

/-- **The boundary of the plumbing according to a tree is simply connected** for `n ≥ 3`,
`n = m + 1` (compare Bredon, *Introduction to Compact Transformation Groups*, p. 272, on the
boundary of `P^{4m}(E₈)` for `m = 1` and `m ≥ 2`). -/
theorem plumbing_tree_simplyConnected {m : ℕ} (hm : 2 ≤ m) {T : SimpleGraph (Fin k)}
    (hT : T.IsTree) : SimplyConnectedSpace (GraphPlumbingBoundary m T) :=
  GraphPlumbingBoundary.simplyConnectedSpace hm hT

/-- **The cohomology of the plumbing according to a tree** (Bredon, *Introduction to Compact
Transformation Groups*, p. 269), `n = m + 1 ≥ 1`: the restrictions to the copies of `E(τ_n)` give an
isomorphism of `Hⁿ(P^{2n}(T); ℤ)` onto the product over the `k` vertices of the groups
`Hⁿ(E(τ_n); ℤ) = ℤ`; `H⁰(P^{2n}(T); ℤ) = ℤ`, and the other groups vanish. -/
theorem plumbing_tree_cohomology (m : ℕ) {T : SimpleGraph (Fin k)} (hT : T.IsTree) :
    Function.Bijective (GraphPlumbing.restrict m T) ∧
    Nonempty (Coh (TangentDisk (m + 1)) ∅ (m + 1) ≃+ ℤ) ∧
    Nonempty (Coh (GraphPlumbing m T) ∅ (m + 1) ≃+ (Fin k → ℤ)) ∧
    Nonempty (Coh (GraphPlumbing m T) ∅ 0 ≃+ ℤ) ∧
    ∀ i : ℕ, i ≠ 0 → i ≠ m + 1 → Subsingleton (Coh (GraphPlumbing m T) ∅ i) := by
  have h := GraphPlumbing.bijective_restrict (m := m) hT
  obtain ⟨V, hV⟩ := TangentDisk.exists_isGen_bundle m
  obtain ⟨x, hx⟩ := GraphPlumbing.exists_isGen_coh_zero (m := m) hT
  exact ⟨h, ⟨hV.equiv.symm⟩, ⟨(AddEquiv.ofBijective _ h).trans
    (AddEquiv.piCongrRight fun _ => hV.equiv.symm)⟩, ⟨hx.equiv.symm⟩,
      fun _ => GraphPlumbing.subsingleton_coh hT⟩

/-- **The plumbing according to a tree is simply connected** for `n ≥ 2`, `n = m + 1` (Bredon,
*Introduction to Compact Transformation Groups*, p. 269). -/
theorem plumbing_tree_simplyConnectedSpace {m : ℕ} (hm : 1 ≤ m) {T : SimpleGraph (Fin k)}
    (hT : T.IsTree) : SimplyConnectedSpace (GraphPlumbing m T) :=
  GraphPlumbing.simplyConnectedSpace hm hT

/-- **The matrix of the plumbing according to a tree** (Bredon, *Introduction to Compact
Transformation Groups*, p. 271), `n = m + 1 ≥ 2`. The matrix `N = plumbingMatrix m T` has on the
diagonal the entries `2` for `n` even and `0` for `n` odd; for an edge `(v, w)` the entry is `1` for
`n` even, and for `n` odd it is `1` if `v < w` and `-1` if `w < v`; the other entries are `0`. There
are isomorphisms `Φ : ℤᵏ ≅ Hⁿ(P, ∂P; ℤ)` and `Ψ : ℤᵏ ≅ Hⁿ(P; ℤ)`, `P = P^{2n}(T)`, such that the map
`Hⁿ(P, ∂P; ℤ) → Hⁿ(P; ℤ)` sends `Φ a` to `Ψ (a N)`. In terms of generators `U` of `Hⁿ(E, S; ℤ)` and
`V` of `Hⁿ(E; ℤ)`, `E = E(τ_n)` with the unit sphere bundle `S`, and suitable signs, `Φ` sends the
`v`-th basis vector to plus or minus the class of `U` in the copy `v`, extended by zero, and the
restriction of `Ψ b` to the copy `w` is plus or minus `b_w V`. -/
theorem plumbing_tree_matrix {m : ℕ} (hm : 1 ≤ m) {T : SimpleGraph (Fin k)} [DecidableRel T.Adj]
    (hT : T.IsTree) :
    (∀ v, plumbingMatrix m T v v = if Even (m + 1) then 2 else 0) ∧
    (∀ v w, T.Adj v w → plumbingMatrix m T v w = if Even (m + 1) ∨ v < w then 1 else -1) ∧
    (∀ v w, v ≠ w → ¬ T.Adj v w → plumbingMatrix m T v w = 0) ∧
    ∃ (U : Coh (TangentDisk (m + 1)) {p | p.IsUnit} (m + 1))
      (V : Coh (TangentDisk (m + 1)) ∅ (m + 1)) (α β : Fin k → ℤ)
      (Φ : (Fin k → ℤ) ≃+ Coh (GraphPlumbing m T) (graphPlumbingBoundary m T) (m + 1))
      (Ψ : (Fin k → ℤ) ≃+ Coh (GraphPlumbing m T) ∅ (m + 1)),
      (Function.Bijective fun c : ℤ => c • U) ∧ (Function.Bijective fun c : ℤ => c • V) ∧
      (∀ v, α v = 1 ∨ α v = -1) ∧ (∀ v, β v = 1 ∨ β v = -1) ∧
      (∀ a, Φ a = ∑ v, (a v * α v) • GraphPlumbing.thomClass U v) ∧
      (∀ b w, GraphPlumbing.restrict m T (Ψ b) w = (b w * β w) • V) ∧
      ∀ a, GraphPlumbing.forget m T (Φ a) = Ψ (a ᵥ* plumbingMatrix m T) :=
  ⟨fun _ => ite_eq_left rfl, fun _ _ h => (ite_eq_right h.ne).trans (ite_eq_left h),
    fun _ _ h h' => (ite_eq_right h).trans (ite_eq_right h'), GraphPlumbing.exists_bases hT hm⟩

/-- **The cohomology of the boundary of the plumbing according to a tree** (Bredon, *Introduction to
Compact Transformation Groups*, pp. 270–271, in homology), `n = m + 1 ≥ 2`: with the map `a ↦ a N`
of `ℤᵏ` given by the matrix `N` of the plumbing, `H^{n-1}(∂P^{2n}(T); ℤ)` is its kernel and
`Hⁿ(∂P^{2n}(T); ℤ)` is its cokernel; `H⁰` and `H^{2n-1}` are `ℤ`, and the other groups vanish. -/
theorem plumbing_tree_boundary_cohomology {m : ℕ} (hm : 1 ≤ m) {T : SimpleGraph (Fin k)}
    [DecidableRel T.Adj] (hT : T.IsTree) :
    (∀ a, rowMap (plumbingMatrix m T) a = a ᵥ* plumbingMatrix m T) ∧
    Nonempty (Coh (GraphPlumbingBoundary m T) ∅ m ≃+ (rowMap (plumbingMatrix m T)).ker) ∧
    Nonempty (Coh (GraphPlumbingBoundary m T) ∅ (m + 1) ≃+
      (Fin k → ℤ) ⧸ (rowMap (plumbingMatrix m T)).range) ∧
    Nonempty (Coh (GraphPlumbingBoundary m T) ∅ 0 ≃+ ℤ) ∧
    Nonempty (Coh (GraphPlumbingBoundary m T) ∅ (m + (m + 1)) ≃+ ℤ) ∧
    ∀ i, i ≠ 0 → i ≠ m → i ≠ m + 1 → i ≠ m + (m + 1) →
      Subsingleton (Coh (GraphPlumbingBoundary m T) ∅ i) := by
  obtain ⟨⟨x, hx⟩, h₁, h₂, ⟨y, hy⟩, h₃⟩ := GraphPlumbingBoundary.cohomology (m := m) hT hm
  exact ⟨fun _ => rfl, h₁, h₂, ⟨hx.equiv.symm⟩, ⟨hy.equiv.symm⟩, h₃⟩

/-- **The boundary is a cohomology sphere exactly for determinant `±1`** (Bredon, *Introduction to
Compact Transformation Groups*, p. 271): for a tree `T` and `n = m + 1 ≥ 2` the boundary
`∂P^{2n}(T)` has the integral cohomology of `S^{2n-1}` if and only if the determinant of the matrix
of the plumbing is `±1`. -/
theorem plumbing_tree_determinant {m : ℕ} (hm : 1 ≤ m) {T : SimpleGraph (Fin k)}
    [DecidableRel T.Adj] (hT : T.IsTree) :
    Cech.IsIntCohomologySphere (GraphPlumbingBoundary m T) (m + (m + 1)) ↔
      (plumbingMatrix m T).det = 1 ∨ (plumbingMatrix m T).det = -1 :=
  (GraphPlumbingBoundary.isIntCohomologySphere_iff hT hm).trans Int.isUnit_iff

/-- **The plumbing according to the graph `E₈`** (Bredon, *Introduction to Compact Transformation
Groups*, pp. 271–272), `n = m + 1`: `E₈` is a tree, the matrix of the plumbing has determinant `1`,
and for `n ≥ 2` the boundary `∂P^{2n}(E₈)` has the integral cohomology of `S^{2n-1}`. Bredon
considers `n` even; the skew-symmetric matrix for `n` odd has determinant `1` as well. -/
theorem plumbing_eEight (m : ℕ) : eEight.IsTree ∧ (plumbingMatrix m eEight).det = 1 ∧
    (1 ≤ m → Cech.IsIntCohomologySphere (GraphPlumbingBoundary m eEight) (m + (m + 1))) :=
  ⟨isTree_eEight, det_plumbingMatrix_eEight m, GraphPlumbingBoundary.isIntCohomologySphere_eEight⟩

/-- **The boundary of `P^{2n}(E₈)` is homeomorphic to `S^{2n-1}`** for `n = m + 1 ≥ 3` (Bredon,
*Introduction to Compact Transformation Groups*, p. 272, for `n` even). -/
theorem plumbing_eEight_sphere {m : ℕ} (hm : 2 ≤ m) :
    Nonempty (GraphPlumbingBoundary m eEight ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (m + (m + 1) + 1))) 1) :=
  GraphPlumbingBoundary.nonempty_homeomorph_sphere_eEight hm

end CompactTransformationGroups
