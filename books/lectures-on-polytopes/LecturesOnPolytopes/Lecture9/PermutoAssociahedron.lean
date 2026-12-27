module

public import TopComb.Polytopes.PermutoAssociahedronLattice
public import TopComb.Polytopes.TriangulationSections

/-!
# Lecture 9: the permuto-associahedron

G. M. Ziegler, *Lectures on Polytopes*, Theorem 9.15, pp. 315–318, with its inequalities.

The poset of Definition 9.13 is `WithBot (BracketedPartition n)`, with `n ≥ 2`; see the file on
partially bracketed ordered partitions. A completely bracketed permutation is a pair of a
permutation `σ` of `Fin n` and a triangulation `T` of the polygon with the vertices `(i, i ^ 2)`,
`0 ≤ i ≤ n`, or the binary tree `t` of `T`. The letter at the place `i` is `σ i`, and letters and
places are numbered from `0`.

The point for the vertex `(i, i ^ 2)` is the sum of the unit vectors of the first `i` letters of the
permutation. In the formula of the theorem, `f` with the index `σ(i)` has this meaning.
-/

public section

open MeasureTheory TopComb TopComb.Polytopes TopComb.Polytopes.OrderedPartition
  TopComb.Polytopes.BracketedPartition TopComb.Subdivisions Convex
open Set (range)

namespace LecturesOnPolytopes

variable {n : ℕ}

/-- The sum of the unit vectors of the first `i` letters of a permutation (p. 315). -/
def letterPartialSum (σ : Equiv.Perm (Fin n)) (i : ℕ) : Fin n → ℝ :=
  ∑ l ∈ {l : Fin n | (l : ℕ) < i}, Pi.single (σ l) 1

private theorem partialSum_apply (σ : Equiv.Perm (Fin n)) (i : ℕ) (k : Fin n) :
    letterPartialSum σ i k = staircasePoint n i (σ.symm k) := by
  classical
  rw [letterPartialSum, Finset.sum_apply, Finset.sum_filter, staircasePoint,
    Finset.sum_eq_single (σ.symm k)]
  · simp
  · intro l _ hl
    have : k ≠ σ l := fun h => hl (by rw [h, σ.symm_apply_apply])
    simp [this]
  · simp

private theorem treeVector_partialSum (σ : Equiv.Perm (Fin n)) (t : BinaryTree Unit) :
    treeVector (letterPartialSum σ) t 0 = permutedTreeVector σ t := by
  ext k
  simp only [permutedTreeVector, treeVector, Finset.sum_apply, Pi.smul_apply, Pi.add_apply,
    partialSum_apply]

/-- **The map of a completely bracketed permutation** (p. 315). For a permutation `σ` and a
triangulation with the tree `t` there is a continuous map `γ` from the polygon to the cube
`[0, 1] ^ n` that is affine on each triangle and has the value `letterPartialSum σ i` at
`(i, i ^ 2)`.

**Theorem 9.15, the integral** (p. 317): three times the integral of `γ` is the sum of the vectors
`(j - i) (k - i) (k - j) / 2 • (f_i + f_j + f_k)` over the triangles `i < j < k` of the
triangulation, where `f_i` is `letterPartialSum σ i`. -/
theorem theorem_9_15_integral (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) {t : BinaryTree Unit}
    (ht : t.numNodes + 1 = n) : ∃ γ : EuclideanSpace ℝ (Fin 2) → Fin n → ℝ,
      ContinuousOn γ (convexHull ℝ (range (parabolaPoints n))) ∧
      (∀ x ∈ convexHull ℝ (range (parabolaPoints n)), γ x ∈ Set.Icc 0 1) ∧
      (∀ i j k : ℕ, (i, j, k) ∈ triangles t 0 → ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
        γ (a • parabola i + b • parabola j + c • parabola k) =
          a • letterPartialSum σ i + b • letterPartialSum σ j + c • letterPartialSum σ k) ∧
      (3 : ℝ) • ∫ x in convexHull ℝ (range (parabolaPoints n)), γ x =
        ∑ x ∈ triangles t 0, (((x.2.1 : ℝ) - x.1) * (x.2.2 - x.1) * (x.2.2 - x.2.1) / 2) •
          (letterPartialSum σ x.1 + letterPartialSum σ x.2.1 + letterPartialSum σ x.2.2) := by
  obtain ⟨γ, h1, h2, -, h3, h4⟩ :=
    exists_piecewiseLinear_integral_eq_treeVector hn (letterPartialSum σ) ht
  refine ⟨γ, h1, fun x hx => ?_, h2, h4⟩
  refine convexHull_min ?_ (convex_Icc 0 1) (h3 x hx)
  rintro _ ⟨i, -, rfl⟩
  refine ⟨fun k => ?_, fun k => ?_⟩ <;>
    rw [partialSum_apply, staircasePoint] <;> split_ifs <;> simp

/-- **Theorem 9.15, the vertices** (p. 317). For a permutation `σ` and a triangulation `T` let `v`
be the sum of the vectors `(j - i) (k - i) (k - j) / 2 • (f_i + f_j + f_k)` over the triangles
`i < j < k` of `T`. These points are the vertices of the polytope, and different pairs `(σ, T)` give
different points. -/
theorem theorem_9_15_vertices (hn : 2 ≤ n) :
    Set.BijOn (fun x : Equiv.Perm (Fin n) × Subdivision (parabolaPoints n) =>
        triangulationVector (letterPartialSum x.1) x.2) {x | x.2.IsTriangulation}
      ((permutoAssociahedron n).extremePoints ℝ) := by
  have h := bijOn_permutedTreeVector hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hb := bijOn_treeSubdivision (isConvexPolygon_parabolaPoints m) hm
  have key (σ : Equiv.Perm (Fin (m + 1))) {t : BinaryTree Unit} (ht : t.numNodes = m) :
      triangulationVector (letterPartialSum σ) (treeSubdivision (parabolaPoints (m + 1)) t) =
        permutedTreeVector σ t := by
    rw [triangulationVector_treeSubdivision hm _ ht, treeVector_partialSum]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨σ, T⟩ hT
    obtain ⟨t, ht, rfl⟩ := hb.surjOn hT
    simp only
    rw [key σ ht]
    exact h.mapsTo (x := (σ, t)) (congrArg (· + 1) ht)
  · rintro ⟨σ, T⟩ hT ⟨τ, U⟩ hU hTU
    obtain ⟨t, ht, rfl⟩ := hb.surjOn hT
    obtain ⟨u, hu, rfl⟩ := hb.surjOn hU
    simp only at hTU
    rw [key σ ht, key τ hu] at hTU
    have h1 : ((σ, t) : Equiv.Perm (Fin (m + 1)) × BinaryTree Unit) = (τ, u) :=
      h.injOn (congrArg (· + 1) ht) (congrArg (· + 1) hu) hTU
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    rfl
  · intro v hv
    obtain ⟨⟨σ, t⟩, ht, rfl⟩ := h.surjOn hv
    have ht' : t.numNodes = m := Nat.succ_injective ht
    exact ⟨(σ, treeSubdivision (parabolaPoints (m + 1)) t), hb.mapsTo ht', key σ ht'⟩

/-- **Theorem 9.15, the number of the vertices** (pp. 317 and 318) is `n!` times the Catalan number
`C_(n - 1)`. -/
theorem theorem_9_15_vertices_ncard (hn : 2 ≤ n) :
    ((permutoAssociahedron n).extremePoints ℝ).ncard = n.factorial * catalan (n - 1) :=
  ncard_extremePoints_permutoAssociahedron hn

/-- **Theorem 9.15** (p. 317). The convex hull of the points of the completely bracketed
permutations is a polytope whose face lattice is isomorphic to the poset of Definition 9.13. The
isomorphism sends each completely bracketed permutation to its point, and an element `A` with at
least two blocks and `b` pairs of brackets to a face of dimension `n - 2 - b`, which is the convex
hull of the points of the completely bracketed permutations below `A`. -/
theorem theorem_9_15 (hn : 2 ≤ n) :
    permutoAssociahedron n = convexHull ℝ {v | ∃ (σ : Equiv.Perm (Fin n)) (t : BinaryTree Unit),
      t.numNodes + 1 = n ∧ treeVector (letterPartialSum σ) t 0 = v} ∧
    IsPolytope (permutoAssociahedron n) ∧
    ∃ e : WithBot (BracketedPartition n) ≃o FaceLattice (permutoAssociahedron n),
      (∀ (σ : Equiv.Perm (Fin n)) (t : BinaryTree Unit) (ht : t.numNodes + 1 = n),
        (e (bracketedPermutation σ t ht)).1 = {treeVector (letterPartialSum σ) t 0}) ∧
      ∀ A : BracketedPartition n,
        (e A).1 = convexHull ℝ {v | ∃ (σ : Equiv.Perm (Fin n)) (t : BinaryTree Unit)
          (ht : t.numNodes + 1 = n), bracketedPermutation σ t ht ≤ A ∧
            treeVector (letterPartialSum σ) t 0 = v} ∧
        (A.partition.IsProper → affineDim (e A).1 + A.brackets.card + 2 = n) := by
  simp_rw [treeVector_partialSum]
  refine ⟨rfl, isPolytope_permutoAssociahedron n, permutoAssociahedronFaceOrderIso hn,
    fun σ t ht => ?_, fun A => ⟨?_, fun hA => ?_⟩⟩ <;> rw [permutoAssociahedronFaceOrderIso_coe]
  · exact permutoFace_bracketedPermutation hn σ ht
  · exact permutoFace_eq_convexHull hn A
  · exact affineDim_permutoFace hn hA

/-- **Theorem 9.15, dimension and hyperplane** (p. 317). The polytope has dimension `n - 1`, and its
affine hull is the hyperplane of the points with the sum of coordinates `(n ^ 4 - n ^ 2) / 4`. -/
theorem theorem_9_15_hyperplane (hn : 2 ≤ n) :
    affineDim (permutoAssociahedron n) = n - 1 ∧
      (affineSpan ℝ (permutoAssociahedron n) : Set (Fin n → ℝ)) =
        {x | ∑ k, x k = ((n : ℝ) ^ 4 - n ^ 2) / 4} :=
  ⟨affineDim_permutoAssociahedron hn,
    Set.ext fun _ => mem_affineSpan_permutoAssociahedron_iff hn⟩

/-- **Theorem 9.15, integrality and sphere** (pp. 317 and 318). The coordinates of the vertices are
integers, and all vertices have the same distance from the origin. -/
theorem theorem_9_15_sphere (hn : 2 ≤ n) {v : Fin n → ℝ}
    (hv : v ∈ (permutoAssociahedron n).extremePoints ℝ) :
    (∀ k, ∃ z : ℤ, v k = z) ∧
      ∑ k, v k ^ 2 = (n + 1).choose 3 * (30 * (n : ℝ) ^ 4 - 33 * n ^ 2 + 2) / 70 := by
  obtain ⟨⟨σ, t⟩, ht, rfl⟩ := (bijOn_permutedTreeVector hn).surjOn hv
  refine ⟨fun k => exists_treeVector_eq_intCast t 0 _, ?_⟩
  rw [← sum_sq_treeVector_staircasePoint ht]
  exact Equiv.sum_comp σ.symm fun k => treeVector (staircasePoint n) t 0 k ^ 2

/-- **Theorem 9.15, the functionals** (p. 318). Let `φ` be an ordered partition. The coefficient of
the functional at a letter `k` is `i + j`, if the block of `k` occupies the places `i, …, j`,
counted from `1`. In Lean, `i` is `φ.before k + 1` and `j` is `φ.upTo k`: there are `φ.before k`
letters in the blocks before `k`, and the block of `k` has `j - i + 1` letters. The functional is
minimal at exactly those vertices whose completely bracketed permutation is below `φ`. -/
theorem theorem_9_15_functionals (hn : 2 ≤ n) (φ : OrderedPartition n) :
    (∀ x, partitionForm φ x = ∑ k, (((φ.before k + 1 : ℕ) : ℝ) + φ.upTo k) * x k) ∧
    (∀ k, φ.before k + (φ.block k).card = φ.upTo k) ∧
    (∀ x ∈ permutoAssociahedron n, partitionBound φ ≤ partitionForm φ x) ∧
    ∀ (σ : Equiv.Perm (Fin n)) (t : BinaryTree Unit) (ht : t.numNodes + 1 = n),
      partitionForm φ (treeVector (letterPartialSum σ) t 0) = partitionBound φ ↔
        bracketedPermutation σ t ht ≤ ofPartition φ := by
  refine ⟨fun x => ?_, φ.before_add_card_block, fun x => partitionBound_le_of_mem hn φ,
    fun σ t ht => ?_⟩
  · rw [partitionForm_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [letterWeight]
    push_cast
    ring
  · rw [treeVector_partialSum]
    exact partitionForm_eq_partitionBound_iff hn φ σ ht

/-- **Theorem 9.15, the minima of the functionals** (p. 318). The minimum for `φ` is the sum of
`(n ^ 4 - n ^ 2) / 4`, of `(6 n ^ 5 - 5 n ^ 3 - n) / 30`, and of `C(b + 1, 3) (3 b ^ 2 - 2) / 10`
for the numbers `b` of the letters in the blocks of `φ`. -/
theorem theorem_9_15_minimum (φ : OrderedPartition n) :
    partitionBound φ = ((n : ℝ) ^ 4 - n ^ 2) / 4 + (6 * (n : ℝ) ^ 5 - 5 * n ^ 3 - n) / 30 +
      ∑ S ∈ φ.blocks, ((S.card + 1).choose 3 : ℝ) * (3 * (S.card : ℝ) ^ 2 - 2) / 10 := by
  rfl

/-- **Theorem 9.15, the facets** (p. 318). The facets are the sets of the points with equality in
the inequality of an ordered partition with at least two blocks. -/
theorem theorem_9_15_facets (hn : 2 ≤ n) {F : Set (Fin n → ℝ)} :
    IsFacet (permutoAssociahedron n) F ↔ ∃ φ : OrderedPartition n, φ.IsProper ∧
      F = {x ∈ permutoAssociahedron n | partitionForm φ x = partitionBound φ} :=
  isFacet_permutoAssociahedron_iff hn

/-- **Theorem 9.15, the linear description** (p. 318). The polytope is given by the equation for the
sum of the coordinates and by one inequality for each ordered partition with at least two blocks. -/
theorem theorem_9_15_inequalities (hn : 2 ≤ n) :
    permutoAssociahedron n = {x : Fin n → ℝ | ∑ k, x k = ((n : ℝ) ^ 4 - n ^ 2) / 4 ∧
      ∀ φ : OrderedPartition n, φ.IsProper → partitionBound φ ≤ partitionForm φ x} :=
  Set.ext fun _ => mem_permutoAssociahedron_iff hn

/-- **The associahedra in the permuto-associahedron** (p. 316). The polytope is the convex hull of
the `n!` polytopes that arise from the polytope of Proposition 9.12 by the permutations of the
coordinates. -/
theorem page_316_convexHull (hn : 2 ≤ n) :
    permutoAssociahedron n = convexHull ℝ (⋃ σ : Equiv.Perm (Fin n),
      (fun (x : Fin n → ℝ) k => x (σ.symm k)) '' sphericalAssociahedron n) := by
  have hs : sphericalAssociahedron n =
      convexHull ℝ ((fun t => treeVector (staircasePoint n) t 0) '' {t | t.numNodes + 1 = n}) :=
    parabolaImage_eq_convexHull hn _
  refine Set.Subset.antisymm (convexHull_mono ?_) (convexHull_min ?_ (convex_convexHull ℝ _))
  · rintro _ ⟨σ, t, ht, rfl⟩
    refine Set.mem_iUnion.2 ⟨σ, _, ?_, rfl⟩
    rw [hs]
    exact subset_convexHull ℝ _ ⟨t, ht, rfl⟩
  · refine Set.iUnion_subset fun σ => ?_
    have h := (LinearMap.funLeft ℝ ℝ σ.symm).image_convexHull
      ((fun t => treeVector (staircasePoint n) t 0) '' {t | t.numNodes + 1 = n})
    rw [hs]
    refine h.subset.trans (convexHull_mono ?_)
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨σ, t, ht, rfl⟩

/-- **The edges of the permuto-associahedron** (pp. 312 and 317), for `n ≥ 3`. The points of two
completely bracketed permutations are joined by an edge if and only if they differ by the exchange
of one pair of brackets, or by the exchange of two neighboring letters with their own pair of
brackets. -/
theorem theorem_9_15_edges (hn : 3 ≤ n) {σ τ : Equiv.Perm (Fin n)} {s t : BinaryTree Unit}
    (hs : s.numNodes + 1 = n) (ht : t.numNodes + 1 = n) :
    IsEdge (permutoAssociahedron n) (segment ℝ (treeVector (letterPartialSum σ) s 0)
        (treeVector (letterPartialSum τ) t 0)) ↔
      (σ = τ ∧ ∃ D ∈ chords s 0, D ∉ chords t 0 ∧ ∀ p ∈ chords s 0, p ≠ D → p ∈ chords t 0) ∨
      (s = t ∧ ∃ i j : Fin n, (j : ℕ) = i + 1 ∧ ((i : ℕ), (i : ℕ) + 2) ∈ chords s 0 ∧
        τ = σ * Equiv.swap i j) := by
  rw [treeVector_partialSum, treeVector_partialSum]
  exact isEdge_segment_permutedTreeVector_iff hn hs ht

end LecturesOnPolytopes
