module

public import TopComb.Polytopes.BlindMani
public import TopComb.Polytopes.EdgeDirections

/-!
# Chapter 5: The h-vector of a simple polytope

J. Matoušek, *Lectures on Discrete Geometry*, Section 5.5, pp. 102–103.

Heights are measured by a linear functional `f`. `TopComb.Polytopes.IsGeneric P f` says that `f` is
not constant on any edge of `P`, that is, no edge is horizontal. The number `h_i` of the vertices at
which exactly `i` edges go up is `TopComb.Polytopes.upDegreeCount P f i`. -/

public section

open Set Convex PreAbstractSimplicialComplex TopComb.Polytope TopComb.Polytopes

namespace LecturesOnDiscreteGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
  {f : E →ₗ[ℝ] ℝ} {d : ℕ}

/-- **The h-vector of a simple polytope** (p. 102). For every polytope there is a height without
horizontal edges. The number `h_i` is the number of the vertices `v` with exactly `i` neighbors that
are higher than `v`. For a simple polytope of dimension `d` the other `d - i` neighbors are lower,
and `h_0 = h_d = 1`. -/
theorem page_102_h_vector (hP : IsPolytope P) :
    (∃ g : E →ₗ[ℝ] ℝ, IsGeneric P g) ∧
      (∀ i, upDegreeCount P f i =
        {v ∈ P.extremePoints ℝ | {w ∈ neighbors P v | f v < f w}.ncard = i}.ncard) ∧
      (IsSimple P → IsGeneric P f → affineDim P = d →
        (∀ v ∈ P.extremePoints ℝ,
          {w ∈ neighbors P v | f v < f w}.ncard + {w ∈ neighbors P v | f w < f v}.ncard = d) ∧
        (P.Nonempty → upDegreeCount P f 0 = 1 ∧ upDegreeCount P f d = 1)) := by
  refine ⟨?_, fun i => rfl, ?_⟩
  · obtain ⟨g, hg, -⟩ := exists_generic_perturbation hP 0
    exact ⟨g, isGeneric_of_injOn hP hg⟩
  · rintro hs hf rfl
    refine ⟨fun v hv => ?_, fun hne =>
      ⟨upDegreeCount_zero hP hs hf hne, upDegreeCount_affineDim hP hs hf hne⟩⟩
    have hfin := finite_neighbors hP v
    rw [← ncard_union_eq ?_ (hfin.subset (sep_subset _ _)) (hfin.subset (sep_subset _ _)),
      ← hs v hv]
    · congr 1
      ext w
      constructor
      · rintro (h | h) <;> exact h.1
      · exact fun h => (lt_or_gt_of_ne (hf v w h)).imp (fun h' => ⟨h, h'⟩) fun h' => ⟨h, h'⟩
    · exact disjoint_left.2 fun w h h' => lt_asymm h.2 h'.2

/-- **Lowest vertices** (p. 102). Let `P` be a polytope without horizontal edges. Every nonempty
face has exactly one lowest vertex. If `P` is simple, then a vertex with `i` edges that go up is the
lowest vertex of exactly `C(i, k)` faces of dimension `k`. -/
theorem page_102_lowest_vertices (hP : IsPolytope P) (hf : IsGeneric P f) :
    (∀ F, IsFace P F → F.Nonempty →
      ∃! v, v ∈ P.extremePoints ℝ ∧ v ∈ F ∧ ∀ x ∈ F, f v ≤ f x) ∧
      (IsSimple P → ∀ v ∈ P.extremePoints ℝ, ∀ k,
        {F | IsKFace P k F ∧ v ∈ F ∧ ∀ x ∈ F, f v ≤ f x}.ncard =
          {w ∈ neighbors P v | f v < f w}.ncard.choose k) :=
  ⟨fun _ hF hne => existsUnique_lowest_vertex hP hf hF hne,
    fun hs _ hv k => (hs.isSimpleVertex hv).ncard_faces_lowest hP hf k⟩

/-- **Formula** (5.1) (p. 102). In a simple polytope of dimension `d` without horizontal edges the
number of faces of dimension `k` is `∑ i, C(i, k) h_i`, where `h_i` is the number of the vertices
with exactly `i` edges that go up. -/
theorem formula_5_1 (hP : IsPolytope P) (hs : IsSimple P) (hf : IsGeneric P f)
    (hdim : affineDim P = d) (k : ℕ) :
    {F | IsKFace P k F}.ncard = ∑ i ∈ Finset.range (d + 1), i.choose k * upDegreeCount P f i := by
  subst hdim
  exact ncard_isKFace_eq_sum_upDegreeCount hP hs hf k

/-- **Formula** (5.2) (p. 103): the h-vector is determined by the f-vector. In a simple polytope of
dimension `d` without horizontal edges `h_j = ∑ k, (-1)^(k-j) C(k, j) f_k`. Therefore the numbers
`h_j` are the same for all heights without horizontal edges, and `h_j = h_{d-j}`. -/
theorem formula_5_2 (hP : IsPolytope P) (hs : IsSimple P) (hf : IsGeneric P f)
    (hdim : affineDim P = d) {j : ℕ} (hj : j ≤ d) :
    (upDegreeCount P f j : ℤ) = ∑ k ∈ Finset.range (d + 1),
      (-1) ^ (k - j) * (k.choose j : ℤ) * {F | IsKFace P k F}.ncard ∧
      (∀ g : E →ₗ[ℝ] ℝ, IsGeneric P g → upDegreeCount P g j = upDegreeCount P f j) ∧
      upDegreeCount P f j = upDegreeCount P f (d - j) := by
  subst hdim
  exact ⟨upDegreeCount_eq_sum_ncard_isKFace hP hs hf hj,
    fun g hg => upDegreeCount_eq hP hs hg hf j, (upDegreeCount_sub hP hs hf hj).symm⟩

/-- **The h-vectors of a simplicial polytope and of its dual** (p. 103). Let `P` be a simple
polytope of dimension `d ≥ 1` without horizontal edges, and let `Q` be a polytope whose face lattice
is the face lattice of `P` with the order reversed. Then `Q` is simplicial, and its h-vector,
computed from the numbers of its faces, is the h-vector of `P`, computed from the directions of the
edges. -/
theorem page_103_dual_h_vector {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {Q : Set E'} (hP : IsPolytope P) (hs : IsSimple P)
    (hf : IsGeneric P f) (hdim : affineDim P = d) (hd : 1 ≤ d) (hQ : IsPolytope Q)
    (h : IsCombinatoriallyPolar P Q) :
    IsSimplicial Q ∧
      ∀ i ≤ d, (boundaryComplex Q).hNumber d i = upDegreeCount P f i := by
  subst hdim
  exact ⟨(h.isSimple_iff hP hQ).1 hs, fun i hi =>
    (upDegreeCount_eq_hNumber hP hs hf hQ h hd hi).symm⟩

end LecturesOnDiscreteGeometry
