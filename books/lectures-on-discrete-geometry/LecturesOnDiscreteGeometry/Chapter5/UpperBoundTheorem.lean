module

public import TopComb.CellShelling.Polytopes
public import TopComb.PolytopeTverberg.Neighborly
public import TopComb.SimplicialPolytopes.PolytopeGTheorem
public import TopComb.SimplicialPolytopes.UpperBoundTheorem

/-!
# Chapter 5: The upper bound theorem and the h-vector

J. Matoušek, *Lectures on Discrete Geometry*, Section 5.5, pp. 100–105.

The number of the faces of dimension `k` of a polytope `P` is `{F | Convex.IsKFace P k F}.ncard`.
The h-vector is the one of the boundary complex of a simplicial polytope, `(boundaryComplex
P).hNumber`; the book states the same relations for the dual simple polytopes. -/

public section

open Set Convex PreAbstractSimplicialComplex TopComb TopComb.CellShelling TopComb.FaceNumbers
  TopComb.GTheorem TopComb.Polytope TopComb.PolytopeTverberg TopComb.SimplicialPolytopes

namespace LecturesOnDiscreteGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- **Theorem 5.5.1** (p. 100), the upper bound theorem. Among all polytopes of dimension `d ≥ 2`
with `N + 1` vertices, the cyclic polytope has the largest number of faces of each dimension `k`. -/
theorem theorem_5_5_1 {d N : ℕ} (hd : 2 ≤ d) (hP : IsPolytope P) (hdim : affineDim P = d)
    (hn : (P.extremePoints ℝ).ncard = N + 1) {t : Fin (N + 1) → ℝ} (ht : StrictMono t) {k : ℕ}
    (hk : k < d) :
    {F | IsKFace P k F}.ncard ≤ {F | IsKFace (cyclicPolytope d t) k F}.ncard :=
  ncard_isKFace_le_cyclic ht hd hP hdim hn hk

/-- **Lemma 5.5.4** (p. 101). For every polytope `P` of dimension `d ≥ 1` there is a simplicial
polytope of dimension `d` with the same number of vertices and with at least as many faces of each
dimension. -/
theorem lemma_5_5_4 {d : ℕ} (hd : 1 ≤ d) (hP : IsPolytope P) (hdim : affineDim P = d) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin d)), IsPolytope Q ∧ IsSimplicial Q ∧ affineDim Q = d ∧
      (Q.extremePoints ℝ).ncard = (P.extremePoints ℝ).ncard ∧
      ∀ k < d, {F | IsKFace P k F}.ncard ≤ {F | IsKFace Q k F}.ncard := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  obtain ⟨Q, h1, h2, h3, h4, h5⟩ := exists_isSimplicial_faceCount_ge hP hdim
  exact ⟨Q, h1, h2, h3, h4, fun k hk => h5 k (by omega)⟩

/-- **The Dehn–Sommerville relations** (p. 103): `h_i = h_{d-i}` for a simplicial polytope of
dimension `d ≥ 1`. -/
theorem page_103_dehn_sommerville {d : ℕ} (hd : 1 ≤ d) (hP : IsPolytope P) (hsimp : IsSimplicial P)
    (hdim : affineDim P = d) {i : ℕ} (hi : i ≤ d) :
    (boundaryComplex P).hNumber d i = (boundaryComplex P).hNumber d (d - i) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  exact (hNumber_sub_eq_boundaryComplex hP hsimp hdim hi).symm

/-- **The h-vector and the f-vector** (pp. 102–103). Let `P` be a simplicial polytope of dimension
`d ≥ 1` and let `f_{-1} = 1` and `f_k` be the number of its faces of dimension `k`, for `k < d`.
Then `f_{j-1} = ∑ i ≤ j, C(d - i, j - i) h_i` and
`h_j = ∑ i ≤ j, (-1)^(j-i) C(d - i, j - i) f_{i-1}`. In particular `h_0 = 1` and `h_1 = n - d` for
the number `n` of the vertices. -/
theorem page_103_h_vector {d : ℕ} (hd : 1 ≤ d) (hP : IsPolytope P) (hsimp : IsSimplicial P)
    (hdim : affineDim P = d) :
    ((boundaryComplex P).augFaceCount 0 = 1 ∧
      ∀ k < d, (boundaryComplex P).augFaceCount (k + 1) = {F | IsKFace P k F}.ncard) ∧
    (∀ j ≤ d, ((boundaryComplex P).augFaceCount j : ℤ) =
      ∑ i ∈ Finset.range (j + 1), ((d - i).choose (j - i) : ℤ) * (boundaryComplex P).hNumber d i) ∧
    (∀ j ≤ d, (boundaryComplex P).hNumber d j = ∑ i ∈ Finset.range (j + 1),
      (-1 : ℤ) ^ (j - i) * ((d - i).choose (j - i) : ℤ) * (boundaryComplex P).augFaceCount i) ∧
    (boundaryComplex P).hNumber d 0 = 1 ∧
    (boundaryComplex P).hNumber d 1 = (P.extremePoints ℝ).ncard - d := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have h1 : ∀ k < e + 1, (boundaryComplex P).augFaceCount (k + 1) = {F | IsKFace P k F}.ncard :=
    fun k hk => (augFaceCount_succ _ k).trans
      (faceCount_boundaryComplex_eq hP hsimp hdim (by omega))
  refine ⟨⟨augFaceCount_zero _, h1⟩, fun j hj => augFaceCount_eq_sum_hNumber hj,
    fun j hj => hNumber_eq_sum hj, ?_, ?_⟩
  · rw [hNumber_eq_sum (Nat.zero_le _)]
    simp [augFaceCount_zero]
  · have h2 : (boundaryComplex P).augFaceCount 1 = (P.extremePoints ℝ).ncard := by
      rw [h1 0 (by omega), ← ncard_image_of_injective (P.extremePoints ℝ) singleton_injective]
      congr 1
      ext F
      constructor
      · rintro ⟨hF, hne, h0⟩
        obtain ⟨v, rfl⟩ := exists_eq_singleton_iff_nonempty_subsingleton.2
          ⟨hne, affineDim_eq_zero_iff_subsingleton.1 h0⟩
        exact ⟨v, (Polytopes.isFace_singleton_iff hP).1 hF, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨(Polytopes.isFace_singleton_iff hP).2 hv, singleton_nonempty v,
          affineDim_eq_zero_iff_subsingleton.2 subsingleton_singleton⟩
    rw [hNumber_eq_sum hd, Finset.sum_range_succ, Finset.sum_range_one, h2]
    simp [augFaceCount_zero]
    ring

/-- **The bound** (5.3) (p. 103): `h_i ≤ C(n - d + i - 1, i)` for a simplicial polytope of dimension
`d ≥ 1` with `n` vertices. -/
theorem formula_5_3 {d : ℕ} (hd : 1 ≤ d) (hP : IsPolytope P) (hsimp : IsSimplicial P)
    (hdim : affineDim P = d) (i : ℕ) :
    (boundaryComplex P).hNumber d i ≤ ((P.extremePoints ℝ).ncard - d + i - 1).choose i := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  exact hNumber_boundaryComplex_le hP hsimp hdim i

/-- **Shellability** (p. 104), a theorem of Bruggesser and Mani. The boundary complex of every
polytope is shellable. -/
theorem page_104_shellable (hP : IsPolytope P) :
    CellShelling.IsShellable (Iio (⊤ : Polytopes.FaceLattice P)) :=
  isShellable_boundary_polytope hP

/-- **The upper bound theorem for spheres** (p. 104), a theorem of Stanley. A simplicial complex
with `N + 1` vertices whose polyhedron is homeomorphic to the sphere of dimension `d - 1` has at
most as many faces of dimension `k` as the cyclic polytope of dimension `d` with `N + 1` vertices.
-/
theorem page_104_spheres {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d N : ℕ} (hd : 2 ≤ d)
    (hK : K.faces.Finite)
    (e : Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hn : K.faceCount 0 = N + 1) (hdN : d ≤ N) {t : Fin (N + 1) → ℝ} (ht : StrictMono t) {k : ℕ}
    (hk : k < d) :
    K.faceCount k ≤ {F | IsKFace (cyclicPolytope d t) k F}.ncard := by
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
  have h := faceCount_le_of_homeomorph_sphere hK e k
  have h1 := faceCount_cyclic ht hd hdN hk
  rw [hn, ← h1] at h
  refine h.trans (le_of_eq ?_)
  exact faceCount_boundaryComplex_eq (isPolytope_cyclicPolytope _ t)
    (isSimplicial_hull_cyclicPts ht) (finrank_vectorSpan_hull_cyclicPts ht hdN) (by omega)

/-- **The g-theorem** (pp. 104–105). A sequence `h_0, …, h_d` is the h-vector of a simplicial
polytope of dimension `d ≥ 1` if and only if `h_i = h_{d-i}`, `h_0 = 1`, and the differences `g_0 =
1`, `g_i = h_i - h_{i-1}` for `1 ≤ i ≤ d / 2` are the beginning of an M-sequence, that is, of the
numbers of the monomials of degree `i` in a set of monomials that is closed under divisors. In
particular the h-vector is unimodal. -/
theorem page_105_g_theorem {d : ℕ} (hd : 1 ≤ d) (h : ℕ → ℤ) :
    ((∃ P : Set (EuclideanSpace ℝ (Fin d)), IsPolytope P ∧ IsSimplicial P ∧ affineDim P = d ∧
      ∀ i ≤ d, (boundaryComplex P).hNumber d i = h i) ↔
        (∀ i ≤ d, h (d - i) = h i) ∧ h 0 = 1 ∧ ∃ g : ℕ → ℕ,
          (∃ (r : ℕ) (M : Set (Fin r →₀ ℕ)), IsLowerSet M ∧ 0 ∈ M ∧
            ∀ i, {m ∈ M | m.degree = i}.ncard = g i) ∧
          ∀ i, 2 * (i + 1) ≤ d → h (i + 1) - h i = g (i + 1)) ∧
      ∀ P : Set (EuclideanSpace ℝ (Fin d)), IsPolytope P → IsSimplicial P → affineDim P = d →
        ∀ i, 2 * (i + 1) ≤ d →
          (boundaryComplex P).hNumber d i ≤ (boundaryComplex P).hNumber d (i + 1) :=
  ⟨(gTheorem_polytope hd h).trans mcMullenConditions_iff, fun _ h1 h2 h3 =>
    (mcMullenConditions_boundaryComplex h1 h2 hd h3).le_succ⟩

end LecturesOnDiscreteGeometry
