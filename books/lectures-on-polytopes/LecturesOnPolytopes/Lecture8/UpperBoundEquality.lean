module

public import TopComb.FaceNumbers.Cyclic
public import TopComb.Polytopes.UpperBoundEquality

/-!
# Lecture 8: the upper bound theorem with the cases of equality

G. M. Ziegler, *Lectures on Polytopes*, Section 8.4, pp. 254–258: the cases of equality in Theorem
8.23 and Lemma 8.26, the perturbation of Lemma 8.24, Corollary 8.28 and Seidel's bound.

`IsNeighborly P k` says that the convex hull of every set of at most `k` vertices of `P` is a face.
"Neighborly" without a number means `⌊d/2⌋`-neighborly. The cyclic polytope of dimension `d` with
`n = N + 1` vertices is `convexHull ℝ (range (cyclicPts d t))` with `t` strictly monotone;
`cyclicFaceNumber n d k` is its number of faces with `k` vertices.
-/

public section

open Set Convex PreAbstractSimplicialComplex TopComb.Polytope TopComb.PolytopeTverberg
open TopComb.FaceNumbers TopComb.SimplicialPolytopes TopComb.Polytopes Filter

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
  {d k l N : ℕ}

/-- The number of the faces of dimension `k` of the cyclic polytope. -/
theorem page_254_cyclic_faces {t : Fin (N + 1) → ℝ} (ht : StrictMono t) (h2 : 2 ≤ d) (hdN : d ≤ N)
    (hk : k < d) :
    {G | IsKFace (convexHull ℝ (range (cyclicPts d t))) k G}.ncard =
      cyclicFaceNumber (N + 1) d (k + 1) := by
  rw [← faceCount_cyclic ht h2 hdN hk]
  exact (faceCount_boundaryComplex_eq (d := d - 1) (isPolytope_hull _)
    (isSimplicial_hull_cyclicPts ht)
    (by rw [finrank_vectorSpan_hull_cyclicPts ht hdN]; omega) (by omega)).symm

/-- **Theorem 8.23, the case of equality** (p. 254). Let `P` be a polytope of dimension `d ≥ 2` with
`n = N + 1` vertices. If `P` has for one `k` with `⌊d/2⌋ ≤ k ≤ d` as many faces of
dimension `k - 1` as the cyclic polytope, then `P` is neighborly. -/
theorem theorem_8_23_equality (hP : IsPolytope P) (hd : 2 ≤ d) (hdim : affineDim P = d)
    (hn : (P.extremePoints ℝ).ncard = N + 1) {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (hdk : d / 2 ≤ k) (hk : k ≤ d)
    (h : {G | IsKFace P (k - 1) G}.ncard =
      {G | IsKFace (convexHull ℝ (range (cyclicPts d t))) (k - 1) G}.ncard) :
    IsNeighborly P (d / 2) := by
  have hN := affineDim_lt_ncard_extremePoints hP (nonempty_of_affineDim_pos (P := P) (by omega))
  rw [page_254_cyclic_faces ht hd (by omega) (by omega), ← hn] at h
  exact (isNeighborly_of_ncard_isKFace_eq hP hdim (by omega) (by omega) h).1

/-- A supplement to Theorem 8.23: if equality holds for one `k` with `⌊d/2⌋ < k ≤ d`, then `P` is
also simplicial (p. 255: the neighborly polytopes that are not simplicial have fewer faces of these
dimensions). -/
theorem page_255_equality_simplicial (hP : IsPolytope P) (hd : 2 ≤ d) (hdim : affineDim P = d)
    (hn : (P.extremePoints ℝ).ncard = N + 1) {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (hdk : d / 2 < k) (hk : k ≤ d)
    (h : {G | IsKFace P (k - 1) G}.ncard =
      {G | IsKFace (convexHull ℝ (range (cyclicPts d t))) (k - 1) G}.ncard) :
    IsSimplicial P := by
  have hN := affineDim_lt_ncard_extremePoints hP (nonempty_of_affineDim_pos (P := P) (by omega))
  rw [page_254_cyclic_faces ht hd (by omega) (by omega), ← hn] at h
  exact (isNeighborly_of_ncard_isKFace_eq hP hdim (by omega) (by omega) h).2 (by omega)

/-- **Lemma 8.24** (p. 254, Klee and McMullen). The vertices `v` of a polytope `P` of dimension `d`
can be moved to points `g v` at distance less than any `ε > 0` from `v` such that the points `g v`
are the vertices of a simplicial polytope `P'` with the same affine hull and
`f_(k-1)(P) ≤ f_(k-1)(P')` for all `1 ≤ k ≤ d`. For a `P` that is not simplicial the perturbation
can be chosen such that all these inequalities with `k > ⌊d/2⌋` are strict. -/
theorem lemma_8_24 (hP : IsPolytope P) (hne : P.Nonempty) (hdim : affineDim P = d) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (g : E → E) (P' : Set E), (∀ v ∈ P.extremePoints ℝ, dist (g v) v < ε) ∧
      InjOn g (P.extremePoints ℝ) ∧ P'.extremePoints ℝ = g '' P.extremePoints ℝ ∧
      IsPolytope P' ∧ IsSimplicial P' ∧ affineSpan ℝ P' = affineSpan ℝ P ∧
      ∀ k, 1 ≤ k → k ≤ d →
        {G | IsKFace P (k - 1) G}.ncard ≤ {G | IsKFace P' (k - 1) G}.ncard ∧
        (d / 2 < k → {G | IsKFace P (k - 1) G}.ncard = {G | IsKFace P' (k - 1) G}.ncard →
          IsSimplicial P) := by
  obtain ⟨g, P', h1, h2, -, h3, h4, h5, h6, h7⟩ := exists_simplicial_perturbation hP hne hε
  refine ⟨g, P', h1, h2, h3, h4, h5, h6, fun k hk1 hk => ?_⟩
  obtain ⟨h8, h9⟩ := h7 (k - 1) (by omega)
  refine ⟨h8, fun hdk heq => ?_⟩
  by_contra hs
  exact (h9 hs (by omega)).ne heq

omit [FiniteDimensional ℝ E] in
/-- **The simple upper bound** (p. 254): `f_(k-1) ≤ binom n k` for every polytope with `n`
vertices. -/
theorem page_254_bound (hP : IsPolytope P) (hk : 1 ≤ k) :
    {G | IsKFace P (k - 1) G}.ncard ≤ (P.extremePoints ℝ).ncard.choose k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact ncard_isKFace_le_choose hP m

/-- **The simple upper bound, the case of equality** (p. 254): for `1 ≤ k ≤ n` equality holds if and
only if the polytope is `k`-neighborly. -/
theorem page_254_bound_equality (hP : IsPolytope P) (hk : 1 ≤ k)
    (hkn : k ≤ (P.extremePoints ℝ).ncard) :
    {G | IsKFace P (k - 1) G}.ncard = (P.extremePoints ℝ).ncard.choose k ↔ IsNeighborly P k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact ncard_isKFace_eq_choose_iff hP hkn

/-- **Lemma 8.26, the case of equality** (p. 255). Let `P` be a simplicial polytope of dimension
`d ≥ 1` with `n ≥ d + 2` vertices. The equation `h_k = binom (n - d - 1 + k) k` holds for all
`k ≤ l` if and only if `l ≤ ⌊d/2⌋` and `P` is `l`-neighborly. For a simplex see
`lemma_8_26_simplex`. -/
theorem lemma_8_26_equality (hP : IsPolytope P) (hs : IsSimplicial P) (hd : 1 ≤ d)
    (hdim : affineDim P = d) (hn : d + 2 ≤ (P.extremePoints ℝ).ncard) :
    (∀ k ≤ l, (boundaryComplex P).hNumber d k =
        ((P.extremePoints ℝ).ncard - d - 1 + k).choose k) ↔
      l ≤ d / 2 ∧ IsNeighborly P l := by
  rw [← forall_hNumber_eq_choose_iff_isNeighborly hP hs hdim hd hn]
  refine forall_congr' fun k => forall_congr' fun _ => ?_
  rw [show (P.extremePoints ℝ).ncard - d + k - 1 = (P.extremePoints ℝ).ncard - d - 1 + k by omega]

/-- For a simplex, `n = d + 1`, the equation of Lemma 8.26 holds for all `k ≤ d` (p. 255); so the
equivalence of `lemma_8_26_equality` needs at least `d + 2` vertices. -/
theorem lemma_8_26_simplex (hP : IsSimplex P) (hd : 1 ≤ d) (hdim : affineDim P = d) (hk : k ≤ d) :
    (boundaryComplex P).hNumber d k = ((P.extremePoints ℝ).ncard - d - 1 + k).choose k := by
  have hn := affineDim_lt_ncard_extremePoints hP.1 (nonempty_of_affineDim_pos (P := P) (by omega))
  have hs : IsSimplicial P := fun G _ _ => hP.2.mono inter_subset_left
  have h1 := (forall_augFaceCount_eq_choose_iff hP.1 hs (by omega) hdim.ge).2
    fun S hS _ => hP.isFace_convexHull hS
  rw [(forall_hNumber_eq_choose_iff (by omega) le_rfl).2 h1 k hk]
  rw [show (P.extremePoints ℝ).ncard - d + k - 1 = (P.extremePoints ℝ).ncard - d - 1 + k by omega]

/-- **The f-vector of the neighborly simplicial polytopes** (p. 255): it is that of the cyclic
polytope of the same dimension with the same number of vertices. -/
theorem page_255_neighborly_fvector (hP : IsPolytope P) (hs : IsSimplicial P) (hd : 2 ≤ d)
    (hdim : affineDim P = d) (hn : (P.extremePoints ℝ).ncard = N + 1) {t : Fin (N + 1) → ℝ}
    (ht : StrictMono t) (h : IsNeighborly P (d / 2)) (hk : k < d) :
    {G | IsKFace P k G}.ncard =
      {G | IsKFace (convexHull ℝ (range (cyclicPts d t))) k G}.ncard := by
  have hN := affineDim_lt_ncard_extremePoints hP (nonempty_of_affineDim_pos (P := P) (by omega))
  rw [page_254_cyclic_faces ht hd (by omega) hk, ← hn]
  exact ncard_isKFace_eq_cyclicFaceNumber hP hs hdim h hk

/-- **Corollary 8.28** (p. 257). For a neighborly simplicial polytope of dimension `d` with `n`
vertices and `1 ≤ k ≤ d`, the number `f_(k-1)` is the sum over `0 ≤ i ≤ d / 2` of
`(binom (d-i) (k-i) + binom i (k-d+i)) binom (n-d-1+i) i`, with one half of the term for `i = d / 2`
if `d` is even. The binomial coefficients are written as in `formula_8_25`. -/
theorem corollary_8_28 (hP : IsPolytope P) (hs : IsSimplicial P) (hdim : affineDim P = d)
    (h : IsNeighborly P (d / 2)) (hk1 : 1 ≤ k) (hk : k ≤ d) :
    ({G | IsKFace P (k - 1) G}.ncard : ℚ) = halfSum d fun i =>
      ((d - i).choose (d - k) + i.choose (d - k) : ℚ) *
        ((P.extremePoints ℝ).ncard - d - 1 + i).choose i := by
  have hn := affineDim_lt_ncard_extremePoints hP (nonempty_of_affineDim_pos (P := P) (by omega))
  rw [ncard_isKFace_eq_cyclicFaceNumber hP hs hdim h (by omega), Nat.sub_add_cancel hk1,
    cyclicFaceNumber_eq_halfSum _ hk]
  refine halfSum_congr fun i _ => ?_
  rw [show (P.extremePoints ℝ).ncard - d + i - 1 = (P.extremePoints ℝ).ncard - d - 1 + i by omega]

/-- **Corollary 8.28, the maximum** (p. 257): the sum in `corollary_8_28` is for every `k` an upper
bound for `f_(k-1)` for all polytopes of dimension `d` with `n` vertices. -/
theorem corollary_8_28_maximal (hP : IsPolytope P) (hdim : affineDim P = d) (hk1 : 1 ≤ k)
    (hk : k ≤ d) :
    ({G | IsKFace P (k - 1) G}.ncard : ℚ) ≤ halfSum d fun i =>
      ((d - i).choose (d - k) + i.choose (d - k) : ℚ) *
        ((P.extremePoints ℝ).ncard - d - 1 + i).choose i := by
  have hn := affineDim_lt_ncard_extremePoints hP (nonempty_of_affineDim_pos (P := P) (by omega))
  have h1 : (cyclicFaceNumber (P.extremePoints ℝ).ncard d k : ℚ) = halfSum d fun i =>
      ((d - i).choose (d - k) + i.choose (d - k) : ℚ) *
        ((P.extremePoints ℝ).ncard - d - 1 + i).choose i := by
    rw [cyclicFaceNumber_eq_halfSum _ hk]
    refine halfSum_congr fun i _ => ?_
    rw [show (P.extremePoints ℝ).ncard - d + i - 1 = (P.extremePoints ℝ).ncard - d - 1 + i by omega]
  rw [← h1]
  have h2 := ncard_isKFace_le (d := d - 1) (j := k - 1) hP (by rw [← affineDim_def]; omega)
    (by omega)
  rw [show d - 1 + 1 = d by omega, Nat.sub_add_cancel hk1] at h2
  exact_mod_cast h2

/-- **Corollary 8.28 for `k = d`** (p. 257): the number of facets of a cyclic polytope is the sum of
`2 binom (n-d-1+i) i` over `0 ≤ i ≤ d / 2`, with one half of the term for `i = d / 2` if `d` is
even. -/
theorem corollary_8_28_facets {t : Fin (N + 1) → ℝ} (ht : StrictMono t) (hd : 2 ≤ d) (hdN : d ≤ N) :
    ({G | IsKFace (convexHull ℝ (range (cyclicPts d t))) (d - 1) G}.ncard : ℚ) =
      halfSum d fun i => 2 * ((N + 1 - d - 1 + i).choose i : ℚ) := by
  rw [page_254_cyclic_faces ht hd hdN (by omega), Nat.sub_add_cancel (by omega),
    cyclicFaceNumber_self_eq_halfSum]
  refine halfSum_congr fun i _ => ?_
  rw [show N + 1 - d + i - 1 = N + 1 - d - 1 + i by omega]

/-- **Seidel's bound** (p. 258), the first form: a simplicial polytope of dimension `d ≥ 1` has at
most twice as many facets as proper faces with at most `⌊d/2⌋` vertices, the empty face included. -/
theorem page_258_seidel_faces (hP : IsPolytope P) (hs : IsSimplicial P) (hd : 1 ≤ d)
    (hdim : affineDim P = d) :
    {G | IsKFace P (d - 1) G}.ncard ≤
      2 * ∑ i ∈ Finset.range (d / 2 + 1), (boundaryComplex P).augFaceCount i := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  exact ncard_facets_le_sum hP hs hdim

/-- **Seidel's bound** (p. 258): a polytope of dimension `d ≥ 1` with `n` vertices has at most
`2 ∑_{i ≤ d/2} binom n i` facets. It need not be simplicial. -/
theorem page_258_seidel (hP : IsPolytope P) (hd : 1 ≤ d) (hdim : affineDim P = d) :
    {G | IsKFace P (d - 1) G}.ncard ≤
      2 * ∑ i ∈ Finset.range (d / 2 + 1), (P.extremePoints ℝ).ncard.choose i := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  exact ncard_facets_le hP hdim

/-- **The growth of the number of facets** (p. 258): for fixed `d ≥ 1` the number of facets of the
cyclic polytope of dimension `d` with `n` vertices has the order of growth `n ^ ⌊d/2⌋`. -/
theorem page_258_growth (hd : 1 ≤ d) :
    (fun n : ℕ => (cyclicFaceNumber n d d : ℝ)) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (d / 2) :=
  isTheta_cyclicFaceNumber_self hd

end LecturesOnPolytopes
