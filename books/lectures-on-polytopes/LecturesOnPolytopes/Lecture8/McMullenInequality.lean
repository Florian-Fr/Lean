module

public import TopComb.FaceNumbers.VertexLinks
public import TopComb.Polytopes.UpperBoundEquality

/-!
# Lecture 8: McMullen's inequality

G. M. Ziegler, *Lectures on Polytopes*, Section 8.4, pp. 256–257: the formulas (8.27a), (8.27b) and
(8.27) with the cases of equality. `link K {v}` is the link of the vertex `v`, and `P` is a
simplicial polytope of dimension `d + 1`, whose vertex links have h-vectors `h_0, …, h_d`.
-/

public section

open Finset Convex PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
open TopComb.Polytope TopComb.PolytopeTverberg TopComb.FaceNumbers TopComb.Polytopes
open TopComb.Rigidity

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
  {d l : ℕ}

/-- **Formula (8.27a)** (p. 256), for every finite simplicial complex `K` and all `d` and `k`:
`∑_v h_k(link v) = (k + 1) h_(k+1)(K) + (d + 1 - k) h_k(K)`, where the h-vector of `K` is taken for
the dimension `d` and those of the links for the dimension `d - 1`. The proof does not use a
shelling. -/
theorem formula_8_27a_complex {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) (d k : ℕ) :
    ∑ v ∈ (finite_vertices hfin).toFinset, (link K {v}).hNumber d k =
      (k + 1) * K.hNumber (d + 1) (k + 1) + (d + 1 - k) * K.hNumber (d + 1) k :=
  sum_hNumber_link hfin d k

/-- **Formula (8.27a)** (p. 256) for the boundary complex of a polytope of dimension `d + 1`. -/
theorem formula_8_27a [DecidableEq E] (hP : IsPolytope P) (hdim : affineDim P = d + 1) (k : ℕ) :
    ∑ v ∈ hP.extremePoints_finite.toFinset, (link (boundaryComplex P) {v}).hNumber d k =
      (k + 1) * (boundaryComplex P).hNumber (d + 1) (k + 1) +
        (d + 1 - k) * (boundaryComplex P).hNumber (d + 1) k :=
  sum_hNumber_link_boundaryComplex hP (by omega) d k

/-- The inequality `h_k(link v) ≤ h_k(∂P)` for each vertex `v` (p. 257), proved with a shelling that
begins with the star of `v`. -/
theorem page_257_link_le [DecidableEq E] (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d + 1) {v : E} (hv : v ∈ P.extremePoints ℝ) (k : ℕ) :
    (link (boundaryComplex P) {v}).hNumber d k ≤ (boundaryComplex P).hNumber (d + 1) k :=
  (hNumber_link_le hP hs hdim hv k).2

/-- **Inequality (8.27b)** (p. 257): `∑_v h_k(link v) ≤ n h_k(∂P)`. -/
theorem inequality_8_27b [DecidableEq E] (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d + 1) (k : ℕ) :
    ∑ v ∈ hP.extremePoints_finite.toFinset, (link (boundaryComplex P) {v}).hNumber d k ≤
      (P.extremePoints ℝ).ncard * (boundaryComplex P).hNumber (d + 1) k :=
  sum_hNumber_link_le hP hs hdim k

/-- **Inequality (8.27)** (p. 256): `(k + 1) h_(k+1) ≤ (n - d + k) h_k` for a simplicial polytope of
dimension `d ≥ 1` with `n` vertices. -/
theorem inequality_8_27 {d : ℕ} (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d) (hd : 1 ≤ d) (k : ℕ) :
    (k + 1) * (boundaryComplex P).hNumber d (k + 1) ≤
      ((P.extremePoints ℝ).ncard - d + k) * (boundaryComplex P).hNumber d k := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  exact_mod_cast succ_mul_hNumber_succ_le hP hs hdim k

/-- The case of equality for the links (p. 257): `h_k(link v) = h_k(∂P)` holds for all vertices `v`
and all `k ≤ l` if and only if `P` is `(l + 1)`-neighborly, `l < dim P`. -/
theorem page_257_link_equality [DecidableEq E] (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d + 1) (hl : l ≤ d) :
    (∀ k ≤ l, ∀ v ∈ P.extremePoints ℝ, (link (boundaryComplex P) {v}).hNumber d k =
        (boundaryComplex P).hNumber (d + 1) k) ↔ IsNeighborly P (l + 1) :=
  forall_hNumber_link_eq_iff hP hs hdim hl

/-- **The case of equality in (8.27b)** (p. 257): equality holds for all `k ≤ l` if and only if `P`
is `(l + 1)`-neighborly, `l < dim P`. -/
theorem equality_8_27b [DecidableEq E] (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d + 1) (hl : l ≤ d) :
    (∀ k ≤ l, ∑ v ∈ hP.extremePoints_finite.toFinset,
        (link (boundaryComplex P) {v}).hNumber d k =
          (P.extremePoints ℝ).ncard * (boundaryComplex P).hNumber (d + 1) k) ↔
      IsNeighborly P (l + 1) :=
  forall_sum_hNumber_link_eq_iff hP hs hdim hl

/-- **The case of equality in (8.27)** (p. 257): for `l < d` equality holds for all `k ≤ l` if and
only if `P` is `(l + 1)`-neighborly. -/
theorem equality_8_27 {d : ℕ} (hP : IsPolytope P) (hs : IsSimplicial P) (hdim : affineDim P = d)
    (hl : l < d) :
    (∀ k ≤ l, (k + 1) * (boundaryComplex P).hNumber d (k + 1) =
        ((P.extremePoints ℝ).ncard - d + k) * (boundaryComplex P).hNumber d k) ↔
      IsNeighborly P (l + 1) :=
  forall_succ_mul_hNumber_succ_eq_iff hP hs hdim hl

end LecturesOnPolytopes
