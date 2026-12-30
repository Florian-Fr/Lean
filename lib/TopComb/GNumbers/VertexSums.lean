module

public import TopComb.FaceNumbers.VertexLinks
public import TopComb.GNumbers.LowerBound

/-!
# The g-numbers of the links of the vertices

* `TopComb.GNumbers.sum_gNumber_link`: **the sum over the links of the vertices** of a finite
  complex `K`, `∑ v, g_k (link v) = (k + 1) g_(k+1) + (n + 2 - k) g_k`, where the numbers `g_k` of
  `K` are those of a complex of dimension `n`.
* `TopComb.GNumbers.gNumber_succ_eq_zero`: `g_(k+1) = 0` for homology spheres of dimension `2 k`.
* `TopComb.GNumbers.faceCount_zero_le_mul_gNumber`: **homology spheres of dimension `2 k` without
  missing faces of dimension greater than `k` have at most `(k + 2) g_k` vertices.**
* `TopComb.GNumbers.faceCount_zero_le_four_mul_gNumber`: the case `f_0 ≤ 4 g_2` of dimension four.

## References

* P. McMullen, *The maximum numbers of faces of a convex polytope*, Mathematika 17 (1970), 179–184.
* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
-/

public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex
  TopComb.FaceNumbers TopComb.GTheorem TopComb.Rigidity

namespace TopComb.GNumbers

variable {ι : Type*} [DecidableEq ι]

/-- **The g-numbers of the links of the vertices** (Lemma 2.6 of arXiv:2604.16905, due to
P. McMullen). For a finite simplicial complex `K` with the numbers `g_k` of a complex of dimension
`n` one has `∑ v, g_k (link v) = (k + 1) g_(k+1) + (n + 2 - k) g_k` for all `k ≥ 0`, where the sum
is over the vertices of `K` and `g_k (link v)` is computed in dimension `n - 1`. The complex need
not be pure. -/
theorem sum_gNumber_link {K : PreAbstractSimplicialComplex ι} (hfin : K.faces.Finite) (n k : ℕ) :
    ∑ v ∈ (Rigidity.finite_vertices hfin).toFinset, gNumber (link K {v}) n k =
      (k + 1) * gNumber K (n + 1) (k + 1) + (n + 2 - k) * gNumber K (n + 1) k := by
  cases k with
  | zero =>
    simp only [gNumber]
    rw [sum_hNumber_link hfin n 0]
    push_cast
    ring
  | succ k =>
    simp only [gNumber, sum_sub_distrib]
    rw [sum_hNumber_link hfin n (k + 1), sum_hNumber_link hfin n k]
    push_cast
    ring

variable {F : Type*} [Field F] [Finite ι] {L : PreAbstractSimplicialComplex ι}

/-- For a homology sphere of dimension `2 k` one has `g_(k+1) = 0`, since `h_k = h_(k+1)`. -/
theorem gNumber_succ_eq_zero {k : ℕ} (hL : IsGorensteinStar F L (2 * k)) :
    gNumber L (2 * k + 1) (k + 1) = 0 := by
  have h := hL.hNumber_sub_eq (i := k) (by omega)
  rw [show 2 * k + 1 - k = k + 1 by omega] at h
  rw [gNumber, h, sub_self]

/-- **Corollary 2.7 of arXiv:2604.16905.** Let `k ≥ 1`, and let `L` be a homology sphere of
dimension `2 k` over a field of characteristic two such that all missing faces of `L` have dimension
at most `k`. Then `f_0 ≤ (k + 2) g_k`. -/
theorem faceCount_zero_le_mul_gNumber [CharP F 2] {k : ℕ} (hk : 1 ≤ k)
    (hL : IsSphereInClass F k (2 * k) L) :
    (L.faceCount 0 : ℤ) ≤ (k + 2) * gNumber L (2 * k + 1) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hfin : L.faces.Finite := Set.toFinite _
  have hsum := sum_gNumber_link hfin (2 * (m + 1)) (m + 1)
  rw [gNumber_succ_eq_zero hL.isGorensteinStar] at hsum
  have h1 : ∀ v ∈ (Rigidity.finite_vertices hfin).toFinset,
      1 ≤ gNumber (link L {v}) (2 * (m + 1)) (m + 1) := fun v hv =>
    IsSphereInClass.one_le_gNumber (j := m + 1) (d := 2 * m + 1)
      (IsSphereInClass.link_vertex (d := 2 * m + 1) hL
        (Rigidity.mem_vertices.1 ((Set.Finite.mem_toFinset _).1 hv)))
      (by omega) (by omega)
  have h2 := card_nsmul_le_sum _ _ 1 h1
  rw [hsum, card_toFinset_vertices hfin, nsmul_eq_mul, mul_one] at h2
  refine h2.trans_eq ?_
  push_cast
  ring

/-- **Four-dimensional spheres without missing faces of dimension greater than two** have at most
`4 g_2` vertices. This is the case `k = 2` of Corollary 2.7 of arXiv:2604.16905. -/
theorem faceCount_zero_le_four_mul_gNumber [CharP F 2] (hL : IsSphereInClass F 2 4 L) :
    (L.faceCount 0 : ℤ) ≤ 4 * gNumber L 5 2 := by
  simpa using faceCount_zero_le_mul_gNumber (k := 2) one_le_two hL

end TopComb.GNumbers
