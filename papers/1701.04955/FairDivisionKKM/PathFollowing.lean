module

public import TopComb.Combinatorics.Pseudomanifold.PathFollowing
public import TopComb.Combinatorics.Pseudomanifold.Basic

/-!
# Path following for facewise affine maps (Section 4)

Lemma 4.5 of M. Asada, F. Frick, V. Pisharody, M. Polevy, D. Stoner, L. H. Tsang, Z. Wellner,
*Fair division and generalizations of Sperner- and KKM-type results*, arXiv:1701.04955, proved by
the library's `TopComb.Pseudomanifold.even_ncard_zeroSet_add_ncard_posBoundarySet`.

A facewise affine map `f : K → ℝ^d` is given by its values `f v : Fin d → ℝ` at the vertices `v`
of `K`; points of `|K|` are written in barycentric coordinates `w : ι → ℝ`, supported on a face
`σ` of `K` (`TopComb.Pseudomanifold.IsPointOf`), where `f` takes the value
`∑ v ∈ σ, w v • f v` (`TopComb.Pseudomanifold.affineValue`). Here `d = n + 1`; the first `d - 1`
components of `f` are the components `Fin.castSucc i` and the last component `f_d` is the
component `Fin.last n`.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.Pseudomanifold

namespace FairDivisionKKM

variable {ι : Type*} [DecidableEq ι]

/-- **Lemma 4.5.** Let `f : K → ℝ^d` be a non-degenerate facewise affine map from a
`d`-pseudomanifold `K` (`d = n + 1`) to `ℝ^d`. Then `r(f) ≡ r₊(f) mod 2`, where `r(f)` is the
number of zeros of `f` and `r₊(f)` is the number of zeros of `(f₁, …, f_{d-1})` in `∂K` with
positive last component `f_d`. -/
theorem lemma_4_5 {n : ℕ} {K : PreAbstractSimplicialComplex ι}
    (hK : IsPseudomanifoldWithBoundary K (n + 1)) {f : ι → Fin (n + 1) → ℝ}
    (hf : IsNondegenerate K f) :
    (zeroSet K f).ncard ≡ (posBoundarySet K f).ncard [MOD 2] := by
  obtain ⟨k, hk⟩ :=
    even_ncard_zeroSet_add_ncard_posBoundarySet hK.2.1.isWeakPseudomanifold hK.1 hf
  unfold Nat.ModEq
  omega

end FairDivisionKKM
