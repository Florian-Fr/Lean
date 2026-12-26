module

public import TopComb.FaceNumbers.CohenMacaulay
public import TopComb.FaceRing.CohenMacaulayRing
public import TopComb.FaceRing.Hochster

/-!
# Face numbers and face rings

This module collects the results on the numbers of faces of simplicial complexes and on their face
rings (Stanley–Reisner rings).

**The f-vector and the h-vector.** For a complex `K`, `K.faceCount j` is the number of faces of
dimension `j`, and `K.hNumber d i` is the `i`-th `h`-number, where `d` is the number of vertices of
the facets.

* Shellable complexes: `h_i` counts the facets of a shelling whose restriction set has `i` elements,
  and `h_i ≤ binom (n - d + i - 1) i` for `n` vertices
  (`TopComb.FaceNumbers.hNumber_le_of_isShellable`).
* Boundary complexes of simplicial polytopes are shellable (H. Bruggesser and P. Mani,
  `TopComb.FaceNumbers.isShellable_boundaryComplex`), and their `h`-vector is symmetric
  (`TopComb.FaceNumbers.hNumber_sub_eq_boundaryComplex`).
* The `h`-numbers and the face numbers of the cyclic polytopes: `TopComb.FaceNumbers.hNumber_cyclic`,
  `TopComb.FaceNumbers.faceCount_cyclic`.
* **The upper bound theorem for simplicial polytopes** (P. McMullen, 1970):
  `TopComb.FaceNumbers.faceCount_boundaryComplex_le_cyclic`.
* **The upper bound theorem for simplicial spheres** (R. Stanley, 1975):
  `TopComb.FaceNumbers.faceCount_le_of_homeomorph_sphere`. It uses that triangulations of spheres are
  Cohen–Macaulay over every commutative ring
  (`TopComb.FaceNumbers.isCohenMacaulay_of_homeomorph_sphere`) and Eulerian
  (`TopComb.FaceNumbers.isEulerianSphere_of_homeomorph_sphere`), and that the `h`-numbers of
  Cohen–Macaulay complexes satisfy `0 ≤ h_i ≤ binom (n - d + i - 1) i`
  (`TopComb.FaceNumbers.hNumber_nonneg_of_isCohenMacaulay`,
  `TopComb.FaceNumbers.hNumber_le_of_isCohenMacaulay`).

**The face ring** `K.StanleyReisnerRing R` is the polynomial ring in the vertices modulo the monomials
of the sets that are not faces.

* The monomials supported on the faces are a basis (`TopComb.FaceRing.monomialBasis`). This gives the
  Hilbert function (`TopComb.FaceRing.finrank_facePiece`) and the Hilbert series
  `h(t) / (1 - t)^d` (`TopComb.FaceRing.hilbertSeries_mul_one_sub_pow`).
* The Krull dimension over a field is the largest number of vertices of a face
  (`TopComb.FaceRing.ringKrullDim_stanleyReisnerRing_field`).
* Linear systems of parameters: the criterion by restriction to the faces
  (`TopComb.FaceRing.finite_paramMap_iff`) and their existence over infinite fields
  (`TopComb.FaceRing.exists_finite_paramMap`). Over every commutative ring there are the universal
  parameters, which are not linear (`TopComb.FaceRing.finite_universalParam`).
* The face ring of a shellable complex is free over the polynomial ring of a linear system of
  parameters, with the monomials of the restriction sets as a basis (B. Kind and P. Kleinschmidt,
  `TopComb.FaceRing.restrictionBasis`).

**Cohen–Macaulay complexes.** `TopComb.IsCohenMacaulay k K` is the condition on the reduced homology
of the links of all faces.

* **Reisner's theorem** (G. A. Reisner, 1976): `K` is Cohen–Macaulay over the field `k` if and only if
  `k[K]` is a Cohen–Macaulay ring
  (`TopComb.FaceRing.ringIsCohenMacaulay_stanleyReisnerRing_iff`).
* In this case every linear system of parameters is a regular sequence
  (`TopComb.FaceRing.isWeaklyRegular_paramMap_of_spansFace`), the face ring is a free module over its
  polynomial ring (`TopComb.FaceRing.free_paramModule_of_isCohenMacaulay`), and `h_i` is the dimension
  of the part of degree `i` of the quotient (`TopComb.FaceRing.finrank_gradedPiece_of_spansFace`).
* **Hochster's formula** (M. Hochster, 1977): the Koszul homology of the face ring is the sum of the
  reduced homology of the induced subcomplexes (`TopComb.FaceRing.finrank_koszulHomology`). It is
  `Tor_i(k[K], k)` (`TopComb.MonomialIdeals.finrank_tor_faceRing`).

## Examples

* `TopComb.FaceRing.two_mul_faceCount_three_le`: a triangulation of the 3-sphere with `n` vertices has
  at most `n (n - 3) / 2` tetrahedra.
* `TopComb.FaceRing.not_ringIsCohenMacaulay_disjointEdges`: the face ring of two disjoint edges,
  `k[x_0, x_1, x_2, x_3] / (x_0 x_2, x_0 x_3, x_1 x_2, x_1 x_3)`, is not Cohen–Macaulay.
-/

public section

open Metric PreAbstractSimplicialComplex TopComb.FaceNumbers

namespace TopComb.FaceRing

/-- **Example.** A triangulation of the 3-sphere with `n` vertices has at most `n (n - 3) / 2`
tetrahedra. The boundary complex of the cyclic polytope `C_4(n)` attains this number. -/
theorem two_mul_faceCount_three_le {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    2 * K.faceCount 3 ≤ K.faceCount 0 * (K.faceCount 0 - 3) := by
  classical
  have h := faceCount_le_of_homeomorph_sphere hK e 3
  -- There are at least four vertices.
  obtain ⟨n, hn⟩ : ∃ n, K.faceCount 0 = n + 4 := by
    obtain ⟨s, hs⟩ := exists_mem_of_ne_bot (ne_bot_of_homeomorph_sphere e)
    obtain ⟨τ, hτ, -, hc⟩ := isPure_iff.mp (isPure_of_homeomorph_sphere hK e) s hs
    have : Finite {a : ι // ({a} : Finset ι) ∈ K} :=
      (hK.preimage Finset.singleton_injective.injOn).to_subtype
    have h1 : Nat.card τ ≤ Nat.card {a : ι // ({a} : Finset ι) ∈ K} :=
      Nat.card_le_card_of_injective (fun a => ⟨a.1, (K.isRelLowerSet_faces hτ).2
        (Finset.singleton_subset_iff.mpr a.2) (Finset.singleton_nonempty _)⟩)
        fun a b hab => Subtype.ext (Subtype.mk.inj hab)
    rw [card_vertices_eq_faceCount_zero, Nat.card_eq_finsetCard, hc] at h1
    exact ⟨K.faceCount 0 - 4, by omega⟩
  rw [hn] at h ⊢
  have h2 : cyclicFaceNumber (n + 4) 4 4 = 2 + 2 * n + (n + 1).choose 2 := by
    simp [cyclicFaceNumber, cyclicHNumber, Finset.sum_range_succ]
    ring
  have h3 : (n + 1).choose 2 * 2 = (n + 1) * n := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self (n + 1)).two_dvd
  have h4 : K.faceCount 3 ≤ 2 + 2 * n + (n + 1).choose 2 := h.trans_eq h2
  have h5 : n + 4 - 3 = n + 1 := by omega
  rw [h5]
  nlinarith

/-- Two disjoint edges: the complex with the facets `{0, 1}` and `{2, 3}`. This is the complex
`PreAbstractSimplicialComplex.disjointTwoEdges`. -/
def disjointEdges : PreAbstractSimplicialComplex (Fin 4) := ofFacets ![{0, 1}, {2, 3}]

theorem mem_disjointEdges {σ : Finset (Fin 4)} :
    σ ∈ disjointEdges ↔ σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {2, 3}) := by
  rw [disjointEdges, mem_ofFacets_iff, Fin.exists_fin_two]
  rfl

theorem isPure_disjointEdges : disjointEdges.IsPure 1 := by
  refine isPure_iff.mpr fun σ hσ => ?_
  obtain ⟨-, h⟩ := mem_disjointEdges.mp hσ
  rcases h with h | h
  · exact ⟨{0, 1}, mem_disjointEdges.mpr ⟨by simp, Or.inl subset_rfl⟩, h, rfl⟩
  · exact ⟨{2, 3}, mem_disjointEdges.mpr ⟨by simp, Or.inr subset_rfl⟩, h, rfl⟩

/-- **Example.** The face ring of two disjoint edges is not a Cohen–Macaulay ring, over any field: the
complex is pure of dimension `1`, and it is not connected. -/
theorem not_ringIsCohenMacaulay_disjointEdges (k : Type*) [Field k] :
    ¬ TauCeti.Ring.IsCohenMacaulay (disjointEdges.StanleyReisnerRing k) := by
  rw [ringIsCohenMacaulay_stanleyReisnerRing_iff]
  intro h
  have h1 := h.facet_reachable isPure_disjointEdges (σ := {0, 1}) (τ := {2, 3})
    (mem_disjointEdges.mpr ⟨by simp, Or.inl subset_rfl⟩)
    (mem_disjointEdges.mpr ⟨by simp, Or.inr subset_rfl⟩)
    rfl rfl
  have key : ∀ τ : Finset (Fin 4), τ.card = 2 → (τ ⊆ {0, 1} ∨ τ ⊆ {2, 3}) →
      1 ≤ (({0, 1} : Finset (Fin 4)) ∩ τ).card → τ = {0, 1} := by decide
  have h2 : ∀ τ, Relation.ReflTransGen (FacetAdjacent disjointEdges 1) {0, 1} τ → τ = {0, 1} := by
    intro τ hτ
    induction hτ with
    | refl => rfl
    | tail _ hb ih =>
      subst ih
      obtain ⟨-, hτ, -, hc, hi⟩ := hb
      exact key _ hc (mem_disjointEdges.mp hτ).2 hi
  exact absurd (h2 _ h1) (by decide)

end TopComb.FaceRing
