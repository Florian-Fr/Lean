module

public import TopComb.FaceRing.Overview
public import TopComb.FaceRingLocalCohomology.FiniteLength
public import TopComb.FaceRingLocalCohomology.Schenzel
public import TopComb.FaceRingLocalCohomology.Socle

/-!
# Depth and local cohomology of face rings

Let `K` be a simplicial complex on a finite set of vertices, `k` a field, `k[K]` the face ring and
`𝔪` the ideal of the variables of the polynomial ring in the vertices. All names below are in the
namespace `TopComb.FaceRingLocalCohomology`.

**Depth.**
* `le_depth_iff`: `depth k[K] ≥ r` if and only if `H̃_i(link σ; k) = 0` for all faces `σ`, including
  the empty face, and all `i < r - |σ| - 1`.
* `depth_eq_iff_skeleton`: `depth k[K] - 1` is the largest `m` such that the `m`-skeleton of `K` is
  Cohen–Macaulay (D. E. Smith, T. Hibi).
* `depth_congr`: the depth depends only on the space of `K` (J. Munkres).

**Local cohomology.**
* `cechCohomologyEquiv`: Hochster's formula for the Čech complex of the variables, with the
  components `cechCohomologyEquiv_apply`.
* `localCohomologyEquivCechX`: for every module over a polynomial ring over a noetherian ring, the
  Čech complex of the variables computes Mathlib's functor `localCohomology`.
* `faceLocalCohomologyEquiv`: Hochster's formula for `localCohomology`.
* `ringIsCohenMacaulay_iff_faceLocalCohomology`: `k[K]` is Cohen–Macaulay if and only if its local
  cohomology vanishes below the dimension.

**Buchsbaum complexes.**
* `isBuchsbaum_iff_isFiniteLength_localCohomology`: `K` is Buchsbaum if and only if the local
  cohomology has finite length below the top degree; its dimension is then that of the reduced
  homology of `K` (`finrank_faceLocalCohomology_of_isBuchsbaum`).
* `finrank_gradedPiece_of_isBuchsbaum`: Schenzel's formula for the Hilbert function of the quotient
  by a linear system of parameters.
* `schenzelNumber_nonneg`, `exists_isMSequence_schenzelNumber`: the numbers `h'_s(K)` are
  nonnegative and form an M-sequence.
* `choose_mul_sum_le_hNumber`, `choose_mul_sum_le_hNumber_of_chartedSpace`: lower bounds for the
  h-numbers of Buchsbaum complexes and of triangulated manifolds.

**Gorenstein face rings.** In `FaceRingIsGorenstein` the face ring `k[K]` is defined to be
Gorenstein if it is Cohen–Macaulay of type one, that is, if the last Betti number of `k[K]` over the
polynomial ring is one. The equivalence with the definition by the injective dimension is not
proved here.
* `faceRingIsGorenstein_iff`: Stanley's theorem: `k[K]` is Gorenstein if and only if `K` is the join
  of a simplex with a complex that is empty or Gorenstein*.
* `faceRingIsGorenstein_iff_finrank_socle`: a Cohen–Macaulay face ring is Gorenstein if and only if
  the socle of the quotient by a linear system of parameters has dimension one.

## Example

Let `K` be the graph with the four vertices `0, 1, 2, 3` and the edges `{0, 1}` and `{2, 3}`. Its
face ring has Krull dimension two and depth one (`faceDepth_disjointEdges`). The graph is Buchsbaum
over every field (`isBuchsbaum_disjointEdges`), and `H^1_𝔪(k[K])` has dimension one
(`finrank_faceLocalCohomology_disjointEdges`), since the graph has two components.
-/

public section

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopComb.SetChain
  TopComb.FaceRing

namespace TopComb.FaceRingLocalCohomology

variable (k : Type*) [Field k]

theorem disjointEdges_ne_bot : disjointEdges ≠ ⊥ :=
  ne_bot_of_le_ne_bot (a := disjointEdges) (fun h => notMem_bot (h ▸
    mem_disjointEdges.mpr ⟨singleton_nonempty 0, Or.inl (by decide)⟩ :
      ({0} : Finset (Fin 4)) ∈ (⊥ : PreAbstractSimplicialComplex (Fin 4)))) le_rfl

/-- **Example.** The face ring of two disjoint edges has depth one. -/
theorem faceDepth_disjointEdges : faceDepth k disjointEdges = 1 := by
  have hd : ∀ σ ∈ disjointEdges, σ.card ≤ 1 + 1 := fun σ hσ => isPure_disjointEdges.card_le hσ
  have hσ : ∃ σ ∈ disjointEdges, σ.card = 1 + 1 :=
    ⟨{0, 1}, mem_disjointEdges.mpr ⟨by simp, Or.inl subset_rfl⟩, rfl⟩
  have h1 := one_le_faceDepth (k := k) disjointEdges_ne_bot
  have h2 := faceDepth_le_dimension (k := k) hd hσ
  have h3 : faceDepth k disjointEdges ≠ (1 + 1 : ℕ) := fun h =>
    not_ringIsCohenMacaulay_disjointEdges k
      ((ringIsCohenMacaulay_stanleyReisnerRing_iff k disjointEdges).mpr
        ((faceDepth_eq_iff_isCohenMacaulay hd hσ).mp h))
  refine le_antisymm (Order.le_of_lt_add_one ?_) h1
  exact (lt_of_le_of_ne h2 h3).trans_eq (by norm_num)

/-- **Example.** Two disjoint edges form a Buchsbaum complex over every field. -/
theorem isBuchsbaum_disjointEdges : IsBuchsbaum k disjointEdges := by
  refine (isBuchsbaum_iff_of_isPure isPure_disjointEdges disjointEdges_ne_bot).mpr fun σ hσ => ?_
  have hc : 0 < σ.card := card_pos.mpr (mem_disjointEdges.mp hσ).1
  rcases (by omega : 1 + 1 - σ.card = 0 ∨ σ.card = 1 ∧ 1 + 1 - σ.card = 1) with h | ⟨h1, h⟩
  · rw [h]
    exact isAcyclicBelow_zero
  · rw [h]
    obtain ⟨τ, hτ, -⟩ := exists_mem_link_card_eq isPure_disjointEdges disjointEdges_ne_bot
      (.inr hσ) (by omega)
    exact isAcyclicBelow_one_of_mem hτ

/-- Two disjoint edges have two components: the reduced homology in degree zero has dimension
one. -/
theorem finrank_homologyOfCard_disjointEdges :
    Module.finrank k (homologyOfCard k (augFaces disjointEdges) 1) = 1 := by
  have h0 := finrank_homologyOfCard_add (k := k) (isLowerSet_augFaces disjointEdges) 1
  have hmem : ∀ σ, σ ∈ augFaces disjointEdges ↔ σ ⊆ {0, 1} ∨ σ ⊆ {2, 3} := fun σ => by
    rcases σ.eq_empty_or_nonempty with rfl | hne
    · simp [empty_mem_augFaces]
    · exact ⟨fun h => (mem_disjointEdges.mp (h.resolve_left hne.ne_empty)).2,
        fun h => .inr (mem_disjointEdges.mpr ⟨hne, h⟩)⟩
  have f1 : faces (augFaces disjointEdges) 1 = {{0}, {1}, {2}, {3}} := by
    ext σ
    change σ ∈ augFaces disjointEdges ∧ σ.card = 1 ↔ _
    rw [hmem]
    revert σ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  have f2 : faces (augFaces disjointEdges) 2 = {{0, 1}, {2, 3}} := by
    ext σ
    change σ ∈ augFaces disjointEdges ∧ σ.card = 2 ↔ _
    rw [hmem]
    revert σ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  have b1 : ∀ v : Fin 4, bdFace k {v} = Finsupp.single ∅ 1 := fun v => by
    simp [bdFace, sgn, pos, filter_singleton]
  have r1 : Module.finrank k ((Finsupp.supported k k (faces (augFaces disjointEdges) 1)).map
      (bd k)) = 1 := by
    rw [Finsupp.supported_eq_span_single, Submodule.map_span, f1,
      show bd k '' ((fun i => Finsupp.single i 1) '' {{0}, {1}, {2}, {3}}) =
        {Finsupp.single (∅ : Finset (Fin 4)) 1} by
          simp only [Set.image_insert_eq, Set.image_singleton, bd_single_one, b1,
            Set.insert_eq_of_mem, Set.mem_singleton_iff]]
    exact finrank_span_singleton (by simp)
  have b2 : ∀ v w : Fin 4, v < w →
      bdFace k {v, w} = Finsupp.single {w} 1 - Finsupp.single {v} 1 := fun v w h => by
    have hvw : v ∉ ({w} : Finset (Fin 4)) := by simpa using h.ne
    have e1 : ({v, w} : Finset (Fin 4)).erase v = {w} := erase_insert hvw
    have e2 : ({v, w} : Finset (Fin 4)).erase w = {v} := by
      rw [pair_comm]
      exact erase_insert (by simpa using h.ne')
    rw [bdFace, sum_insert hvw, sum_singleton, e1, e2]
    simp [sgn, pos, filter_insert, filter_singleton, h, h.not_gt, sub_eq_add_neg]
  have r2 : Module.finrank k ((Finsupp.supported k k (faces (augFaces disjointEdges) 2)).map
      (bd k)) = 2 := by
    rw [Finsupp.supported_eq_span_single, Submodule.map_span, f2,
      show bd k '' ((fun i => Finsupp.single i 1) '' {{0, 1}, {2, 3}}) =
        Set.range ![Finsupp.single ({1} : Finset (Fin 4)) (1 : k) - Finsupp.single {0} 1,
          Finsupp.single {3} 1 - Finsupp.single {2} 1] by
          simp only [Set.image_insert_eq, Set.image_singleton, bd_single_one,
            b2 0 1 (by decide), b2 2 3 (by decide), Matrix.range_cons, Matrix.range_empty,
            Set.union_empty, Set.singleton_union]]
    refine (finrank_span_eq_card (LinearIndependent.pair_iff.mpr fun s t h => ?_)).trans
      (Fintype.card_fin 2)
    exact ⟨by simpa using DFunLike.congr_fun h {1}, by simpa using DFunLike.congr_fun h {3}⟩
  have c1 : (faces (augFaces disjointEdges) 1).ncard = 4 := by
    rw [f1, show ({{0}, {1}, {2}, {3}} : Set (Finset (Fin 4))) =
      (({{0}, {1}, {2}, {3}} : Finset (Finset (Fin 4))) : Set (Finset (Fin 4))) by simp,
      Set.ncard_coe_finset]
    decide
  rw [r1, r2, c1] at h0
  omega

/-- **Example.** The local cohomology `H^1_𝔪(k[K])` of the face ring of two disjoint edges has
dimension one. -/
theorem finrank_faceLocalCohomology_disjointEdges :
    Module.finrank k (FaceLocalCohomology k disjointEdges 1) = 1 :=
  (finrank_faceLocalCohomology_of_isBuchsbaum (isBuchsbaum_disjointEdges k) isPure_disjointEdges
    disjointEdges_ne_bot one_lt_two).trans (finrank_homologyOfCard_disjointEdges k)

end TopComb.FaceRingLocalCohomology
