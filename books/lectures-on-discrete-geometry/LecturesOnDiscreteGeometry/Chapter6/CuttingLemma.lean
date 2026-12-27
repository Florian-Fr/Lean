module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Cuttings.CuttingLemma
public import TopComb.Polytopes.BottomVertexComplexes

/-!
# Chapter 6: The cutting lemma in arbitrary dimension

J. Matoušek, *Lectures on Discrete Geometry*, Section 6.5, pp. 157–163.

The simplices of the bottom-vertex triangulation of a polytope of dimension `n` are the families
`v 0, …, v n` with `IsBottomVertexSimplex bottomOrder n P v`; the point `v n` is the lowest vertex
of `P`, the point `v (n - 1)` the lowest vertex of a facet, and so on. The height of a point is its
last coordinate, and ties are broken by the other coordinates.

For the axioms (C0)–(C3) the hyperplanes are zero sets of affine forms `h a`. The arrangement of `S`
is divided inside a bounded polyhedron `{x | ∀ b, 0 ≤ W b x}`, the box, and the height is a linear
form `ℓ` that is not constant on any line that is an intersection of hyperplanes. All hyperplanes,
with the walls of the box, are in general position.
-/

public section

open Module TopComb TopComb.AffineArrangement TopComb.Cuttings TopComb.Polytopes Convex
open scoped Nat

namespace LecturesOnDiscreteGeometry

variable {d n : ℕ}

/-- **The order of the points of `ℝ^d` by height** (p. 160): by the last coordinate, and in the case
of a tie by the last but one, and so on. -/
@[expose]
def bottomOrder (x : EuclideanSpace ℝ (Fin d)) : Lex (Fin d → ℝ) :=
  toLex fun i => x i.rev

private theorem injective_bottomOrder : Function.Injective (bottomOrder (d := d)) := by
  intro x y h
  ext i
  have h1 := congrFun (toLex_inj.1 h) i.rev
  simpa using h1

private theorem hasUniqueBottoms (P : Set (EuclideanSpace ℝ (Fin d))) :
    HasUniqueBottoms bottomOrder P :=
  hasUniqueBottoms_of_injOn injective_bottomOrder.injOn

/-- **Definition of the bottom-vertex triangulation** (p. 160). The triangulation of a point
consists of this point. The triangulation of a polytope `P` of dimension `n + 1` consists of the
cones with the lowest vertex of `P` as apex over the simplices of the facets that do not contain
this vertex.
The only simplex of a segment is the segment. -/
theorem page_160_bottom_vertex_simplices {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytope P) :
    (∀ v : Fin 1 → EuclideanSpace ℝ (Fin d),
      IsBottomVertexSimplex bottomOrder 0 P v ↔ P = {v 0}) ∧
    (∀ v : Fin (n + 2) → EuclideanSpace ℝ (Fin d),
      IsBottomVertexSimplex bottomOrder (n + 1) P v ↔
        v (Fin.last (n + 1)) ∈ P.extremePoints ℝ ∧
        (∀ u ∈ P.extremePoints ℝ, bottomOrder (v (Fin.last (n + 1))) ≤ bottomOrder u) ∧
        ∃ F, IsFacet P F ∧ v (Fin.last (n + 1)) ∉ F ∧
          IsBottomVertexSimplex bottomOrder n F (Fin.init v)) ∧
    (affineDim P = 1 → ∀ v, IsBottomVertexSimplex bottomOrder 1 P v →
      convexHull ℝ (Set.range v) = P) := by
  refine ⟨fun v => Iff.rfl, fun v => and_assoc, fun h1 v hv => Set.Subset.antisymm ?_ ?_⟩
  · refine convexHull_min ?_ hP.convex
    rintro _ ⟨i, rfl⟩
    exact hv.mem_self i
  · intro x hx
    obtain ⟨w, hw, hxw⟩ := exists_isBottomVertexSimplex bottomOrder hP h1 hx
    -- a vertex between two points of `P` is one of them
    have hbtw : ∀ a ∈ P, ∀ b ∈ P.extremePoints ℝ, ∀ c ∈ P, Wbtw ℝ a b c → a = b ∨ c = b :=
      fun a ha b hb c hc h => (mem_extremePoints_iff_forall_segment.1 hb).2 a ha c hc
        (mem_segment_iff_wbtw.2 h)
    have hlast : w (Fin.last 1) = v (Fin.last 1) :=
      hasUniqueBottoms P P (isFace_self P) _ _ hw.isBottomVertex_last hv.isBottomVertex_last
    have hne : ∀ v, IsBottomVertexSimplex bottomOrder 1 P v → v 0 ≠ v (Fin.last 1) :=
      fun v hv h => absurd (hv.affineIndependent.injective h) (by simp)
    have h0 : w 0 = v 0 := by
      by_contra h
      have hc : Collinear ℝ P := by
        rw [collinear_iff_finrank_le_one]
        exact h1.le
      have h2 : Collinear ℝ {w 0, v 0, v (Fin.last 1)} := hc.subset (by
        rintro _ (rfl | rfl | rfl)
        exacts [hw.mem_self _, hv.mem_self _, hv.mem_self _])
      rcases h2.wbtw_or_wbtw_or_wbtw with h3 | h3 | h3
      · exact (hbtw _ (hw.mem_self _) _ (hv.mem _) _ (hv.mem_self _) h3).elim h
          fun h => hne v hv h.symm
      · exact (hbtw _ (hv.mem_self _) _ (hv.mem _) _ (hw.mem_self _) h3).elim (hne v hv)
          fun h => hne w hw (h.trans hlast.symm)
      · exact (hbtw _ (hv.mem_self _) _ (hw.mem _) _ (hv.mem_self _) h3).elim
          (fun h => hne w hw (h.symm.trans hlast.symm)) fun h' => h h'.symm
    have hvw : w = v := by
      funext i
      have h2 : i = 0 ∨ i = Fin.last 1 := by
        rcases i with ⟨i, hi⟩
        simp only [Fin.ext_iff, Fin.val_last, Fin.val_zero]
        omega
      rcases h2 with rfl | rfl
      exacts [h0, hlast]
    exact hvw ▸ hxw

/-- **The bottom-vertex triangulation is a triangulation** (p. 160). Let `P` be a polytope of
dimension `n`. The convex hulls of the simplices cover `P`; the vertices of a simplex are `n + 1`
affinely independent vertices of `P`; and two simplices, and also two faces of simplices, meet in
the convex hull of their common vertices. So the simplices and their faces are a simplicial
complex. -/
theorem page_160_bottom_vertex_triangulation {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsPolytope P) (hn : affineDim P = n) :
    ⋃ v ∈ {v | IsBottomVertexSimplex bottomOrder n P v}, convexHull ℝ (Set.range v) = P ∧
    (∀ v, IsBottomVertexSimplex bottomOrder n P v →
      AffineIndependent ℝ v ∧ ∀ i, v i ∈ P.extremePoints ℝ) ∧
    (∀ v w, IsBottomVertexSimplex bottomOrder n P v → IsBottomVertexSimplex bottomOrder n P w →
      ∀ s ⊆ Set.range v, ∀ t ⊆ Set.range w,
        convexHull ℝ s ∩ convexHull ℝ t = convexHull ℝ (s ∩ t)) ∧
    ∃ K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d)), K.space = P ∧
      K.vertices = P.extremePoints ℝ ∧ ∀ s, s ∈ K.faces ↔
        s.Nonempty ∧ ∃ v, IsBottomVertexSimplex bottomOrder n P v ∧ (s : Set _) ⊆ Set.range v := by
  have hr := hasUniqueBottoms P
  refine ⟨Set.Subset.antisymm (Set.iUnion₂_subset fun v hv => ?_) fun x hx => ?_,
    fun v hv => ⟨hv.affineIndependent, hv.mem⟩,
    fun v w hv hw s hs t ht => hv.convexHull_inter_of_subset hr hP hw hs ht,
    bottomVertexComplex hr hP n, space_bottomVertexComplex hr hP hn,
    vertices_bottomVertexComplex hr hP hn, fun s => Iff.rfl⟩
  · refine convexHull_min ?_ hP.convex
    rintro _ ⟨i, rfl⟩
    exact IsBottomVertexSimplex.mem_self hv i
  · obtain ⟨v, hv, hxv⟩ := exists_isBottomVertexSimplex bottomOrder hP hn hx
    exact Set.mem_iUnion₂.2 ⟨v, hv, hxv⟩

/-- **The box and the cells** (pp. 160–161). For a set `S` of hyperplanes the simplices of the
scheme `𝒯` are those of the bottom-vertex triangulations of the cells of the arrangement of `S` in
the box. They cover the box and have disjoint interiors. The cell of a point `y` consists of the
points on the same closed side of all hyperplanes. -/
theorem page_160_cells {α β : Type*} [Fintype α] [Fintype β]
    {h : α → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ} {W : β → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ}
    {ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ} (hf : IsGeneralPosition (Sum.elim h W))
    (hl : IsGenericHeight (Sum.elim h W) ℓ) (hb : Bornology.IsBounded {x | ∀ b, 0 ≤ W b x})
    (hi : (interior {x | ∀ b, 0 ≤ W b x}).Nonempty) (S : Finset α) :
    (∀ v, v ∈ (bottomVertexScheme h W hf hl).regions S ↔
      ∃ y, (∀ b, 0 < W b y) ∧ (∀ a ∈ S, h a y ≠ 0) ∧ IsBottomVertexSimplex ℓ _
        {x | (∀ a ∈ S, 0 ≤ h a y * h a x) ∧ ∀ b, 0 ≤ W b x} v) ∧
    ⋃ v ∈ (bottomVertexScheme h W hf hl).regions S, convexHull ℝ (Set.range v) =
      {x | ∀ b, 0 ≤ W b x} ∧
    ∀ v ∈ (bottomVertexScheme h W hf hl).regions S,
      ∀ w ∈ (bottomVertexScheme h W hf hl).regions S, v ≠ w →
        Disjoint (interior (convexHull ℝ (Set.range v)))
          (interior (convexHull ℝ (Set.range w))) := by
  refine ⟨fun v => mem_bottomVertexScheme_iff_exists_cell hb, Set.Subset.antisymm
    (Set.iUnion₂_subset fun v hv => convexHull_subset_of_mem_bottomVertexScheme hv)
    (subset_iUnion_bottomVertexScheme hb ?_ S),
    fun v hv w hw => pairwiseDisjoint_bottomVertexScheme hb S hv hw⟩
  rw [(convex_setOf_nonneg W).closure_interior_eq_closure_of_nonempty_interior hi]
  exact subset_closure

/-- **The axioms (C0)–(C3) in `ℝ^d`** (pp. 160–161). Let `I(Δ)` be the set of the hyperplanes that
meet the interior of a simplex `Δ`, and `D(Δ)` the set of those that contain a vertex of `Δ`.

* (C0): `|D(Δ)| ≤ d (d + 3) / 2`, and the number of the simplices with a given set `D` is bounded in
  terms of `d` and the number of walls.
* (C1): if `Δ` belongs to the triangulation for `S`, then `D(Δ) ⊆ S` and `I(Δ) ∩ S = ∅`.
* (C2): if `Δ` belongs to the triangulation for some set, `D(Δ) ⊆ S` and `I(Δ) ∩ S = ∅`, then `Δ`
  belongs to the triangulation for `S`.
* (C3): the triangulation for `S` has at most `4^d (m^d + 1) (|S|^d + 1)` simplices for a box with
  `m` walls. -/
theorem page_161_axioms {α β : Type*} [Fintype α] [Fintype β]
    {h : α → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ} {W : β → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ}
    {ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ} (hf : IsGeneralPosition (Sum.elim h W))
    (hl : IsGenericHeight (Sum.elim h W) ℓ) :
    ∃ D I : AffineBasis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1)) ℝ
        (EuclideanSpace ℝ (Fin d)) → Finset α,
      (∀ v a, a ∈ D v ↔ ∃ i, h a (v i) = 0) ∧
      (∀ v a, a ∈ I v ↔ ({x | h a x = 0} ∩ interior (convexHull ℝ (Set.range v))).Nonempty) ∧
      (∀ S, ∀ v ∈ (bottomVertexScheme h W hf hl).regions S, (D v).card ≤ d * (d + 3) / 2) ∧
      (∀ D₀ : Finset α, ({v | D v = D₀ ∧ ∃ S, v ∈ (bottomVertexScheme h W hf hl).regions S}.ncard
        : ℝ) ≤ 4 ^ d * ((Fintype.card β : ℝ) ^ d + 1) * ((D₀.card : ℝ) ^ d + 1)) ∧
      (∀ S, ∀ v ∈ (bottomVertexScheme h W hf hl).regions S, D v ⊆ S ∧ Disjoint (I v) S) ∧
      (∀ S S', ∀ v ∈ (bottomVertexScheme h W hf hl).regions S', D v ⊆ S → Disjoint (I v) S →
        v ∈ (bottomVertexScheme h W hf hl).regions S) ∧
      ∀ S, (((bottomVertexScheme h W hf hl).regions S).card : ℝ) ≤
        4 ^ d * ((Fintype.card β : ℝ) ^ d + 1) * ((S.card : ℝ) ^ d + 1) := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have h0 : ∀ S, ∀ v ∈ (bottomVertexScheme h W hf hl).regions S,
      ((bottomVertexScheme h W hf hl).defining v).card ≤ d * (d + 3) / 2 := fun S v hv =>
    (definedByAtMost_bottomVertexScheme hf hl S v hv).trans_eq (by rw [hd])
  have h3 : ∀ S, (((bottomVertexScheme h W hf hl).regions S).card : ℝ) ≤
      4 ^ d * ((Fintype.card β : ℝ) ^ d + 1) * ((S.card : ℝ) ^ d + 1) := fun S =>
    (sizeAtMost_bottomVertexScheme hf hl S).trans_eq (by rw [hd])
  refine ⟨(bottomVertexScheme h W hf hl).defining, (bottomVertexScheme h W hf hl).conflict,
    fun v a => mem_defining_bottomVertexScheme, fun v a => mem_conflict_bottomVertexScheme_iff,
    h0, fun D₀ => ?_, fun S v hv => ⟨(bottomVertexScheme h W hf hl).defining_subset hv,
      (bottomVertexScheme h W hf hl).disjoint_conflict hv⟩,
    fun S S' v hv => (bottomVertexScheme h W hf hl).mem_regions hv, h3⟩
  refine le_trans (Nat.cast_le.2 ?_) (h3 D₀)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
  rintro v ⟨rfl, S, hv⟩
  exact (bottomVertexScheme h W hf hl).mem_regions hv subset_rfl
    (((bottomVertexScheme h W hf hl).disjoint_conflict hv).mono_right
      ((bottomVertexScheme h W hf hl).defining_subset hv))

/-- **Theorem 6.5.3, the cutting lemma for arbitrary dimension** (p. 160). For every `d` there is a
constant `C`, such that for every family of `n` hyperplanes in `ℝ^d` and every `r ≥ 1` the space has
a subdivision into at most `C r^d` generalized simplices with nonempty and disjoint interiors, such
that the interior of each of them meets at most `n / r` of the hyperplanes. The hyperplanes need not
be in general position, and they may be repeated. (In the book `d ≥ 1` and `1 < r ≤ n`.) -/
theorem theorem_6_5_3 (d : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (h : Fin n → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ), (∀ i, (h i).linear ≠ 0) →
      ∀ r : ℝ, 1 ≤ r → ∃ 𝒞 : Finset (Set (EuclideanSpace ℝ (Fin d))),
        (𝒞.card : ℝ) ≤ C * r ^ d ∧
        (∀ Δ ∈ 𝒞, ∃ g : Fin (d + 1) → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ,
          Δ = {x | ∀ j, 0 ≤ g j x}) ∧
        (∀ Δ ∈ 𝒞, (interior Δ).Nonempty) ∧ ⋃ Δ ∈ 𝒞, Δ = Set.univ ∧
        (𝒞 : Set (Set (EuclideanSpace ℝ (Fin d)))).PairwiseDisjoint interior ∧
        ∀ Δ ∈ 𝒞, ({i | ({x | h i x = 0} ∩ interior Δ).Nonempty}.ncard : ℝ) ≤ n / r := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  obtain ⟨C, hC, H⟩ := exists_isCutting d
  refine ⟨C, hC, fun n h hh r hr => ?_⟩
  obtain ⟨𝒞, h1, h2, h3⟩ := H hd h Finset.univ (fun i _ => by
    by_contra! h0
    refine hh i (LinearMap.ext fun x => ?_)
    have h4 := linear_sub (h i) x 0
    rwa [sub_zero, h0, h0, sub_zero] at h4) r hr
  refine ⟨𝒞, h2, fun Δ hΔ => ?_, h1.2, Set.eq_univ_of_forall fun x => ?_, h3, fun Δ hΔ => ?_⟩
  · have h4 := h1.1 Δ hΔ
    unfold IsGeneralizedSimplex at h4
    rwa [hd] at h4
  · obtain ⟨Δ, hΔ, hx⟩ := h1.3 x
    exact Set.mem_iUnion₂.2 ⟨Δ, hΔ, hx⟩
  · have h4 := h1.4 Δ hΔ
    rw [← Set.ncard_coe_finset, Finset.card_univ, Fintype.card_fin] at h4
    convert h4 using 4
    ext i
    simp

/-- **The cutting lemma 4.5.3 in Section 6.5** (p. 157). For every family of `n` lines in the plane
and every `r ≥ 1` there is a `1/r`-cutting with at most `C r^2` generalized triangles, which have
nonempty and disjoint interiors. -/
theorem page_157_cutting_lemma : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (h : Fin n → EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ), (∀ i, (h i).linear ≠ 0) →
      ∀ r : ℝ, 1 ≤ r → ∃ 𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2))),
        (𝒞.card : ℝ) ≤ C * r ^ 2 ∧
        (∀ Δ ∈ 𝒞, ∃ g : Fin 3 → EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ, Δ = {x | ∀ j, 0 ≤ g j x}) ∧
        (∀ Δ ∈ 𝒞, (interior Δ).Nonempty) ∧ ⋃ Δ ∈ 𝒞, Δ = Set.univ ∧
        (𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint interior ∧
        ∀ Δ ∈ 𝒞, ({i | ({x | h i x = 0} ∩ interior Δ).Nonempty}.ncard : ℝ) ≤ n / r :=
  theorem_6_5_3 2

/-- **Exercise 6.5.4** (p. 163), used on p. 160: the bottom-vertex triangulation of a simple
polytope of dimension `n` with `f₀` vertices has at most `n! f₀` simplices. -/
theorem exercise_6_5_4 {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytope P) (hs : IsSimple P)
    (hn : affineDim P = n) :
    {v | IsBottomVertexSimplex bottomOrder n P v}.ncard ≤ n ! * (P.extremePoints ℝ).ncard :=
  ncard_isBottomVertexSimplex_le hP (hasUniqueBottoms P) hs hn

end LecturesOnDiscreteGeometry
