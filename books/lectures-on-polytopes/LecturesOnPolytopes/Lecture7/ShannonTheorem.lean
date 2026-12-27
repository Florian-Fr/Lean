module

public import LecturesOnPolytopes.Lecture7.Zones

/-!
# Lecture 7: Shannon's theorem

G. M. Ziegler, *Lectures on Polytopes*, Section 7.3, pp. 207–208.

An essential arrangement of `n` hyperplanes in a vector space `V` of dimension `d` is given by
linear forms `l i`, no two of them parallel and none of them zero, with only the zero vector in the
intersection of their kernels. Its regions are described by sign vectors `σ`. A region is adjacent
to the hyperplane of `l g` if this hyperplane is a wall of the region,
`TopComb.AffineArrangement.IsWall l σ g`.

The bounds for the regions that are not adjacent to a hyperplane, and for the simple vertices off a
zone, are stated under the condition that the other hyperplanes have only the zero vector in common,
or that the vector of the zone lies in the span of the other vectors. Without it every region is
adjacent to the hyperplane, see `page_208_all_adjacent`. A vertex counts as a vertex off a zone if
it lies on no edge of the zone; `theorem_7_20_prism` shows how these conditions enter. -/

public section

open Module Set Convex TopComb TopComb.Polytopes TopComb.AffineArrangement

namespace LecturesOnPolytopes

section Arrangements

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {l : ι → V →ₗ[ℝ] ℝ} {σ : ι → SignType} {g : ι}

omit [Fintype ι] in
/-- **Simplicial regions** (p. 207). A region of an essential arrangement is simplicial if and only
if it is the set of the positive combinations of the vectors of a basis. -/
theorem page_207_simplicial_region (hl : ∀ x, (∀ i, l i x = 0) → x = 0)
    (h0 : ∀ i, l i ≠ 0) (hσ : σ ∈ regions (centralForms l)) :
    IsSimplicialRegion l σ ↔ ∃ b : Basis (Fin (finrank ℝ V)) ℝ V,
      ∀ x, (∀ i, SignType.sign (l i x) = σ i) ↔ ∀ k, 0 < b.repr x k :=
  isSimplicialRegion_iff_exists_basis hl h0 hσ

/-- **Shannon's theorem** (p. 208). Every essential arrangement of `n` hyperplanes in a space of
dimension `d` has at least `2 * n` simplicial regions. At least `2 * d` simplicial regions are
adjacent to each hyperplane. If the other hyperplanes have only the zero vector in common, then at
least `2 * (n - d)` simplicial regions are not adjacent to the hyperplane. -/
theorem page_208_shannon (hs : IsSimpleFamily ℝ l) (hl : ∀ x, (∀ i, l i x = 0) → x = 0) :
    2 * Fintype.card ι ≤ {σ | IsSimplicialRegion l σ}.ncard ∧
    (∀ g, 2 * finrank ℝ V ≤ {σ | IsSimplicialRegion l σ ∧ IsWall l σ g}.ncard) ∧
    ∀ g, (∀ x, (∀ i, i ≠ g → l i x = 0) → x = 0) → 2 * (Fintype.card ι - finrank ℝ V) ≤
      {σ | IsSimplicialRegion l σ ∧ ¬IsWall l σ g}.ncard :=
  ⟨two_mul_card_le_ncard_isSimplicialRegion hs hl,
    two_mul_finrank_le_ncard_isWall hl fun i => (hs i).1,
    fun _ hg => two_mul_sub_le_ncard_not_isWall hs hg⟩

omit [Fintype ι] [FiniteDimensional ℝ V] in
/-- **Opposite regions** (p. 208). The opposite of a simplicial region is a simplicial region. -/
theorem page_208_opposite (h : IsSimplicialRegion l σ) : IsSimplicialRegion l (-σ) := h.neg

omit [Fintype ι] [FiniteDimensional ℝ V] in
/-- If the other hyperplanes contain a common point outside the hyperplane of `l g`, then all
regions are adjacent to this hyperplane. This explains the condition in the last part of
`page_208_shannon`. -/
theorem page_208_all_adjacent {x : V} (hx : ∀ i, i ≠ g → l i x = 0) (hg : l g x ≠ 0)
    (hσ : σ ∈ regions (centralForms l)) : IsWall l σ g := by
  obtain ⟨y, -, rfl⟩ := hσ
  refine ⟨y - (l g y / l g x) • x, ?_, fun i hi => ?_⟩
  · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hg, sub_self]
  · have hne : i ≠ g := by
      rintro rfl
      exact hi (Submodule.mem_span_singleton_self _)
    rw [map_sub, map_smul, hx i hne, smul_zero, sub_zero]
    rfl

end Arrangements

section Zonotopes

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {v : ι → E}

/-- **Theorem 7.20** (p. 208), Shannon's theorem for zonotopes. A zonotope of dimension `d` with `n`
zones has at least `2 * n` simple vertices. For each zone, at least `2 * d` simple vertices lie on
an edge of the zone. If the vector of the zone lies in the span of the other vectors, then at least
`2 * (n - d)` simple vertices lie on no edge of the zone. -/
theorem theorem_7_20 (hv : IsSimpleFamily ℝ v) (z : E) :
    2 * Fintype.card ι ≤ {x | IsSimpleVertex (centeredZonotope v z) x}.ncard ∧
    (∀ g, 2 * affineDim (centeredZonotope v z) ≤ {x | IsSimpleVertex (centeredZonotope v z) x ∧
      ∃ F, IsEdge (centeredZonotope v z) F ∧ IsInZone v g F ∧ x ∈ F}.ncard) ∧
    ∀ g, v g ∈ Submodule.span ℝ (v '' {i | i ≠ g}) →
      2 * (Fintype.card ι - affineDim (centeredZonotope v z)) ≤
        {x | IsSimpleVertex (centeredZonotope v z) x ∧
          ¬∃ F, IsEdge (centeredZonotope v z) F ∧ IsInZone v g F ∧ x ∈ F}.ncard := by
  rw [centeredZonotope_eq_zonotopeCell]
  exact ⟨two_mul_card_le_ncard_isSimpleVertex hv z, two_mul_affineDim_le_ncard_isSimpleVertex hv z,
    fun _ hg => two_mul_sub_le_ncard_isSimpleVertex hv z hg⟩

/-- The vectors `(1, 0, 0)`, `(0, 1, 0)`, `(1, 1, 0)` and `(0, 0, 1)`. Their zonotope is a prism
over a centrally symmetric hexagon. -/
def prismVectors : Fin 4 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 1]]

/-- **The conditions in Theorem 7.20** (p. 208). The prism over a hexagon has dimension three and
four zones. For each edge direction of the hexagon, every vertex of the prism lies on a proper face
that belongs to the zone, namely on the bottom or on the top. For the direction of the axis, every
vertex lies on an edge of the zone. So for the last part of `theorem_7_20`, with the bound
`2 * (4 - 3) = 2`, it matters that only the edges of the zone are considered, and that the vector of
the zone lies in the span of the other vectors. -/
theorem theorem_7_20_prism :
    IsSimpleFamily ℝ prismVectors ∧ affineDim (centeredZonotope prismVectors 0) = 3 ∧
    (∀ g, g ≠ 3 → prismVectors g ∈ Submodule.span ℝ (prismVectors '' {i | i ≠ g}) ∧
      ∀ x ∈ (centeredZonotope prismVectors 0).extremePoints ℝ,
        ∃ F, IsFace (centeredZonotope prismVectors 0) F ∧ F ≠ centeredZonotope prismVectors 0 ∧
          IsInZone prismVectors g F ∧ x ∈ F) ∧
    ∀ x ∈ (centeredZonotope prismVectors 0).extremePoints ℝ,
      ∃ F, IsEdge (centeredZonotope prismVectors 0) F ∧ IsInZone prismVectors 3 F ∧ x ∈ F := by
  have hsimple : IsSimpleFamily ℝ prismVectors := by
    intro i
    refine ⟨fun h => ?_, fun j hj h => ?_⟩
    · have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      fin_cases i <;> simp [prismVectors] at h0 h1 h2
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
      have h0 := congrFun ha 0
      have h1 := congrFun ha 1
      have h2 := congrFun ha 2
      fin_cases i <;> fin_cases j <;> simp [prismVectors] at hj h0 h1 h2 <;> linarith
  have h3 : prismVectors 3 ∉ Submodule.span ℝ (prismVectors '' {i | i ≠ 3}) := by
    intro h
    have h1 : Submodule.span ℝ (prismVectors '' {i | i ≠ 3}) ≤
        LinearMap.ker (LinearMap.proj 2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, hi, rfl⟩
      change prismVectors i 2 = 0
      fin_cases i <;> first | rfl | exact absurd rfl hi
    have h2 : prismVectors 3 2 = 0 := h1 h
    simp [prismVectors] at h2
  have hspan : Submodule.span ℝ (range prismVectors) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have h1 : x = x 0 • prismVectors 0 + x 1 • prismVectors 1 + x 2 • prismVectors 3 := by
      funext k
      fin_cases k <;> simp [prismVectors]
    rw [h1]
    have hmem : ∀ i, prismVectors i ∈ Submodule.span ℝ (range prismVectors) := fun i =>
      Submodule.subset_span (mem_range_self i)
    exact add_mem (add_mem (Submodule.smul_mem _ _ (hmem 0)) (Submodule.smul_mem _ _ (hmem 1)))
      (Submodule.smul_mem _ _ (hmem 3))
  rw [centeredZonotope_eq_zonotopeCell]
  refine ⟨hsimple, ?_, fun g hg => ⟨?_, fun x hx => ?_⟩, fun x hx =>
    exists_isEdge_isInZone_of_notMem_span hsimple h3 hx⟩
  · rw [affineDim_zonotope, OrientedMatroid.rank_ofVectors, hspan, finrank_top, finrank_fin_fun]
  · have hmem : ∀ i, i ≠ g → prismVectors i ∈ Submodule.span ℝ (prismVectors '' {i | i ≠ g}) :=
      fun i hi => Submodule.subset_span ⟨i, hi, rfl⟩
    have h2 : prismVectors 2 = prismVectors 0 + prismVectors 1 := by
      funext k
      fin_cases k <;> simp [prismVectors]
    fin_cases g
    · change prismVectors 0 ∈ _
      rw [show prismVectors 0 = prismVectors 2 - prismVectors 1 by rw [h2, add_sub_cancel_right]]
      exact sub_mem (hmem 2 (by decide)) (hmem 1 (by decide))
    · change prismVectors 1 ∈ _
      rw [show prismVectors 1 = prismVectors 2 - prismVectors 0 by rw [h2, add_sub_cancel_left]]
      exact sub_mem (hmem 2 (by decide)) (hmem 0 (by decide))
    · change prismVectors 2 ∈ _
      rw [h2]
      exact add_mem (hmem 0 (by decide)) (hmem 1 (by decide))
    · exact absurd rfl hg
  · obtain ⟨F, h1, h4, h5, h6⟩ := exists_isFace_isInZone_of_notMem_span h3 hx
    exact ⟨F, h1, h4, h6 g hg, h5⟩

end Zonotopes

end LecturesOnPolytopes
