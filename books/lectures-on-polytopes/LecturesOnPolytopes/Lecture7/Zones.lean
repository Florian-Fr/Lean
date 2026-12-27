module

public import LecturesOnPolytopes.Lecture7.ZonotopeFaces

/-!
# Lecture 7: the zones of a zonotope

G. M. Ziegler, *Lectures on Polytopes*, Section 7.3, p. 206.

`TopComb.Polytopes.IsInZone v g F` states that the set `F` has the segment `[-v g, v g]` as a
Minkowski summand. A family of vectors is simple, `TopComb.AffineArrangement.IsSimpleFamily`, if it
contains no zero vector and no two parallel vectors.
-/

public section

open Module Set Convex TopComb TopComb.Polytopes TopComb.AffineArrangement
open scoped Pointwise

namespace LecturesOnPolytopes

variable {ι κ E : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : ι → E} {w : κ → E} {z z' : E} {F : Set E} {g : ι}

omit [Fintype ι] in
/-- **Zones** (p. 206). The zone of `v g` is the set of the faces with the Minkowski summand
`[-v g, v g]`. -/
theorem page_206_zone : IsInZone v g F ↔ ∃ G : Set E, F = G + segment ℝ (-v g) (v g) := Iff.rfl

/-- **Zones and hyperplanes** (p. 206). The face at which the linear form `φ` is largest lies in the
zone of `v g` if and only if `φ` lies in the hyperplane `{φ | φ (v g) = 0}`. -/
theorem page_206_zone_hyperplane (v : ι → E) (z : E) (g : ι) (φ : E →ₗ[ℝ] ℝ) :
    IsInZone v g {x ∈ centeredZonotope v z | ∀ y ∈ centeredZonotope v z, φ y ≤ φ x} ↔
      φ (v g) = 0 := by
  rw [centeredZonotope_eq_zonotopeCell, setOf_isMaxOn_zonotopeCell,
    isInZone_zonotopeCell_iff (signsOf_mem_covectors v φ)]
  exact sign_eq_zero_iff

variable [FiniteDimensional ℝ E]

/-- **The zones cover the surface** (p. 206). In a zonotope of dimension at least two every proper
nonempty face lies in a facet that belongs to the zone of a nonzero vector. -/
theorem page_206_cover (hd : 2 ≤ affineDim (centeredZonotope v z))
    (hF : IsFace (centeredZonotope v z) F) (hne : F.Nonempty) (hFZ : F ≠ centeredZonotope v z) :
    ∃ g H, v g ≠ 0 ∧ IsFacet (centeredZonotope v z) H ∧ IsInZone v g H ∧ F ⊆ H := by
  rw [centeredZonotope_eq_zonotopeCell] at *
  exact exists_isInZone_superset hd hF hne hFZ

/-- **Parallel vectors** (p. 206). Two nonzero vectors have the same zone if and only if they are
parallel. -/
theorem page_206_parallel (v : ι → E) (z : E) {g h : ι} (hh : v h ≠ 0) :
    (∀ F, IsFace (centeredZonotope v z) F → F.Nonempty → (IsInZone v g F ↔ IsInZone v h F)) ↔
      Submodule.span ℝ {v g} = Submodule.span ℝ {v h} := by
  rw [centeredZonotope_eq_zonotopeCell, ← forall_isInZone_iff (z := z) hh]
  constructor
  · exact fun H X hX => H _ (isFace_zonotopeCell z hX) (zonotopeCell_nonempty v z X)
  · intro H F hF hne
    obtain ⟨X, hX, rfl⟩ := (isFace_zonotope_iff hne).1 hF
    exact H X hX

/-- **The edges of a zone** (p. 206). In a zonotope of a simple family every edge lies in exactly
one zone, the edges in the zone of `v g` are translates of the segment `[-v g, v g]`, and there are
such edges. -/
theorem page_206_edges (hv : IsSimpleFamily ℝ v) (z : E) :
    (∀ F, IsEdge (centeredZonotope v z) F → ∃! g, IsInZone v g F) ∧
    ∀ g, (∀ F, IsEdge (centeredZonotope v z) F → IsInZone v g F →
      ∃ a, F = {a} + segment ℝ (-v g) (v g)) ∧
      ∃ F, IsEdge (centeredZonotope v z) F ∧ IsInZone v g F := by
  rw [centeredZonotope_eq_zonotopeCell]
  refine ⟨fun F hF => exists_isInZone_of_isEdge hv hF, fun g =>
    ⟨fun F hF hg => eq_segment_of_isEdge_of_isInZone hv hF hg, ?_⟩⟩
  obtain ⟨F, -, hF, hg, -⟩ := exists_isEdge_eq_segment hv z g
  exact ⟨F, hF, hg⟩

omit [FiniteDimensional ℝ E] in
/-- **Every zonotope has a simple vector configuration** (p. 206). -/
theorem page_206_exists_simple (v : ι → E) (z : E) :
    ∃ (m : ℕ) (w : Fin m → E), m ≤ Fintype.card ι ∧ IsSimpleFamily ℝ w ∧
      centeredZonotope v z = centeredZonotope w z := by
  simp only [centeredZonotope_eq_zonotopeCell]
  exact exists_isSimpleFamily_zonotope_eq v z

/-- **A simple vector configuration is determined by the zonotope** (p. 206), up to permutations and
changes of signs. In particular the number of zones depends only on the zonotope. -/
theorem page_206_unique (hv : IsSimpleFamily ℝ v) (hw : IsSimpleFamily ℝ w)
    (h : centeredZonotope v z = centeredZonotope w z') :
    (∃ e : ι ≃ κ, ∀ i, v i = w (e i) ∨ v i = -w (e i)) ∧ Fintype.card ι = Fintype.card κ := by
  rw [centeredZonotope_eq_zonotopeCell, centeredZonotope_eq_zonotopeCell] at h
  obtain ⟨e, he⟩ := exists_equiv_of_zonotope_eq hv hw h
  exact ⟨⟨e, he⟩, Fintype.card_congr e⟩

/-- **Simple zonotopes and simplicial arrangements** (p. 206). The zonotope of a simple family is a
simple polytope if and only if all regions of the arrangement of the hyperplanes
`{φ | φ (v i) = 0}` are simplicial. More precisely, the vertex of a region `σ` is simple if and only
if the region is simplicial. -/
theorem page_206_simple (hv : IsSimpleFamily ℝ v) (z : E) :
    (IsSimple (centeredZonotope v z) ↔ IsSimplicial fun i => Dual.eval ℝ E (v i)) ∧
    ∀ σ ∈ regions (centralForms fun i => Dual.eval ℝ E (v i)),
      IsSimpleVertex (centeredZonotope v z) (z + ∑ i, (σ i : ℝ) • v i) ↔
        IsSimplicialRegion (fun i => Dual.eval ℝ E (v i)) σ := by
  rw [centeredZonotope_eq_zonotopeCell]
  exact ⟨isSimple_zonotope_iff hv z, fun σ hσ => isSimpleVertex_zonotope_iff hv hσ⟩

end LecturesOnPolytopes
