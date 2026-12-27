module

public import TopComb.Polytopes.IntegralPointSets
public import TopComb.Polytopes.CyclicTypes

/-!
# Faces of convex hulls of integral points in space

* `TopComb.Polytopes.extremePoints_latticeHull`: the points are the vertices of the hull if each of
  them is the only zero of a nonnegative integral affine function.
* `TopComb.Polytopes.isFacet_latticeHull_iff_mem`: the facets of the hull from a list of sets of
  indices, by a decidable condition on the supporting triples.
* `TopComb.Polytopes.exists_orderIso_latticeHull`: **two hulls whose facets have the same lists of
  indices have isomorphic face lattices.**
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

variable {n : ℕ} {c c' : Fin n → ℤ × ℤ × ℤ} {V W : Finset (Fin n)}

theorem latticeHull_singleton (i : Fin n) : latticeHull c {i} = {latticePoint c i} := by
  rw [latticeHull, Finset.coe_singleton, image_singleton, convexHull_singleton]

theorem latticeHull_pair (i j : Fin n) :
    latticeHull c {i, j} = segment ℝ (latticePoint c i) (latticePoint c j) := by
  rw [latticeHull, Finset.coe_pair, image_pair, convexHull_pair]

/-- A point that is the only zero of a nonnegative integral affine function is a vertex. -/
theorem isFace_singleton_latticePoint {i : Fin n} (ρ : ℤ × ℤ × ℤ × ℤ)
    (h0 : ∀ j ∈ V, 0 ≤ latticeValue c ρ j)
    (h1 : ∀ j, j ∈ ({i} : Finset (Fin n)) ↔ j ∈ V ∧ latticeValue c ρ j = 0) :
    IsFace (latticeHull c V) {latticePoint c i} :=
  latticeHull_singleton (c := c) i ▸ isFace_latticeHull ρ h0 h1

/-- **The vertices of the hull are the given points**, if each point is the only zero of an integral
affine function that is nonnegative on the points. -/
theorem extremePoints_latticeHull (ρ : Fin n → ℤ × ℤ × ℤ × ℤ)
    (h0 : ∀ i ∈ V, ∀ j ∈ V, 0 ≤ latticeValue c (ρ i) j)
    (h1 : ∀ i ∈ V, ∀ j, j ∈ ({i} : Finset (Fin n)) ↔ j ∈ V ∧ latticeValue c (ρ i) j = 0) :
    (latticeHull c V).extremePoints ℝ = latticePoint c '' V := by
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨i, hi, rfl⟩
  exact (isFace_singleton_iff (isPolytope_latticeHull V)).1
    (isFace_singleton_latticePoint (ρ i) (h0 i hi) (h1 i hi))

theorem ncard_extremePoints_latticeHull (hc : Function.Injective c) (ρ : Fin n → ℤ × ℤ × ℤ × ℤ)
    (h0 : ∀ i ∈ V, ∀ j ∈ V, 0 ≤ latticeValue c (ρ i) j)
    (h1 : ∀ i ∈ V, ∀ j, j ∈ ({i} : Finset (Fin n)) ↔ j ∈ V ∧ latticeValue c (ρ i) j = 0) :
    ((latticeHull c V).extremePoints ℝ).ncard = V.card := by
  rw [extremePoints_latticeHull ρ h0 h1, ncard_image_of_injective _ (latticePoint_injective c hc),
    ncard_coe_finset]

/-- The hull of the points in `V` has at most `V.card` vertices. -/
theorem ncard_extremePoints_latticeHull_le :
    ((latticeHull c V).extremePoints ℝ).ncard ≤ V.card := by
  classical
  have h1 : (latticeHull c V).extremePoints ℝ ⊆ (V.image (latticePoint c) : Finset _) := by
    rw [Finset.coe_image]
    exact extremePoints_convexHull_subset
  exact (ncard_le_ncard h1).trans ((ncard_coe_finset _).le.trans Finset.card_image_le)

/-- **The list of the facets**: `𝓕` contains the points on the plane of every supporting triple, and
each member of `𝓕` is given by such a triple. -/
def IsFacetList (c : Fin n → ℤ × ℤ × ℤ) (V : Finset (Fin n)) (𝓕 : Finset (Finset (Fin n))) : Prop :=
  (∀ i ∈ V, ∀ j ∈ V, ∀ k ∈ V, IsFacetTriple c V i j k → planeFilter c V i j k ∈ 𝓕) ∧
    𝓕.Nonempty ∧ ∀ W ∈ 𝓕, ∃ i ∈ V, ∃ j ∈ V, ∃ k ∈ V, IsFacetTriple c V i j k ∧
      planeFilter c V i j k = W

instance (𝓕 : Finset (Finset (Fin n))) : Decidable (IsFacetList c V 𝓕) := by
  unfold IsFacetList
  infer_instance

namespace IsFacetList

variable {𝓕 : Finset (Finset (Fin n))}

theorem affineDim_eq (h : IsFacetList c V 𝓕) : affineDim (latticeHull c V) = 3 := by
  obtain ⟨W, hW⟩ := h.2.1
  obtain ⟨i, hi, j, hj, k, hk, h1, -⟩ := h.2.2 W hW
  exact (h1.affineDim_eq hi hj hk).1

/-- **The facets of the hull are the hulls of the members of the list.** -/
theorem isFacet_iff (h : IsFacetList c V 𝓕) {F : Set (EuclideanSpace ℝ (Fin 3))} :
    IsFacet (latticeHull c V) F ↔ ∃ W ∈ 𝓕, F = latticeHull c W := by
  constructor
  · intro hF
    obtain ⟨i, hi, j, hj, k, hk, h1, rfl⟩ := exists_isFacetTriple h.affineDim_eq hF
    exact ⟨_, h.1 i hi j hj k hk h1, rfl⟩
  · rintro ⟨W, hW, rfl⟩
    obtain ⟨i, hi, j, hj, k, hk, h1, h2⟩ := h.2.2 W hW
    exact (h1.isFacet_of_eq hi hj hk h2).1

/-- The indices of the points of `V` in the facet of a member of the list. -/
theorem mem_iff (h : IsFacetList c V 𝓕) (hW : W ∈ 𝓕) {l : Fin n} (hl : l ∈ V) :
    latticePoint c l ∈ latticeHull c W ↔ l ∈ W := by
  refine ⟨fun hmem => ?_, latticePoint_mem⟩
  obtain ⟨i, hi, j, hj, k, hk, h1, rfl⟩ := h.2.2 W hW
  rw [← h1.eq_setOf.1] at hmem
  have h2 : planeMap c i j k (latticePoint c l) = 0 := hmem.2
  rw [planeMap_latticePoint, Int.cast_eq_zero] at h2
  exact mem_planeFilter.2 ⟨hl, h2⟩

end IsFacetList

/-- **Two hulls with the same list of facets have isomorphic face lattices**, if all points are
vertices. The isomorphism respects the indices. -/
theorem exists_orderIso_latticeHull {𝓕 : Finset (Finset (Fin n))}
    (h : IsFacetList c Finset.univ 𝓕) (h' : IsFacetList c' Finset.univ 𝓕)
    (hc : Function.Injective c) (hc' : Function.Injective c')
    (hv : (latticeHull c Finset.univ).extremePoints ℝ = range (latticePoint c))
    (hv' : (latticeHull c' Finset.univ).extremePoints ℝ = range (latticePoint c')) :
    ∃ e : FaceLattice (latticeHull c Finset.univ) ≃o FaceLattice (latticeHull c' Finset.univ),
      ∀ F i, latticePoint c' i ∈ (e F).1 ↔ latticePoint c i ∈ F.1 := by
  classical
  refine exists_orderIso_of_isFacet_iff (isPolytope_latticeHull _) (isPolytope_latticeHull _) hv hv'
    (latticePoint_injective c hc) (latticePoint_injective c' hc') fun S => ?_
  have key : ∀ {b : Fin n → ℤ × ℤ × ℤ}, IsFacetList b Finset.univ 𝓕 → Function.Injective b →
      (latticeHull b Finset.univ).extremePoints ℝ = range (latticePoint b) →
      (IsFacet (latticeHull b Finset.univ) (convexHull ℝ (latticePoint b '' S)) ↔
        S.toFinset ∈ 𝓕) := by
    intro b hb hbi hbv
    have h1 : convexHull ℝ (latticePoint b '' S) = latticeHull b S.toFinset := by
      rw [latticeHull, Set.coe_toFinset]
    rw [h1, hb.isFacet_iff]
    refine ⟨fun ⟨W, hW, hSW⟩ => ?_, fun hS => ⟨_, hS, rfl⟩⟩
    have h2 : S.toFinset = W := by
      ext l
      rw [← hb.mem_iff hW (Finset.mem_univ l), ← hSW]
      refine ⟨latticePoint_mem, fun hl => ?_⟩
      have h3 : latticePoint b l ∈ (latticeHull b Finset.univ).extremePoints ℝ := hbv ▸ ⟨l, rfl⟩
      have h4 := inter_extremePoints_subset_extremePoints_of_subset
        (latticeHull_mono (Finset.subset_univ _)) ⟨hl, h3⟩
      obtain ⟨m, hm, hml⟩ := extremePoints_convexHull_subset h4
      rwa [← latticePoint_injective b hbi hml]
    exact h2 ▸ hW
  rw [key h hc hv, key h' hc' hv']

end TopComb.Polytopes
