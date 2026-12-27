module

public import TopComb.Polytope.Image
public import TopComb.Polytopes.OrderedPartitions
public import TopComb.Polytopes.PermutohedronZonotope
public import TopComb.Polytopes.Tamari

/-!
# Lecture 0: the permutahedron and the associahedron

G. M. Ziegler, *Lectures on Polytopes*, Example 0.10, pp. 17–18.

`permutahedron d` is the convex hull of the vectors that arise from `(1, 2, …, d)` by permutations
of the coordinates. The polytope `TopComb.Polytopes.permutohedron d` of the library is its translate
by `-(1, …, 1)`. The coordinates are numbered from `0` on.

An ordered partition of the set of coordinates is given by a total preorder `r`: `r i j` means that
the block of `i` is the block of `j` or comes before it
(`TopComb.Polytopes.OrderedPartition`). `OrderedPartition.ofMap b` is the ordered partition with the
blocks `b ⁻¹ {0}, b ⁻¹ {1}, …`. The nonempty faces of `P` form the set `PaperLib.polytopeFaces P`.

The associahedron `K_(n-2)` of the book is `associahedron m` with `m = n - 1`. A bracketing of `n`
letters is given by its brackets, and a bracket around the letters `a + 1, …, b` is the diagonal
`(a, b)` of a convex polygon with the vertices `0, …, n`; two brackets are disjoint or nested if and
only if the diagonals do not cross. So the complete bracketings are the triangulations of the
`(n + 1)`-gon, and an application of the associative law is a flip.
-/

@[expose] public section

open Set Convex TopComb.Polytope TopComb.Polytopes

namespace LecturesOnPolytopes

/-- The vector `(σ 0 + 1, …, σ (d - 1) + 1)`, a permutation of the coordinates of `(1, …, d)`. -/
def permutahedronVertex {d : ℕ} (σ : Equiv.Perm (Fin d)) : Fin d → ℝ := fun i => (σ i : ℕ) + 1

/-- **The permutahedron** (Example 0.10, p. 17): the convex hull of the vectors that arise from
`(1, …, d)` by permutations of the coordinates. -/
def permutahedron (d : ℕ) : Set (Fin d → ℝ) := convexHull ℝ (range (permutahedronVertex (d := d)))

/-- The translation by `v` as an affine map. -/
noncomputable def translation {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E) : E →ᵃ[ℝ] E :=
  (AffineEquiv.constVAdd ℝ E v).toAffineMap

@[simp] theorem translation_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (v x : E) :
    translation v x = v + x := rfl

theorem translation_injective {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E) :
    Function.Injective (translation v) := fun _ _ h => add_left_cancel h

theorem translation_permPoint {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    translation 1 (permPoint σ) = permutahedronVertex σ := by
  funext i
  simp [permPoint, permutahedronVertex, add_comm]

/-- The permutahedron is the translate by `(1, …, 1)` of the one with the coordinates
`0, …, d - 1`. -/
theorem permutahedron_eq_image (d : ℕ) : permutahedron d = translation 1 '' permutohedron d := by
  rw [permutohedron, AffineMap.image_convexHull, ← range_comp, permutahedron]
  exact congrArg (fun f => convexHull ℝ (range f)) (funext fun σ => (translation_permPoint σ).symm)

theorem isPolytope_permutahedron (d : ℕ) : IsPolytope (permutahedron d) := by
  rw [permutahedron_eq_image]
  exact isPolytope_image_affineMap (isPolytope_permutohedron d) _

/-- **Example 0.10, dimension and vertices** (p. 17). The permutahedron in `ℝ^d` has the dimension
`d - 1`. Its vertices are the vectors that arise from `(1, …, d)` by permutations of the
coordinates, and different permutations give different vertices, `d!` in all. -/
theorem example_0_10 (d : ℕ) :
    affineDim (permutahedron d) = d - 1 ∧
      (permutahedron d).extremePoints ℝ = range permutahedronVertex ∧
      Function.Injective (permutahedronVertex (d := d)) ∧
      ((permutahedron d).extremePoints ℝ).ncard = d.factorial := by
  have hinj : Function.Injective (permutahedronVertex (d := d)) := fun σ τ h => by
    ext i
    simpa [permutahedronVertex] using congrFun h i
  have hext : (permutahedron d).extremePoints ℝ = range permutahedronVertex := by
    refine Subset.antisymm extremePoints_convexHull_subset ?_
    rintro _ ⟨σ, rfl⟩
    have h := isFace_image_of_injective (isPolytope_permutohedron d)
      ((isFace_singleton_iff (isPolytope_permutohedron d)).2
        ((extremePoints_permutohedron d).ge ⟨σ, rfl⟩)) _ (translation_injective 1)
    rw [image_singleton, translation_permPoint, ← permutahedron_eq_image] at h
    exact (isFace_singleton_iff (isPolytope_permutahedron d)).1 h
  refine ⟨?_, hext, hinj, ?_⟩
  · rw [permutahedron_eq_image, affineDim_image_of_injective _ (translation_injective 1),
      affineDim_permutohedron]
  · rw [hext, ← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin]

/-- **Example 0.10, the permutahedron is a zonotope** (p. 17): it is the sum of the point
`(1, …, d)` and of the segments `[0, e_i - e_j]` for `i < j`. Compare Example 7.15. -/
theorem example_0_10_zonotope (d : ℕ) :
    permutahedron d = translation (permutahedronVertex 1) ''
      {x | ∃ c : {p : Fin d × Fin d // p.1 < p.2} → ℝ, (∀ p, 0 ≤ c p ∧ c p ≤ 1) ∧
        ∑ p, c p • ((Pi.single p.1.1 1 - Pi.single p.1.2 1 : Fin d → ℝ)) = x} := by
  rw [permutahedron_eq_image, permutohedron_eq_image_zonotope, image_image]
  have h : {x | ∃ c : {p : Fin d × Fin d // p.1 < p.2} → ℝ, (∀ p, 0 ≤ c p ∧ c p ≤ 1) ∧
        ∑ p, c p • ((Pi.single p.1.1 1 - Pi.single p.1.2 1 : Fin d → ℝ)) = x} =
      zonotope Finset.univ (rootVector d) := by
    ext x
    simp only [zonotope, Finset.mem_univ, true_imp_iff]
    rfl
  rw [h]
  refine image_congr fun x _ => ?_
  rw [← translation_permPoint]
  simp [add_assoc]

/-- The nonempty faces of a translate of a polytope are the translates of its nonempty faces. -/
noncomputable def translatedFacesOrderIso {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P Q : Set E} (hP : IsPolytope P) (v : E)
    (hQ : Q = translation v '' P) :
    {F : Set E // F ∈ PaperLib.polytopeFaces P} ≃o {F : Set E // F ∈ PaperLib.polytopeFaces Q} where
  toFun F := ⟨translation v '' F.1, hQ ▸ isFace_image_of_injective hP F.2.1 _
    (translation_injective v), F.2.2.image _⟩
  invFun G := ⟨P ∩ translation v ⁻¹' G.1, isFace_inter_preimage hP _ (hQ ▸ G.2.1), by
    obtain ⟨y, hy⟩ := G.2.2
    obtain ⟨x, hx, rfl⟩ := hQ ▸ IsExposed.subset G.2.1 hy
    exact ⟨x, hx, hy⟩⟩
  left_inv F := Subtype.ext ((congrArg (P ∩ ·)
    (preimage_image_eq _ (translation_injective v))).trans
    (inter_eq_right.2 (IsExposed.subset F.2.1)))
  right_inv G := Subtype.ext ((image_inter_preimage _ _ _).trans
    (inter_eq_right.2 (hQ ▸ IsExposed.subset G.2.1)))
  map_rel_iff' := image_subset_image_iff (translation_injective v)

/-- **Example 0.10, the faces of the permutahedron** (p. 18). The poset of the nonempty faces of the
permutahedron is the poset of the ordered partitions of the set of the `d` coordinates. The vertices
of the face of an ordered partition belong to the permutations whose values increase from block to
block, and the face of an ordered partition with `k + 1` nonempty blocks has the dimension
`d - (k + 1)`. In particular the facets are given by the ordered partitions into two blocks. -/
theorem example_0_10_faces (d : ℕ) :
    ∃ e : OrderedPartition d ≃o
        {F : Set (Fin d → ℝ) // F ∈ PaperLib.polytopeFaces (permutahedron d)},
      (∀ r σ, permutahedronVertex σ ∈ (e r).1 ↔ ∀ i j, ¬r.1 j i → σ i < σ j) ∧
      ∀ (k : ℕ) (b : Fin d → Fin (k + 1)), Function.Surjective b →
        affineDim (e (OrderedPartition.ofMap fun i => (b i : ℕ))).1 + (k + 1) = d := by
  refine ⟨(orderedPartitionFaceOrderIso d).trans (translatedFacesOrderIso
    (isPolytope_permutohedron d) 1 (permutahedron_eq_image d)), fun r σ => ?_, fun k b hb => ?_⟩
  · refine Iff.trans ?_ (permPoint_mem_orderedPartitionFace_iff r σ)
    rw [← translation_permPoint]
    exact (translation_injective 1).mem_set_image
  · refine Eq.trans ?_ (affineDim_orderedPartitionFace b hb)
    exact congrArg (· + (k + 1)) (affineDim_image_of_injective _ (translation_injective 1) _)

/-- **The associahedron, vertices** (p. 18). The associahedron `K_(n-2)`, with `n = m + 1` letters,
is a polytope whose vertices correspond to the triangulations of a convex `(n + 1)`-gon, that is, to
the complete bracketings of `n` letters. Their number is the Catalan number `C_(n-1)`, which is
`binom (2n - 2) (n - 1) / n`. -/
theorem page_18_associahedron {m : ℕ} (hm : 1 ≤ m) :
    IsPolytope (associahedron m) ∧ affineDim (associahedron m) = m - 1 ∧
      Nonempty (Triangulation m ≃ (associahedron m).extremePoints ℝ) ∧
      ((associahedron m).extremePoints ℝ).ncard = (2 * m).choose m / (m + 1) :=
  ⟨isPolytope_associahedron m, affineDim_associahedron hm, ⟨triangulationEquiv hm⟩, by
    rw [ncard_extremePoints_associahedron hm, catalan_eq_centralBinom_div, Nat.centralBinom]⟩

/-- **The associahedron, edges** (p. 18). Two vertices of the associahedron are joined by an edge if
and only if the triangulations are related by a flip, that is, if the bracketings are related by one
application of the associative law. -/
theorem page_18_associahedron_edges {m : ℕ} (hm : 1 ≤ m) (M N : Triangulation m) :
    (graph (associahedron m)).Adj (triangulationEquiv hm M) (triangulationEquiv hm N) ↔
      IsUpFlip M N ∨ IsUpFlip N M :=
  graph_associahedron_adj_iff hm M N

end LecturesOnPolytopes
