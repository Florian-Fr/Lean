module

public import TopComb.Polytopes.Crosspolytopes
public import TopComb.Polytopes.FreeSumPolarity
public import TopComb.Polytopes.PolygonDiameters
public import TopComb.Polytopes.ProductOfTriangles

/-!
# Lecture 0: pyramids, bipyramids, prisms and products

G. M. Ziegler, *Lectures on Polytopes*, Example 0.5, pp. 9–10. The dimensions and faces of pyramids
and the dimensions of products are in `LecturesOnPolytopes.Lecture0.Products`.

`Convex.pyramid P x₀` is the convex hull of `P` and `x₀`, and `bipyramid P x y` is the convex hull
of `P`, `x` and `y`. Combinatorial equivalence of polytopes in different spaces is an isomorphism of
their face lattices, and `IsCombinatoriallyPolar P Q` means that the face lattice of `P` is
isomorphic to the opposite of that of `Q`.
-/

public section

open Set Convex TopComb.Polytope TopComb.Polytopes

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {P : Set E} {Q : Set F}

/-! ### Pyramids -/

/-- **The type of a pyramid does not depend on the apex** (Example 0.5, p. 9): pyramids over
affinely isomorphic polytopes are affinely isomorphic, and pyramids over combinatorially equivalent
polytopes are combinatorially equivalent. For `P = Q` this is the independence of the apex. -/
theorem example_0_5_pyramid_type (hP : IsPolytope P) {x₀ : E} {y₀ : F}
    (hx₀ : x₀ ∉ affineSpan ℝ P) (hy₀ : y₀ ∉ affineSpan ℝ Q) :
    (AffinelyIsomorphic P Q → AffinelyIsomorphic (pyramid P x₀) (pyramid Q y₀)) ∧
      (Nonempty (FaceLattice P ≃o FaceLattice Q) →
        Nonempty (FaceLattice (pyramid P x₀) ≃o FaceLattice (pyramid Q y₀))) :=
  ⟨affinelyIsomorphic_pyramid hP.convex hx₀ hy₀,
    fun ⟨e⟩ => nonempty_orderIso_pyramid hx₀ hy₀ e⟩

/-- **A pyramid is a simplex if and only if its base is a simplex** (Example 0.5, p. 9). -/
theorem example_0_5_pyramid_simplex (hP : IsPolytope P) {x₀ : E} (hx₀ : x₀ ∉ affineSpan ℝ P) :
    IsSimplex (pyramid P x₀) ↔ IsSimplex P :=
  isSimplex_pyramid_iff hP hx₀

/-! ### Bipyramids -/

/-- **Bipyramids** (Example 0.5, p. 9). Let `x` and `y` be points outside the affine hull of `P`
such that a relative interior point of the segment from `x` to `y` is a relative interior point of
`P`. The convex hull of `P`, `x` and `y` is a polytope of dimension `dim P + 1`. -/
theorem example_0_5_bipyramid (hP : IsPolytope P) {x y : E} (hx : x ∉ affineSpan ℝ P)
    (hy : y ∉ affineSpan ℝ P) (h : ∃ z ∈ openSegment ℝ x y, z ∈ intrinsicInterior ℝ P) :
    IsPolytope (convexHull ℝ (P ∪ {x, y})) ∧
      affineDim (convexHull ℝ (P ∪ {x, y})) = affineDim P + 1 :=
  ⟨isPolytope_bipyramid hP x y, IsBipyramidPair.affineDim_bipyramid ⟨hx, hy, h⟩⟩

/-- The faces of a bipyramid other than itself are the faces `G ≠ P` of the base and the pyramids
over them with one of the two apexes (Example 0.5, p. 9). -/
theorem example_0_5_bipyramid_faces (hP : IsPolytope P) {x y : E} (h : IsBipyramidPair P x y)
    {K : Set E} :
    IsFace (bipyramid P x y) K ∧ K ≠ bipyramid P x y ↔
      ∃ G, (IsFace P G ∧ G ≠ P) ∧ (K = G ∨ K = pyramid G x ∨ K = pyramid G y) :=
  h.isFace_iff hP

/-- The combinatorial type of a bipyramid depends only on that of the base (Example 0.5, p. 9). -/
theorem example_0_5_bipyramid_type (hP : IsPolytope P) (hQ : IsPolytope Q) {x y : E} {x' y' : F}
    (h : IsBipyramidPair P x y) (h' : IsBipyramidPair Q x' y')
    (e : Nonempty (FaceLattice P ≃o FaceLattice Q)) :
    Nonempty (FaceLattice (bipyramid P x y) ≃o FaceLattice (bipyramid Q x' y')) :=
  e.elim fun e => h.nonempty_orderIso hP h' hQ e

/-- **The crosspolytopes are iterated bipyramids** (Example 0.5, p. 9): the crosspolytope of
dimension `d + 1` is the bipyramid over the crosspolytope of dimension `d` in the hyperplane
`x_{d + 1} = 0`, with the apexes `±e_{d + 1}`. -/
theorem example_0_5_bipyramid_crosspolytope (d : ℕ) :
    let P : Set (Fin (d + 1) → ℝ) := (fun x : Fin d → ℝ => Fin.snoc x 0) '' crosspolytope d
    IsBipyramidPair P (Pi.single (Fin.last d) 1) (-Pi.single (Fin.last d) 1) ∧
      crosspolytope (d + 1) =
        bipyramid P (Pi.single (Fin.last d) 1) (-Pi.single (Fin.last d) 1) := by
  have h : (fun x : Fin d → ℝ => (Fin.snoc x 0 : Fin (d + 1) → ℝ)) '' crosspolytope d =
      snocLinearMap d '' (crosspolytope d ×ˢ {0}) := by
    rw [prod_singleton, image_image]
    rfl
  dsimp only
  rw [h]
  exact ⟨isBipyramidPair_crosspolytope d, crosspolytope_succ d⟩

/-! ### Products -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- **The faces of a product** (Example 0.5, p. 10): the nonempty faces of `P × Q` are the products
of nonempty faces of `P` and nonempty faces of `Q`. -/
theorem example_0_5_product_faces {K : Set (E × F)} (hK : K.Nonempty) :
    IsFace (P ×ˢ Q) K ↔
      ∃ G H, (IsFace P G ∧ G.Nonempty) ∧ (IsFace Q H ∧ H.Nonempty) ∧ K = G ×ˢ H :=
  isFace_prod_iff hK

/-- **The face numbers of a product** (Example 0.5, p. 10): `f_k (P × Q)` is the sum of the products
`f_i (P) f_j (Q)` with `i + j = k`. -/
theorem example_0_5_product_faceCount (hP : IsPolytope P) (hQ : IsPolytope Q) (k : ℕ) :
    faceCount (P ×ˢ Q) k = ∑ ij ∈ Finset.antidiagonal k, faceCount P ij.1 * faceCount Q ij.2 :=
  faceCount_prod hP hQ k

/-! ### Prisms -/

/-- **The prism is polar to the bipyramid** (Example 0.5, p. 10). Let `P` be a polytope with `0` in
its interior, and let `P°` be its polar with respect to a perfect pairing. The bipyramid over
`P° × {0}` with the apexes `(0, ±1)` has the prism `P × [-1, 1]` as its polar. -/
theorem example_0_5_prism (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) [B.IsPerfPair] (hP : IsPolytope P)
    (h0 : 0 ∈ interior P) :
    IsBipyramidPair (B.oneSidedPolar P ×ˢ {0} : Set (F × ℝ)) (0, 1) (0, -1) ∧
      P ×ˢ Icc (-1 : ℝ) 1 = {x | ∀ y ∈ bipyramid (B.oneSidedPolar P ×ˢ {0}) (0, 1) (0, -1),
        B x.1 y.1 + x.2 * y.2 ≤ 1} :=
  ⟨isBipyramidPair_prod (interior_subset_intrinsicInterior
    (zero_mem_interior_polar B hP.isBounded)), by
    conv_lhs => rw [prod_Icc_eq_polar_bipyramid B hP (interior_subset h0),
      LinearMap.oneSidedPolar_def]
    rfl⟩

omit [FiniteDimensional ℝ F] in
/-- **Prisms and bipyramids, combinatorially** (Example 0.5, p. 10): if `Q` is combinatorially polar
to `P`, then every prism over `Q` is combinatorially polar to every bipyramid over `P`. -/
theorem example_0_5_prism_combinatorial (hP : IsPolytope P) {x y : E} (h : IsBipyramidPair P x y)
    (hPQ : IsCombinatoriallyPolar P Q) {a b : ℝ} (hab : a ≠ b) :
    IsCombinatoriallyPolar (bipyramid P x y) (Q ×ˢ segment ℝ a b) :=
  h.isCombinatoriallyPolar hP hPQ hab

/-- **The cubes are iterated prisms** (Example 0.5, p. 10): `C_d × [-1, 1] = C_{d + 1}`, where the
pair `(x, t)` is identified with the vector `(x_1, …, x_d, t)`. -/
theorem example_0_5_prism_cube (d : ℕ) :
    cube (d + 1) = (fun x : (Fin d → ℝ) × ℝ => (Fin.snoc x.1 x.2 : Fin (d + 1) → ℝ)) ''
      (cube d ×ˢ Icc (-1) 1) :=
  cube_succ d

/-! ### The product of two triangles -/

/-- **The product of two triangles** (Example 0.5, p. 10) has dimension four, nine vertices and six
facets. Every facet is the product of an edge of one triangle with the other triangle, and any two
facets meet in a face of dimension two. -/
theorem example_0_5_triangles (hP : IsSimplex P) (hd : affineDim P = 2) (hQ : IsSimplex Q)
    (hd' : affineDim Q = 2) :
    affineDim (P ×ˢ Q) = 4 ∧ ((P ×ˢ Q).extremePoints ℝ).ncard = 9 ∧
      {K | IsFacet (P ×ˢ Q) K}.ncard = 6 ∧
      (∀ K, IsFacet (P ×ˢ Q) K → (∃ x y, x ≠ y ∧ IsFace P (segment ℝ x y) ∧
        K = segment ℝ x y ×ˢ Q) ∨ ∃ x y, x ≠ y ∧ IsFace Q (segment ℝ x y) ∧
          K = P ×ˢ segment ℝ x y) ∧
      ∀ K K', IsFacet (P ×ˢ Q) K → IsFacet (P ×ˢ Q) K' → K ≠ K' →
        IsFace (P ×ˢ Q) (K ∩ K') ∧ affineDim (K ∩ K') = 2 := by
  obtain ⟨h1, h2, h3⟩ := affineDim_triangle_prod hP hd hQ hd'
  refine ⟨h1, h2, h3, fun K hK => ?_, fun K K' hK hK' hne => ⟨hK.1.inter hK'.1,
    (affineDim_inter_facets_triangle_prod hP hd hQ hd' hK hK' hne).2⟩⟩
  obtain ⟨z, hz⟩ := hK.2.1
  have hz := hK.1.subset hz
  rcases (isFacet_prod_iff hP.isPolytope hQ.isPolytope ⟨_, hz.1⟩ ⟨_, hz.2⟩).1 hK with
    ⟨H, hH, rfl⟩ | ⟨H, hH, rfl⟩
  · obtain ⟨x, y, hxy, rfl⟩ := exists_eq_segment_of_affineDim_eq_one
      (hP.isPolytope.of_isFace hH.1) (by have := hH.2.2.2; omega)
    exact Or.inl ⟨x, y, hxy, hH.1, rfl⟩
  · obtain ⟨x, y, hxy, rfl⟩ := exists_eq_segment_of_affineDim_eq_one
      (hQ.isPolytope.of_isFace hH.1) (by have := hH.2.2.2; omega)
    exact Or.inr ⟨x, y, hxy, hH.1, rfl⟩

/-- **The polar of the product of two triangles** (Example 0.5, p. 10) is a polytope of dimension
four with six vertices such that any two vertices are joined by an edge, and it is not a simplex. -/
theorem example_0_5_triangles_polar (hP : IsSimplex P) (hd : affineDim P = 2) (hQ : IsSimplex Q)
    (hd' : affineDim Q = 2) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {R : Set V} (hR : IsPolytope R)
    (hPR : IsCombinatoriallyPolar (P ×ˢ Q) R) :
    affineDim R = 4 ∧ (R.extremePoints ℝ).ncard = 6 ∧
      (∀ u ∈ R.extremePoints ℝ, ∀ v ∈ R.extremePoints ℝ, u ≠ v → IsFace R (segment ℝ u v)) ∧
        ¬IsSimplex R := by
  obtain ⟨h1, h2⟩ := ncard_extremePoints_polar_triangle_prod hP hd hQ hd' hR hPR
  exact ⟨h1, h2, fun u hu v hv => isFace_segment_polar_triangle_prod hP hd hQ hd' hR hPR hu hv,
    not_isSimplex_polar_triangle_prod hP hd hQ hd' hR hPR⟩

/-! ### Products of polygons -/

/-- **Products of polygons** (Example 0.5, p. 10): the product of `k` polygons with `m` vertices has
dimension `2 k`, `m ^ k` vertices and `k m` facets. -/
theorem example_0_5_polygons {k m : ℕ} {P : Fin k → Set E} (hP : ∀ i, IsPolytope (P i))
    (hd : ∀ i, affineDim (P i) = 2) (hm : ∀ i, ((P i).extremePoints ℝ).ncard = m) :
    IsPolytope (univ.pi P) ∧ affineDim (univ.pi P) = 2 * k ∧
      ((univ.pi P).extremePoints ℝ).ncard = m ^ k ∧
        {H | IsFacet (univ.pi P) H}.ncard = k * m := by
  have hne : ∀ i, (P i).Nonempty := fun i => by
    rw [nonempty_iff_ne_empty]
    intro h
    have h1 := hd i
    rw [h, affineDim_empty] at h1
    omega
  refine ⟨isPolytope_pi hP, ?_, ?_, ?_⟩
  · simp [affineDim_pi hne, hd, mul_comm]
  · rw [ncard_extremePoints_pi, Finset.prod_congr rfl fun i _ => hm i, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  · rw [ncard_facets_pi hP hne, Finset.sum_congr rfl fun i _ =>
      (ncard_facets_eq_ncard_extremePoints (hP i) (hd i)).trans (hm i), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Products in odd dimensions** (Example 0.5, p. 10): the prism over the product of `k` polygons
with `m` vertices has dimension `2 k + 1`, `2 m ^ k` vertices and `k m + 2` facets. -/
theorem example_0_5_polygons_prism {k m : ℕ} {P : Fin k → Set E} (hP : ∀ i, IsPolytope (P i))
    (hd : ∀ i, affineDim (P i) = 2) (hm : ∀ i, ((P i).extremePoints ℝ).ncard = m) {a b : ℝ}
    (hab : a ≠ b) :
    IsPolytope (univ.pi P ×ˢ segment ℝ a b) ∧
      affineDim (univ.pi P ×ˢ segment ℝ a b) = 2 * k + 1 ∧
      ((univ.pi P ×ˢ segment ℝ a b).extremePoints ℝ).ncard = 2 * m ^ k ∧
        {H | IsFacet (univ.pi P ×ˢ segment ℝ a b) H}.ncard = k * m + 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := example_0_5_polygons hP hd hm
  have hs := isPolytope_segment a b
  have hsne : (segment ℝ a b).Nonempty := ⟨a, left_mem_segment ℝ a b⟩
  have hne : (univ.pi P).Nonempty := univ_pi_nonempty_iff.2 fun i => by
    rw [nonempty_iff_ne_empty]
    intro h
    have h1 := hd i
    rw [h, affineDim_empty] at h1
    omega
  refine ⟨isPolytope_prod h1 hs, ?_, ?_, ?_⟩
  · rw [affineDim_prod hne hsne, h2, affineDim_segment hab]
  · rw [ncard_extremePoints_prod, h3, extremePoints_segment_eq, ncard_pair hab, mul_comm]
  · rw [ncard_facets_prod h1 hs hne hsne, h4, ncard_facets_segment hab]

end LecturesOnPolytopes
