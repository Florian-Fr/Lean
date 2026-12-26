module

public import TopComb.EmbeddedComplexes.Subcomplexes
public import TopComb.HW.Statement
public import TopComb.PLMfd.Realization
public import TopComb.SubcomplexBounds.Overview

/-!
# Piecewise linear embeddings and subcomplexes of spheres

A finite simplicial complex with a piecewise linear embedding in `ℝ^m` is isomorphic, without
subdivision, to a subcomplex of a combinatorial `m`-sphere (K. Adiprasito and Z. Patáková). There is
no condition on the codimension.

The image of the embedding lies in a large simplex. A triangulation of this simplex in which the
image is a subcomplex is a combinatorial `m`-ball, and the cone over its boundary completes it to a
combinatorial `m`-sphere. So a subdivision of the complex is a subcomplex of a combinatorial
`m`-sphere, and `isSphereSubcomplex_of_plHomeomorphic_of_le` applies. The triangulation of the
sphere contains the complex, but in general not with the given embedding.

For `m = 2 d` this gives the bound `f_d(T) ≤ (d + 2) f_{d-1}(T)` of B. Grünbaum, G. Kalai and K. S.
Sarkaria for complexes with a piecewise linear embedding in `ℝ^{2d}`.

## Main declarations

* `TopComb.EmbeddedComplexes.isSphereSubcomplex_of_isPLOn`: **the embedding theorem** for a map
  from the polyhedron of a complex with a finite vertex type;
  `TopComb.EmbeddedComplexes.isSphereSubcomplex_of_plEmbeds` for complexes on the vertices
  `0, …, N`; `TopComb.EmbeddedComplexes.isSphereSubcomplex_of_triangulates` for geometric simplicial
  complexes.
* `TopComb.EmbeddedComplexes.IsSphereSubcomplex.faceCount_le`,
  `TopComb.EmbeddedComplexes.IsSphereSubcomplex.faceCount_le_mul_choose`: the bounds for
  subcomplexes of combinatorial `2d`-spheres.
* `TopComb.EmbeddedComplexes.faceCount_le_of_isPLOn`,
  `TopComb.EmbeddedComplexes.faceCount_le_of_plEmbeds`: **the bound for piecewise linear
  embeddings** in `ℝ^{2d}`, `d ≥ 1`; the versions `…_mul_choose…` are in terms of the number of
  vertices.

## References

* K. Adiprasito, Z. Patáková, *A higher-dimensional version of Fáry's theorem*, arXiv:2404.12265.
* K. Adiprasito, *Combinatorial Lefschetz theorems beyond positivity*, arXiv:1812.10454.
* S. A. Papadakis, V. Petrotou, *The characteristic 2 anisotropicity of simplicial spheres*,
  arXiv:2012.09815.
-/

@[expose] public section

open PreAbstractSimplicialComplex Geometry Set TopComb.StellarMoves

namespace TopComb.EmbeddedComplexes

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {m d : ℕ}

/-! ### Subcomplexes of balls -/

/-- A complex that is isomorphic to a subcomplex of a combinatorial `m`-ball is isomorphic to a
subcomplex of a combinatorial `m`-sphere, the union of the ball and the cone over its boundary. -/
theorem isSphereSubcomplex_of_map_le_ball {T : PreAbstractSimplicialComplex ι}
    {B : PreAbstractSimplicialComplex κ} {f : ι → κ} (hB : IsCombinatorialBall B m)
    (hf : {x | ({x} : Finset ι) ∈ T}.InjOn f) (h : T.map f ≤ B) : IsSphereSubcomplex T m := by
  have h1 : ({.inr 0} : Finset (κ ⊕ ℕ)) ∉ B.map Sum.inl := by
    rw [singleton_mem_map_iff]
    rintro ⟨x, -, hx⟩
    simp at hx
  refine isSphereSubcomplex_of_map_le (f := Sum.inl ∘ f)
    (isCombinatorialSphere_coneOff (hB.map _ Sum.inl_injective) h1)
    (Sum.inl_injective.comp_injOn hf) ?_
  rw [← PreAbstractSimplicialComplex.map_map]
  exact (map_mono_complex _ h).trans le_sup_left

/-! ### Triangulations of a large simplex -/

section Geometric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A compact polyhedron `Y` in a space of dimension `m` is the polyhedron of a subcomplex of a
finite geometric simplicial complex that is a combinatorial `m`-ball. -/
theorem exists_isCombinatorialBall_triangulates [DecidableEq E] {Y : Set E}
    (hY : IsCompactPolyhedron Y) (hm : Module.finrank ℝ E = m) :
    ∃ K L : SimplicialComplex ℝ E, IsCombinatorialBall K.toPreAbstractSimplicialComplex m ∧
      Triangulates L Y ∧ L ≤ K := by
  obtain ⟨V, hVne, hV, hYV⟩ := RegNbhd.exists_simplex_superset
    (hY.isCompact.isBounded.union (Metric.isBounded_ball (x := (0 : E)) (r := 1)))
  have hcard : V.card = m + 1 := by
    have h1 : (interior (convexHull ℝ (V : Set E))).Nonempty :=
      ⟨0, mem_interior.2 ⟨_, subset_union_right.trans hYV, Metric.isOpen_ball,
        Metric.mem_ball_self one_pos⟩⟩
    have h2 := hV.affineSpan_eq_top_iff_card_eq_finrank_add_one.1 (by
      rw [Subtype.range_coe]
      exact interior_convexHull_nonempty_iff_affineSpan_eq_top.1 h1)
    simpa [hm] using h2
  -- the simplex and its faces
  let K₀ : SimplicialComplex ℝ E := .ofAffineIndependent (PreAbstractSimplicialComplex.simplex V)
    (hV.mono (iUnion₂_subset fun s hs => Finset.coe_subset.2 (mem_simplex.1 hs).2))
  have hK₀ : Triangulates K₀ (convexHull ℝ (V : Set E)) := by
    refine ⟨finite_faces_simplex V, Subset.antisymm (fun y hy => ?_) ?_⟩
    · obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 hy
      exact convexHull_mono (Finset.coe_subset.2 (mem_simplex.1 hs).2) hys
    · exact SimplicialComplex.convexHull_subset_space (K := K₀) (mem_simplex.2 ⟨hVne, subset_rfl⟩)
  have hball : IsPLBallE m (convexHull ℝ (V : Set E)) :=
    (isCombinatorialBall_iff_of_triangulates hK₀).1 (isCombinatorialBall_simplex hcard)
  obtain ⟨K, hK, hKY, -⟩ := (isCell_convexHull hV).isCompactPolyhedron.exists_triangulation
    (ι := Unit) (M := Empty) (F := E) (Y := fun _ => Y) (fun _ => hY)
    (fun _ => subset_union_left.trans hYV) (f := Empty.elim) (fun i => i.elim)
  exact ⟨K, _, (isCombinatorialBall_iff_of_triangulates hK).2 hball, hKY (), subcomplexIn_le _ _⟩

/-- **The embedding theorem for geometric simplicial complexes.** Let `S` be a finite geometric
simplicial complex with a piecewise linear embedding of its polyhedron `X` in a space `F` of
dimension `m`. Then `S` is isomorphic to a subcomplex of a combinatorial `m`-sphere (K. Adiprasito
and Z. Patáková, arXiv:2404.12265). -/
theorem isSphereSubcomplex_of_triangulates [DecidableEq E] {S : SimplicialComplex ℝ E} {X : Set E}
    (hS : Triangulates S X) {f : E → F} (hf : TauCeti.IsPLOn f X) (hinj : InjOn f X)
    (hm : Module.finrank ℝ F = m) : IsSphereSubcomplex S.toPreAbstractSimplicialComplex m := by
  classical
  obtain ⟨K, L, hK, hL, hLK⟩ := exists_isCombinatorialBall_triangulates
    (hS.isCompactPolyhedron.image hf) hm
  exact (isSphereSubcomplex_iff_of_plHomeomorphic hS.1 hL.1 (sameStellarType_of_plEquiv hS hL
    (PLEquiv.ofInjOn hS.isCompactPolyhedron hf hinj)).plHomeomorphic).2
    (isSphereSubcomplex_of_map_le_ball (f := id) hK (injOn_id _)
      (by rw [PreAbstractSimplicialComplex.map_id]; exact hLK))

/-- **The embedding theorem** (K. Adiprasito and Z. Patáková, *A higher-dimensional version of
Fáry's theorem*, arXiv:2404.12265, Theorem 2). Let `T` be a finite simplicial complex with a
piecewise linear embedding `f : |T| → F` in a space of dimension `m`. Then `T` is isomorphic,
without subdivision, to a subcomplex of a combinatorial triangulation of the `m`-sphere.

There is no condition on the codimension. The complex is embedded in the sphere in general not by
`f`: for `m = 4` a triangle may be locally knotted. -/
theorem isSphereSubcomplex_of_isPLOn [Fintype ι] {T : PreAbstractSimplicialComplex ι}
    {f : (ι → ℝ) → F} (hf : TauCeti.IsPLOn f (realizedCoords T))
    (hinj : InjOn f (realizedCoords T)) (hm : Module.finrank ℝ F = m) :
    IsSphereSubcomplex T m := by
  classical
  have hT : Triangulates (unitRealization T) (realizedCoords T) :=
    ⟨finite_faces_map (Set.toFinite _) _, space_unitRealization T⟩
  exact (isSphereSubcomplex_iff_of_plHomeomorphic (Set.toFinite _) hT.1
    (sameStellarType_unitRealization T).plHomeomorphic).2
    (isSphereSubcomplex_of_triangulates hT hf hinj hm)

/-- **The embedding theorem** for a complex `K` on the vertices `0, …, N`: if `|K|` has a piecewise
linear embedding in `ℝ^m`, then `K` is isomorphic to a subcomplex of a combinatorial `m`-sphere
(K. Adiprasito and Z. Patáková, arXiv:2404.12265, Theorem 2). -/
theorem isSphereSubcomplex_of_plEmbeds {N : ℕ} {K : Cx N} (h : HW.PLEmbeds K m) :
    IsSphereSubcomplex K.toPre m := by
  obtain ⟨f, hf, hinj⟩ := h
  rw [Cx.space_eq_realizedCoords] at hinj
  have hf' := hf.isPiecewiseAffineOn.isPLOn
  rw [Cx.space_eq_realizedCoords] at hf'
  exact isSphereSubcomplex_of_isPLOn hf' hinj (by simp)

end Geometric

/-! ### The bound of Grünbaum, Kalai and Sarkaria -/

section Bound

variable {T : PreAbstractSimplicialComplex ι}

/-- **The bound of Grünbaum, Kalai and Sarkaria** `f_d(T) ≤ (d + 2) f_{d-1}(T)` for a complex `T`
that is isomorphic to a subcomplex of a combinatorial `2d`-sphere, `d ≥ 1` (K. Adiprasito,
arXiv:1812.10454, Corollary 4.8). -/
theorem IsSphereSubcomplex.faceCount_le (h : IsSphereSubcomplex T (2 * d)) (hd : 1 ≤ d) :
    T.faceCount d ≤ (d + 2) * T.faceCount (d - 1) := by
  obtain ⟨S, hS, h⟩ := h
  obtain ⟨s⟩ := FaceNumbers.nonempty_homeomorph_sphere_of_isCombinatorialSphere hS
  exact SubcomplexBounds.faceCount_le_of_map_le Sum.inl_injective h hd hS.finite_faces s

/-- The bound in terms of the number `n` of vertices, `f_d(T) ≤ (d + 2) binom n d`. -/
theorem IsSphereSubcomplex.faceCount_le_mul_choose (h : IsSphereSubcomplex T (2 * d))
    (hd : 1 ≤ d) : T.faceCount d ≤ (d + 2) * (T.faceCount 0).choose d := by
  obtain ⟨S, hS, h⟩ := h
  obtain ⟨s⟩ := FaceNumbers.nonempty_homeomorph_sphere_of_isCombinatorialSphere hS
  have := SubcomplexBounds.faceCount_le_mul_choose_of_homeomorph_sphere hd hS.finite_faces s h
  rwa [show (Sum.inl : ι → ι ⊕ ℕ) = (⟨Sum.inl, Sum.inl_injective⟩ : ι ↪ ι ⊕ ℕ) from rfl,
    FaceNumbers.faceCount_map, FaceNumbers.faceCount_map] at this

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The bound for piecewise linear embeddings.** Let `T` be a finite simplicial complex with a
piecewise linear embedding of its polyhedron in a space of dimension `2 d`, `d ≥ 1`. Then
`f_d(T) ≤ (d + 2) f_{d-1}(T)`.

The bound was conjectured by B. Grünbaum, G. Kalai and K. S. Sarkaria. It is stated for piecewise
linear embeddings in Section 1.6 of K. Adiprasito, *Combinatorial Lefschetz theorems beyond
positivity*, arXiv:1812.10454. The Lefschetz property used here is the one in characteristic two, by
S. Papadakis and V. Petrotou, arXiv:2012.09815; the passage to subcomplexes of spheres is due to K.
Adiprasito and Z. Patáková, arXiv:2404.12265. -/
theorem faceCount_le_of_isPLOn [Fintype ι] {f : (ι → ℝ) → F}
    (hf : TauCeti.IsPLOn f (realizedCoords T)) (hinj : InjOn f (realizedCoords T)) (hd : 1 ≤ d)
    (hF : Module.finrank ℝ F = 2 * d) : T.faceCount d ≤ (d + 2) * T.faceCount (d - 1) :=
  (isSphereSubcomplex_of_isPLOn hf hinj hF).faceCount_le hd

/-- The bound for piecewise linear embeddings in terms of the number of vertices: a finite
simplicial complex with `n` vertices and a piecewise linear embedding in a space of dimension `2 d`,
`d ≥ 1`, has at most `(d + 2) binom n d` faces of dimension `d`. -/
theorem faceCount_le_mul_choose_of_isPLOn [Fintype ι] {f : (ι → ℝ) → F}
    (hf : TauCeti.IsPLOn f (realizedCoords T)) (hinj : InjOn f (realizedCoords T)) (hd : 1 ≤ d)
    (hF : Module.finrank ℝ F = 2 * d) : T.faceCount d ≤ (d + 2) * (T.faceCount 0).choose d :=
  (isSphereSubcomplex_of_isPLOn hf hinj hF).faceCount_le_mul_choose hd

/-- **The bound for piecewise linear embeddings** in `ℝ^{2d}`, for a complex on the vertices
`0, …, N`; see `faceCount_le_of_isPLOn`. -/
theorem faceCount_le_of_plEmbeds {N : ℕ} {K : Cx N} (h : HW.PLEmbeds K (2 * d)) (hd : 1 ≤ d) :
    K.toPre.faceCount d ≤ (d + 2) * K.toPre.faceCount (d - 1) :=
  (isSphereSubcomplex_of_plEmbeds h).faceCount_le hd

/-- The bound for piecewise linear embeddings in `ℝ^{2d}` in terms of the number of vertices; see
`faceCount_le_mul_choose_of_isPLOn`. -/
theorem faceCount_le_mul_choose_of_plEmbeds {N : ℕ} {K : Cx N} (h : HW.PLEmbeds K (2 * d))
    (hd : 1 ≤ d) : K.toPre.faceCount d ≤ (d + 2) * (K.toPre.faceCount 0).choose d :=
  (isSphereSubcomplex_of_plEmbeds h).faceCount_le_mul_choose hd

end Bound

end TopComb.EmbeddedComplexes
