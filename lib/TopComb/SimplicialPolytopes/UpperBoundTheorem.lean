module

public import TopComb.FaceNumbers.Cyclic
public import TopComb.SimplicialPolytopes.PolytopeGTheorem
public import TopComb.SimplicialPolytopes.VertexTriangulation

/-!
# The upper bound theorem for convex polytopes

Let `P` be a polytope of dimension `d + 1` with `n` vertices, not necessarily simplicial. A
triangulation of `P` without additional vertices induces a triangulation of the boundary, a sphere
of dimension `d` with `n` vertices, and each `j`-dimensional proper face of `P` contains a
`j`-dimensional simplex of the triangulation that spans the same affine subspace. So the upper
bounds for simplicial spheres hold for the face numbers of `P`.

* `TopComb.SimplicialPolytopes.exists_sphere_faceCount_ge`: a simplicial sphere with the same number
  of vertices and at least as many faces of each dimension.
* `TopComb.SimplicialPolytopes.exists_isSimplicial_faceCount_ge`: a simplicial polytope with these
  properties.
* `TopComb.SimplicialPolytopes.ncard_isKFace_le`,
  `TopComb.SimplicialPolytopes.ncard_isKFace_le_cyclic`: **the upper bound theorem** of P. McMullen
  for all convex polytopes: the cyclic polytope has the largest number of `j`-dimensional faces
  among the polytopes of the same dimension with the same number of vertices.

The theorem is due to P. McMullen, *The maximum numbers of faces of a convex polytope*, Mathematika
17 (1970), 179–184. The bound for simplicial spheres used here is due to R. Stanley, *The upper
bound conjecture and Cohen–Macaulay rings*, Stud. Appl. Math. 54 (1975), 135–142.
-/

@[expose] public section

open Set PreAbstractSimplicialComplex TopComb.Polytope TopComb.FaceNumbers

namespace TopComb.SimplicialPolytopes

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : Set E} {d j : ℕ}

omit [FiniteDimensional ℝ E] in
/-- A face of `P` contains the subsets of `P` that lie in its affine span. -/
theorem subset_of_subset_affineSpan {G H : Set E} (hG : Convex.IsFace P G) (hne : G.Nonempty)
    (hHP : H ⊆ P) (hH : H ⊆ affineSpan ℝ G) : H ⊆ G := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨l, hl⟩ := hG ⟨x, hx⟩
  have hconst : ∀ y ∈ G, l y = l x := fun y hy => by
    rw [hl] at hx hy
    exact le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  have h1 : ∀ y ∈ affineSpan ℝ G, l y = l x := fun y hy =>
    AffineMap.eqOn_affineSpan (f := (l : E →ₗ[ℝ] ℝ).toAffineMap) (g := AffineMap.const ℝ E (l x))
      (fun z hz => hconst z hz) hy
  intro y hy
  rw [hl] at hx ⊢
  exact ⟨hHP hy, fun z hz => (hx.2 z hz).trans (h1 y (hH hy)).ge⟩

/-- **Faces of a triangulation.** If `T` is a finite triangulation of a polytope `P` of dimension
`d + 1`, then the triangulation of the frontier has at least as many `j`-dimensional faces as `P`,
`j ≤ d`. -/
theorem ncard_isKFace_le_faceCount (hP : Convex.IsPolytope P)
    (hd : Module.finrank ℝ (vectorSpan ℝ P) = d + 1) {T : Geometry.SimplicialComplex ℝ E}
    (hfin : T.faces.Finite) (hT : T.space = P) (hj : j ≤ d) :
    {G | Convex.IsKFace P j G}.ncard ≤
      (frontierComplex P T).toPreAbstractSimplicialComplex.faceCount j := by
  classical
  subst hT
  have key : ∀ G, Convex.IsKFace T.space j G → ∃ σ : Finset E,
      σ ∈ (frontierComplex T.space T).faces ∧ σ.card = j + 1 ∧
        affineSpan ℝ (σ : Set E) = affineSpan ℝ G := by
    rintro G ⟨hG, ⟨x, hx⟩, hdim⟩
    rw [Convex.affineDim_def] at hdim
    have hsp := Triangulation.space_restrict hP.convex hG
    have hfin' := Triangulation.finite_restrict hfin G
    have hconv : Convex ℝ (Triangulation.restrict T G).space := by
      rw [hsp]
      exact hG.convex hP.convex
    have hdim' : Module.finrank ℝ (vectorSpan ℝ (Triangulation.restrict T G).space) = j := by
      rw [hsp, hdim]
    obtain ⟨ρ, hρ, -⟩ := (Triangulation.restrict T G).mem_space_iff.mp (hsp.symm ▸ hx)
    obtain ⟨σ, hσ, -, hσc⟩ := (Triangulation.isPure hfin' hconv hdim').exists_coface
      (show ρ ∈ (Triangulation.restrict T G).toPreAbstractSimplicialComplex from hρ)
    have h1 := Triangulation.affineSpan_eq_of_card hdim' hσ hσc
    rw [hsp] at h1
    refine ⟨σ, ⟨hσ.1, G, hG, ?_, hσ.2⟩, hσc, h1⟩
    rintro rfl
    omega
  choose! f hf hfc hfs using key
  rw [faceCount_def]
  refine ncard_le_ncard_of_injOn f (fun G hG => ⟨hf G hG, hfc G hG⟩) ?_ ?_
  · intro G hG H hH hGH
    have h1 : affineSpan ℝ G = affineSpan ℝ H := by rw [← hfs G hG, ← hfs H hH, hGH]
    exact Subset.antisymm
      (subset_of_subset_affineSpan hH.1 hH.2.1 hG.1.subset (h1 ▸ subset_affineSpan ℝ G))
      (subset_of_subset_affineSpan hG.1 hG.2.1 hH.1.subset (h1 ▸ subset_affineSpan ℝ H))
  · exact hfin.subset fun σ hσ => hσ.1.1

/-- The triangulation of the frontier has the vertices of the polytope, if the triangulation has no
additional vertices. -/
theorem faceCount_zero_frontierComplex (hP : Convex.IsPolytope P)
    (hd : 0 < Module.finrank ℝ (vectorSpan ℝ P)) {T : Geometry.SimplicialComplex ℝ E}
    (hT : T.space = P) (hV : ∀ σ ∈ T.faces, (σ : Set E) ⊆ P.extremePoints ℝ) :
    (frontierComplex P T).toPreAbstractSimplicialComplex.faceCount 0 =
      (P.extremePoints ℝ).ncard := by
  rw [faceCount_def]
  symm
  refine ncard_congr (fun v _ => {v}) (fun v hv => ⟨⟨?_, {v}, ?_, ?_, ?_⟩, by simp⟩) ?_ ?_
  · obtain ⟨σ, hσ, hvσ⟩ := T.mem_space_iff.mp (hT.symm ▸ hv.1)
    have h1 : v ∈ (convexHull ℝ (σ : Set E)).extremePoints ℝ :=
      inter_extremePoints_subset_extremePoints_of_subset
        (hT ▸ T.convexHull_subset_space hσ) ⟨hvσ, hv⟩
    exact T.down_closed hσ (Finset.singleton_subset_iff.mpr
      (Finset.mem_coe.mp (extremePoints_convexHull_subset h1))) (Finset.singleton_nonempty v)
  · exact (mem_extremePoints_iff_isFace hP).mp hv
  · rintro rfl
    rw [vectorSpan_singleton, finrank_bot] at hd
    exact lt_irrefl _ hd
  · rw [Finset.coe_singleton]
  · exact fun a b _ _ h => Finset.singleton_injective h
  · rintro σ ⟨hσ, hc⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
    exact ⟨v, hV _ hσ.1 (Finset.mem_coe.mpr (Finset.mem_singleton_self v)), rfl⟩

/-- The number of faces of each dimension does not change under an injective affine map. -/
theorem ncard_isKFace_image (hP : Convex.IsPolytope P) (g : E →ᵃ[ℝ] F)
    (hg : Function.Injective g) (j : ℕ) :
    {G | Convex.IsKFace (g '' P) j G}.ncard = {G | Convex.IsKFace P j G}.ncard := by
  rw [← ncard_image_of_injective _ hg.image_injective]
  congr 1
  ext G
  constructor
  · rintro ⟨hG, hne, hdim⟩
    have himage : g '' (P ∩ g ⁻¹' G) = G := by
      rw [image_inter_preimage]
      exact inter_eq_right.mpr hG.subset
    refine ⟨P ∩ g ⁻¹' G, ⟨isFace_inter_preimage hP g hG, ?_, ?_⟩, himage⟩
    · rw [← himage] at hne
      exact hne.of_image
    · rw [← affineDim_image_of_injective g hg, himage, hdim]
  · rintro ⟨G, ⟨hG, hne, hdim⟩, rfl⟩
    exact ⟨isFace_image_of_injective hP hG g hg, hne.image g,
      by rw [affineDim_image_of_injective g hg, hdim]⟩

/-- **Comparison with a simplicial sphere.** For each polytope of dimension `d + 1` there is a
finite simplicial complex, homeomorphic to the sphere `S^d`, with the same number of vertices and at
least as many `j`-dimensional faces for each `j ≤ d`. -/
theorem exists_sphere_faceCount_ge (hP : Convex.IsPolytope P)
    (hd : Module.finrank ℝ (vectorSpan ℝ P) = d + 1) :
    ∃ K : PreAbstractSimplicialComplex ℕ, K.faces.Finite ∧
      Nonempty (Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∧
      K.faceCount 0 = (P.extremePoints ℝ).ncard ∧
      ∀ j ≤ d, {G | Convex.IsKFace P j G}.ncard ≤ K.faceCount j := by
  classical
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [vectorSpan_empty, finrank_bot] at hd
    omega
  obtain ⟨f, P, hf, rfl, h⟩ := exists_image_eq hne hd
  replace hP := h hP
  rw [finrank_vectorSpan_image f hf] at hd
  rw [extremePoints_image hP f hf, ncard_image_of_injective _ hf]
  simp only [ncard_isKFace_image hP f hf]
  obtain ⟨T, hfin, hT, hV⟩ := exists_triangulation_extremePoints hP
  have hcomp := hP.isCompact
  have hint : (interior P).Nonempty := by
    rw [hP.convex.interior_nonempty_iff_affineSpan_eq_top]
    have hne' : (affineSpan ℝ P : Set _).Nonempty := (hne.of_image).mono (subset_affineSpan ℝ P)
    refine (AffineSubspace.direction_eq_top_iff_of_nonempty hne').mp ?_
    rw [direction_affineSpan]
    exact Submodule.eq_top_of_finrank_eq (by rw [hd, finrank_euclideanSpace_fin])
  set B := frontierComplex P T with hB
  have hBfin : B.faces.Finite := hfin.subset fun σ hσ => hσ.1
  obtain ⟨e⟩ := nonempty_poly_homeomorph_space B hBfin
  obtain ⟨e'⟩ := nonempty_frontier_homeomorph_sphere hP.convex hint hcomp.isBounded
  have e'' : Nerve.Poly B.toPreAbstractSimplicialComplex ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    e.trans ((Homeomorph.setCongr
      (space_frontierComplex hP.convex hcomp.isClosed hint hT)).trans e')
  -- label the vertices by natural numbers
  obtain ⟨κ, _, i, L, hL⟩ :=
    GTheorem.exists_map_eq_of_finite (K := B.toPreAbstractSimplicialComplex) hBfin
  let u : κ ↪ ℕ := (Finite.equivFin κ).toEmbedding.trans Fin.valEmbedding
  have hcount : ∀ j, (L.map u).faceCount j = B.toPreAbstractSimplicialComplex.faceCount j :=
    fun j => by rw [faceCount_map, ← hL, faceCount_map]
  refine ⟨L.map u, ?_, ⟨(Nerve.relabelHomeomorph L u).symm.trans
    ((Nerve.relabelHomeomorph L i).trans
    ((Nerve.congrHomeomorph hL).trans e''))⟩, ?_, fun j hj => ?_⟩
  · refine ((toFinite L.faces).image fun σ => σ.image u).subset fun σ hσ => ?_
    exact mem_map_iff.mp hσ
  · rw [hcount]
    exact faceCount_zero_frontierComplex hP (by omega) hT hV
  · rw [hcount]
    exact ncard_isKFace_le_faceCount hP hd hfin hT hj

/-- **The upper bound theorem for convex polytopes** (P. McMullen, 1970), numerical form. A polytope
of dimension `d + 1` with `n` vertices has at most as many `j`-dimensional faces, `j ≤ d`, as the
cyclic polytope of dimension `d + 1` with `n` vertices. -/
theorem ncard_isKFace_le (hP : Convex.IsPolytope P)
    (hd : Module.finrank ℝ (vectorSpan ℝ P) = d + 1) (hj : j ≤ d) :
    {G | Convex.IsKFace P j G}.ncard ≤
      cyclicFaceNumber (P.extremePoints ℝ).ncard (d + 1) (j + 1) := by
  obtain ⟨K, hK, ⟨e⟩, h0, h⟩ := exists_sphere_faceCount_ge hP hd
  rw [← h0]
  exact (h j hj).trans (faceCount_le_of_homeomorph_sphere hK e j)

/-- The faces with `j + 1` vertices of the boundary complex of a simplicial polytope of dimension
`d + 1` correspond to the `j`-dimensional faces of the polytope, `j ≤ d`. -/
theorem faceCount_boundaryComplex_eq (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hd : Module.finrank ℝ (vectorSpan ℝ P) = d + 1) (hj : j ≤ d) :
    (boundaryComplex P).faceCount j = {G | Convex.IsKFace P j G}.ncard := by
  classical
  rw [faceCount_def]
  refine ncard_congr (fun σ _ => convexHull ℝ (σ : Set E)) ?_ ?_ ?_
  · rintro σ ⟨hσ, hc⟩
    obtain ⟨h1, -, h2⟩ := isFace_convexHull hP hsimp hσ
    refine ⟨h1, (Finset.coe_nonempty.mpr hσ.1).convexHull, ?_⟩
    rw [Convex.affineDim_def]
    exact finrank_vectorSpan_convexHull h2 hc
  · rintro σ τ ⟨hσ, -⟩ ⟨hτ, -⟩ h
    refine Finset.coe_injective ?_
    rw [← extremePoints_inter_convexHull hP hσ, ← extremePoints_inter_convexHull hP hτ]
    exact congrArg _ h
  · rintro G ⟨hG, hne, hdim⟩
    have hGP : G ≠ P := by
      rintro rfl
      rw [Convex.affineDim_def] at hdim
      omega
    have h1 := faceVertices_mem_boundaryComplex hP hG hne hGP
    have h2 := convexHull_faceVertices hP hG
    obtain ⟨-, -, h3⟩ := isFace_convexHull hP hsimp h1
    refine ⟨faceVertices P G, ⟨h1, ?_⟩, h2⟩
    have h4 := h1.1.card_pos
    have h5 := finrank_vectorSpan_convexHull h3 (m := (faceVertices P G).card - 1) (by omega)
    rw [h2, ← Convex.affineDim_def, hdim] at h5
    omega

/-- **Comparison with a simplicial polytope.** For each polytope `P` of dimension `d + 1` there is a
simplicial polytope of dimension `d + 1` with the same number of vertices and at least as many
`j`-dimensional faces for each `j ≤ d`. -/
theorem exists_isSimplicial_faceCount_ge (hP : Convex.IsPolytope P)
    (hd : Module.finrank ℝ (vectorSpan ℝ P) = d + 1) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin (d + 1))), Convex.IsPolytope Q ∧ IsSimplicial Q ∧
      Module.finrank ℝ (vectorSpan ℝ Q) = d + 1 ∧
      (Q.extremePoints ℝ).ncard = (P.extremePoints ℝ).ncard ∧
      ∀ j ≤ d, {G | Convex.IsKFace P j G}.ncard ≤ {G | Convex.IsKFace Q j G}.ncard := by
  obtain ⟨K, hK, e, h0, h⟩ := exists_sphere_faceCount_ge hP hd
  obtain ⟨Q, hQ, hs, hdim, hQK⟩ := exists_isSimplicial_of_sphere hK e
  have h1 : ∀ j ≤ d, (boundaryComplex Q).faceCount j = K.faceCount j := fun j hj => by
    rw [← augFaceCount_succ, ← augFaceCount_succ, hQK (j + 1) (by omega)]
  refine ⟨Q, hQ, hs, hdim, ?_, fun j hj => ?_⟩
  · rw [← h0, ← h1 0 (Nat.zero_le d), faceCount_zero_boundaryComplex hQ (by omega)]
  · rw [← faceCount_boundaryComplex_eq hQ hs hdim hj, h1 j hj]
    exact h j hj

/-- **The upper bound theorem** (P. McMullen, 1970). Let `P` be a convex polytope of dimension
`D ≥ 2` with `N + 1` vertices. For each `j < D` the number of `j`-dimensional faces of `P` is at
most that of the cyclic polytope, the convex hull of any `N + 1` points on the moment curve in
`ℝ^D`. -/
theorem ncard_isKFace_le_cyclic {D N : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t) (h2 : 2 ≤ D)
    (hP : Convex.IsPolytope P) (hdim : Module.finrank ℝ (vectorSpan ℝ P) = D)
    (hn : (P.extremePoints ℝ).ncard = N + 1) (hj : j < D) :
    {G | Convex.IsKFace P j G}.ncard ≤ {G | Convex.IsKFace (hull (cyclicPts D t)) j G}.ncard := by
  obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
  have hD : d + 1 ≤ N := by
    have h1 := hP.extremePoints_finite.fintype
    have h3 : vectorSpan ℝ P = vectorSpan ℝ (range ((↑) : P.extremePoints ℝ → E)) := by
      have h4 := Convex.IsFace.eq_convexHull_extremePoints hP (IsExposed.refl P)
      rw [inter_eq_left.mpr extremePoints_subset] at h4
      rw [Subtype.range_coe, ← vectorSpan_convexHull (P.extremePoints ℝ)]
      exact congrArg _ h4
    rw [h3] at hdim
    have h4 := finrank_vectorSpan_range_le ℝ ((↑) : P.extremePoints ℝ → E) (n := N)
      (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hn])
    omega
  rw [← faceCount_boundaryComplex_eq (isPolytope_hull _) (isSimplicial_hull_cyclicPts ht)
    (finrank_vectorSpan_hull_cyclicPts ht hD) (Nat.lt_succ_iff.mp hj), faceCount_cyclic ht h2 hD hj,
    ← hn]
  exact ncard_isKFace_le hP hdim (Nat.lt_succ_iff.mp hj)

end TopComb.SimplicialPolytopes
