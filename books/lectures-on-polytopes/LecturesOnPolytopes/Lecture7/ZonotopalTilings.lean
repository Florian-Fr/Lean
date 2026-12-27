module

public import LecturesOnPolytopes.Lecture7.ZonotopeFaces
public import TopComb.Polytopes.DiagramRidges
public import TopComb.Polytopes.ProductFaces
public import TopComb.Polytopes.RegularZonotopalTilings
public import TopComb.PseudosphereArrangements.LinearArrangements

/-!
# Lecture 7: zonotopal tilings

G. M. Ziegler, *Lectures on Polytopes*, Section 7.5, pp. 217–219.

A zonotopal tiling of rank `d` is a polyhedral complex of dimension `d - 1`. A tiling comes with
sign vectors in `TopComb.Polytopes.IsZonotopalTiling v z 𝒪`: the tile of `X ∈ 𝒪` is the set
`TopComb.Polytopes.zonotopeCell v z X` of the points `z + ∑ i, c i • v i` with coefficients between
`-1` and `1` and with `c i = X i` where `X i` is not zero.

The direction of view in `E × ℝ` is the last coordinate axis, and the facets that are seen are the
lower ones, as in Definition 5.3. The arrangement of a tiling with sign vectors is given by its
oriented matroid, which is a lift by one element of the oriented matroid of the vectors; the
additional element is the line at infinity.
-/

public section

open Module Set Convex TopComb TopComb.Polytopes TopComb.OrientedMatroid
  TopComb.PseudosphereArrangements
open scoped Pointwise

namespace LecturesOnPolytopes

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A set is a zonotope if it is the zonotope of a finite family of vectors with some center. -/
def IsZonotope (P : Set E) : Prop :=
  ∃ (n : ℕ) (v : Fin n → E) (z : E), P = centeredZonotope v z

/-- **Zonotopal tilings** (Definition 7.29, p. 218). A zonotopal tiling of rank `d` is a finite
polyhedral complex of dimension `d - 1` such that its underlying set and all its cells are
zonotopes. -/
structure IsZonotopalTilingOfRank (Γ : GeometricPolyhedralComplex E) (d : ℕ) : Prop where
  /-- The complex is finite. -/
  finite : Γ.cells.Finite
  /-- The underlying set is a zonotope. -/
  isZonotope_sUnion : IsZonotope (⋃₀ Γ.cells)
  /-- The cells are zonotopes. -/
  isZonotope : ∀ P ∈ Γ.cells, IsZonotope P
  /-- The dimension is `d - 1`. -/
  affineDim_add_one : affineDim (⋃₀ Γ.cells) + 1 = d

/-- **Regular zonotopal tilings** (Definition 7.29, p. 218). The tiling consists of the projections
of the lower faces of a `d`-dimensional zonotope whose projection has dimension `d - 1`. -/
def IsRegularZonotopalTiling [FiniteDimensional ℝ E] (Γ : GeometricPolyhedralComplex E) (d : ℕ) :
    Prop :=
  ∃ (Z : Set (E × ℝ)) (hZ : IsPolytope Z), IsZonotope Z ∧ affineDim Z = d ∧
    affineDim (Prod.fst '' Z) + 1 = d ∧ Γ = lowerComplex hZ

variable {ι : Type*} [Fintype ι]

private theorem isZonotope_centeredZonotope (v : ι → E) (z : E) :
    IsZonotope (centeredZonotope v z) := by
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, v ∘ e.symm, z, ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c ∘ e.symm, fun i => hc _, by
      rw [← e.symm.sum_comp]
      rfl⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c ∘ e, fun i => hc _, ?_⟩
    rw [← e.symm.sum_comp]
    simp

private theorem isZonotope_zonotopeCell (v : ι → E) (z : E) (X : ι → SignType) :
    IsZonotope (zonotopeCell v z X) := by
  classical
  have h : zonotopeCell v z X =
      centeredZonotope (fun i : {i // X i = 0} => v i) (z + ∑ i with X i ≠ 0, (X i : ℝ) • v i) := by
    rw [zonotopeCell_eq_add, (definition_7_13 _ _).2.2]
    congr 1
    exact Finset.sum_subtype _ (by simp) _
  exact h ▸ isZonotope_centeredZonotope _ _

/-- **Tilings with sign vectors** (Definition 7.29, p. 218). The cells of a zonotopal tiling with
sign vectors of the zonotope `Z` form a zonotopal tiling of rank `dim Z + 1`, and the tiles
correspond to the sign vectors. -/
theorem definition_7_29 {v : ι → E} {z : E} {𝒪 : Set (ι → SignType)}
    (h : IsZonotopalTiling v z 𝒪) :
    IsZonotopalTilingOfRank h.toComplex (affineDim (centeredZonotope v z) + 1) ∧
      ⋃₀ h.toComplex.cells = centeredZonotope v z ∧ InjOn (zonotopeCell v z) 𝒪 := by
  have h1 : ⋃₀ h.toComplex.cells = centeredZonotope v z :=
    h.sUnion_cells_toComplex.trans (centeredZonotope_eq_zonotopeCell v z).symm
  refine ⟨⟨h.finite_cells_toComplex, h1 ▸ isZonotope_centeredZonotope v z, ?_, by rw [h1]⟩, h1,
    h.injOn⟩
  rintro _ ⟨X, -, rfl⟩
  exact isZonotope_zonotopeCell v z X

variable [FiniteDimensional ℝ E]

private theorem lowerComplex_congr {P Q : Set (E × ℝ)} (hP : IsPolytope P) (hQ : IsPolytope Q)
    (h : P = Q) : lowerComplex hP = lowerComplex hQ := by
  subst h
  rfl

/-- **Regular tilings by heights** (Definition 7.29, p. 218). A complex is a regular zonotopal
tiling if and only if there are vectors `v i` with heights `h i` such that its cells are the tiles
of the sign vectors `i ↦ sign (φ (v i) - h i)`, for all linear forms `φ`. A regular zonotopal tiling
is a zonotopal tiling. -/
theorem definition_7_29_regular (Γ : GeometricPolyhedralComplex E) (d : ℕ) :
    (IsRegularZonotopalTiling Γ d ↔ affineDim (⋃₀ Γ.cells) + 1 = d ∧
      ∃ (n : ℕ) (v : Fin n → E) (h : Fin n → ℝ) (z : E), Γ.cells = zonotopeCell v z ''
        {X | ∃ φ : E →ₗ[ℝ] ℝ, ∀ i, SignType.sign (φ (v i) - h i) = X i}) ∧
    (IsRegularZonotopalTiling Γ d → IsZonotopalTilingOfRank Γ d) := by
  have key : ∀ {n : ℕ} (v : Fin n → E) (h : Fin n → ℝ),
      {X | ∃ φ : E →ₗ[ℝ] ℝ, ∀ i, SignType.sign (φ (v i) - h i) = X i} =
        (ofVectors ℝ (liftVectors v h)).affineCovectors := fun v h =>
    ext fun X => mem_affineCovectors_liftVectors.symm
  have h1 : IsRegularZonotopalTiling Γ d → affineDim (⋃₀ Γ.cells) + 1 = d ∧
      ∃ (n : ℕ) (v : Fin n → E) (h : Fin n → ℝ) (z : E),
        Γ = (isZonotopalTiling_affineCovectors (isLift_liftVectors v h) z).toComplex := by
    rintro ⟨Z, hZ, ⟨n, w, p, rfl⟩, -, hd, rfl⟩
    rw [sUnion_cells_lowerComplex]
    refine ⟨hd, n, fun i => (w i).1, fun i => (w i).2, p.1, ?_⟩
    rw [← lowerComplex_zonotope]
    exact lowerComplex_congr _ _ (centeredZonotope_eq_zonotopeCell w p)
  refine ⟨⟨fun h => ?_, ?_⟩, fun h => ?_⟩
  · obtain ⟨hd, n, v, a, z, rfl⟩ := h1 h
    exact ⟨hd, n, v, a, z, by rw [key, IsZonotopalTiling.cells_toComplex]⟩
  · rintro ⟨hd, n, v, h, z, hΓ⟩
    rw [key] at hΓ
    have h2 : Γ = (isZonotopalTiling_affineCovectors (isLift_liftVectors v h) z).toComplex :=
      GeometricPolyhedralComplex.ext_cells fun Q => by rw [hΓ, IsZonotopalTiling.cells_toComplex]
    rw [h2, IsZonotopalTiling.sUnion_cells_toComplex, affineDim_zonotope] at hd
    have h3 := lowerComplex_liftVectors v h (z, 0)
    refine ⟨_, isPolytope_zonotopeCell (liftVectors v h) (z, 0) 0, isZonotope_zonotopeCell _ _ _,
      ?_, ?_, h2.trans h3.symm⟩
    · rw [affineDim_zonotope, (isLift_liftVectors v h).rank_eq, hd]
    · rw [← sUnion_cells_lowerComplex (isPolytope_zonotopeCell (liftVectors v h) (z, 0) 0), h3,
        IsZonotopalTiling.sUnion_cells_toComplex, affineDim_zonotope, hd]
  · obtain ⟨hd, n, v, a, z, rfl⟩ := h1 h
    have h2 := definition_7_29 (isZonotopalTiling_affineCovectors (isLift_liftVectors v a) z)
    rw [h2.2.1] at hd
    exact hd ▸ h2.1

end Definitions

section FrontFacets

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem affineDim_fst_image {P F : Set (E × ℝ)} (hP : IsPolytope P)
    (h : IsLowerFace P F) : affineDim (Prod.fst '' F) = affineDim F := by
  obtain ⟨-, ℓ, -, rfl⟩ := (isLowerFace_iff hP).1 h
  let g : E →ᵃ[ℝ] E × ℝ := (AffineMap.id ℝ E).prod ℓ
  have hg : Function.Injective g := fun x y hxy => congrArg Prod.fst hxy
  rw [← TopComb.Polytope.affineDim_image_of_injective g hg, image_image]
  congr 1
  refine (image_congr fun p hp => ?_).trans (image_id _)
  exact Prod.ext rfl hp.2.symm

/-- **The front facets of a zonotope** (p. 217). Let `Z` be the zonotope of vectors `w i` in
`E × ℝ`, and let its projection to `E` have a smaller dimension. The projection is a zonotope. It is
covered by the projections of the lower facets of `Z`. Each lower facet is mapped injectively onto a
zonotope of the same dimension, and the images of any two lower facets meet in a common face, which
may be empty. -/
theorem page_217_front_facets (w : ι → E × ℝ) (p : E × ℝ)
    (hd : affineDim (Prod.fst '' centeredZonotope w p) + 1 = affineDim (centeredZonotope w p)) :
    Prod.fst '' centeredZonotope w p = centeredZonotope (fun i => (w i).1) p.1 ∧
    Prod.fst '' centeredZonotope w p =
      ⋃ F ∈ {F | IsFacet (centeredZonotope w p) F ∧ IsLowerFace (centeredZonotope w p) F},
        Prod.fst '' F ∧
    (∀ F, IsFacet (centeredZonotope w p) F → IsLowerFace (centeredZonotope w p) F →
      InjOn Prod.fst F ∧ IsZonotope (Prod.fst '' F) ∧
        affineDim (Prod.fst '' F) = affineDim (Prod.fst '' centeredZonotope w p)) ∧
    ∀ F G, IsLowerFace (centeredZonotope w p) F → IsLowerFace (centeredZonotope w p) G →
      IsFace (Prod.fst '' F) (Prod.fst '' F ∩ Prod.fst '' G) := by
  have hP : IsPolytope (centeredZonotope w p) := (definition_7_13 w p).1
  have hU := sUnion_cells_lowerComplex hP
  refine ⟨?_, ?_, fun F hF hlow => ⟨?_, ?_, ?_⟩, fun F G hF hG => ?_⟩
  · rw [centeredZonotope_eq_zonotopeCell, centeredZonotope_eq_zonotopeCell]
    exact fst_image_zonotopeCell (fun i => (w i).1) (fun i => (w i).2) p 0
  · refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun F hF => image_mono hF.1.1.subset)
    obtain ⟨F, hF, hxF⟩ := exists_isLowerFace_of_mem hP hx
    have hconv : Convex ℝ (⋃₀ (lowerComplex hP).cells) := by
      rw [hU]
      exact hP.convex.linear_image (LinearMap.fst ℝ E ℝ)
    obtain ⟨C, hC, hFC, hdC⟩ := GeometricPolyhedralComplex.exists_superset_affineDim_eq
      (finite_cells_lowerComplex hP) hconv rfl ⟨F, hF, rfl⟩
    obtain ⟨G, hG, rfl⟩ := (mem_cells_lowerComplex hP).1 hC
    rw [affineDim_fst_image hP hG, hU] at hdC
    exact mem_iUnion₂.2 ⟨G, ⟨isFacet_iff_affineDim_add_one.2 ⟨⟨hG.1, hG.2.1⟩, by rw [hdC, hd]⟩,
      hG⟩, hFC hxF⟩
  · exact (injOn_fst_lowerFaceComplex hP).mono (subset_sUnion_of_mem hlow)
  · have hF' := hF.1
    rw [centeredZonotope_eq_zonotopeCell] at hF'
    obtain ⟨X, -, rfl⟩ := (isFace_zonotope_iff hF.2.1).1 hF'
    rw [show w = fun i => ((w i).1, (w i).2) from rfl, fst_image_zonotopeCell]
    exact isZonotope_zonotopeCell _ _ _
  · have h := (isFacet_iff_affineDim_add_one.1 hF).2
    rw [affineDim_fst_image hP hlow]
    omega
  · exact (lowerComplex hP).isFace_inter ⟨F, hF, rfl⟩ ⟨G, hG, rfl⟩

end FrontFacets

section Stretchable

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : ι → E} {L : OrientedMatroid (Option ι)}

/-- **Arrangements from regular tilings** (Lemma 7.30, p. 218), in every rank. Let `L` be a lift of
the oriented matroid of the vectors `v i` such that its tiling is regular. Then there are numbers
`h i` such that the affine covectors of `L` are the sign vectors of the points `φ` of the dual space
with respect to the hyperplanes `{φ | φ (v i) = h i}`. The oriented matroid `L` is realizable, and
every arrangement of pseudospheres with this oriented matroid, up to a relabeling and changes of the
positive sides, is stretchable. The arrangements of pseudolines are the case `n = 2`. -/
theorem lemma_7_30 (hL : IsLift (ofVectors ℝ v) L) (h : IsRegularTiling v L.affineCovectors) :
    (∃ h : ι → ℝ, L.affineCovectors =
      {X | ∃ φ : E →ₗ[ℝ] ℝ, ∀ i, SignType.sign (φ (v i) - h i) = X i}) ∧
    L.IsRealizable ℝ ∧
    ∀ {I : Type*} [Finite I] {n : ℕ} (𝒜 : PseudosphereArrangement I (UnitSphere n))
      (π : I ≃ Option ι) (ε : I → ℤˣ), IsSignedIso 𝒜.toOrientedMatroid L π ε →
        𝒜.IsStretchable := by
  refine ⟨h.imp fun _ hh => hh.trans (ext fun X => mem_affineCovectors_liftVectors),
    h.isRealizable hL, fun 𝒜 π ε hε => ?_⟩
  rw [𝒜.isStretchable_iff_isRealizable, hε.isRealizable_iff]
  exact h.isRealizable hL

end Stretchable

end LecturesOnPolytopes
