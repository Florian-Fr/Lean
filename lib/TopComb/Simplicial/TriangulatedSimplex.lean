module

public import TopComb.FairDivision.Pseudomanifold

/-!
# Simplices triangulated by faces of a larger complex

`K` is a finite geometric simplicial complex in a real vector space and `Δ` a convex set with
barycentric coordinates, that is, a simplex of dimension `k` with a bijective affine
parametrization by the standard simplex (`TopComb.SimplexCoords`). If the faces of `K` that are
contained in `Δ` cover `Δ`, then they form a triangulation of `Δ`, and the results on geometric
triangulations of the standard simplex apply: a face of `k` vertices that lies in a facet of `Δ`
is contained in exactly one face of `k + 1` vertices in `Δ`
(`TopComb.SimplexCoords.exists_unique_facet`), and any other face of `k` vertices in `Δ` is contained
in exactly two (`TopComb.SimplexCoords.exists_two_facets`).

This is the local input of path-following arguments that change the dimension.
-/

@[expose] public section

noncomputable section

open Set TopComb.FairDivision

namespace TopComb

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Barycentric coordinates on the set `Δ`: a map to the standard simplex of dimension `k` whose
inverse is the restriction of an affine map. -/
structure SimplexCoords (k : ℕ) (Δ : Set E) where
  /-- The affine parametrization of `Δ`. -/
  param : (Fin (k + 1) → ℝ) →ᵃ[ℝ] E
  /-- The barycentric coordinates. -/
  coord : E → Fin (k + 1) → ℝ
  param_mem : ∀ w ∈ simplex (Fin (k + 1)), param w ∈ Δ
  coord_param : ∀ w ∈ simplex (Fin (k + 1)), coord (param w) = w
  coord_mem : ∀ x ∈ Δ, coord x ∈ simplex (Fin (k + 1))
  param_coord : ∀ x ∈ Δ, param (coord x) = x

namespace SimplexCoords

variable {k : ℕ} {Δ : Set E} (c : SimplexCoords k Δ)

theorem injOn_coord : InjOn c.coord Δ := fun x hx y hy h => by
  rw [← c.param_coord x hx, h, c.param_coord y hy]

theorem convexHull_eq {A : Set E} (hA : A ⊆ Δ) :
    convexHull ℝ A = c.param '' convexHull ℝ (c.coord '' A) := by
  rw [AffineMap.image_convexHull, image_image]
  congr 1
  exact (EqOn.image_eq (fun x hx => c.param_coord x (hA hx)) |>.trans (image_id' A)).symm

theorem convexHull_coord_subset {A : Set E} (hA : A ⊆ Δ) :
    convexHull ℝ (c.coord '' A) ⊆ simplex (Fin (k + 1)) :=
  convexHull_min (by rintro _ ⟨x, hx, rfl⟩; exact c.coord_mem x (hA hx)) (convex_simplex _)

theorem coord_mem_convexHull {A : Set E} (hA : A ⊆ Δ) {x : E} (hx : x ∈ convexHull ℝ A) :
    c.coord x ∈ convexHull ℝ (c.coord '' A) := by
  rw [c.convexHull_eq hA] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  rwa [c.coord_param z (c.convexHull_coord_subset hA hz)]

open Classical in
/-- The faces of `K` contained in `Δ`, in barycentric coordinates. -/
def pullback (K : Geometry.SimplicialComplex ℝ E) :
    Geometry.SimplicialComplex ℝ (Fin (k + 1) → ℝ) where
  faces := {s | ∃ σ ∈ K.faces, (σ : Set E) ⊆ Δ ∧ σ.image c.coord = s}
  isRelLowerSet_faces := by
    rintro _ ⟨σ, hσ, hσΔ, rfl⟩
    refine ⟨(K.nonempty_of_mem_faces hσ).image _, fun t ht hne => ?_⟩
    obtain ⟨τ, hτ, rfl⟩ := Finset.subset_image_iff.1 ht
    exact ⟨τ, K.down_closed hσ hτ (Finset.image_nonempty.1 hne),
      (Finset.coe_subset.2 hτ).trans hσΔ, rfl⟩
  indep := by
    rintro _ ⟨σ, hσ, hσΔ, rfl⟩
    refine AffineIndependent.of_comp c.param ?_
    have hmem : ∀ v : (σ.image c.coord : Finset _), c.param v ∈ σ := by
      rintro ⟨v, hv⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
      rwa [c.param_coord x (hσΔ hx)]
    have hinj : Function.Injective
        fun v : (σ.image c.coord : Finset _) => (⟨c.param v, hmem v⟩ : σ) := by
      rintro ⟨v, hv⟩ ⟨w, hw⟩ h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw
      have h' : c.param (c.coord x) = c.param (c.coord y) := congrArg Subtype.val h
      rw [c.param_coord x (hσΔ hx), c.param_coord y (hσΔ hy)] at h'
      simp [h']
    exact (K.indep hσ).comp_embedding ⟨_, hinj⟩
  inter_subset_convexHull := by
    rintro _ _ ⟨σ, hσ, hσΔ, rfl⟩ ⟨τ, hτ, hτΔ, rfl⟩ x ⟨hx, hx'⟩
    rw [Finset.coe_image] at hx hx'
    have hxΔ := c.convexHull_coord_subset hσΔ hx
    have hint := K.inter_subset_convexHull hσ hτ
      ⟨c.convexHull_eq hσΔ ▸ mem_image_of_mem _ hx, c.convexHull_eq hτΔ ▸ mem_image_of_mem _ hx'⟩
    have h := c.coord_mem_convexHull (inter_subset_left.trans hσΔ) hint
    rw [c.coord_param x hxΔ] at h
    refine convexHull_mono ?_ h
    rw [Finset.coe_image, Finset.coe_image]
    exact image_inter_subset _ _ _

variable {c} {K : Geometry.SimplicialComplex ℝ E}

theorem finite_pullback (hfin : K.faces.Finite) : (c.pullback K).faces.Finite := by
  classical
  refine (hfin.image fun σ => σ.image c.coord).subset ?_
  rintro _ ⟨σ, hσ, -, rfl⟩
  exact ⟨σ, hσ, by congr⟩

/-- If the faces of `K` in `Δ` cover `Δ`, they form a triangulation. -/
theorem space_pullback
    (hΔ : ∀ x ∈ Δ, ∃ σ ∈ K.faces, (σ : Set E) ⊆ Δ ∧ x ∈ convexHull ℝ (σ : Set E)) :
    (c.pullback K).space = simplex (Fin (k + 1)) := by
  classical
  ext w
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨_, ⟨σ, -, hσΔ, rfl⟩, hw⟩
    rw [Finset.coe_image] at hw
    exact c.convexHull_coord_subset hσΔ hw
  · intro hw
    obtain ⟨σ, hσ, hσΔ, hx⟩ := hΔ _ (c.param_mem w hw)
    refine ⟨_, ⟨σ, hσ, hσΔ, rfl⟩, ?_⟩
    rw [Finset.coe_image, ← c.coord_param w hw]
    exact c.coord_mem_convexHull hσΔ hx

/-- A face of `K` in the `k`-dimensional simplex `Δ` has at most `k + 1` vertices. -/
theorem card_le (c : SimplexCoords k Δ)
    (hΔ : ∀ x ∈ Δ, ∃ σ ∈ K.faces, (σ : Set E) ⊆ Δ ∧ x ∈ convexHull ℝ (σ : Set E))
    {σ : Finset E} (hσ : σ ∈ K.faces) (hσΔ : (σ : Set E) ⊆ Δ) : σ.card ≤ k + 1 := by
  classical
  rw [← Finset.card_image_of_injOn (c.injOn_coord.mono hσΔ)]
  simpa using card_le_of_supportedIn (space_pullback (c := c) hΔ) (I := Finset.univ)
    ⟨σ, hσ, hσΔ, by congr⟩ fun v _ i hi => absurd (Finset.mem_univ i) hi

/-- A face of `K` in a facet of the `k`-dimensional simplex `Δ` has at most `k` vertices. -/
theorem card_le_of_coord (c : SimplexCoords k Δ)
    (hΔ : ∀ x ∈ Δ, ∃ σ ∈ K.faces, (σ : Set E) ⊆ Δ ∧ x ∈ convexHull ℝ (σ : Set E))
    {σ : Finset E} (hσ : σ ∈ K.faces) (hσΔ : (σ : Set E) ⊆ Δ) {i : Fin (k + 1)}
    (hi : ∀ v ∈ σ, c.coord v i = 0) : σ.card ≤ k := by
  classical
  rw [← Finset.card_image_of_injOn (c.injOn_coord.mono hσΔ)]
  refine (card_le_of_supportedIn (space_pullback (c := c) hΔ) (I := Finset.univ.erase i)
    ⟨σ, hσ, hσΔ, by congr⟩ fun v hv j hj => ?_).trans (by simp)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
  obtain rfl : j = i := by simpa using hj
  exact hi x hx

open Classical in
theorem image_mem_incidentFacets {ρ σ : Finset E} (hρΔ : (ρ : Set E) ⊆ Δ) (hσ : σ ∈ K.faces)
    (hσΔ : (σ : Set E) ⊆ Δ) :
    σ.image c.coord ∈ (c.pullback K).toPreAbstractSimplicialComplex.incidentFacets k
      (ρ.image c.coord) ↔ ρ ⊆ σ ∧ σ.card = k + 1 := by
  rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff,
    Finset.card_image_of_injOn (c.injOn_coord.mono hσΔ)]
  refine ⟨fun h => ⟨fun x hx => ?_, h.2.2⟩, fun h => ⟨⟨σ, hσ, hσΔ, by congr⟩,
    Finset.image_subset_image h.1, h.2⟩⟩
  obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 (h.2.1 (Finset.mem_image_of_mem _ hx))
  exact c.injOn_coord (hσΔ hy) (hρΔ hx) hxy ▸ hy

open Classical in
theorem mem_incidentFacets_iff_exists {ρ : Finset E} (hρΔ : (ρ : Set E) ⊆ Δ)
    {s : Finset (Fin (k + 1) → ℝ)} :
    s ∈ (c.pullback K).toPreAbstractSimplicialComplex.incidentFacets k (ρ.image c.coord) ↔
      ∃ σ ∈ K.faces, (σ : Set E) ⊆ Δ ∧ ρ ⊆ σ ∧ σ.card = k + 1 ∧ σ.image c.coord = s := by
  constructor
  · intro h
    obtain ⟨σ, hσ, hσΔ, rfl⟩ := (PreAbstractSimplicialComplex.mem_incidentFacets_iff.1 h).1
    have h' := (image_mem_incidentFacets hρΔ hσ hσΔ).1 (by convert h)
    exact ⟨σ, hσ, hσΔ, h'.1, h'.2, by congr⟩
  · rintro ⟨σ, hσ, hσΔ, h1, h2, rfl⟩
    exact (image_mem_incidentFacets hρΔ hσ hσΔ).2 ⟨h1, h2⟩

theorem image_coord_injective {σ τ : Finset E} [DecidableEq (Fin (k + 1) → ℝ)]
    (hσΔ : (σ : Set E) ⊆ Δ) (hτΔ : (τ : Set E) ⊆ Δ) (h : σ.image c.coord = τ.image c.coord) :
    σ = τ := by
  have h' := congrArg (fun s : Finset (Fin (k + 1) → ℝ) => (s : Set (Fin (k + 1) → ℝ))) h
  simp only [Finset.coe_image] at h'
  exact Finset.coe_injective ((c.injOn_coord.image_eq_image_iff hσΔ hτΔ).1 h')

open Classical in
theorem isRidge_image {ρ : Finset E} (hρ : ρ ∈ K.faces) (hρΔ : (ρ : Set E) ⊆ Δ)
    (hcard : ρ.card = k) :
    (c.pullback K).toPreAbstractSimplicialComplex.IsRidge k (ρ.image c.coord) :=
  PreAbstractSimplicialComplex.isRidge_iff.2 ⟨⟨ρ, hρ, hρΔ, by congr⟩, by
    rw [Finset.card_image_of_injOn (c.injOn_coord.mono hρΔ), hcard]⟩

open Classical in
theorem one_le_encard (hfin : K.faces.Finite)
    (hΔ : ∀ x ∈ Δ, ∃ σ ∈ K.faces, (σ : Set E) ⊆ Δ ∧ x ∈ convexHull ℝ (σ : Set E))
    {ρ : Finset E} (hρ : ρ ∈ K.faces) (hρΔ : (ρ : Set E) ⊆ Δ) :
    1 ≤ ((c.pullback K).toPreAbstractSimplicialComplex.incidentFacets k
      (ρ.image c.coord)).encard := by
  obtain ⟨τ, hτ, hρτ, -, hcard⟩ := exists_face_card_eq_of_supportedIn (finite_pullback hfin)
    (space_pullback hΔ) Finset.univ (t := ρ.image c.coord) ⟨ρ, hρ, hρΔ, by congr⟩
    (fun v _ i hi => absurd (Finset.mem_univ i) hi)
  exact Set.one_le_encard_iff_nonempty.2 ⟨τ, PreAbstractSimplicialComplex.mem_incidentFacets_iff.2
    ⟨hτ, hρτ, by simpa using hcard⟩⟩

/-- A face with `k` vertices that lies in a facet of the triangulated `k`-dimensional simplex `Δ` is
contained in exactly one face of `Δ` with `k + 1` vertices. -/
theorem exists_unique_facet (c : SimplexCoords k Δ) (hfin : K.faces.Finite)
    (hΔ : ∀ x ∈ Δ, ∃ σ ∈ K.faces, (σ : Set E) ⊆ Δ ∧ x ∈ convexHull ℝ (σ : Set E))
    {ρ : Finset E} (hρ : ρ ∈ K.faces) (hρΔ : (ρ : Set E) ⊆ Δ) (hcard : ρ.card = k)
    {i : Fin (k + 1)} (hi : ∀ v ∈ ρ, c.coord v i = 0) :
    ∃ σ, ∀ τ, (τ ∈ K.faces ∧ (τ : Set E) ⊆ Δ ∧ ρ ⊆ τ ∧ τ.card = k + 1) ↔ τ = σ := by
  classical
  have hle := encard_incidentFacets_le_one_of_coord (space_pullback (c := c) hΔ)
    (ρ := ρ.image c.coord) (PreAbstractSimplicialComplex.isRidge_iff.1
      (isRidge_image hρ hρΔ hcard)).1 (PreAbstractSimplicialComplex.isRidge_iff.1
      (isRidge_image hρ hρΔ hcard)).2 (c := i) (by
        intro v hv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
        exact hi x hx)
  obtain ⟨s, hs⟩ := Set.encard_eq_one.1 (le_antisymm hle (one_le_encard hfin hΔ hρ hρΔ))
  obtain ⟨σ, hσ, hσΔ, hρσ, hσc, rfl⟩ := (mem_incidentFacets_iff_exists hρΔ).1
    (hs ▸ Set.mem_singleton s)
  refine ⟨σ, fun τ => ⟨fun ⟨h1, h2, h3, h4⟩ => ?_, by rintro rfl; exact ⟨hσ, hσΔ, hρσ, hσc⟩⟩⟩
  have := (image_mem_incidentFacets (c := c) hρΔ h1 h2).2 ⟨h3, h4⟩
  rw [hs] at this
  exact image_coord_injective h2 hσΔ this

/-- A face with `k` vertices of the triangulated `k`-dimensional simplex `Δ` that does not lie in a
facet of `Δ` is contained in exactly two faces of `Δ` with `k + 1` vertices. -/
theorem exists_two_facets (c : SimplexCoords k Δ) (hfin : K.faces.Finite)
    (hΔ : ∀ x ∈ Δ, ∃ σ ∈ K.faces, (σ : Set E) ⊆ Δ ∧ x ∈ convexHull ℝ (σ : Set E))
    {ρ : Finset E} (hρ : ρ ∈ K.faces) (hρΔ : (ρ : Set E) ⊆ Δ) (hcard : ρ.card = k)
    (hi : ∀ i, ∃ v ∈ ρ, c.coord v i ≠ 0) :
    ∃ σ σ', σ ≠ σ' ∧
      ∀ τ, (τ ∈ K.faces ∧ (τ : Set E) ⊆ Δ ∧ ρ ⊆ τ ∧ τ.card = k + 1) ↔ τ = σ ∨ τ = σ' := by
  classical
  have hle := encard_incidentFacets_le_two (space_pullback (c := c) hΔ)
    (isRidge_image hρ hρΔ hcard)
  have hne : ((c.pullback K).toPreAbstractSimplicialComplex.incidentFacets k
      (ρ.image c.coord)).encard ≠ 1 := fun h => by
    obtain ⟨i, h'⟩ := exists_coord_eq_zero_of_isBoundaryRidge (finite_pullback hfin)
      (space_pullback (c := c) hΔ)
      (PreAbstractSimplicialComplex.isBoundaryRidge_iff.2 ⟨isRidge_image hρ hρΔ hcard, h⟩)
    obtain ⟨v, hv, hvi⟩ := hi i
    exact hvi (h' _ (Finset.mem_image_of_mem _ hv))
  have h1 := one_le_encard (c := c) hfin hΔ hρ hρΔ
  have h2 : ((c.pullback K).toPreAbstractSimplicialComplex.incidentFacets k
      (ρ.image c.coord)).encard = 2 := by
    refine le_antisymm hle ?_
    have := Order.add_one_le_of_lt (lt_of_le_of_ne h1 hne.symm)
    rwa [one_add_one_eq_two] at this
  obtain ⟨s, s', hss, hs⟩ := Set.encard_eq_two.1 h2
  obtain ⟨σ, hσ, hσΔ, hρσ, hσc, rfl⟩ := (mem_incidentFacets_iff_exists hρΔ).1
    (hs ▸ Set.mem_insert s _)
  obtain ⟨σ', hσ', hσΔ', hρσ', hσc', rfl⟩ := (mem_incidentFacets_iff_exists hρΔ).1
    (hs ▸ Set.mem_insert_of_mem _ (Set.mem_singleton s'))
  refine ⟨σ, σ', fun h => hss (by rw [h]), fun τ => ⟨fun ⟨h1, h2, h3, h4⟩ => ?_, ?_⟩⟩
  · have := (image_mem_incidentFacets (c := c) hρΔ h1 h2).2 ⟨h3, h4⟩
    rw [hs] at this
    exact this.imp (image_coord_injective h2 hσΔ) (image_coord_injective h2 hσΔ')
  · rintro (rfl | rfl)
    · exact ⟨hσ, hσΔ, hρσ, hσc⟩
    · exact ⟨hσ', hσΔ', hρσ', hσc'⟩

end SimplexCoords

end TopComb
