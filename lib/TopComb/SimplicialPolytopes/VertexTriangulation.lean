module

public import TopComb.EquivariantTriangulation.CWStructure
public import TopComb.Nerve.Polyhedron
public import TopComb.Polytope.Triangulation
public import TopComb.Subdivisions.Regular

/-!
# Triangulations of the boundary of a polytope on its vertices

* `TopComb.SimplicialPolytopes.ofIsTriangulation`: the geometric simplicial complex of a
  triangulation of a point configuration.
* `TopComb.SimplicialPolytopes.exists_triangulation_extremePoints`: each polytope has a
  triangulation whose vertices are vertices of the polytope.
* `TopComb.SimplicialPolytopes.frontierComplex P T`: the faces of `T` that lie in proper faces of
  `P`. If `T` is a triangulation of a polytope `P` with interior points, then they triangulate the
  frontier of `P` (`TopComb.SimplicialPolytopes.space_frontierComplex`).
* `TopComb.SimplicialPolytopes.nonempty_poly_homeomorph_space`: the polyhedron of the abstract
  complex of a finite geometric simplicial complex is homeomorphic to its space.
* `TopComb.SimplicialPolytopes.nonempty_frontier_homeomorph_sphere`: the frontier of a bounded
  convex set with interior points in `ℝ^d` is homeomorphic to the unit sphere.
-/

@[expose] public section

open Set TopComb.Polytope

namespace TopComb.SimplicialPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

section OfTriangulation

open TopComb.Subdivisions

variable [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {p : ι ↪ E}

/-- The geometric simplicial complex of a triangulation of a point configuration. -/
def ofIsTriangulation (S : Subdivision p) (hS : S.IsTriangulation) :
    Geometry.SimplicialComplex ℝ E where
  faces := {σ | ∃ C ∈ S.cells, C.map p = σ}
  isRelLowerSet_faces := by
    rintro σ ⟨C, hC, rfl⟩
    refine ⟨(S.nonempty hC).map, fun τ hτ hne => ?_⟩
    obtain ⟨D, hD, rfl⟩ := Finset.subset_map_iff.mp hτ
    exact ⟨D, hS.mem_of_subset hC hD (Finset.map_nonempty.mp hne), rfl⟩
  indep := by
    rintro σ ⟨C, hC, rfl⟩
    have h1 : AffineIndependent ℝ ((↑) : p '' (C : Set ι) → E) := by
      rw [← affineIndependent_equiv (Equiv.Set.image p C p.injective)]
      exact hS C hC
    rwa [← Finset.coe_map] at h1
  inter_subset_convexHull := by
    classical
    rintro σ τ ⟨C, hC, rfl⟩ ⟨D, hD, rfl⟩ x ⟨hx, hx'⟩
    rw [Finset.coe_map] at hx hx' ⊢
    rw [Finset.coe_map]
    obtain ⟨w, hw, hwC⟩ := mem_convexHull_image_iff.mp hx
    obtain ⟨w', hw', hwD⟩ := mem_convexHull_image_iff.mp hx'
    obtain rfl := hS.isRep_unique hC hD hw hwC hw' hwD
    rw [← image_inter p.injective, ← Finset.coe_inter]
    exact mem_convexHull_image_iff.mpr
      ⟨w, hw, fun i hi => Finset.mem_inter.mpr ⟨hwC i hi, hwD i hi⟩⟩

theorem space_ofIsTriangulation (S : Subdivision p) (hS : S.IsTriangulation) :
    (ofIsTriangulation S hS).space = convexHull ℝ (range p) := by
  refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨σ, ⟨C, -, rfl⟩, hxσ⟩ := (ofIsTriangulation S hS).mem_space_iff.mp hx
    rw [Finset.coe_map] at hxσ
    exact convexHull_mono (image_subset_range p C) hxσ
  · obtain ⟨C, hC, hxC⟩ := S.exists_mem hx
    refine (ofIsTriangulation S hS).mem_space_iff.mpr ⟨C.map p, ⟨C, hC, rfl⟩, ?_⟩
    rwa [Finset.coe_map]

/-- **Triangulations without additional vertices.** Each polytope has a finite triangulation whose
vertices are vertices of the polytope. -/
theorem exists_triangulation_extremePoints (hP : Convex.IsPolytope P) :
    ∃ T : Geometry.SimplicialComplex ℝ E, T.faces.Finite ∧ T.space = P ∧
      ∀ σ ∈ T.faces, (σ : Set E) ⊆ P.extremePoints ℝ := by
  have := hP.extremePoints_finite.fintype
  let p : P.extremePoints ℝ ↪ E := Function.Embedding.subtype _
  obtain ⟨S, -, hS⟩ := exists_isRegular_isTriangulation p
  refine ⟨ofIsTriangulation S hS, ?_, ?_, ?_⟩
  · exact (toFinite S.cells).image fun C => C.map p
  · rw [space_ofIsTriangulation]
    have h1 := Convex.IsFace.eq_convexHull_extremePoints hP (IsExposed.refl P)
    rw [inter_eq_left.mpr extremePoints_subset] at h1
    exact (congrArg _ Subtype.range_coe).trans h1.symm
  · rintro σ ⟨C, -, rfl⟩ x hx
    obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    exact v.2

end OfTriangulation

/-! ### The complex of the frontier -/

/-- The subcomplex of the faces of `T` that lie in proper faces of `P`. -/
def frontierComplex (P : Set E) (T : Geometry.SimplicialComplex ℝ E) :
    Geometry.SimplicialComplex ℝ E where
  faces := {σ | σ ∈ T.faces ∧ ∃ G, Convex.IsFace P G ∧ G ≠ P ∧ (σ : Set E) ⊆ G}
  isRelLowerSet_faces := by
    rintro σ ⟨hσ, G, hG, hGP, hσG⟩
    exact ⟨T.nonempty_of_mem_faces hσ, fun τ hτ hne =>
      ⟨T.down_closed hσ hτ hne, G, hG, hGP, (Finset.coe_subset.mpr hτ).trans hσG⟩⟩
  indep hσ := T.indep hσ.1
  inter_subset_convexHull hσ hτ := T.inter_subset_convexHull hσ.1 hτ.1

theorem mem_frontierComplex {T : Geometry.SimplicialComplex ℝ E} {σ : Finset E} :
    σ ∈ (frontierComplex P T).faces ↔
      σ ∈ T.faces ∧ ∃ G, Convex.IsFace P G ∧ G ≠ P ∧ (σ : Set E) ⊆ G := Iff.rfl

/-- Each frontier point of a closed convex set with interior points lies in a proper face. -/
theorem exists_isFace_of_mem_frontier (hconv : Convex ℝ P) (hclosed : IsClosed P)
    (hint : (interior P).Nonempty) {x : E} (hx : x ∈ frontier P) :
    ∃ G, Convex.IsFace P G ∧ G ≠ P ∧ x ∈ G := by
  rw [hclosed.frontier_eq] at hx
  obtain ⟨l, hl⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hx.2
  have hle : ∀ y ∈ P, l y ≤ l x := by
    have h1 : P ⊆ closure (interior P) := by
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]
      exact subset_closure
    have h2 : closure (interior P) ⊆ {y | l y ≤ l x} :=
      closure_minimal (fun y hy => (hl y hy).le) (isClosed_le l.continuous continuous_const)
    exact h1.trans h2
  refine ⟨{y ∈ P | ∀ z ∈ P, l z ≤ l y}, fun _ => ⟨l, rfl⟩, fun h => ?_, hx.1, hle⟩
  obtain ⟨y, hy⟩ := hint
  have h1 : y ∈ {y ∈ P | ∀ z ∈ P, l z ≤ l y} := h.symm ▸ interior_subset hy
  exact (hl y hy).not_ge (h1.2 x hx.1)

/-- A proper face of a set contains no interior points of the set. -/
theorem notMem_interior_of_isFace {G : Set E} (hG : Convex.IsFace P G) (hGP : G ≠ P) {x : E}
    (hx : x ∈ G) : x ∉ interior P := by
  intro hint
  obtain ⟨l, hl⟩ := hG ⟨x, hx⟩
  obtain ⟨-, hmax⟩ : x ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x} := hl ▸ hx
  refine hGP (hG.subset.antisymm fun y hy => ?_)
  rw [hl]
  refine ⟨hy, fun z hz => (hmax z hz).trans ?_⟩
  -- the segment from `y` to `x` can be extended beyond `x`
  have h1 : Filter.Tendsto (fun t : ℝ => x + t • (x - y)) (nhdsWithin 0 (Ioi 0)) (nhds x) := by
    have h2 : Continuous fun t : ℝ => x + t • (x - y) := by fun_prop
    have h3 := h2.tendsto 0
    rw [zero_smul, add_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((h1.eventually (mem_interior_iff_mem_nhds.mp hint)).and
    self_mem_nhdsWithin).exists
  have h2 := hmax _ ht
  rw [map_add, map_smul, map_sub, smul_eq_mul] at h2
  by_contra h3
  have := mul_pos (show 0 < t from ht0) (sub_pos.mpr (not_le.mp h3))
  linarith

/-- **A triangulation of a polytope induces a triangulation of the frontier.** -/
theorem space_frontierComplex {T : Geometry.SimplicialComplex ℝ E} (hconv : Convex ℝ P)
    (hclosed : IsClosed P) (hint : (interior P).Nonempty) (hT : T.space = P) :
    (frontierComplex P T).space = frontier P := by
  refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨σ, ⟨-, G, hG, hGP, hσG⟩, hxσ⟩ := (frontierComplex P T).mem_space_iff.mp hx
    have hxG : x ∈ G := convexHull_min hσG (hG.convex hconv) hxσ
    rw [hclosed.frontier_eq]
    exact ⟨hG.subset hxG, notMem_interior_of_isFace hG hGP hxG⟩
  · obtain ⟨G, hG, hGP, hxG⟩ := exists_isFace_of_mem_frontier hconv hclosed hint hx
    subst hT
    rw [← Triangulation.space_restrict hconv hG] at hxG
    obtain ⟨σ, ⟨hσ, hσG⟩, hxσ⟩ := (Triangulation.restrict T G).mem_space_iff.mp hxG
    exact (frontierComplex T.space T).mem_space_iff.mpr ⟨σ, ⟨hσ, G, hG, hGP, hσG⟩, hxσ⟩

/-! ### Homeomorphisms -/

/-- The polyhedron of the abstract complex of a finite geometric simplicial complex is homeomorphic
to the space of the geometric complex. -/
theorem nonempty_poly_homeomorph_space (T : Geometry.SimplicialComplex ℝ E)
    (hT : T.faces.Finite) : Nonempty (Nerve.Poly T.toPreAbstractSimplicialComplex ≃ₜ T.space) := by
  classical
  let V := {v : E // {v} ∈ T.faces}
  have : Finite V := (hT.preimage Finset.singleton_injective.injOn).to_subtype
  let p : V ↪ E := Function.Embedding.subtype _
  obtain ⟨e, -⟩ := EquivariantTriangulation.exists_realization_homeomorph T p (fun v => v.2)
    fun x hx => ⟨⟨x, hx⟩, rfl⟩
  set A := EquivariantTriangulation.vertexScheme T p fun v => v.2 with hA
  have h1 : A.toPreAbstractSimplicialComplex.map p = T.toPreAbstractSimplicialComplex := by
    refine SetLike.ext fun σ => ?_
    rw [PreAbstractSimplicialComplex.mem_map_iff]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      rw [← Finset.map_eq_image]
      exact hτ
    · intro hσ
      have h2 : ∀ v ∈ σ, v ∈ range p := fun v hv =>
        ⟨⟨v, T.down_closed hσ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)⟩,
          rfl⟩
      have h3 : (σ : Set E) ⊆ p '' univ := by
        rw [image_univ]
        exact h2
      obtain ⟨τ, -, rfl⟩ := Finset.subset_set_image_iff.mp h3
      refine ⟨τ, ?_, rfl⟩
      rw [← Finset.map_eq_image] at hσ
      exact hσ
  exact ⟨(Nerve.congrHomeomorph h1.symm).trans
    ((Nerve.relabelHomeomorph A.toPreAbstractSimplicialComplex p).symm.trans
      ((Nerve.realizationHomeomorph A).symm.trans e))⟩

/-- The frontier of a bounded convex set with interior points is homeomorphic to the unit sphere of
the space. -/
theorem nonempty_frontier_homeomorph_sphere (hconv : Convex ℝ P) (hint : (interior P).Nonempty)
    (hb : Bornology.IsBounded P) : Nonempty (frontier P ≃ₜ Metric.sphere (0 : E) 1) := by
  obtain ⟨h, -, -, hfr⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hint hb
  exact ⟨(h.image _).trans (Homeomorph.setCongr hfr)⟩

end TopComb.SimplicialPolytopes
