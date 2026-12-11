module

public import TopComb.PLMfd.Derived
public import TauCeti.Analysis.Convex.SimplicialComplex.CommonSubdivision
public import TauCeti.Analysis.Convex.Intrinsic
public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
public import TauCeti.Analysis.Convex.SimplicialComplex.Relative

@[expose] public section

/-!
# Affine maps become simplicial after subdivision

This is the range side of RS 2.14 for an affine map, as needed by Lemma CYL (the simplicial
collapse of a cylindrical complex onto its top).

**Main theorem** (`TopComb.exists_isSubdivision_simplicial_of_affine`, and
`TopComb.exists_isSubdivision_simplicial_of_linear` for a continuous affine map). For a finite
complex `K` in `E` and an affine map `π : E → F` (finite-dimensional), there are a finite
subdivision `K'` of `K` and a triangulation `K₀` of `π |K|` such that `π` maps the vertex set of
every simplex of `K'` onto the vertex set of a simplex of `K₀`. So `π` is simplicial from `K'` to
`K₀`.

**Proof.**
1. *Target.* `K₀₀` triangulates `π |K|` with every `π σ` (`σ ∈ K`) a subcomplex
   (`TopComb.IsCompactPolyhedron.exists_triangulation`). Hence a simplex of `K₀₀` whose open
   simplex meets `π σ` lies in `π σ`.
2. *Cells.* `C = σ ∩ π⁻¹ τ`, for `σ ∈ K` and `τ ∈ K₀₀` with `ri σ ∩ π⁻¹ (ri τ) ≠ ∅`. Then
   `ri C = ri σ ∩ π⁻¹ (ri τ)` (`TopComb.intrinsicInterior_inter_preimage`). This gives that
   distinct cells have disjoint intrinsic interiors and that their frontiers are covered by
   smaller cells, through carriers.
3. *Points.* `p(C) ∈ ri C` with `π p(C) = b τ`, the centroid of `τ`
   (`TopComb.exists_mem_intrinsicInterior_inter_preimage_eq`, which uses `τ ⊆ π σ`).
4. *Subdivide.* TauCeti's `exists_subdivision` with the prescribed points gives `K'`, and
   `isSubdivision_of_cells` shows it is a finite subdivision of `K`.
5. *Chains.* Every vertex of a simplex `s` of `K'` is a point `p(C_v)`. For an edge `{v, w}` of
   `s`, the cell containing it is `C_v` or `C_w`, so the targets `τ_v, τ_w` are comparable.
6. *Image.* `π s = {b τ_v}` is the simplex of a chain in the derived subdivision
   `K₀ = TopComb.derived K₀₀ _ b`.

The relative-interior facts are proved with segment arguments
(`TopComb.eventually_add_smul_sub_mem`, `TopComb.mem_intrinsicInterior_of_mem_openSegment`) from
TauCeti's `eventually_add_smul_mem_of_mem_intrinsicInterior` and
`intrinsicInterior_mono_of_inter_intrinsicInterior_nonempty`.

`TopComb.IsSubdivision.triangulates_subcomplexIn` records that the subcomplexes of `K` stay
triangulated in `K'`. This is the form Lemma CYL needs once `K` has been adapted to given
subpolyhedra.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  2.14–2.16.
* R. T. Rockafellar, *Convex Analysis*, Princeton (1970), Theorems 6.5 and 6.7.
-/

noncomputable section

open Set Geometry TauCeti Filter Topology

namespace TopComb

section Segment

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- From an intrinsic interior point `x` of `S`, a small step away from a point `y ∈ S` stays
in `S`. -/
theorem eventually_add_smul_sub_mem {S : Set V} {x y : V} (hx : x ∈ intrinsicInterior ℝ S)
    (hy : y ∈ S) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), x + ε • (x - y) ∈ S := by
  have hv : x - y ∈ (affineSpan ℝ S).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hx) hy
  exact (eventually_add_smul_mem_of_mem_intrinsicInterior hx hv).filter_mono nhdsWithin_le_nhds

/-- `x` lies on the open segment from `y` to `x + ε • (x - y)`. -/
theorem lineMap_add_smul_sub {x y : V} {ε : ℝ} (hε : 0 < ε) :
    AffineMap.lineMap y (x + ε • (x - y)) (1 / (1 + ε)) = x := by
  rw [AffineMap.lineMap_apply_module']
  have h : (1 + ε) ≠ 0 := by positivity
  rw [show x + ε • (x - y) - y = (1 + ε) • (x - y) by module, smul_smul,
    show 1 / (1 + ε) * (1 + ε) = 1 by field_simp, one_smul]
  abel

theorem lineMap_mem_openSegment {x y : V} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    AffineMap.lineMap x y t ∈ openSegment ℝ x y := by
  rw [openSegment_eq_image_lineMap]
  exact ⟨t, ⟨ht0, ht1⟩, rfl⟩

/-- `x` lies on the open segment from `y` to `x + ε • (x - y)`. -/
theorem mem_openSegment_add_smul_sub {x y : V} {ε : ℝ} (hε : 0 < ε) :
    x ∈ openSegment ℝ y (x + ε • (x - y)) := by
  have := lineMap_mem_openSegment (x := y) (y := x + ε • (x - y)) (t := 1 / (1 + ε))
    (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
  rwa [lineMap_add_smul_sub hε] at this

theorem AffineMap.mem_openSegment_map (π : V →ᵃ[ℝ] W) {x y z : V} (h : x ∈ openSegment ℝ y z) :
    π x ∈ openSegment ℝ (π y) (π z) := by
  rw [openSegment_eq_image_lineMap] at h ⊢
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, ht, (AffineMap.apply_lineMap π y z t).symm⟩

/-- A point of an open segment from an intrinsic interior point to a point of a convex set is an
intrinsic interior point. -/
theorem mem_intrinsicInterior_of_mem_openSegment {S : Set V} (hS : Convex ℝ S) {z w x : V}
    (hz : z ∈ intrinsicInterior ℝ S) (hw : w ∈ S) (hx : x ∈ openSegment ℝ z w) :
    x ∈ intrinsicInterior ℝ S :=
  hS.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hz
    (subset_intrinsicClosure hw) hx

theorem affine_add_smul_sub (π : V →ᵃ[ℝ] W) (x y : V) (ε : ℝ) :
    π (x + ε • (x - y)) = π x + ε • (π x - π y) := by
  rw [add_comm x, ← vadd_eq_add, AffineMap.map_vadd, map_smul, ← vsub_eq_sub,
    AffineMap.linear_apply_vsub, vadd_eq_add, vsub_eq_sub, add_comm]

end Segment

/-! ### The cells `σ ∩ π⁻¹ τ` -/

section Cell

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ E] (π : E →ᵃ[ℝ] F) {S : Set E} {T : Set F}

/-- **The intrinsic interior of a cell `S ∩ π⁻¹ T`** (Rockafellar 6.5 and 6.7, in the form
needed here): if some point of `ri S` maps into `ri T`, then
`ri (S ∩ π⁻¹ T) = ri S ∩ π⁻¹ (ri T)`. -/
theorem intrinsicInterior_inter_preimage (hS : Convex ℝ S) (hT : Convex ℝ T)
    (h : ∃ z ∈ intrinsicInterior ℝ S, π z ∈ intrinsicInterior ℝ T) {x : E} :
    x ∈ intrinsicInterior ℝ (S ∩ π ⁻¹' T) ↔
      x ∈ intrinsicInterior ℝ S ∧ π x ∈ intrinsicInterior ℝ T := by
  obtain ⟨z, hzS, hzT⟩ := h
  have hC : Convex ℝ (S ∩ π ⁻¹' T) := hS.inter (hT.affine_preimage π)
  have hzC : z ∈ S ∩ π ⁻¹' T :=
    ⟨intrinsicInterior_subset hzS, show π z ∈ T from intrinsicInterior_subset hzT⟩
  constructor
  · intro hx
    refine ⟨intrinsicInterior_mono_of_inter_intrinsicInterior_nonempty hS inter_subset_left
      ⟨z, hzC, hzS⟩ hx, ?_⟩
    -- push `x` away from `z` inside the cell, then pull back along the image segment
    obtain ⟨ε, hεC, hε⟩ := ((eventually_add_smul_sub_mem hx hzC).and
      self_mem_nhdsWithin).exists
    have hε : (0 : ℝ) < ε := hε
    have hseg : π x ∈ openSegment ℝ (π z) (π (x + ε • (x - z))) :=
      AffineMap.mem_openSegment_map π (mem_openSegment_add_smul_sub hε)
    exact mem_intrinsicInterior_of_mem_openSegment hT hzT hεC.2 hseg
  · rintro ⟨hxS, hxT⟩
    obtain ⟨w, hw⟩ := (show (S ∩ π ⁻¹' T).Nonempty from ⟨z, hzC⟩).intrinsicInterior hC
    have hwC := intrinsicInterior_subset hw
    obtain ⟨ε, ⟨hεS, hεT⟩, hε⟩ := (((eventually_add_smul_sub_mem hxS hwC.1).and
      (eventually_add_smul_sub_mem hxT hwC.2)).and self_mem_nhdsWithin).exists
    have hε : (0 : ℝ) < ε := hε
    have hx' : x + ε • (x - w) ∈ S ∩ π ⁻¹' T :=
      ⟨hεS, by simp only [mem_preimage, affine_add_smul_sub]; exact hεT⟩
    have hseg : x ∈ openSegment ℝ w (x + ε • (x - w)) := mem_openSegment_add_smul_sub hε
    exact mem_intrinsicInterior_of_mem_openSegment hC hw hx' hseg

/-- **A prescribed image point.** If `T ⊆ π S`, a point of `ri S` maps into `ri T`, and
`y ∈ ri T`, then some point of `ri (S ∩ π⁻¹ T)` maps to `y`. -/
theorem exists_mem_intrinsicInterior_inter_preimage_eq (hS : Convex ℝ S) (hT : Convex ℝ T)
    (hTS : T ⊆ π '' S) (h : ∃ z ∈ intrinsicInterior ℝ S, π z ∈ intrinsicInterior ℝ T) {y : F}
    (hy : y ∈ intrinsicInterior ℝ T) :
    ∃ x ∈ intrinsicInterior ℝ (S ∩ π ⁻¹' T), π x = y := by
  obtain ⟨z₀, hz₀S, hz₀T⟩ := h
  have hC : Convex ℝ (S ∩ π ⁻¹' T) := hS.inter (hT.affine_preimage π)
  have hne : (S ∩ π ⁻¹' T).Nonempty :=
    ⟨z₀, intrinsicInterior_subset hz₀S, show π z₀ ∈ T from intrinsicInterior_subset hz₀T⟩
  obtain ⟨z, hz⟩ := hne.intrinsicInterior hC
  have hzC := intrinsicInterior_subset hz
  obtain ⟨ε, hεT, hε⟩ := ((eventually_add_smul_sub_mem hy hzC.2).and self_mem_nhdsWithin).exists
  have hε : (0 : ℝ) < ε := hε
  obtain ⟨c, hcS, hc⟩ := hTS hεT
  have hcC : c ∈ S ∩ π ⁻¹' T := ⟨hcS, by rw [mem_preimage, hc]; exact hεT⟩
  refine ⟨AffineMap.lineMap z c (1 / (1 + ε)), mem_intrinsicInterior_of_mem_openSegment hC hz hcC
    (lineMap_mem_openSegment (by positivity) (by rw [div_lt_one (by positivity)]; linarith)), ?_⟩
  rw [AffineMap.apply_lineMap, hc, lineMap_add_smul_sub hε]

end Cell

/-! ### The theorem -/

section Main

/-- In a complex, a face whose open simplex meets the simplex of a face `s` is a face of `s`. -/
theorem subset_of_mem_intrinsicInterior {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : SimplicialComplex ℝ V} {s t : Finset V} (hs : s ∈ L.faces) (ht : t ∈ L.faces) {x : V}
    (hxt : x ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set V)))
    (hxs : x ∈ convexHull ℝ (s : Set V)) : t ⊆ s := by
  obtain ⟨u, hu, hus, hxu⟩ :=
    SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior hs hxs
  rw [SimplicialComplex.eq_of_mem_intrinsicInterior ht hu hxt hxu]
  exact hus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]

/-- **An affine map becomes simplicial after subdivision** (RS 2.14, range side, for an affine
map). For a finite complex `K` and an affine map `π`, there are a finite subdivision `K'` of `K`
and a triangulation `K₀` of `π |K|` such that `π` maps the vertex set of every simplex of `K'`
onto the vertex set of a simplex of `K₀`; so `π` maps every simplex of `K'` affinely onto a
simplex of `K₀`. -/
theorem exists_isSubdivision_simplicial_of_affine {K : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) (π : E →ᵃ[ℝ] F) :
    ∃ (K' : SimplicialComplex ℝ E) (K₀ : SimplicialComplex ℝ F),
      K'.IsSubdivision K ∧ K'.faces.Finite ∧ Triangulates K₀ (π '' K.space) ∧
      ∀ s ∈ K'.faces, s.image π ∈ K₀.faces := by
  classical
  have : Finite K.faces := hK.to_subtype
  have hπc : Continuous π := π.continuous_of_finiteDimensional
  -- the target: a triangulation of `π |K|` in which every `π σ` is a subcomplex
  set X := π '' K.space with hXdef
  have hYX : ∀ σ : K.faces, π '' convexHull ℝ (σ : Set E) ⊆ X := fun σ =>
    image_mono (SimplicialComplex.convexHull_subset_space σ.2)
  have hY : ∀ σ : K.faces, IsCompactPolyhedron (π '' convexHull ℝ (σ : Set E)) := fun σ => by
    rw [π.image_convexHull, ← Finset.coe_image]
    exact isCompactPolyhedron_convexHull_finset _
  have hX : IsCompactPolyhedron X := by
    have : X = ⋃ σ : K.faces, π '' convexHull ℝ (σ : Set E) := by
      rw [hXdef, SimplicialComplex.space, image_iUnion₂, iUnion_subtype]
    rw [this]
    exact IsCompactPolyhedron.iUnion hY
  obtain ⟨K₀₀, hK₀₀, hsubc, -⟩ := hX.exists_triangulation (M := Empty) (F := ℝ)
    (f := Empty.elim) hY hYX (fun m => m.elim)
  have hadapt : ∀ σ ∈ K.faces, ∀ τ ∈ K₀₀.faces, ∀ y ∈ intrinsicInterior ℝ (convexHull ℝ
      (τ : Set F)), y ∈ π '' convexHull ℝ (σ : Set E) →
        convexHull ℝ (τ : Set F) ⊆ π '' convexHull ℝ (σ : Set E) := by
    intro σ hσ τ hτ y hyτ hyσ
    rw [← (hsubc ⟨σ, hσ⟩).2] at hyσ
    obtain ⟨t, ⟨ht, htY⟩, hyt⟩ := SimplicialComplex.mem_space_iff.1 hyσ
    exact (convexHull_mono (Finset.coe_subset.2
      (subset_of_mem_intrinsicInterior ht hτ hyτ hyt))).trans htY
  -- the cells `σ ∩ π⁻¹ τ`, for `σ ∈ K`, `τ ∈ K₀₀` with `ri σ ∩ π⁻¹ (ri τ) ≠ ∅`
  let S : Set (Finset E × Finset F) := {q | q.1 ∈ K.faces ∧ q.2 ∈ K₀₀.faces ∧
    ∃ z ∈ intrinsicInterior ℝ (convexHull ℝ (q.1 : Set E)),
      π z ∈ intrinsicInterior ℝ (convexHull ℝ (q.2 : Set F))}
  have : Finite S :=
    ((hK.prod hK₀₀.1).subset fun q (hq : q ∈ S) => ⟨hq.1, hq.2.1⟩).to_subtype
  let P : S → Set E := fun i =>
    convexHull ℝ (i.1.1 : Set E) ∩ π ⁻¹' convexHull ℝ (i.1.2 : Set F)
  have hPv : ∀ i, Convex ℝ (P i) := fun i =>
    (convex_convexHull ℝ _).inter ((convex_convexHull ℝ _).affine_preimage π)
  have hPc : ∀ i, IsCompact (P i) := fun i =>
    (i.1.1.finite_toSet.isCompact_convexHull ℝ).inter_right
      ((i.1.2.finite_toSet.isClosed_convexHull ℝ).preimage hπc)
  have hri' : ∀ (i : S) x, x ∈ intrinsicInterior ℝ (P i) ↔
      x ∈ intrinsicInterior ℝ (convexHull ℝ (i.1.1 : Set E)) ∧
        π x ∈ intrinsicInterior ℝ (convexHull ℝ (i.1.2 : Set F)) := fun i x =>
    intrinsicInterior_inter_preimage π (convex_convexHull ℝ _) (convex_convexHull ℝ _) i.2.2.2
  -- the prescribed points, over the centroids of the target simplices
  let b : Finset F → F := fun t => t.centroid ℝ id
  have hb : ∀ τ ∈ K₀₀.faces, b τ ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set F)) :=
    fun τ hτ => centroid_mem_intrinsicInterior hτ
  have hp : ∀ i : S, ∃ x ∈ intrinsicInterior ℝ (P i), π x = b i.1.2 := fun i => by
    obtain ⟨z, hz, hπz⟩ := i.2.2.2
    exact exists_mem_intrinsicInterior_inter_preimage_eq π (convex_convexHull ℝ _)
      (convex_convexHull ℝ _) (hadapt _ i.2.1 _ i.2.2.1 _ hπz
        (mem_image_of_mem _ (intrinsicInterior_subset hz))) i.2.2.2 (hb _ i.2.2.1)
  choose p hpP hpb using hp
  have hri : Pairwise fun i j => Disjoint (intrinsicInterior ℝ (P i))
      (intrinsicInterior ℝ (P j)) := by
    intro i j hij
    refine disjoint_left.2 fun x hxi hxj => hij ?_
    rw [hri'] at hxi hxj
    exact Subtype.ext (Prod.ext
      (SimplicialComplex.eq_of_mem_intrinsicInterior i.2.1 j.2.1 hxi.1 hxj.1)
      (SimplicialComplex.eq_of_mem_intrinsicInterior i.2.2.1 j.2.2.1 hxi.2 hxj.2))
  have hcar : ∀ i, ∀ x ∈ P i, ∃ j, x ∈ intrinsicInterior ℝ (P j) ∧ P j ⊆ P i := by
    intro i x hx
    obtain ⟨σ', hσ', hσ'σ, hxσ'⟩ :=
      SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior i.2.1 hx.1
    obtain ⟨τ', hτ', hτ'τ, hxτ'⟩ :=
      SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior i.2.2.1 hx.2
    exact ⟨⟨(σ', τ'), hσ', hτ', x, hxσ', hxτ'⟩, (hri' _ x).2 ⟨hxσ', hxτ'⟩,
      inter_subset_inter (convexHull_mono (Finset.coe_subset.2 hσ'σ))
        (preimage_mono (convexHull_mono (Finset.coe_subset.2 hτ'τ)))⟩
  have hfr : ∀ i, intrinsicFrontier ℝ (P i) ⊆ ⋃ (j) (_ : j ≠ i ∧ P j ⊆ P i), P j := fun i =>
    intrinsicFrontier_subset_iUnion_of_exists_mem_intrinsicInterior i (hPc i).isClosed (hcar i)
  obtain ⟨K', hK's, hK'P, hK'f, -⟩ := SimplicialComplex.exists_subdivision P hPc hPv p hpP
    (locallyFinite_of_finite P) hri hfr
  have hcov : ∀ x ∈ K.space, ∃ i, x ∈ P i := by
    intro x hx
    obtain ⟨σ, ⟨hσ, hxσ⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hx
    have hπx : π x ∈ K₀₀.space := by rw [hK₀₀.2]; exact mem_image_of_mem π hx
    obtain ⟨τ, ⟨hτ, hxτ⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hπx
    exact ⟨⟨(σ, τ), hσ, hτ, x, hxσ, hxτ⟩, intrinsicInterior_subset hxσ,
      show π x ∈ _ from intrinsicInterior_subset hxτ⟩
  obtain ⟨hK'K, hK'fin, -⟩ := SimplicialComplex.isSubdivision_of_cells (K := K) (M := K')
    (σ := fun i => i.1.1) (fun i => i.2.1) (fun i => inter_subset_left) hPv hcov hK's
    (fun i => (hK'P i).2) (fun s hs => let ⟨i, _, h⟩ := hK'f s hs; ⟨i, h⟩)
  -- the target complex: the derived subdivision of `K₀₀` at the centroids
  have hFs : ∀ t, t ∈ hK₀₀.1.toFinset ↔ t ∈ K₀₀.faces := fun t => hK₀₀.1.mem_toFinset
  refine ⟨K', derived hFs hb, hK'K, hK'fin, ⟨finite_faces_derived hFs hb,
    (isSubdivision_derived hFs hb).space_eq.trans hK₀₀.2⟩, fun s hs => ?_⟩
  -- every vertex of a simplex of `K'` is a prescribed point
  have hvert : ∀ v ∈ s, ∃ i, p i = v := fun v hv => by
    obtain ⟨i, hi, -⟩ := hK'f {v}
      (K'.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v))
    exact ⟨i, Finset.mem_singleton.1 hi⟩
  choose c hc using hvert
  have hpinj : ∀ i j, p i = p j → i = j := fun i j h => by
    by_contra hij
    exact disjoint_left.1 (hri hij) (hpP i) (h ▸ hpP j)
  have hτmem : ∀ v (hv : v ∈ s), π v ∈ intrinsicInterior ℝ
      (convexHull ℝ ((c v hv).1.2 : Set F)) := fun v hv => by
    have := ((hri' _ _).1 (hpP (c v hv))).2
    rwa [hc v hv] at this
  have hcomp : ∀ v (hv : v ∈ s) w (hw : w ∈ s), w ∈ P (c v hv) →
      (c w hw).1.2 ⊆ (c v hv).1.2 := fun v hv w hw hwP =>
    subset_of_mem_intrinsicInterior (c v hv).2.2.1 (c w hw).2.2.1 (hτmem w hw) hwP.2
  -- the target simplices of the vertices form a chain
  let ch : Finset (Finset F) := s.attach.image fun v => (c v.1 v.2).1.2
  have hch : IsChainIn hK₀₀.1.toFinset ch := by
    refine ⟨(Finset.attach_nonempty_iff.2 (K'.nonempty_of_mem_faces hs)).image _, ?_, ?_⟩
    · intro t ht
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 ht
      exact (hFs _).2 (c v.1 v.2).2.2.1
    · intro t ht u hu
      obtain ⟨⟨v, hv⟩, -, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨⟨w, hw⟩, -, rfl⟩ := Finset.mem_image.1 hu
      have he : ({v, w} : Finset E) ∈ K'.faces := K'.down_closed hs
        (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw)) (Finset.insert_nonempty _ _)
      obtain ⟨j, hj, hjP⟩ := hK'f _ he
      rcases Finset.mem_insert.1 hj with h | h
      · obtain rfl : j = c v hv := hpinj _ _ (h.trans (hc v hv).symm)
        exact Or.inr (hcomp v hv w hw (hjP (by simp)))
      · obtain rfl : j = c w hw := hpinj _ _ ((Finset.mem_singleton.1 h).trans (hc w hw).symm)
        exact Or.inl (hcomp w hw v hv (hjP (by simp)))
  have hπv : ∀ v (hv : v ∈ s), π v = b (c v hv).1.2 := fun v hv => by
    have := hpb (c v hv)
    rwa [hc v hv] at this
  have himg : s.image π = ch.image b := by
    ext y
    simp only [ch, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨_, ⟨v, hv, rfl⟩, (hπv v hv).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, hπv v hv⟩
  rw [himg]
  exact image_mem_derived_faces hFs hb hch

/-- `exists_isSubdivision_simplicial_of_affine` for a continuous affine map (RS 2.14, range side,
for a linear projection). -/
theorem exists_isSubdivision_simplicial_of_linear {K : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) (π : E →ᴬ[ℝ] F) :
    ∃ (K' : SimplicialComplex ℝ E) (K₀ : SimplicialComplex ℝ F),
      K'.IsSubdivision K ∧ K'.faces.Finite ∧ Triangulates K₀ (π '' K.space) ∧
      ∀ s ∈ K'.faces, s.image π ∈ K₀.faces :=
  exists_isSubdivision_simplicial_of_affine hK π.toAffineMap

end Main

/-! ### Subcomplexes survive subdivision -/

/-- **A subdivision triangulates every subcomplex.** If `K'` subdivides `K` and `A ≤ K`, the
simplices of `K'` lying in `|A|` triangulate `|A|`. -/
theorem IsSubdivision.triangulates_subcomplexIn {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {K K' A : SimplicialComplex ℝ V} (h : K'.IsSubdivision K)
    (hK' : K'.faces.Finite) (hAK : A ≤ K) : Triangulates (subcomplexIn K' A.space) A.space := by
  refine ⟨finite_faces_subcomplexIn hK' _, space_subcomplexIn_eq fun x hx => ?_⟩
  obtain ⟨a, ha, hxa⟩ := SimplicialComplex.mem_space_iff.1 hx
  have hxa' : x ∈ (K'.restrict (convexHull ℝ (a : Set V))).space := by
    rw [h.space_restrict (hAK ha)]
    exact hxa
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hxa'
  obtain ⟨hs1, hs2⟩ := SimplicialComplex.mem_restrict_faces.1 hs
  refine ⟨s, hs1, hxs, (convexHull_min hs2 (convex_convexHull ℝ _)).trans
    (SimplicialComplex.convexHull_subset_space ha)⟩

end TopComb
