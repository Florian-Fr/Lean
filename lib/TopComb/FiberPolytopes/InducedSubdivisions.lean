module

public import TopComb.FiberPolytopes.Basic
public import TopComb.Polytopes.RegularComplexes

/-!
# Induced subdivisions of a projection of polytopes

Let `P` be the convex hull of finitely many points `p i` in `V` and `π : V → E` a linear map. A
subdivision `S` of the configuration of the points `π (p i)` is **induced** by the projection
`P → π(P)` if every cell of `S` is the set of the labels of a face of `P`. An induced subdivision is
**tight** if the projection preserves the dimensions of the faces of `P` that belong to its cells.

* `TopComb.Subdivisions.Subdivision.IsInduced`: the induced subdivisions; the coherent subdivisions
  are induced (`TopComb.Subdivisions.Subdivision.IsCoherent.isInduced`).
* `TopComb.Subdivisions.Subdivision.IsInduced.refineBy`: the refinement of an induced subdivision by
  the values of a linear functional is induced.
* `TopComb.Subdivisions.Subdivision.IsTight`, `isTight_iff_disjoint`: a subdivision is tight if and
  only if the projection is injective on the affine hulls of its faces.
* `TopComb.Subdivisions.Subdivision.dense_isTight_refineBy`: **the refinements by generic
  functionals are tight.**
* `TopComb.Subdivisions.Subdivision.minimal_isInduced_iff`: **the minimal induced subdivisions are
  the tight ones.** `TopComb.Subdivisions.Subdivision.minimal_isCoherent_iff` is the same statement
  for the coherent subdivisions.
* `TopComb.Subdivisions.Subdivision.affineSpan_eq_of_maximal`: the maximal cells of a subdivision
  have full dimension. So tightness can be tested on the maximal cells
  (`TopComb.Subdivisions.Subdivision.isTight_iff_maximal`).

## References

* L. Billera, B. Sturmfels, *Fiber polytopes* (1992).
* G. M. Ziegler, *Lectures on Polytopes*, Section 9.1.
-/

@[expose] public section

open Finset Module Topology
open Set (range)

namespace TopComb.Subdivisions

/-! ### Faces of faces -/

section CellFaces

variable {ι E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {C F G : Finset ι}

/-- A face of a face is a face. -/
theorem IsCellFace.trans {a : ι → E} (h : IsCellFace a C F) (h' : IsCellFace a F G) :
    IsCellFace a C G := by
  obtain ⟨ℓ, hℓ, hF⟩ := h
  obtain ⟨m, hm, hG⟩ := h'
  have hev : ∀ᶠ N : ℝ in Filter.atTop, ∀ i ∈ C, 0 < ℓ (a i) → 0 < N * ℓ (a i) + m (a i) := by
    refine (Filter.eventually_all_finset C).2 fun i _ => ?_
    by_cases h0 : 0 < ℓ (a i)
    · filter_upwards [Filter.eventually_gt_atTop (-m (a i) / ℓ (a i))] with N hN _
      rw [div_lt_iff₀ h0] at hN
      linarith
    · exact .of_forall fun N h => (h0 h).elim
  obtain ⟨N, hN⟩ := hev.exists
  have hval (i : ι) : (N • ℓ + m) (a i) = N * ℓ (a i) + m (a i) := rfl
  refine ⟨N • ℓ + m, fun i hi => ?_, fun i => ?_⟩
  · rw [hval]
    rcases (hℓ i hi).lt_or_eq with h0 | h0
    · exact (hN i hi h0).le
    · rw [← h0, mul_zero, zero_add]
      exact hm i ((hF i).2 ⟨hi, h0.symm⟩)
  · rw [hG, hF, hval]
    constructor
    · rintro ⟨⟨hi, h0⟩, h1⟩
      exact ⟨hi, by rw [h0, h1, mul_zero, add_zero]⟩
    · rintro ⟨hi, h1⟩
      rcases (hℓ i hi).lt_or_eq with h0 | h0
      · exact absurd h1 (hN i hi h0).ne'
      · rw [← h0, mul_zero, zero_add] at h1
        exact ⟨⟨hi, h0.symm⟩, h1⟩

/-- The preimage of a face under a linear projection is a face. -/
theorem IsCellFace.of_map {p : ι → V} {π : V →ₗ[ℝ] E}
    (h : IsCellFace (fun i => π (p i)) C F) : IsCellFace p C F := by
  obtain ⟨ℓ, hℓ, hF⟩ := h
  exact ⟨ℓ.comp π.toAffineMap, hℓ, hF⟩

/-- A face of `C` that lies in `D ⊆ C` is a face of `D`. -/
theorem IsCellFace.mono_left {a : ι → E} {D : Finset ι} (h : IsCellFace a C F) (hD : D ⊆ C)
    (hF : F ⊆ D) : IsCellFace a D F := by
  obtain ⟨ℓ, hℓ, h⟩ := h
  exact ⟨ℓ, fun i hi => hℓ i (hD hi),
    fun i => ⟨fun hi => ⟨hF hi, ((h i).1 hi).2⟩, fun hi => (h i).2 ⟨hD hi.1, hi.2⟩⟩⟩

end CellFaces

variable {ι E V : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ι → V} {π : V →ₗ[ℝ] E}

namespace Subdivision

/-! ### Induced subdivisions -/

/-- A subdivision of the projection of the points `p i` is **induced** by the projection if every
cell is the set of the labels of a face of the convex hull of the points `p i`. -/
def IsInduced {a : ι → E} (S : Subdivision a) (p : ι → V) : Prop :=
  ∀ C ∈ S.cells, IsCellFace p univ C

variable [FiniteDimensional ℝ E] {S T : Subdivision fun i => π (p i)} {C D : Finset ι}

/-- The trivial subdivision is induced. -/
theorem isInduced_top : (⊤ : Subdivision fun i => π (p i)).IsInduced p := fun _ hC =>
  (mem_cells_top_iff.1 hC).2.of_map

/-- Refinement of an induced subdivision by the values of a linear functional gives an induced
subdivision. -/
theorem IsInduced.refineBy (hS : S.IsInduced p) (f : V →ₗ[ℝ] ℝ) :
    (S.refineBy fun i => f (p i)).IsInduced p := by
  rintro F ⟨-, C, hC, ℓ, hℓ, hF⟩
  have hval (z : V) : (f.toAffineMap - ℓ.comp π.toAffineMap) z = f z - ℓ (π z) := rfl
  refine (hS C hC).trans ⟨f.toAffineMap - ℓ.comp π.toAffineMap, fun i hi => ?_, fun i => ?_⟩
  · rw [hval]
    exact sub_nonneg.2 (hℓ i hi)
  · rw [hF, hval, sub_eq_zero, eq_comm (a := f (p i))]

/-- **Coherent subdivisions are induced.** -/
theorem IsCoherent.isInduced (hS : S.IsCoherent p) : S.IsInduced p := by
  obtain ⟨f, rfl⟩ := hS
  rintro C ⟨-, ℓ, hℓ, hC⟩
  have hval (z : V) : (f.toAffineMap - ℓ.comp π.toAffineMap) z = f z - ℓ (π z) := rfl
  refine ⟨f.toAffineMap - ℓ.comp π.toAffineMap, fun i _ => ?_, fun i => ?_⟩
  · rw [hval]
    exact sub_nonneg.2 (hℓ i)
  · rw [hC, hval, sub_eq_zero, eq_comm (a := f (p i))]
    simp

/-- The coherent subdivision for a functional is the refinement of the trivial subdivision. -/
theorem refineBy_top {a : ι → E} (h : ι → ℝ) :
    (⊤ : Subdivision a).refineBy h = regularSubdivision a h := by
  symm
  refine eq_of_cells_subset ?_
  rintro C ⟨hne, ℓ, hℓ, hC⟩
  exact ⟨hne, univ, mem_cells_top_iff.2 ⟨hne.mono (subset_univ C), IsCellFace.refl _ _⟩, ℓ,
    fun i _ => hℓ i, by simpa using hC⟩

omit [FiniteDimensional ℝ E] in
/-- If the points `p i` are affinely independent, that is, if `P` is a simplex, then every
subdivision of the projected points is induced. -/
theorem isInduced_of_affineIndependent (hp : AffineIndependent ℝ p)
    (S : Subdivision fun i => π (p i)) : S.IsInduced p := fun C _ =>
  isCellFace_of_affineIndependent (hp.comp_embedding (Function.Embedding.subtype _)) (subset_univ C)

/-! ### Tight subdivisions -/

omit [FiniteDimensional ℝ E] in
/-- A subdivision of the projected points is **tight** if for every cell the face of the convex hull
of the points `p i` and its projection have the same dimension. -/
def IsTight {a : ι → E} (S : Subdivision a) (p : ι → V) : Prop :=
  ∀ C ∈ S.cells, Convex.affineDim (convexHull ℝ (p '' (C : Set ι))) =
    Convex.affineDim (convexHull ℝ (a '' (C : Set ι)))

omit [Fintype ι] [FiniteDimensional ℝ E] in
theorem affineDim_convexHull_image_eq_iff [FiniteDimensional ℝ V] (C : Set ι) :
    Convex.affineDim (convexHull ℝ (p '' C)) =
        Convex.affineDim (convexHull ℝ ((fun i => π (p i)) '' C)) ↔
      Disjoint (vectorSpan ℝ (p '' C)) (LinearMap.ker π) := by
  have h (s : Set V) : vectorSpan ℝ (convexHull ℝ s) = vectorSpan ℝ s := by
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  have h' (s : Set E) : vectorSpan ℝ (convexHull ℝ s) = vectorSpan ℝ s := by
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  have hmap : vectorSpan ℝ ((fun i => π (p i)) '' C) = (vectorSpan ℝ (p '' C)).map π := by
    have h1 := AffineMap.map_vectorSpan (s := p '' C) π.toAffineMap
    rw [LinearMap.toAffineMap_linear, Set.image_image] at h1
    exact h1.symm
  rw [Convex.affineDim, Convex.affineDim, h, h', hmap]
  have h3 := LinearMap.finrank_range_add_finrank_ker (π.domRestrict (vectorSpan ℝ (p '' C)))
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h3
  rw [disjoint_iff, ← Submodule.finrank_eq_zero (R := ℝ)]
  omega

variable [FiniteDimensional ℝ V]

omit [Fintype ι] [FiniteDimensional ℝ E] in
/-- A subdivision is tight if and only if the projection is injective on the affine hull of each
face. -/
theorem isTight_iff_disjoint : S.IsTight p ↔
    ∀ C ∈ S.cells, Disjoint (vectorSpan ℝ (p '' (C : Set ι))) (LinearMap.ker π) :=
  forall₂_congr fun _ _ => affineDim_convexHull_image_eq_iff _

omit [Fintype ι] [FiniteDimensional ℝ E] in
/-- Two points of a face of a tight subdivision with the same projection are equal. -/
theorem IsTight.eq_of_map_eq (hS : S.IsTight p) (hC : C ∈ S.cells) {y z : V}
    (hy : y ∈ convexHull ℝ (p '' (C : Set ι))) (hz : z ∈ convexHull ℝ (p '' (C : Set ι)))
    (h : π y = π z) : y = z := by
  have h1 : y - z ∈ vectorSpan ℝ (p '' (C : Set ι)) := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ hy)
      (convexHull_subset_affineSpan _ hz)
  have h2 : y - z ∈ LinearMap.ker π := by rw [LinearMap.mem_ker, map_sub, h, sub_self]
  exact sub_eq_zero.1 (Submodule.disjoint_def.1 (isTight_iff_disjoint.1 hS C hC) _ h1 h2)

/-- An induced subdivision that refines a tight subdivision is equal to it. -/
theorem IsTight.eq_of_le (hS : S.IsTight p) (hT : T.IsInduced p) (h : T ≤ S) : T = S := by
  refine le_antisymm h fun C hC => ?_
  obtain ⟨x, w, hw, hwC⟩ := exists_isRep_pos (fun i => π (p i)) (S.nonempty hC)
  obtain ⟨D, hD, w', hw', hwD⟩ := T.exists_isRep (mem_convexHull_range_iff.2 ⟨w, hw⟩)
  obtain ⟨F, hF, hDF⟩ := h D hD
  have hCF := subset_of_isRep hC hF hw hwC hw' fun i hi => hDF (hwD i hi)
  -- the two representations give the same point of `P`
  have hpt {v : ι → ℝ} (hv : IsRep (fun i => π (p i)) v x) (hvF : ∀ i, v i ≠ 0 → i ∈ F) :
      (∑ i, v i • p i ∈ convexHull ℝ (p '' (F : Set ι))) ∧ π (∑ i, v i • p i) = x :=
    ⟨mem_convexHull_image_iff.2 ⟨v, ⟨hv.nonneg, hv.sum_eq, rfl⟩, hvF⟩, by
      rw [map_sum, ← hv.sum_smul]
      simp_rw [map_smul]⟩
  have h1 := hpt hw fun i hi => hCF ((hwC i).1 hi)
  have h2 := hpt hw' fun i hi => hDF (hwD i hi)
  have h3 := hS.eq_of_map_eq hF h1.1 h2.1 (h1.2.trans h2.2.symm)
  exact ⟨D, hD, fun i hi => (hT D hD).mem_of_isRep ⟨hw'.nonneg, hw'.sum_eq, h3.symm⟩ hwD
    ⟨hw.nonneg, hw.sum_eq, rfl⟩ (fun _ _ => mem_univ _) i ((hwC i).2 hi)⟩

/-! ### Generic functionals -/

omit [Fintype ι] [FiniteDimensional ℝ E] in
/-- **Generic functionals**: for the functionals `f` in a dense set, `f` agrees with a function of
the form `ℓ ∘ π` at the points of a set `C` only if the projection preserves the dimension of the
convex hull of these points. -/
theorem dense_generic_functional [Finite ι] (p : ι → V) (π : V →ₗ[ℝ] E) :
    Dense {f : StrongDual ℝ V | ∀ (C : Set ι) (ℓ : E →ᵃ[ℝ] ℝ), (∀ i ∈ C, ℓ (π (p i)) = f (p i)) →
      Disjoint (vectorSpan ℝ (p '' C)) (LinearMap.ker π)} := by
  let I := {C : Set ι // ¬Disjoint (vectorSpan ℝ (p '' C)) (LinearMap.ker π)}
  have hv (C : I) : ∃ v ∈ vectorSpan ℝ (p '' C.1), π v = 0 ∧ v ≠ 0 := by
    have := C.2
    rw [Submodule.disjoint_def] at this
    push Not at this
    exact this
  choose v hvC hvπ hv0 using hv
  have hopen (C : I) : IsOpen {f : StrongDual ℝ V | f (v C) ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  have hdense (C : I) : Dense {f : StrongDual ℝ V | f (v C) ≠ 0} := by
    obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (hv0 C)
    let K : Submodule ℝ (StrongDual ℝ V) :=
      LinearMap.ker (ContinuousLinearMap.apply ℝ ℝ (v C)).toLinearMap
    have hK (f : StrongDual ℝ V) : f ∈ K ↔ f (v C) = 0 := Iff.rfl
    have hset : {f : StrongDual ℝ V | f (v C) ≠ 0} = (K : Set (StrongDual ℝ V))ᶜ := rfl
    rw [hset, ← interior_eq_empty_iff_dense_compl]
    by_contra H
    have htop := K.eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.2 H)
    exact hg ((hK g).1 (htop ▸ Submodule.mem_top))
  refine (dense_iInter_of_isOpen hopen hdense).mono fun f hf C ℓ hℓ => ?_
  by_contra hC
  refine Set.mem_iInter.1 hf ⟨C, hC⟩ ?_
  -- `f - ℓ.linear ∘ π` vanishes on the direction space
  have h1 : vectorSpan ℝ (p '' C) ≤ LinearMap.ker (f.toLinearMap - ℓ.linear ∘ₗ π) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    have h2 := ℓ.linear_apply_vsub (π (p i)) (π (p j))
    rw [vsub_eq_sub, vsub_eq_sub, hℓ i hi, hℓ j hj] at h2
    change f (p i - p j) - ℓ.linear (π (p i - p j)) = 0
    rw [map_sub, map_sub, h2, sub_self]
  have h3 : f (v ⟨C, hC⟩) - ℓ.linear (π (v ⟨C, hC⟩)) = 0 := h1 (hvC ⟨C, hC⟩)
  rwa [hvπ, map_zero, sub_zero] at h3

/-- **Refinements by generic functionals are tight.** -/
theorem dense_isTight_refineBy (p : ι → V) (π : V →ₗ[ℝ] E) :
    Dense {f : StrongDual ℝ V | ∀ S : Subdivision fun i => π (p i),
      (S.refineBy fun i => f (p i)).IsTight p} := by
  refine (dense_generic_functional p π).mono fun f hf S => isTight_iff_disjoint.2 ?_
  rintro F ⟨-, C, hC, ℓ, -, hF⟩
  exact hf F ℓ fun i hi => ((hF i).1 hi).2

/-- **Every induced subdivision has a tight induced refinement.** -/
theorem IsInduced.exists_isTight_le (hS : S.IsInduced p) :
    ∃ T : Subdivision fun i => π (p i), T.IsInduced p ∧ T.IsTight p ∧ T ≤ S := by
  obtain ⟨f, hf⟩ := (dense_isTight_refineBy p π).nonempty
  exact ⟨_, hS.refineBy f.toLinearMap, hf S, S.refineBy_le _⟩

/-- **The minimal induced subdivisions are the tight induced subdivisions.** -/
theorem minimal_isInduced_iff :
    Minimal (fun T : Subdivision fun i => π (p i) => T.IsInduced p) S ↔
      S.IsInduced p ∧ S.IsTight p := by
  constructor
  · intro h
    obtain ⟨T, hT, hT', hTS⟩ := h.prop.exists_isTight_le
    have := h.eq_of_le hT hTS
    subst this
    exact ⟨hT, hT'⟩
  · rintro ⟨h, h'⟩
    exact ⟨h, fun T hT hTS => (h'.eq_of_le hT hTS).ge⟩

/-- The coherent subdivisions for the functionals of a dense set are tight. -/
theorem dense_isTight_regularSubdivision (p : ι → V) (π : V →ₗ[ℝ] E) :
    Dense {f : StrongDual ℝ V |
      (regularSubdivision (fun i => π (p i)) fun i => f (p i)).IsTight p} := by
  refine (dense_isTight_refineBy p π).mono fun f hf => ?_
  have := hf ⊤
  rwa [refineBy_top] at this

/-- **Every coherent subdivision has a tight coherent refinement.** The functional can be chosen in
every neighborhood of a functional that gives the subdivision. -/
theorem exists_isTight_le_regularSubdivision (p : ι → V) (π : V →ₗ[ℝ] E) (f : StrongDual ℝ V)
    {U : Set (StrongDual ℝ V)} (hU : U ∈ 𝓝 f) :
    ∃ g ∈ U, (regularSubdivision (fun i => π (p i)) fun i => g (p i)).IsTight p ∧
      regularSubdivision (fun i => π (p i)) (fun i => g (p i)) ≤
        regularSubdivision (fun i => π (p i)) fun i => f (p i) := by
  have hc : Continuous fun (g : StrongDual ℝ V) (i : ι) => g (p i) := by fun_prop
  obtain ⟨W, hW, hWo, hfW⟩ := mem_nhds_iff.1 (Filter.inter_mem hU
    ((hc.tendsto f).eventually (eventually_regularSubdivision_le (fun i => π (p i)) _)))
  obtain ⟨g, hg, hgT⟩ := (dense_isTight_regularSubdivision p π).exists_mem_open hWo ⟨f, hfW⟩
  exact ⟨g, (hW hgT).1, hg, (hW hgT).2⟩

/-- **The minimal coherent subdivisions are the tight coherent subdivisions.** -/
theorem minimal_isCoherent_iff :
    Minimal (fun T : Subdivision fun i => π (p i) => T.IsCoherent p) S ↔
      S.IsCoherent p ∧ S.IsTight p := by
  constructor
  · intro h
    obtain ⟨f, rfl⟩ := h.prop
    obtain ⟨g, -, hg, hle⟩ := exists_isTight_le_regularSubdivision p π
      (LinearMap.toContinuousLinearMap f) Filter.univ_mem
    have h1 := h.eq_of_le ⟨g.toLinearMap, rfl⟩ hle
    exact ⟨h.prop, h1 ▸ hg⟩
  · rintro ⟨h, h'⟩
    exact ⟨h, fun T hT hTS => (h'.eq_of_le hT.isInduced hTS).ge⟩

/-! ### Maximal cells -/

omit [FiniteDimensional ℝ E] in
/-- **A segment begins in one cell**: for two points `x` and `y` of the convex hull of the
configuration there is a cell whose convex hull contains `x` and a point `x + ε (y - x)` with
`0 < ε`. -/
theorem exists_mem_segment {a : ι → E} (S : Subdivision a) {x y : E}
    (hx : x ∈ convexHull ℝ (range a)) (hy : y ∈ convexHull ℝ (range a)) :
    ∃ C ∈ S.cells, x ∈ convexHull ℝ (a '' (C : Set ι)) ∧ ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      AffineMap.lineMap x y ε ∈ convexHull ℝ (a '' (C : Set ι)) := by
  by_contra! H
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ C ∈ S.cells,
      AffineMap.lineMap x y ε ∉ convexHull ℝ (a '' (C : Set ι)) := by
    refine (Set.toFinite S.cells).eventually_all.2 fun C hC => ?_
    by_cases hxC : x ∈ convexHull ℝ (a '' (C : Set ι))
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε using H C hC hxC ε hε.1 hε.2
    · have hclosed := (isPolytope_convexHull_image a C).isCompact.isClosed
      have hc : ContinuousAt (fun ε : ℝ => AffineMap.lineMap x y ε) 0 := by fun_prop
      have := hc.eventually_mem (hclosed.isOpen_compl.mem_nhds (by simpa using hxC))
      exact nhdsWithin_le_nhds this
  obtain ⟨ε, h1, h2⟩ := (hev.and (Ioc_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨C, hC, hmem⟩ := S.exists_mem ((convex_convexHull ℝ _).lineMap_mem hx hy
    ⟨h2.1.le, h2.2⟩)
  exact h1 C hC hmem

/-- **The maximal cells have full dimension**: their affine hull is the affine hull of the
configuration. -/
theorem affineSpan_eq_of_maximal {a : ι → E} {S : Subdivision a}
    (hC : Maximal (· ∈ S.cells) C) :
    affineSpan ℝ (a '' (C : Set ι)) = affineSpan ℝ (range a) := by
  refine le_antisymm (affineSpan_mono ℝ (Set.image_subset_range a _)) ?_
  refine affineSpan_le.2 ?_
  rintro _ ⟨j, rfl⟩
  obtain ⟨x, w, hw, hwC⟩ := exists_isRep_pos a (S.nonempty hC.prop)
  obtain ⟨D, hD, hxD, ε, hε, -, hεD⟩ := S.exists_mem_segment (mem_convexHull_range_iff.2 ⟨w, hw⟩)
    (subset_convexHull ℝ _ (Set.mem_range_self j))
  obtain ⟨w', hw', hwD⟩ := mem_convexHull_image_iff.1 hxD
  have hCD := hC.eq_of_le hD (subset_of_isRep hC.prop hD hw hwC hw' hwD)
  subst hCD
  have h1 := convexHull_subset_affineSpan _ hxD
  have h2 := convexHull_subset_affineSpan _ hεD
  have h3 := AffineMap.lineMap_mem (ε⁻¹) h1 h2
  rwa [AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ hε.ne', AffineMap.lineMap_apply_one] at h3

/-- If every cell of `T` is contained in a cell of `T` that is also a cell of `S`, then `S = T`. -/
theorem eq_of_forall_exists_mem {a : ι → E} {S T : Subdivision a}
    (h : ∀ C ∈ T.cells, ∃ D ∈ T.cells, C ⊆ D ∧ D ∈ S.cells) : S = T := by
  refine le_antisymm (fun C hC => ?_) fun C hC => ?_
  · obtain ⟨x, w, hw, hwC⟩ := exists_isRep_pos a (S.nonempty hC)
    obtain ⟨D, hD, w', hw', hwD⟩ := T.exists_isRep (mem_convexHull_range_iff.2 ⟨w, hw⟩)
    obtain ⟨D', hD', hDD', hS⟩ := h D hD
    exact ⟨D', hD', subset_of_isRep hC hS hw hwC hw' fun i hi => hDD' (hwD i hi)⟩
  · obtain ⟨D, -, hCD, hD⟩ := h C hC
    exact ⟨D, hD, hCD⟩

/-- **A subdivision is determined by its maximal cells.** -/
theorem eq_of_maximal {a : ι → E} {S T : Subdivision a}
    (h : ∀ C, Maximal (· ∈ S.cells) C ↔ Maximal (· ∈ T.cells) C) : S = T := by
  have key {S T : Subdivision a} (h : ∀ C, Maximal (· ∈ S.cells) C → Maximal (· ∈ T.cells) C) :
      S ≤ T := fun C hC => by
    obtain ⟨D, hCD, hD⟩ := exists_maximal hC
    exact ⟨D, (h D hD).prop, hCD⟩
  exact le_antisymm (key fun C => (h C).1) (key fun C => (h C).2)

/-- **A subdivision is tight if and only if the faces of its maximal cells have the dimension of the
projection.** -/
theorem isTight_iff_maximal (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤) :
    S.IsTight p ↔ ∀ C, Maximal (· ∈ S.cells) C →
      Convex.affineDim (convexHull ℝ (p '' (C : Set ι))) = finrank ℝ E := by
  have hdim (C) (hC : Maximal (· ∈ S.cells) C) :
      Convex.affineDim (convexHull ℝ ((fun i => π (p i)) '' (C : Set ι))) = finrank ℝ E := by
    rw [Convex.affineDim, ← direction_affineSpan, affineSpan_convexHull,
      affineSpan_eq_of_maximal hC, ha, AffineSubspace.direction_top, finrank_top]
  constructor
  · exact fun h C hC => (h C hC.prop).trans (hdim C hC)
  · intro h
    refine isTight_iff_disjoint.2 fun C hC => ?_
    obtain ⟨D, hCD, hD⟩ := exists_maximal hC
    exact ((affineDim_convexHull_image_eq_iff _).1 ((h D hD).trans (hdim D hD).symm)).mono_left
      (vectorSpan_mono ℝ (Set.image_mono (coe_subset.2 hCD)))

/-- If the points `p i` are affinely independent, then the tight subdivisions are the
triangulations. -/
theorem isTight_iff_isTriangulation (hp : AffineIndependent ℝ p) :
    S.IsTight p ↔ S.IsTriangulation := by
  rw [← isMin_iff]
  have h : (fun T : Subdivision fun i => π (p i) => T.IsInduced p) = fun _ => True :=
    funext fun T => propext ⟨fun _ => trivial, fun _ => isInduced_of_affineIndependent hp T⟩
  have h1 := minimal_isInduced_iff (S := S)
  rw [h, minimal_true] at h1
  exact ⟨fun hS => h1.2 ⟨isInduced_of_affineIndependent hp S, hS⟩, fun hS => (h1.1 hS).2⟩

end Subdivision

end TopComb.Subdivisions
