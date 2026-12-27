module

public import TopComb.FiberPolytopes.InducedSubdivisions

/-!
# Induced subdivisions as sets of faces

Let `P` be a polytope and `π` a linear map. An **induced family** is a set `𝓕` of faces of `P` such
that the projections `π(F)` of its members are the cells of a polyhedral complex that subdivides
`π(P)`, and such that `F = F' ∩ π⁻¹(π(F))` for all members `F` and `F'` with `π(F) ⊆ π(F')`. This is
the definition of an induced subdivision by L. Billera and B. Sturmfels. It does not refer to
labels.

* `TopComb.FiberPolytopes.IsInducedFamily`: the definition.
* `TopComb.FiberPolytopes.inducedFamilyEquiv`: **if `P` is the convex hull of the points `p i`, the
  induced families correspond to the induced subdivisions of the configuration of the points
  `π (p i)`**; the cell of a face `F` consists of the labels `i` with `p i ∈ F`.
* `TopComb.FiberPolytopes.le_iff_sUnion_faceFamily_subset`: the refinement order of the subdivisions
  is the inclusion of the unions of the families.
* `TopComb.FiberPolytopes.IsInducedFamily.eq_of_maximal`: an induced family is determined by its
  inclusion-maximal members.
* `TopComb.FiberPolytopes.faceFamily_regularSubdivision`: the coherent subdivision for a linear
  functional `f` consists of the parts of `P` over the lower faces of the image of `P` under
  `y ↦ (π y, f y)`.

## References

* L. Billera, B. Sturmfels, *Fiber polytopes* (1992).
* G. M. Ziegler, *Lectures on Polytopes*, Definition 9.1.
-/

@[expose] public section

open Set Convex TopComb.Subdivisions

namespace TopComb.FiberPolytopes

variable {ι E V : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A set `𝓕` of faces of `P` is an **induced family** for the projection `π` if the projections of
its members are the cells of a polyhedral complex with the underlying set `π(P)`, and if
`F = F' ∩ π⁻¹(π(F))` for all `F, F' ∈ 𝓕` with `π(F) ⊆ π(F')`. -/
structure IsInducedFamily (P : Set V) (π : V →ₗ[ℝ] E) (𝓕 : Set (Set V)) : Prop where
  isFace : ∀ F ∈ 𝓕, IsFace P F
  exists_complex : ∃ Γ : GeometricPolyhedralComplex E,
    Γ.cells = (fun F => π '' F) '' 𝓕 ∧ ⋃₀ Γ.cells = π '' P
  eq_inter : ∀ F ∈ 𝓕, ∀ F' ∈ 𝓕, π '' F ⊆ π '' F' → F = F' ∩ π ⁻¹' (π '' F)

variable {p : ι → V} {π : V →ₗ[ℝ] E} {C D : Finset ι}

omit [Fintype ι] in
theorem image_convexHull_image (p : ι → V) (π : V →ₗ[ℝ] E) (C : Set ι) :
    π '' convexHull ℝ (p '' C) = convexHull ℝ ((fun i => π (p i)) '' C) := by
  rw [LinearMap.image_convexHull, image_image]

/-- If `C` is a face of `D` after the projection, then the convex hull of the points of `C` is the
part of the convex hull of the points of `D` over the projection. -/
theorem convexHull_eq_inter_preimage (h : IsCellFace (fun i => π (p i)) D C) :
    convexHull ℝ (p '' (C : Set ι)) =
      convexHull ℝ (p '' (D : Set ι)) ∩ π ⁻¹' (π '' convexHull ℝ (p '' (C : Set ι))) := by
  refine Subset.antisymm (subset_inter (convexHull_mono (image_mono (Finset.coe_subset.2 h.subset)))
    (subset_preimage_image _ _)) ?_
  obtain ⟨ℓ, hℓ, hC⟩ := h
  rintro y ⟨hy, hyC⟩
  rw [mem_preimage, image_convexHull_image] at hyC
  rw [← sep_convexHull_image (a := fun i => π (p i)) ℓ hℓ hC] at hyC
  rw [← sep_convexHull_image (a := p) (ℓ.comp π.toAffineMap) hℓ hC]
  exact ⟨hy, hyC.2⟩

/-- The labels of the points on a face. -/
theorem mem_of_mem_convexHull_of_isCellFace (hC : IsCellFace p Finset.univ C) {i : ι}
    (hi : p i ∈ convexHull ℝ (p '' (C : Set ι))) : i ∈ C := by
  classical
  obtain ⟨w, hw, hwC⟩ := mem_convexHull_image_iff.1 hi
  exact hC.mem_of_isRep hw hwC (isRep_single p i) (fun _ _ => Finset.mem_univ _) i (by simp)

theorem convexHull_subset_iff_of_isCellFace (hD : IsCellFace p Finset.univ D) :
    convexHull ℝ (p '' (C : Set ι)) ⊆ convexHull ℝ (p '' (D : Set ι)) ↔ C ⊆ D :=
  ⟨fun h _ hi => mem_of_mem_convexHull_of_isCellFace hD
    (h (subset_convexHull ℝ _ (mem_image_of_mem p hi))),
    fun h => convexHull_mono (image_mono (Finset.coe_subset.2 h))⟩

theorem convexHull_injOn_isCellFace (hC : IsCellFace p Finset.univ C)
    (hD : IsCellFace p Finset.univ D)
    (h : convexHull ℝ (p '' (C : Set ι)) = convexHull ℝ (p '' (D : Set ι))) : C = D :=
  ((convexHull_subset_iff_of_isCellFace hD).1 h.subset).antisymm
    ((convexHull_subset_iff_of_isCellFace hC).1 h.superset)

/-- Every nonempty face of the convex hull of the points `p i` is the convex hull of the points on
it. -/
theorem exists_isCellFace_of_isFace [FiniteDimensional ℝ V] {F : Set V}
    (hF : IsFace (convexHull ℝ (range p)) F) (hne : F.Nonempty) :
    ∃ C : Finset ι, IsCellFace p Finset.univ C ∧ C.Nonempty ∧
      F = convexHull ℝ (p '' (C : Set ι)) := by
  rw [← image_univ, ← Finset.coe_univ] at hF
  exact (isFace_convexHull_image_iff hne).1 hF

/-- The faces of the convex hull of the points `p i` that belong to the cells of a subdivision. -/
def faceFamily {a : ι → E} (S : Subdivision a) (p : ι → V) : Set (Set V) :=
  (fun C : Finset ι => convexHull ℝ (p '' (C : Set ι))) '' S.cells

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] {S T : Subdivision fun i => π (p i)}

/-- The faces of an induced subdivision form an induced family. -/
theorem isInducedFamily_faceFamily (hS : S.IsInduced p) :
    IsInducedFamily (convexHull ℝ (range p)) π (faceFamily S p) where
  isFace := by
    rintro _ ⟨C, hC, rfl⟩
    have := (hS C hC).isFace_convexHull
    rwa [Finset.coe_univ, image_univ] at this
  exists_complex := by
    refine ⟨S.toComplex, ?_, ?_⟩
    · rw [faceFamily, image_image]
      exact image_congr fun C _ => (image_convexHull_image p π C).symm
    · rw [S.sUnion_cells_toComplex, image_convexHull_range]
  eq_inter := by
    rintro _ ⟨C, hC, rfl⟩ _ ⟨D, hD, rfl⟩ h
    simp only [image_convexHull_image] at h
    exact convexHull_eq_inter_preimage (Subdivision.isCellFace_of_subset hC hD
      ((Subdivision.convexHull_subset_convexHull_iff hC hD).1 h))

/-- The subdivision given by an induced family: its cells are the sets of the labels of the points
on the members. -/
def ofInducedFamily (p : ι → V) (π : V →ₗ[ℝ] E) (𝓕 : Set (Set V))
    (h𝓕 : IsInducedFamily (convexHull ℝ (range p)) π 𝓕) : Subdivision fun i => π (p i) where
  cells := {C | IsCellFace p Finset.univ C ∧ convexHull ℝ (p '' (C : Set ι)) ∈ 𝓕}
  nonempty := by
    rintro C ⟨-, hC⟩
    obtain ⟨Γ, hΓ, -⟩ := h𝓕.exists_complex
    have h1 : (π '' convexHull ℝ (p '' (C : Set ι))).Nonempty :=
      Γ.nonempty (hΓ ▸ mem_image_of_mem _ hC)
    rwa [image_nonempty, convexHull_nonempty_iff, image_nonempty, Finset.coe_nonempty] at h1
  mem_of_isCellFace := by
    rintro C G ⟨hC, hCF⟩ hG hne
    obtain ⟨Γ, hΓ, -⟩ := h𝓕.exists_complex
    refine ⟨hC.trans hG.of_map, ?_⟩
    have h1 : convexHull ℝ ((fun i => π (p i)) '' (G : Set ι)) ∈ Γ.cells := by
      refine Γ.mem_of_isFace (P := π '' convexHull ℝ (p '' (C : Set ι)))
        (hΓ ▸ mem_image_of_mem _ hCF) ?_ ((hne.to_set.image _).convexHull)
      rw [image_convexHull_image]
      exact hG.isFace_convexHull
    rw [hΓ] at h1
    obtain ⟨F, hF, hFG⟩ := h1
    have h2 : π '' F = π '' convexHull ℝ (p '' (G : Set ι)) := by
      rw [image_convexHull_image]
      exact hFG
    have h3 := h𝓕.eq_inter F hF _ hCF
      (h2 ▸ image_mono (convexHull_mono (image_mono (Finset.coe_subset.2 hG.subset))))
    rw [h2, ← convexHull_eq_inter_preimage hG] at h3
    exact h3 ▸ hF
  exists_mem := by
    intro x hx
    obtain ⟨Γ, hΓ, hs⟩ := h𝓕.exists_complex
    rw [← image_convexHull_range, ← hs, hΓ] at hx
    obtain ⟨_, ⟨F, hF, rfl⟩, hxF⟩ := hx
    have hne : F.Nonempty := by
      obtain ⟨y, hy, -⟩ := hxF
      exact ⟨y, hy⟩
    obtain ⟨C, hC, -, rfl⟩ := exists_isCellFace_of_isFace (h𝓕.isFace F hF) hne
    refine ⟨C, ⟨hC, hF⟩, ?_⟩
    rwa [← image_convexHull_image]
  disjoint := by
    rintro C D ⟨hC, hCF⟩ ⟨hD, hDF⟩ hne
    obtain ⟨Γ, hΓ, -⟩ := h𝓕.exists_complex
    refine disjoint_left.2 fun x hx hx' => hne ?_
    rw [← image_convexHull_image] at hx hx'
    have h1 := GeometricPolyhedralComplex.eq_of_mem_intrinsicInterior (Γ := Γ)
      (hΓ ▸ mem_image_of_mem _ hCF) (hΓ ▸ mem_image_of_mem _ hDF) hx hx'
    have h2 := h𝓕.eq_inter _ hCF _ hDF h1.subset
    rw [h1, inter_eq_left.2 (subset_preimage_image _ _)] at h2
    exact convexHull_injOn_isCellFace hC hD h2

theorem isInduced_ofInducedFamily {𝓕 : Set (Set V)}
    (h𝓕 : IsInducedFamily (convexHull ℝ (range p)) π 𝓕) :
    (ofInducedFamily p π 𝓕 h𝓕).IsInduced p := fun _ hC => hC.1

theorem faceFamily_ofInducedFamily {𝓕 : Set (Set V)}
    (h𝓕 : IsInducedFamily (convexHull ℝ (range p)) π 𝓕) :
    faceFamily (ofInducedFamily p π 𝓕 h𝓕) p = 𝓕 := by
  ext F
  constructor
  · rintro ⟨C, hC, rfl⟩
    exact hC.2
  · intro hF
    obtain ⟨Γ, hΓ, -⟩ := h𝓕.exists_complex
    have h1 : (π '' F).Nonempty := Γ.nonempty (hΓ ▸ mem_image_of_mem _ hF)
    obtain ⟨C, hC, -, rfl⟩ := exists_isCellFace_of_isFace (h𝓕.isFace F hF) (image_nonempty.1 h1)
    exact ⟨C, ⟨hC, hF⟩, rfl⟩

/-- **The induced subdivisions of the projected points are the induced families of faces** of the
convex hull of the points `p i`. -/
def inducedFamilyEquiv (p : ι → V) (π : V →ₗ[ℝ] E) :
    {S : Subdivision fun i => π (p i) // S.IsInduced p} ≃
      {𝓕 : Set (Set V) // IsInducedFamily (convexHull ℝ (range p)) π 𝓕} where
  toFun S := ⟨faceFamily S.1 p, isInducedFamily_faceFamily S.2⟩
  invFun 𝓕 := ⟨ofInducedFamily p π 𝓕.1 𝓕.2, isInduced_ofInducedFamily 𝓕.2⟩
  left_inv S := Subtype.ext (Subdivision.ext (Set.ext fun C => by
    constructor
    · rintro ⟨hC, D, hD, h⟩
      rwa [← convexHull_injOn_isCellFace (S.2 D hD) hC h]
    · exact fun hC => ⟨S.2 C hC, C, hC, rfl⟩))
  right_inv 𝓕 := Subtype.ext (faceFamily_ofInducedFamily 𝓕.2)

@[simp] theorem coe_inducedFamilyEquiv
    (S : {S : Subdivision fun i => π (p i) // S.IsInduced p}) :
    (inducedFamilyEquiv p π S).1 = faceFamily S.1 p := rfl

omit [FiniteDimensional ℝ V] in
/-- **The refinement order of the induced subdivisions**: `S` refines `T` if and only if the union
of the faces of `S` is contained in the union of the faces of `T`. -/
theorem le_iff_sUnion_faceFamily_subset (hT : T.IsInduced p) :
    S ≤ T ↔ ⋃₀ faceFamily S p ⊆ ⋃₀ faceFamily T p := by
  constructor
  · rintro h _ ⟨_, ⟨C, hC, rfl⟩, hx⟩
    obtain ⟨D, hD, hCD⟩ := h C hC
    exact ⟨_, ⟨D, hD, rfl⟩, convexHull_mono (image_mono (Finset.coe_subset.2 hCD)) hx⟩
  · intro h C hC
    obtain ⟨y, w, hw, hwC⟩ := exists_isRep_pos p (S.nonempty hC)
    obtain ⟨_, ⟨D, hD, rfl⟩, hy⟩ := h ⟨_, ⟨C, hC, rfl⟩,
      mem_convexHull_image_iff.2 ⟨w, hw, fun i hi => (hwC i).1 hi⟩⟩
    obtain ⟨w', hw', hwD⟩ := mem_convexHull_image_iff.1 hy
    exact ⟨D, hD, fun i hi => (hT D hD).mem_of_isRep hw' hwD hw (fun _ _ => Finset.mem_univ _) i
      ((hwC i).2 hi)⟩

omit [Fintype ι] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- An induced subdivision is tight if and only if the projection preserves the dimension of every
member of its family of faces. -/
theorem isTight_iff_faceFamily :
    S.IsTight p ↔ ∀ F ∈ faceFamily S p, affineDim F = affineDim (π '' F) := by
  rw [faceFamily, forall_mem_image]
  exact forall₂_congr fun C _ => by rw [image_convexHull_image]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- The inclusion-maximal faces of the family are the faces of the maximal cells. -/
theorem maximal_faceFamily_iff (hS : S.IsInduced p) {F : Set V} :
    Maximal (· ∈ faceFamily S p) F ↔
      ∃ C, Maximal (· ∈ S.cells) C ∧ convexHull ℝ (p '' (C : Set ι)) = F := by
  constructor
  · rintro ⟨⟨C, hC, rfl⟩, h⟩
    refine ⟨C, ⟨hC, fun D hD hCD => ?_⟩, rfl⟩
    exact (convexHull_subset_iff_of_isCellFace (hS C hC)).1
      (h ⟨D, hD, rfl⟩ (convexHull_mono (image_mono (Finset.coe_subset.2 hCD))))
  · rintro ⟨C, hC, rfl⟩
    refine ⟨⟨C, hC.prop, rfl⟩, ?_⟩
    rintro _ ⟨D, hD, rfl⟩ h
    exact convexHull_mono (image_mono (Finset.coe_subset.2 (hC.2 hD
      ((convexHull_subset_iff_of_isCellFace (hS D hD)).1 h))))

/-- **An induced family is determined by its inclusion-maximal members.** -/
theorem IsInducedFamily.eq_of_maximal {𝓕 𝓖 : Set (Set V)}
    (h𝓕 : IsInducedFamily (convexHull ℝ (range p)) π 𝓕)
    (h𝓖 : IsInducedFamily (convexHull ℝ (range p)) π 𝓖)
    (h : ∀ F, Maximal (· ∈ 𝓕) F ↔ Maximal (· ∈ 𝓖) F) : 𝓕 = 𝓖 := by
  have hS := isInduced_ofInducedFamily h𝓕
  have hT := isInduced_ofInducedFamily h𝓖
  have key : ofInducedFamily p π 𝓕 h𝓕 = ofInducedFamily p π 𝓖 h𝓖 := by
    refine Subdivision.eq_of_maximal fun C => ?_
    rw [← faceFamily_ofInducedFamily h𝓕, ← faceFamily_ofInducedFamily h𝓖] at h
    have h1 := h (convexHull ℝ (p '' (C : Set ι)))
    rw [maximal_faceFamily_iff hS, maximal_faceFamily_iff hT] at h1
    constructor
    · intro hC
      obtain ⟨D, hD, hDC⟩ := h1.1 ⟨C, hC, rfl⟩
      rwa [convexHull_injOn_isCellFace (hT D hD.prop) (hS C hC.prop) hDC] at hD
    · intro hC
      obtain ⟨D, hD, hDC⟩ := h1.2 ⟨C, hC, rfl⟩
      rwa [convexHull_injOn_isCellFace (hS D hD.prop) (hT C hC.prop) hDC] at hD
  rw [← faceFamily_ofInducedFamily h𝓕, ← faceFamily_ofInducedFamily h𝓖, key]

omit [FiniteDimensional ℝ V] in
/-- **The faces of a coherent subdivision are the preimages of lower faces**: the linear functional
`f` gives the map `y ↦ (π y, f y)` to `E × ℝ`. The members of the family of the coherent subdivision
for `f` are the parts of the polytope `P` over the lower faces of the image of `P`. -/
theorem faceFamily_regularSubdivision (p : ι → V) (π : V →ₗ[ℝ] E) (f : V →ₗ[ℝ] ℝ) :
    faceFamily (regularSubdivision (fun i => π (p i)) fun i => f (p i)) p =
      (fun G => convexHull ℝ (range p) ∩ π.prod f ⁻¹' G) ''
        {G | Polytopes.IsLowerFace (π.prod f '' convexHull ℝ (range p)) G} := by
  classical
  have hP : IsPolytope (convexHull ℝ (range p)) := by
    rw [← image_univ, ← Finset.coe_univ]
    exact isPolytope_convexHull_image p _
  have hQ := hP.image_linearMap (π.prod f)
  -- the face over the lower face of an affine function
  have key (ℓ : E →ᵃ[ℝ] ℝ) (hℓ : ∀ i, ℓ (π (p i)) ≤ f (p i)) (C : Finset ι)
      (hC : ∀ i, i ∈ C ↔ ℓ (π (p i)) = f (p i)) :
      convexHull ℝ (p '' (C : Set ι)) = {y ∈ convexHull ℝ (range p) | f y = ℓ (π y)} := by
    have hval (z : V) : (f.toAffineMap - ℓ.comp π.toAffineMap) z = f z - ℓ (π z) := rfl
    have h := sep_convexHull_image (a := p) (C := Finset.univ) (F := C)
      (f.toAffineMap - ℓ.comp π.toAffineMap) (fun i _ => by
        rw [hval]; exact sub_nonneg.2 (hℓ i)) fun i => by
        rw [hC, hval, sub_eq_zero, eq_comm (a := f (p i))]; simp
    rw [← h, Finset.coe_univ, image_univ]
    ext y
    rw [mem_sep_iff, mem_sep_iff, hval, sub_eq_zero]
  ext F
  constructor
  · rintro ⟨C, ⟨hne, ℓ, hℓ, hC⟩, rfl⟩
    have h1 := key ℓ hℓ C hC
    have hle : ∀ y ∈ convexHull ℝ (range p), ℓ (π y) ≤ f y := fun y hy => by
      obtain ⟨w, hw⟩ := mem_convexHull_range_iff.1 hy
      have h2 : IsRep (fun i => π (p i)) w (π y) :=
        ⟨hw.nonneg, hw.sum_eq, by rw [← hw.sum_smul, map_sum]; simp_rw [map_smul]⟩
      refine (h2.le_cost fun i _ => hℓ i).trans_eq ?_
      rw [← hw.sum_smul, map_sum]
      simp
    refine ⟨{q ∈ π.prod f '' convexHull ℝ (range p) | q.2 = ℓ q.1},
      (Polytopes.isLowerFace_iff hQ).2 ⟨?_, ℓ, ?_, rfl⟩, ?_⟩
    · obtain ⟨y, hy⟩ := (hne.to_set.image p).convexHull (𝕜 := ℝ)
      rw [h1] at hy
      exact ⟨_, mem_image_of_mem _ hy.1, hy.2⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact hle y hy
    · beta_reduce
      rw [h1]
      ext y
      exact ⟨fun hy => ⟨hy.1, hy.2.2⟩, fun hy => ⟨hy.1, mem_image_of_mem _ hy.1, hy.2⟩⟩
  · rintro ⟨G, hG, rfl⟩
    obtain ⟨hne, ℓ, hℓ, rfl⟩ := (Polytopes.isLowerFace_iff hQ).1 hG
    have hℓ' : ∀ i, ℓ (π (p i)) ≤ f (p i) := fun i =>
      hℓ _ (mem_image_of_mem _ (subset_convexHull ℝ _ (mem_range_self i)))
    have h1 := key ℓ hℓ' (Finset.univ.filter fun i => ℓ (π (p i)) = f (p i)) (by simp)
    have h2 : convexHull ℝ (range p) ∩ π.prod f ⁻¹'
        {q ∈ π.prod f '' convexHull ℝ (range p) | q.2 = ℓ q.1} =
        {y ∈ convexHull ℝ (range p) | f y = ℓ (π y)} := by
      ext y
      exact ⟨fun hy => ⟨hy.1, hy.2.2⟩, fun hy => ⟨hy.1, mem_image_of_mem _ hy.1, hy.2⟩⟩
    refine ⟨_, ⟨?_, ℓ, hℓ', by simp⟩, h1.trans h2.symm⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := hne
    have h3 : y ∈ {y ∈ convexHull ℝ (range p) | f y = ℓ (π y)} := ⟨hy, hy'⟩
    rw [← h1] at h3
    obtain ⟨_, i, hi, -⟩ := convexHull_nonempty_iff.1 ⟨y, h3⟩
    exact ⟨i, Finset.mem_coe.1 hi⟩

end TopComb.FiberPolytopes
