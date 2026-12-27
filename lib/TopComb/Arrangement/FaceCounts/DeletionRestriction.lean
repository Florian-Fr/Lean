module

public import TopComb.Arrangement.FaceCounts.SimpleArrangements

/-!
# Deletion and restriction for the faces of an arrangement

Let `f i`, `i : ι`, be affine forms on a vector space `V` over an ordered field. The arrangement of
a subfamily `f ∘ e` has the restricted sign vectors as faces, and the arrangement that is induced on
an affine subspace, given as the image of an injective affine map `φ : W →ᵃ V`, has the forms
`f i ∘ φ`. The case of one deleted form `f i` is treated in detail: a face of the smaller
arrangement is a face of the larger one, or lies on one side of the hyperplane of `f i`, or is cut
by it into three faces.

## Main definitions

* `AffineArrangement.deletion f i`: the forms `f j`, `j ≠ i`.
* `AffineArrangement.extendSign i τ ε`: the sign vector `τ` with the additional sign `ε` at `i`.
* `AffineArrangement.IsCut f i τ`: the hyperplane of `f i` meets the face `τ` of the deletion and
  does not contain it.

## Main results

* `AffineArrangement.faces_restrict`, `AffineArrangement.faceDim_restrict`: the faces of the
  restriction to a flat are the faces in this flat, with the same dimensions.
* `AffineArrangement.IsGeneralPosition.restrict`: the restriction of a simple arrangement to one of
  its flats is simple.
* `AffineArrangement.extendSign_mem_faces_of_isCut`, `AffineArrangement.existsUnique_of_not_isCut`:
  a face is cut into three faces, or it stays a face.
* `AffineArrangement.ncard_faces_dim_deletion`: **deletion and restriction for face numbers**: the
  number of `k`-faces is the number of `k`-faces of the deletion plus the numbers of the faces of
  dimension `k` and `k + 1` of the deletion that are cut by the hyperplane.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Sections 6.1 and 6.4.
-/

@[expose] public section

open Module

namespace TopComb.AffineArrangement

section Field

variable {ι K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Every nonempty affine subspace is the image of an injective affine map from a vector space of
the same dimension. -/
theorem exists_injective_range_eq [FiniteDimensional K V] [FiniteDimensional K W]
    {E : AffineSubspace K V} (hE : (E : Set V).Nonempty)
    (hW : finrank K W = finrank K E.direction) :
    ∃ φ : W →ᵃ[K] V, Function.Injective φ ∧ Set.range φ = E := by
  obtain ⟨x, hx⟩ := hE
  let e : W ≃ₗ[K] E.direction := LinearEquiv.ofFinrankEq _ _ hW
  refine ⟨(E.direction.subtype.comp e.toLinearMap).toAffineMap + AffineMap.const K W x, ?_, ?_⟩
  · intro a b h
    simpa using h
  · ext y
    constructor
    · rintro ⟨a, rfl⟩
      simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction (e a).2 hx
    · intro hy
      refine ⟨e.symm ⟨y - x, AffineSubspace.vsub_mem_direction hy hx⟩, ?_⟩
      simp

/-- The forms of an arrangement on the source of an affine map `φ`; for an injective map this is the
restriction of the arrangement to the image of `φ`. -/
def restrict (f : ι → V →ᵃ[K] K) (φ : W →ᵃ[K] V) : ι → W →ᵃ[K] K := fun i => (f i).comp φ

@[simp] theorem restrict_apply (f : ι → V →ᵃ[K] K) (φ : W →ᵃ[K] V) (i : ι) (y : W) :
    restrict f φ i y = f i (φ y) := rfl

/-- The flats of a restriction are the intersections of the flats with the subspace. -/
theorem finrank_direction_flat_restrict {f : ι → V →ᵃ[K] K} {φ : W →ᵃ[K] V}
    (hφ : Function.Injective φ) {t : Finset ι} {E : AffineSubspace K V}
    (h : φ '' (flat (restrict f φ) ⊤ t : Set W) = E) :
    finrank K (flat (restrict f φ) ⊤ t).direction = finrank K E.direction := by
  have h1 : (flat (restrict f φ) ⊤ t).map φ = E := SetLike.coe_injective (by
    rw [AffineSubspace.coe_map, h])
  have h2 : Function.Injective φ.linear := φ.linear_injective_iff.2 hφ
  rw [← h1, AffineSubspace.map_direction]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ h2 _))

/-- **The restriction of a simple arrangement to one of its flats is simple.** -/
theorem IsGeneralPosition.restrict {f : ι → V →ᵃ[K] K} (hf : IsGeneralPosition f)
    {t : Finset ι} (ht : t.card ≤ finrank K V) {φ : W →ᵃ[K] V} (hφ : Function.Injective φ)
    (hr : Set.range φ = flat f ⊤ t) :
    IsGeneralPosition fun i : {i // i ∉ t} => restrict f φ i := by
  classical
  have key : ∀ s : Finset {i // i ∉ t},
      φ '' (flat (fun i : {i // i ∉ t} => AffineArrangement.restrict f φ i) ⊤ s : Set W) =
        flat f ⊤ (t ∪ s.image Subtype.val) := by
    intro s
    ext x
    rw [SetLike.mem_coe, ← flat_flat, mem_flat, ← SetLike.mem_coe, ← hr]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨y, rfl⟩, fun i hi => ?_⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
      exact (mem_flat.1 hy).2 j hj
    · rintro ⟨⟨y, rfl⟩, h⟩
      exact ⟨y, mem_flat.2 ⟨AffineSubspace.mem_top K W y, fun i hi =>
        h i (Finset.mem_image_of_mem _ hi)⟩, rfl⟩
  have hcard : ∀ s : Finset {i // i ∉ t},
      (t ∪ s.image Subtype.val).card = t.card + s.card := by
    intro s
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Subtype.val_injective]
    rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hi'
    exact j.2 hi
  have hW : finrank K W + t.card = finrank K V := by
    have h1 := finrank_direction_flat_restrict (f := f) hφ (t := ∅) (E := flat f ⊤ t)
      (by rw [flat_empty, AffineSubspace.top_coe, Set.image_univ, hr])
    rw [flat_empty, AffineSubspace.direction_top, finrank_top] at h1
    rw [h1]
    exact ((hf t).1 ht).2
  intro s
  have h1 := hf (t ∪ s.image Subtype.val)
  rw [hcard, ← key, Set.image_nonempty] at h1
  refine ⟨fun hs => ?_, fun hs => h1.2 (by omega)⟩
  obtain ⟨h2, h3⟩ := h1.1 (by omega)
  refine ⟨h2, ?_⟩
  have h4 := finrank_direction_flat_restrict (f := fun i : {i // i ∉ t} => f i) hφ (t := s)
    (key s)
  have h5 : (fun i : {i // i ∉ t} => AffineArrangement.restrict f φ i) =
      AffineArrangement.restrict (fun i : {i // i ∉ t} => f i) φ := rfl
  rw [h5, h4]
  omega

/-- The arrangement without the form `f i`. -/
def deletion (f : ι → V →ᵃ[K] K) (i : ι) : {j // j ≠ i} → V →ᵃ[K] K := fun j => f j

@[simp] theorem deletion_apply (f : ι → V →ᵃ[K] K) (i : ι) (j : {j // j ≠ i}) :
    deletion f i j = f j := rfl

theorem IsGeneralPosition.deletion {f : ι → V →ᵃ[K] K} (hf : IsGeneralPosition f) (i : ι) :
    IsGeneralPosition (deletion f i) :=
  hf.comp_injective Subtype.val_injective

end Field

variable {ι κ K V W : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {f : ι → V →ᵃ[K] K} {i : ι} {x : V}

/-! ### Subfamilies and restrictions -/

theorem signVector_comp (e : κ → ι) (x : V) : signVector (f ∘ e) x = signVector f x ∘ e := rfl

/-- The faces of a subfamily are the restricted sign vectors. -/
theorem faces_comp (e : κ → ι) : faces (f ∘ e) = (fun σ => σ ∘ e) '' faces f := by
  rw [faces, faces, ← Set.range_comp]
  rfl

theorem signVector_restrict (φ : W →ᵃ[K] V) (y : W) :
    signVector (restrict f φ) y = signVector f (φ y) := rfl

/-- The faces of the restriction to a flat are the faces that lie in this flat. -/
theorem faces_restrict {t : Finset ι} {φ : W →ᵃ[K] V} (hr : Set.range φ = flat f ⊤ t) :
    faces (restrict f φ) = {σ ∈ faces f | ∀ i ∈ t, σ i = 0} := by
  ext σ
  constructor
  · rintro ⟨y, rfl⟩
    have hy : φ y ∈ (flat f ⊤ t : Set V) := hr ▸ ⟨y, rfl⟩
    exact ⟨⟨φ y, rfl⟩, fun i hi => signVector_eq_zero_iff.2 ((mem_flat.1 hy).2 i hi)⟩
  · rintro ⟨⟨x, rfl⟩, h⟩
    have hx : x ∈ (flat f ⊤ t : Set V) := mem_flat.2 ⟨AffineSubspace.mem_top K V x, fun i hi =>
      signVector_eq_zero_iff.1 (h i hi)⟩
    rw [← hr] at hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨y, rfl⟩

omit [LinearOrder K] in
/-- The restriction to a flat preserves the dimensions of the faces in this flat. -/
theorem faceDim_restrict [Fintype ι] {t : Finset ι} {φ : W →ᵃ[K] V} (hφ : Function.Injective φ)
    (hr : Set.range φ = flat f ⊤ t) {σ : ι → SignType} (hσ : ∀ i ∈ t, σ i = 0) :
    faceDim (restrict f φ) σ = faceDim f σ := by
  refine finrank_direction_flat_restrict hφ ?_
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact mem_faceSpan.2 fun i hi => (mem_flat.1 hy).2 i (by simpa using hi)
  · intro hx
    have hx' : x ∈ (flat f ⊤ t : Set V) := mem_flat.2 ⟨AffineSubspace.mem_top K V x, fun i hi =>
      mem_faceSpan.1 hx i (hσ i hi)⟩
    rw [← hr] at hx'
    obtain ⟨y, rfl⟩ := hx'
    exact ⟨y, mem_flat.2 ⟨AffineSubspace.mem_top K W y, fun i hi =>
      mem_faceSpan.1 hx i (by simpa using hi)⟩, rfl⟩

/-! ### Deletion of one form -/

/-- The sign vector `τ` of the indices different from `i` with the additional sign `ε` at `i`. -/
def extendSign [DecidableEq ι] (i : ι) (τ : {j // j ≠ i} → SignType) (ε : SignType) :
    ι → SignType := fun j => if h : j = i then ε else τ ⟨j, h⟩

section ExtendSign

variable [DecidableEq ι] {τ : {j // j ≠ i} → SignType} {ε : SignType} {σ : ι → SignType}

@[simp] theorem extendSign_self : extendSign i τ ε i = ε := by simp [extendSign]

@[simp] theorem extendSign_val (j : {j // j ≠ i}) : extendSign i τ ε j = τ j := by
  simp [extendSign, j.2]

theorem extendSign_eq_iff : extendSign i τ ε = σ ↔ (∀ j : {j // j ≠ i}, σ j = τ j) ∧ σ i = ε := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h, rfl⟩
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · exact (extendSign_val ⟨j, hj⟩).trans (h ⟨j, hj⟩).symm

theorem extendSign_restrict (σ : ι → SignType) :
    extendSign i (fun j => σ j) (σ i) = σ := extendSign_eq_iff.2 ⟨fun _ => rfl, rfl⟩

theorem extendSign_mem_faces_iff : extendSign i τ ε ∈ faces f ↔
    ∃ x, signVector (deletion f i) x = τ ∧ SignType.sign (f i x) = ε := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, funext fun j => ?_, ?_⟩
    · exact (congrFun hx j).trans (extendSign_val j)
    · exact (congrFun hx i).trans extendSign_self
  · rintro ⟨x, rfl, rfl⟩
    exact ⟨x, (extendSign_restrict (signVector f x)).symm⟩

theorem mem_faces_of_extendSign (h : extendSign i τ ε ∈ faces f) : τ ∈ faces (deletion f i) := by
  obtain ⟨x, h, -⟩ := extendSign_mem_faces_iff.1 h
  exact ⟨x, h⟩

theorem exists_extendSign_mem_faces (h : τ ∈ faces (deletion f i)) :
    ∃ ε, extendSign i τ ε ∈ faces f := by
  obtain ⟨x, h⟩ := h
  exact ⟨_, extendSign_mem_faces_iff.2 ⟨x, h, rfl⟩⟩

end ExtendSign

variable [Fintype ι] [DecidableEq ι] {τ : {j // j ≠ i} → SignType} {ε : SignType}

/-- The face `τ` of the arrangement without the form `f i` is cut by the hyperplane of `f i`: the
hyperplane meets the face, but does not contain it. -/
def IsCut (f : ι → V →ᵃ[K] K) (i : ι) (τ : {j // j ≠ i} → SignType) : Prop :=
  extendSign i τ 0 ∈ faces f ∧ ¬faceSpan (deletion f i) τ ≤ hyperplane (f i)

omit [LinearOrder K] in
theorem faceSpan_extendSign_of_ne_zero (hε : ε ≠ 0) :
    faceSpan f (extendSign i τ ε) = faceSpan (deletion f i) τ := by
  ext x
  rw [mem_faceSpan, mem_faceSpan]
  refine ⟨fun h j hj => h j (by rwa [extendSign_val]), fun h j hj => ?_⟩
  have hji : j ≠ i := fun h => hε (by simpa [h] using hj)
  exact h ⟨j, hji⟩ ((extendSign_val ⟨j, hji⟩).symm.trans hj)

omit [LinearOrder K] in
theorem faceSpan_extendSign_zero :
    faceSpan f (extendSign i τ 0) = faceSpan (deletion f i) τ ⊓ hyperplane (f i) := by
  ext x
  rw [AffineSubspace.mem_inf_iff, mem_faceSpan, mem_faceSpan, mem_hyperplane]
  refine ⟨fun h => ⟨fun j hj => h j (by rwa [extendSign_val]), h i extendSign_self⟩,
    fun h j hj => ?_⟩
  by_cases hji : j = i
  · exact hji ▸ h.2
  · exact h.1 ⟨j, hji⟩ ((extendSign_val ⟨j, hji⟩).symm.trans hj)

omit [LinearOrder K] in
/-- The part of a face on one side of the hyperplane of `f i` has the dimension of the face. -/
theorem faceDim_extendSign_of_ne_zero (hε : ε ≠ 0) :
    faceDim f (extendSign i τ ε) = faceDim (deletion f i) τ := by
  rw [faceDim, faceDim, faceSpan_extendSign_of_ne_zero hε]

/-- The part of a face in a hyperplane that cuts it has dimension one less. -/
theorem IsCut.faceDim_add_one [FiniteDimensional K V] (h : IsCut f i τ) :
    faceDim f (extendSign i τ 0) + 1 = faceDim (deletion f i) τ := by
  obtain ⟨⟨x, hx⟩, h2⟩ := h
  have hx' : x ∈ faceSpan f (extendSign i τ 0) := faceSet_subset_faceSpan hx
  rw [faceSpan_extendSign_zero] at hx'
  rw [faceDim, faceDim, faceSpan_extendSign_zero]
  exact finrank_direction_inf_hyperplane hx' h2

omit [LinearOrder K] in
/-- A face that lies in the hyperplane of `f i` is a face of the larger arrangement. -/
theorem faceDim_extendSign_zero_of_le (h : faceSpan (deletion f i) τ ≤ hyperplane (f i)) :
    faceDim f (extendSign i τ 0) = faceDim (deletion f i) τ := by
  rw [faceDim, faceDim, faceSpan_extendSign_zero, inf_eq_left.2 h]

/-- In a simple arrangement every face in the hyperplane of `f i` is a part of a face of the smaller
arrangement that is cut by this hyperplane. -/
theorem isCut_of_isGeneralPosition (hf : IsGeneralPosition f) (h : extendSign i τ 0 ∈ faces f) :
    IsCut f i τ := by
  refine ⟨h, fun h' => ?_⟩
  obtain ⟨x, hx, -⟩ := extendSign_mem_faces_iff.1 h
  have hx' : x ∈ faceSpan (deletion f i) τ := faceSet_subset_faceSpan hx
  have h1 : faceSpan (deletion f i) τ = flat f ⊤ (Finset.univ.filter fun j =>
      extendSign i τ 1 j = 0) := (faceSpan_extendSign_of_ne_zero one_ne_zero).symm
  rw [h1] at h' hx'
  exact hf.not_flat_le hx' (by simp) h'

variable [IsStrictOrderedRing K]

/-- **A face that is cut by the hyperplane of `f i` consists of three faces**: it has points in the
hyperplane and on both sides. -/
theorem extendSign_mem_faces_of_isCut (h : IsCut f i τ) (ε : SignType) :
    extendSign i τ ε ∈ faces f := by
  obtain ⟨h0, hE⟩ := h
  obtain ⟨x, hx, hxi⟩ := extendSign_mem_faces_iff.1 h0
  rw [sign_eq_zero_iff] at hxi
  have hxE : x ∈ faceSpan (deletion f i) τ := faceSet_subset_faceSpan hx
  obtain ⟨v, hv, hl⟩ := exists_linear_ne_zero (x := x)
    ((AffineSubspace.mem_inf_iff _ _ _).2 ⟨hxE, mem_hyperplane.2 hxi⟩) hE
  obtain ⟨δ, hδ, h1⟩ := exists_pos_signsOn (f := deletion f i)
    (s := Finset.univ.filter fun j => deletion f i j x ≠ 0) (x := x)
    (fun j hj => (Finset.mem_filter.1 hj).2) v
  have h2 : ∀ c, |c| ≤ δ → signVector (deletion f i) (x + c • v) = τ := fun c hc => by
    rw [← hx]
    funext j
    by_cases hj : deletion f i j x = 0
    · have h3 := (mem_direction_flat hxE).1 hv
      rw [signVector, signVector, map_add_smul, hj, h3.2 j ?_, mul_zero, add_zero]
      rw [Finset.mem_filter_univ, ← hx]
      exact signVector_eq_zero_iff.2 hj
    · exact signsOn_eq_iff.1 (h1 c hc) j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
  have h3 : ∀ c, f i (x + c • v) = c * (f i).linear v := fun c => by
    rw [map_add_smul, hxi, zero_add]
  have h4 : |δ| ≤ δ := (abs_of_pos hδ).le
  have h5 : |-δ| ≤ δ := by rwa [abs_neg]
  rw [extendSign_mem_faces_iff]
  rcases SignType.trichotomy ε with rfl | rfl | rfl
  · rcases lt_or_gt_of_ne hl with hl | hl
    · exact ⟨_, h2 δ h4, by rw [h3, sign_neg (mul_neg_of_pos_of_neg hδ hl)]⟩
    · exact ⟨_, h2 (-δ) h5, by rw [h3, sign_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos hδ) hl)]⟩
  · exact ⟨x, hx, sign_eq_zero_iff.2 hxi⟩
  · rcases lt_or_gt_of_ne hl with hl | hl
    · exact ⟨_, h2 (-δ) h5, by rw [h3, sign_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hδ) hl)]⟩
    · exact ⟨_, h2 δ h4, by rw [h3, sign_pos (mul_pos hδ hl)]⟩

/-- A face with points on both sides of the hyperplane of `f i` is cut by it. -/
theorem isCut_of_mem_of_mem (h : extendSign i τ 1 ∈ faces f) (h' : extendSign i τ (-1) ∈ faces f) :
    IsCut f i τ := by
  obtain ⟨x, hx, hxi⟩ := extendSign_mem_faces_iff.1 h
  obtain ⟨y, hy, hyi⟩ := extendSign_mem_faces_iff.1 h'
  rw [sign_eq_one_iff] at hxi
  rw [sign_eq_neg_one_iff] at hyi
  constructor
  · have hd : 0 < f i x - f i y := by linarith
    refine extendSign_mem_faces_iff.2 ⟨x + (f i x / (f i x - f i y)) • (y - x), ?_, ?_⟩
    · rw [← hx]
      funext j
      rw [signVector, map_add_smul, linear_sub]
      exact sign_add_mul_sub ((congrFun hx j).trans (congrFun hy j).symm) (by positivity)
        ((div_le_one hd).2 (by linarith))
    · rw [sign_eq_zero_iff, map_add_smul, linear_sub]
      field_simp
      ring
  · intro hE
    have := mem_hyperplane.1 (hE (faceSet_subset_faceSpan hx))
    exact hxi.ne' this

/-- **A face that is not cut by the hyperplane of `f i` is a face of the larger arrangement**: all
its points have the same sign at `f i`. -/
theorem existsUnique_of_not_isCut (hτ : τ ∈ faces (deletion f i)) (h : ¬IsCut f i τ) :
    ∃! ε, extendSign i τ ε ∈ faces f := by
  obtain ⟨ε, hε⟩ := exists_extendSign_mem_faces hτ
  have key : extendSign i τ 0 ∈ faces f → ∀ ε', extendSign i τ ε' ∈ faces f → ε' = 0 := by
    intro h0 ε' h'
    by_contra h1
    refine h ⟨h0, fun hE => h1 ?_⟩
    obtain ⟨y, hy, rfl⟩ := extendSign_mem_faces_iff.1 h'
    exact sign_eq_zero_iff.2 (mem_hyperplane.1 (hE (faceSet_subset_faceSpan hy)))
  refine ⟨ε, hε, fun ε' hε' => ?_⟩
  rcases SignType.trichotomy ε with rfl | rfl | rfl <;>
    rcases SignType.trichotomy ε' with rfl | rfl | rfl
  · rfl
  · exact (key hε' _ hε).symm
  · exact absurd (isCut_of_mem_of_mem hε' hε) h
  · exact key hε _ hε'
  · rfl
  · exact key hε _ hε'
  · exact absurd (isCut_of_mem_of_mem hε hε') h
  · exact (key hε' _ hε).symm
  · rfl

omit [IsStrictOrderedRing K] in
/-- If a face that is not cut has the sign `ε`, then it has the same dimension in the larger
arrangement. -/
theorem faceDim_of_not_isCut (h : ¬IsCut f i τ) (hε : extendSign i τ ε ∈ faces f) :
    faceDim f (extendSign i τ ε) = faceDim (deletion f i) τ := by
  by_cases h0 : ε = 0
  · subst h0
    refine faceDim_extendSign_zero_of_le ?_
    by_contra h1
    exact h ⟨hε, h1⟩
  · exact faceDim_extendSign_of_ne_zero h0

open scoped Classical in
/-- **Deletion and restriction for the face numbers.** Let `c m` be the number of the faces of
dimension `m` of the arrangement without the form `f i` that are cut by the hyperplane of `f i`.
The number of faces of dimension `k` is the number of faces of dimension `k` of the smaller
arrangement plus `c k + c (k + 1)`. -/
theorem ncard_faces_dim_deletion [FiniteDimensional K V] (i : ι) (k : ℕ) :
    {σ ∈ faces f | faceDim f σ = k}.ncard =
      {τ ∈ faces (deletion f i) | faceDim (deletion f i) τ = k}.ncard +
      {τ | IsCut f i τ ∧ faceDim (deletion f i) τ = k}.ncard +
      {τ | IsCut f i τ ∧ faceDim (deletion f i) τ = k + 1}.ncard := by
  let e : ({j // j ≠ i} → SignType) × SignType ≃ (ι → SignType) :=
    { toFun := fun p => extendSign i p.1 p.2
      invFun := fun σ => (fun j => σ j, σ i)
      left_inv := fun p => by simp
      right_inv := fun σ => extendSign_restrict σ }
  have hmem : ∀ τ, IsCut f i τ → τ ∈ faces (deletion f i) := fun τ h => mem_faces_of_extendSign h.1
  simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]
  rw [← e.sum_comp, Fintype.sum_prod_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  change ∑ ε, (if extendSign i τ ε ∈ faces f ∧ faceDim f (extendSign i τ ε) = k then 1 else 0) = _
  by_cases hτ : τ ∈ faces (deletion f i)
  · by_cases hc : IsCut f i τ
    · have h0 := hc.faceDim_add_one
      have huniv : (Finset.univ : Finset SignType) = {0, -1, 1} := rfl
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      simp only [extendSign_mem_faces_of_isCut hc, true_and, hc, hτ,
        faceDim_extendSign_of_ne_zero (f := f) (i := i) (τ := τ) (ε := -1) (by decide),
        faceDim_extendSign_of_ne_zero (f := f) (i := i) (τ := τ) (ε := 1) (by decide), ← h0,
        add_left_inj]
      omega
    · obtain ⟨ε, hε, hu⟩ := existsUnique_of_not_isCut hτ hc
      rw [Finset.sum_eq_single ε (fun ε' _ h => ite_eq_right fun h' => h (hu ε' h'.1)) (by simp),
        faceDim_of_not_isCut hc hε]
      simp [hc, hτ, hε]
  · have h1 : ∀ ε, extendSign i τ ε ∉ faces f := fun ε h => hτ (mem_faces_of_extendSign h)
    have h2 : ¬IsCut f i τ := fun h => hτ (hmem τ h)
    simp [h1, h2, hτ]

end TopComb.AffineArrangement
