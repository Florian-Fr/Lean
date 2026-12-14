module

public import TopComb.PLMfd.Geometric
public import Mathlib.Analysis.Convex.Star

@[expose] public section

/-!
# Open stars of finite geometric simplicial complexes

The open star of a face consists of the points whose barycentric coordinates at all its
vertices are positive. Its finite intersections are open stars of faces, and each nonempty
open star is bounded and star-convex about the barycenter of its face. These are the open sets
used in Theorem 5.4 of arXiv:1602.04131.
-/

noncomputable section

open Set TopComb Geometry TauCeti PreAbstractSimplicialComplex

namespace EuclideanRips

section Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive-coordinate description of the open star of a face. -/
def coordStar (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) : Set (ι → ℝ) :=
  {z | z ∈ realizedCoords K ∧ ∀ v ∈ σ, 0 < z v}

/-- The coordinate vector of the barycenter of a nonempty finite face. -/
def coordBarycenter (σ : Finset ι) (v : ι) : ℝ :=
  if v ∈ σ then (σ.card : ℝ)⁻¹ else 0

omit [Fintype ι] in
theorem coordBarycenter_nonneg (σ : Finset ι) (v : ι) :
    0 ≤ coordBarycenter σ v := by
  simp only [coordBarycenter]
  split_ifs
  · positivity
  · exact le_rfl

omit [Fintype ι] in
theorem coordBarycenter_pos {σ : Finset ι} {v : ι} (hv : v ∈ σ) :
    0 < coordBarycenter σ v := by
  have hσ : (0 : ℝ) < σ.card := by exact_mod_cast Finset.card_pos.mpr ⟨v, hv⟩
  simp only [coordBarycenter, ite_eq_left hv]
  exact inv_pos.mpr hσ

theorem sum_coordBarycenter {σ : Finset ι} (hσ : σ.Nonempty) :
    ∑ v, coordBarycenter σ v = 1 := by
  have hc : (σ.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hσ
  simp [coordBarycenter, Finset.sum_ite_mem, hc]

theorem support_coordBarycenter {σ : Finset ι} (hσ : σ.Nonempty) :
    (Finset.univ.filter fun v => coordBarycenter σ v ≠ 0) = σ := by
  have hc : (σ.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hσ
  ext v
  simp [coordBarycenter, hc]

theorem coordBarycenter_mem {K : PreAbstractSimplicialComplex ι} {σ : Finset ι}
    (hσ : σ ∈ K) : coordBarycenter σ ∈ coordStar K σ := by
  have hn := (K.isRelLowerSet_faces hσ).1
  refine ⟨mem_realizedCoords_iff.mpr ⟨coordBarycenter_nonneg σ,
    sum_coordBarycenter hn, ?_⟩, fun _ hv => coordBarycenter_pos hv⟩
  rwa [support_coordBarycenter hn]

theorem coordStar_nonempty_iff {K : PreAbstractSimplicialComplex ι} {σ : Finset ι}
    (hσ : σ.Nonempty) : (coordStar K σ).Nonempty ↔ σ ∈ K := by
  constructor
  · rintro ⟨z, hz, hpos⟩
    exact (K.isRelLowerSet_faces (mem_realizedCoords_iff.mp hz).2.2).2
      (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpos v hv).ne'⟩) hσ
  · intro h
    exact ⟨_, coordBarycenter_mem h⟩

theorem starConvex_coordStar {K : PreAbstractSimplicialComplex ι} {σ : Finset ι}
    (hσ : σ ∈ K) : StarConvex ℝ (coordBarycenter σ) (coordStar K σ) := by
  intro z hz a b ha hb hab
  have hw := coordBarycenter_mem hσ
  have hzn := mem_realizedCoords_iff.mp hz.1
  have hwn := mem_realizedCoords_iff.mp hw.1
  have hsum : ∑ v, (a • coordBarycenter σ + b • z) v = 1 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hwn.2.1, hzn.2.1, mul_one, hab]
  have hsupp : (Finset.univ.filter fun v => (a • coordBarycenter σ + b • z) v ≠ 0) ⊆
      Finset.univ.filter fun v => z v ≠ 0 := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hvz
    have hvσ : v ∉ σ := fun hv => (hz.2 v hv).ne' hvz
    have hvw : coordBarycenter σ v = 0 := by simp [coordBarycenter, hvσ]
    exact (Finset.mem_filter.mp hv).2 (by simp [hvw, hvz])
  have hne : (Finset.univ.filter fun v =>
      (a • coordBarycenter σ + b • z) v ≠ 0).Nonempty := by
    by_contra h
    have hz : ∀ v, (a • coordBarycenter σ + b • z) v = 0 := by
      simpa only [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff,
        Finset.mem_univ, true_implies, not_not] using h
    simp only [hz, Finset.sum_const_zero] at hsum
    norm_num at hsum
  refine ⟨mem_realizedCoords_iff.mpr ⟨fun v => ?_, hsum,
    (K.isRelLowerSet_faces hzn.2.2).2 hsupp hne⟩, fun v hv => ?_⟩
  · exact add_nonneg (mul_nonneg ha (hwn.1 v)) (mul_nonneg hb (hzn.1 v))
  · change 0 < a * coordBarycenter σ v + b * z v
    have hwv := hw.2 v hv
    have hzv := hz.2 v hv
    rcases lt_or_eq_of_le ha with hapos | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos hapos hwv) (mul_nonneg hb hzv.le)
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hzv

end Coordinates

section Geometric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (L : SimplicialComplex ℝ E) [Fintype L.vertices] [DecidableEq L.vertices]

/-- The open star as a subset of the Euclidean realization of a geometric complex. -/
def openStar (σ : Finset L.vertices) : Set E :=
  baryMap L '' coordStar (vertexComplex L) σ

/-- The barycenter of a geometric face. -/
def faceBarycenter (σ : Finset L.vertices) : E := baryMap L (coordBarycenter σ)

theorem openStar_subset_space (σ : Finset L.vertices) : openStar L σ ⊆ L.space := by
  rintro x ⟨z, hz, rfl⟩
  rw [← image_baryMap (K := L)]
  exact ⟨z, hz.1, rfl⟩

theorem openStar_nonempty_iff {σ : Finset L.vertices} (hσ : σ.Nonempty) :
    (openStar L σ).Nonempty ↔ σ ∈ vertexComplex L := by
  rw [openStar, image_nonempty]
  exact coordStar_nonempty_iff hσ

theorem faceBarycenter_mem_openStar {σ : Finset L.vertices}
    (hσ : σ ∈ vertexComplex L) : faceBarycenter L σ ∈ openStar L σ :=
  ⟨_, coordBarycenter_mem hσ, rfl⟩

/-- Open stars are star-convex about the barycenters of their faces. -/
theorem starConvex_openStar {σ : Finset L.vertices} (hσ : σ ∈ vertexComplex L) :
    StarConvex ℝ (faceBarycenter L σ) (openStar L σ) :=
  (starConvex_coordStar hσ).linear_image (baryMap L).toLinearMap

/-- The coordinate realization and the geometric realization are homeomorphic under the
barycentric map. -/
def baryHomeomorph : realizedCoords (vertexComplex L) ≃ₜ L.space := by
  let f : realizedCoords (vertexComplex L) → L.space := fun z =>
    ⟨baryMap L z, by
      rw [← image_baryMap (K := L)]
      exact ⟨z, z.property, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro z w h
      apply Subtype.ext
      exact injOn_baryMap z.property w.property (congrArg Subtype.val h)
    · intro x
      have hx : (x : E) ∈ baryMap L '' realizedCoords (vertexComplex L) := by
        rw [image_baryMap]
        exact x.property
      obtain ⟨z, hz, hzx⟩ := hx
      exact ⟨⟨z, hz⟩, Subtype.ext hzx⟩
  let e := Equiv.ofBijective f hf
  have he : Continuous e :=
    ((baryMap L).continuous.comp continuous_subtype_val).subtype_mk _
  letI : CompactSpace (realizedCoords (vertexComplex L)) :=
    isCompact_iff_compactSpace.mp (isCompactPolyhedron_realizedCoords _).isCompact
  exact he.homeoOfEquivCompactToT2

@[simp]
theorem baryHomeomorph_apply (z : realizedCoords (vertexComplex L)) :
    (baryHomeomorph L z : E) = baryMap L z := rfl

theorem baryMap_baryHomeomorph_symm (x : L.space) :
    baryMap L ((baryHomeomorph L).symm x) = x := by
  rw [← baryHomeomorph_apply, Homeomorph.apply_symm_apply]

theorem mem_openStar_iff_coords (σ : Finset L.vertices) (x : L.space) :
    (x : E) ∈ openStar L σ ↔
      ∀ v ∈ σ, 0 < ((baryHomeomorph L).symm x : L.vertices → ℝ) v := by
  constructor
  · rintro ⟨z, hz, hzx⟩
    have he : baryHomeomorph L ⟨z, hz.1⟩ = x := Subtype.ext hzx
    have hzi : (baryHomeomorph L).symm x = ⟨z, hz.1⟩ := by
      rw [← he, Homeomorph.symm_apply_apply]
    simpa [hzi] using hz.2
  · intro hpos
    exact ⟨_, ⟨((baryHomeomorph L).symm x).property, hpos⟩,
      baryMap_baryHomeomorph_symm L x⟩

/-- Open stars are relatively open in the geometric realization. -/
theorem isOpen_openStar (σ : Finset L.vertices) :
    IsOpen {x : L.space | (x : E) ∈ openStar L σ} := by
  have heq : {x : L.space | (x : E) ∈ openStar L σ} =
      ⋂ v ∈ σ, {x : L.space | 0 < ((baryHomeomorph L).symm x : L.vertices → ℝ) v} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    exact mem_openStar_iff_coords L σ x
  rw [heq]
  exact isOpen_biInter_finset fun v _ => isOpen_lt continuous_const
    ((continuous_apply v).comp (continuous_subtype_val.comp
      (baryHomeomorph L).symm.continuous))

/-- A finite geometric complex has compact geometric realization. -/
theorem isCompact_geometricSpace : IsCompact L.space := by
  rw [← image_baryMap (K := L)]
  exact (isCompactPolyhedron_realizedCoords (vertexComplex L)).isCompact.image
    (baryMap L).continuous

theorem isBounded_openStar (σ : Finset L.vertices) : Bornology.IsBounded (openStar L σ) :=
  (isCompact_geometricSpace L).isBounded.subset (openStar_subset_space L σ)

/-- Every point of the geometric realization is in a vertex's open star. -/
theorem exists_mem_openStar_singleton {x : E} (hx : x ∈ L.space) :
    ∃ v : L.vertices, x ∈ openStar L {v} := by
  obtain ⟨z, hz, rfl⟩ := (image_baryMap (K := L)).symm ▸ hx
  have hzn := mem_realizedCoords_iff.mp hz
  obtain ⟨v, hv⟩ := ((vertexComplex L).isRelLowerSet_faces hzn.2.2).1
  have hpos : 0 < z v := (hzn.1 v).lt_of_ne' (Finset.mem_filter.mp hv).2
  exact ⟨v, z, ⟨hz, fun w hw => by simpa only [Finset.mem_singleton.mp hw] using hpos⟩, rfl⟩

/-- Intersections of vertex stars are open stars of the corresponding finite sets. -/
theorem mem_openStar_iff_singletons (σ : Finset L.vertices) (x : E) :
    x ∈ openStar L σ ↔ x ∈ L.space ∧ ∀ v ∈ σ, x ∈ openStar L {v} := by
  constructor
  · intro hx
    refine ⟨openStar_subset_space L σ hx, ?_⟩
    rintro v hv
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨z, ⟨hz.1, fun w hw => by simpa only [Finset.mem_singleton.mp hw] using hz.2 v hv⟩,
      rfl⟩
  · rintro ⟨hx, hstars⟩
    rw [mem_openStar_iff_coords L σ ⟨x, hx⟩]
    intro v hv
    exact (mem_openStar_iff_coords L {v} ⟨x, hx⟩).mp (hstars v hv) v
      (Finset.mem_singleton_self v)

theorem openStar_empty : openStar L ∅ = L.space := by
  ext x
  rw [mem_openStar_iff_singletons]
  simp

/-- A nonempty finite intersection of vertex stars is the open star of that finite set. -/
theorem mem_openStar_iff_forall {σ : Finset L.vertices} (hσ : σ.Nonempty) (x : E) :
    x ∈ openStar L σ ↔ ∀ v ∈ σ, x ∈ openStar L {v} := by
  rw [mem_openStar_iff_singletons]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨v, hv⟩ := hσ
  exact openStar_subset_space L {v} (h v hv)

theorem openStar_eq_iInter {σ : Finset L.vertices} (hσ : σ.Nonempty) :
    openStar L σ = ⋂ v ∈ σ, openStar L {v} := by
  ext x
  simp only [mem_iInter]
  exact mem_openStar_iff_forall L hσ x

omit [DecidableEq L.vertices] in
theorem openStar_mono {σ τ : Finset L.vertices} (h : σ ⊆ τ) :
    openStar L τ ⊆ openStar L σ := by
  rintro x ⟨z, hz, rfl⟩
  exact ⟨z, ⟨hz.1, fun v hv => hz.2 v (h hv)⟩, rfl⟩

end Geometric

end EuclideanRips
