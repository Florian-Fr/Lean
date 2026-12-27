module

public import TopComb.Polytopes.AffineIsomorphism
public import TopComb.Polytopes.PolyhedronFaceNumbers

/-!
# Upper envelopes of affine functions and their projections

Let `f i` be finitely many continuous affine functions on a normed space `E`. The region of `i`
consists of the points at which `f i` is the largest of the functions. The regions are the
projections of faces of the polyhedron `{(x, t) | f i x ≤ t for all i}` of `E × ℝ`, the epigraph of
the upper envelope.

A family of regions `R i` has the faces `⋂ i ∈ σ, R i` with a nonempty set `σ` of indices, as far as
these sets are nonempty. This is the notion of a face for Voronoi diagrams and power diagrams.

## Main definitions

* `diagramFaces R`: the faces of a family `R` of regions.
* `envelopeRegion f i`, `envelopeEpigraph f`: the regions and the epigraph.

## Main results

* `envelopeFaceOrderIso`: **the projection is an isomorphism from the poset of the nonempty proper
  faces of the epigraph onto the poset of the faces of the regions**. `affineDim_image_fst`: it
  keeps the dimension.
* `isFacet_envelopeEpigraph_iff`: the facets correspond to the faces with interior points.
* `isFace_envelopeRegion_iff`: the nonempty faces of the polyhedron `envelopeRegion f i` are the
  faces of the diagram that belong to sets `σ` with `i ∈ σ`.
* `ncard_facets_envelopeRegion_le`: for `n` functions a region has at most `n - 1` facets.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 5.7.
-/

@[expose] public section

open Set Convex Module TopComb.Polytopes

namespace TopComb.VoronoiDiagrams

/-- **The faces of a family of regions** `R i`: the nonempty sets that are the intersection of the
regions with index in a nonempty set `σ`. Different sets `σ` can give the same face. -/
def diagramFaces {ι X : Type*} (R : ι → Set X) : Set (Set X) :=
  {C | C.Nonempty ∧ ∃ σ : Set ι, σ.Nonempty ∧ C = ⋂ i ∈ σ, R i}

theorem region_mem_diagramFaces {ι X : Type*} {R : ι → Set X} {i : ι} (h : (R i).Nonempty) :
    R i ∈ diagramFaces R := ⟨h, {i}, singleton_nonempty i, by simp⟩

theorem finite_diagramFaces {ι X : Type*} [Finite ι] (R : ι → Set X) : (diagramFaces R).Finite :=
  (finite_range fun σ : Set ι => ⋂ i ∈ σ, R i).subset fun _ ⟨_, σ, _, h⟩ => ⟨σ, h.symm⟩

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ι → E →ᴬ[ℝ] ℝ}
  {F : Set (E × ℝ)} {C : Set E} {σ : Set ι} {i : ι} {x : E} {z : E × ℝ}

variable (f) in
/-- The region of `i`: the points at which `f i` is the largest of the functions. -/
def envelopeRegion (i : ι) : Set E := {x | ∀ j, f j x ≤ f i x}

variable (f) in
/-- The epigraph of the upper envelope: the points of `E × ℝ` that lie on or above all graphs. -/
def envelopeEpigraph : Set (E × ℝ) := {z | ∀ i, f i z.1 ≤ z.2}

/-- The affine function `(x, t) ↦ f x - t`. -/
private def slack (f : E →ᴬ[ℝ] ℝ) : E × ℝ →ᴬ[ℝ] ℝ :=
  f.comp (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap -
    (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap

private theorem slack_apply (f : E →ᴬ[ℝ] ℝ) (z : E × ℝ) : slack f z = f z.1 - z.2 := rfl

private theorem sub_app (g h : E →ᴬ[ℝ] ℝ) (x : E) : (g - h) x = g x - h x := rfl

private theorem envelopeEpigraph_eq : envelopeEpigraph f = {z | ∀ i, slack (f i) z ≤ 0} := by
  ext z
  simp [envelopeEpigraph, slack_apply]

theorem isConvexPolyhedron_envelopeEpigraph [Finite ι] :
    TauCeti.IsConvexPolyhedron (envelopeEpigraph f) := by
  rw [envelopeEpigraph_eq]
  exact TauCeti.isConvexPolyhedron_setOf_forall _

theorem envelopeRegion_eq_ne :
    envelopeRegion f i = {x | ∀ j : {j // j ≠ i}, (f j - f i) x ≤ 0} := by
  ext x
  simp only [envelopeRegion, mem_ofPred_eq, sub_app, sub_nonpos, Subtype.forall]
  refine forall_congr' fun j => ⟨fun h _ => h, fun h => ?_⟩
  by_cases hj : j = i
  · rw [hj]
  · exact h hj

/-- The regions are convex polyhedra. -/
theorem isConvexPolyhedron_envelopeRegion [Finite ι] (i : ι) :
    TauCeti.IsConvexPolyhedron (envelopeRegion f i) := by
  rw [envelopeRegion_eq_ne]
  exact TauCeti.isConvexPolyhedron_setOf_forall fun j : {j // j ≠ i} => f j - f i

theorem mem_iInter_envelopeRegion :
    x ∈ ⋂ i ∈ σ, envelopeRegion f i ↔ ∀ i ∈ σ, ∀ j, f j x ≤ f i x := by
  simp [envelopeRegion]

/-! ### The proper faces of the epigraph -/

/-- The points of the epigraph that lie on the graphs of the functions with index in `σ`. -/
private def tightSet (f : ι → E →ᴬ[ℝ] ℝ) (σ : Set ι) : Set (E × ℝ) :=
  {z | (∀ i, f i z.1 ≤ z.2) ∧ ∀ i ∈ σ, f i z.1 = z.2}

private theorem image_fst_tightSet (hσ : σ.Nonempty) :
    Prod.fst '' tightSet f σ = ⋂ i ∈ σ, envelopeRegion f i := by
  ext x
  rw [mem_iInter_envelopeRegion]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩ i hi j
    rw [h2 i hi]
    exact h1 j
  · intro h
    obtain ⟨i, hi⟩ := hσ
    exact ⟨(x, f i x), ⟨h i hi, fun j hj => (h i hi j).antisymm (h j hj i)⟩, rfl⟩

private theorem isFace_tightSet [Finite ι] (σ : Set ι) :
    IsFace (envelopeEpigraph f) (tightSet f σ) := by
  classical
  have h := TauCeti.isExposed_setOf_active (fun i => slack (f i)) (toFinite σ).toFinset
  have h1 : tightSet f σ = {z | (∀ j, slack (f j) z ≤ 0) ∧
      ∀ j ∈ (toFinite σ).toFinset, slack (f j) z = 0} := by
    ext z
    simp [tightSet, slack_apply, sub_eq_zero]
  rwa [← envelopeEpigraph_eq, ← h1] at h

private theorem tightSet_ne (hσ : σ.Nonempty) (hne : (tightSet f σ).Nonempty) :
    tightSet f σ ≠ envelopeEpigraph f := by
  intro h
  obtain ⟨z, hz⟩ := hne
  obtain ⟨i, hi⟩ := hσ
  have h1 : (z.1, z.2 + 1) ∈ envelopeEpigraph f := fun j => (hz.1 j).trans (by simp)
  rw [← h] at h1
  have h2 := h1.2 i hi
  have h3 := hz.2 i hi
  simp only at h2
  linarith

private theorem exists_eq_tightSet [Finite ι] (hF : IsFace (envelopeEpigraph f) F)
    (hne : F.Nonempty) (hF' : F ≠ envelopeEpigraph f) :
    ∃ σ : Set ι, σ.Nonempty ∧ F = tightSet f σ := by
  rw [envelopeEpigraph_eq] at hF hF'
  obtain ⟨I, rfl⟩ := IsExposed.eq_setOf_active _ hF hne
  refine ⟨I, ?_, by ext z; simp [tightSet, slack_apply, sub_eq_zero]⟩
  rw [nonempty_iff_ne_empty]
  intro h
  refine hF' ?_
  rw [Finset.coe_eq_empty.1 h]
  simp

private theorem snd_le_of_mem_tightSet (hσ : σ.Nonempty) (hz : z ∈ tightSet f σ) {t : ℝ}
    (ht : (z.1, t) ∈ envelopeEpigraph f) : z.2 ≤ t := by
  obtain ⟨i, hi⟩ := hσ
  rw [← hz.2 i hi]
  exact ht i

/-- The points of a nonempty proper face of the epigraph are the lowest points of the epigraph on
vertical lines. -/
theorem snd_le_of_mem_face [Finite ι] (hF : IsFace (envelopeEpigraph f) F)
    (hF' : F ≠ envelopeEpigraph f) (hz : z ∈ F) {t : ℝ} (ht : (z.1, t) ∈ envelopeEpigraph f) :
    z.2 ≤ t := by
  obtain ⟨σ, hσ, rfl⟩ := exists_eq_tightSet hF ⟨z, hz⟩ hF'
  exact snd_le_of_mem_tightSet hσ hz ht

variable (f) in
/-- **The projection of the epigraph of an upper envelope**: the nonempty proper faces of the
epigraph correspond to the faces of the regions, by the projection to `E`. -/
noncomputable def envelopeFaceOrderIso [Finite ι] :
    {F : Set (E × ℝ) // IsFace (envelopeEpigraph f) F ∧ F.Nonempty ∧ F ≠ envelopeEpigraph f} ≃o
      diagramFaces (envelopeRegion f) :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun F => ⟨Prod.fst '' F.1, F.2.2.1.image _, by
        obtain ⟨σ, hσ, h⟩ := exists_eq_tightSet F.2.1 F.2.2.1 F.2.2.2
        exact ⟨σ, hσ, by rw [h, image_fst_tightSet hσ]⟩⟩)
      fun F G => by
        refine ⟨fun h z hz => ?_, fun h => image_mono h⟩
        obtain ⟨w, hw, hwz⟩ := h (mem_image_of_mem Prod.fst hz)
        have h1 := snd_le_of_mem_face F.2.1 F.2.2.2 hz (t := w.2)
          (by rw [← hwz]; exact G.2.1.subset hw)
        have h2 := snd_le_of_mem_face G.2.1 G.2.2.2 hw (t := z.2)
          (by rw [hwz]; exact F.2.1.subset hz)
        rwa [show z = w from Prod.ext hwz.symm (h1.antisymm h2)])
    (by
      rintro ⟨_, hne, σ, hσ, rfl⟩
      rw [← image_fst_tightSet hσ] at hne
      exact ⟨⟨tightSet f σ, isFace_tightSet σ, hne.of_image, tightSet_ne hσ hne.of_image⟩,
        Subtype.ext (image_fst_tightSet hσ)⟩)

@[simp] theorem coe_envelopeFaceOrderIso [Finite ι] (F : {F : Set (E × ℝ) //
      IsFace (envelopeEpigraph f) F ∧ F.Nonempty ∧ F ≠ envelopeEpigraph f}) :
    (envelopeFaceOrderIso f F : Set E) = Prod.fst '' F.1 := rfl

/-- The faces of the regions are the projections of the nonempty proper faces of the epigraph. -/
theorem image_fst_faces [Finite ι] : (fun F => Prod.fst '' F) ''
    {F | IsFace (envelopeEpigraph f) F ∧ F.Nonempty ∧ F ≠ envelopeEpigraph f} =
      diagramFaces (envelopeRegion f) := by
  ext C
  constructor
  · rintro ⟨F, hF, rfl⟩
    exact (envelopeFaceOrderIso f ⟨F, hF⟩).2
  · intro hC
    obtain ⟨F, hF⟩ := (envelopeFaceOrderIso f).surjective ⟨C, hC⟩
    exact ⟨F.1, F.2, congrArg Subtype.val hF⟩

/-- The number of the faces of the regions is the number of the nonempty proper faces of the
epigraph. -/
theorem ncard_diagramFaces_eq [Finite ι] : (diagramFaces (envelopeRegion f)).ncard =
    {F | IsFace (envelopeEpigraph f) F ∧ F.Nonempty ∧ F ≠ envelopeEpigraph f}.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (envelopeFaceOrderIso f).toEquiv).symm

/-- **The projection keeps the dimensions of the nonempty proper faces.** -/
theorem affineDim_image_fst [Finite ι] (hF : IsFace (envelopeEpigraph f) F) (hne : F.Nonempty)
    (hF' : F ≠ envelopeEpigraph f) : affineDim (Prod.fst '' F) = affineDim F := by
  obtain ⟨σ, ⟨i, hi⟩, rfl⟩ := exists_eq_tightSet hF hne hF'
  let g : E →ᵃ[ℝ] E × ℝ := (AffineMap.id ℝ E).prod (f i).toAffineMap
  have hg : Function.Injective g := fun x y h => congrArg Prod.fst h
  rw [← affineDim_image_of_injOn (f := g) hg.injOn]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rwa [show g w.1 = w from Prod.ext rfl (hw.2 i hi)]
  · exact fun hz => ⟨z.1, ⟨z, hz, rfl⟩, Prod.ext rfl (hz.2 i hi)⟩

/-! ### The faces of the regions -/

/-- **The nonempty faces of the region of `i`** are the faces of the diagram that belong to sets
`σ` with `i ∈ σ`. -/
theorem isFace_envelopeRegion_iff [Finite ι] (hC : C.Nonempty) : IsFace (envelopeRegion f i) C ↔
    ∃ σ : Set ι, i ∈ σ ∧ C = ⋂ j ∈ σ, envelopeRegion f j := by
  classical
  have hR : envelopeRegion f i = {x | ∀ j, (f j - f i) x ≤ 0} := by
    ext x
    simp [envelopeRegion]
  have key : ∀ I : Set ι, {x | (∀ j, (f j - f i) x ≤ 0) ∧ ∀ j ∈ I, (f j - f i) x = 0} =
      ⋂ j ∈ insert i I, envelopeRegion f j := by
    intro I
    ext x
    rw [mem_iInter_envelopeRegion]
    simp only [mem_ofPred_eq, sub_app, sub_nonpos, sub_eq_zero, forall_mem_insert]
    refine and_congr_right fun h => forall₂_congr fun j _ => ⟨fun h1 k => ?_, fun h1 => ?_⟩
    · rw [h1]
      exact h k
    · exact (h j).antisymm (h1 i)
  constructor
  · intro h
    rw [hR] at h
    obtain ⟨I, rfl⟩ := IsExposed.eq_setOf_active (fun j => f j - f i) h hC
    exact ⟨insert i I, mem_insert i _, key I⟩
  · rintro ⟨σ, hi, rfl⟩
    have h := TauCeti.isExposed_setOf_active (fun j => f j - f i) (toFinite σ).toFinset
    rw [← hR] at h
    rw [← insert_eq_of_mem hi, ← key]
    simp only [Finite.mem_toFinset] at h
    exact h

/-- The faces of the regions, as convex polyhedra, are the faces of the diagram. -/
theorem mem_diagramFaces_envelopeRegion_iff [Finite ι] :
    C ∈ diagramFaces (envelopeRegion f) ↔ C.Nonempty ∧ ∃ i, IsFace (envelopeRegion f i) C := by
  refine and_congr_right fun hC => ⟨fun ⟨σ, ⟨i, hi⟩, h⟩ => ?_, fun ⟨i, h⟩ => ?_⟩
  · exact ⟨i, (isFace_envelopeRegion_iff hC).2 ⟨σ, hi, h⟩⟩
  · obtain ⟨σ, hi, h⟩ := (isFace_envelopeRegion_iff hC).1 h
    exact ⟨σ, ⟨i, hi⟩, h⟩

variable [FiniteDimensional ℝ E]

/-- **For `n` functions a region has at most `n - 1` facets.** -/
theorem ncard_facets_envelopeRegion_le [Finite ι] (i : ι) :
    {H | IsFacet (envelopeRegion f i) H}.ncard ≤ Nat.card ι - 1 := by
  classical
  have := Fintype.ofFinite ι
  rw [envelopeRegion_eq_ne]
  refine (ncard_facets_setOf_forall_le fun j : {j // j ≠ i} => f j - f i).trans ?_
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  simp

omit [FiniteDimensional ℝ E] in
/-- The epigraph has interior points. -/
theorem interior_envelopeEpigraph_nonempty [Finite ι] :
    (interior (envelopeEpigraph f)).Nonempty := by
  obtain ⟨t, ht⟩ := (finite_range fun i => f i 0).bddAbove
  have h1 : IsOpen {z : E × ℝ | ∀ i, f i z.1 < z.2} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((f i).continuous.comp continuous_fst) continuous_snd
  have h2 : {z : E × ℝ | ∀ i, f i z.1 < z.2} ⊆ envelopeEpigraph f := fun z hz i => (hz i).le
  exact ⟨(0, t + 1), interior_maximal h2 h1 fun i => (ht ⟨i, rfl⟩).trans_lt (lt_add_one t)⟩

theorem affineDim_envelopeEpigraph [Finite ι] :
    affineDim (envelopeEpigraph f) = finrank ℝ E + 1 := by
  rw [affineDim_eq_finrank interior_envelopeEpigraph_nonempty]
  simp

/-- **The facets of the epigraph** are the nonempty proper faces whose projection has interior
points. -/
theorem isFacet_envelopeEpigraph_iff [Finite ι] : IsFacet (envelopeEpigraph f) F ↔
    (IsFace (envelopeEpigraph f) F ∧ F.Nonempty ∧ F ≠ envelopeEpigraph f) ∧
      (interior (Prod.fst '' F)).Nonempty := by
  have h : ∀ (hF : IsFace (envelopeEpigraph f) F) (hne : F.Nonempty) (hF' : F ≠ envelopeEpigraph f),
      affineDim F + 1 = affineDim (envelopeEpigraph f) ↔ (interior (Prod.fst '' F)).Nonempty := by
    intro hF hne hF'
    rw [affineDim_envelopeEpigraph, add_left_inj, ← affineDim_image_fst hF hne hF',
      affineDim_eq_finrank_iff _ (hne.image _)]
    exact (hF.convex isConvexPolyhedron_envelopeEpigraph.convex).linear_image
      (LinearMap.fst ℝ E ℝ)
  constructor
  · exact fun ⟨hF, hne, hF', hd⟩ => ⟨⟨hF, hne, hF'⟩, (h hF hne hF').1 hd⟩
  · exact fun ⟨⟨hF, hne, hF'⟩, hd⟩ => ⟨hF, hne, hF', (h hF hne hF').2 hd⟩

end TopComb.VoronoiDiagrams
