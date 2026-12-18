module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Basic
public import Mathlib.Topology.Homotopy.Basic

/-!
# Maps into realizations and straight-line homotopies

For an abstract simplicial complex `K` on a vertex type `ι` (TauCeti), with the weak topology on
its realization `|K|`:

* `TopComb.Simplicial.continuous_realization_of_eventually_support_subset`: a map `Z → |K|` is
  continuous when its barycentric coordinates are continuous and, near every point of `Z`, all its
  values are supported on one finite set of vertices;
* `TopComb.Simplicial.continuous_realization_of_finite_faces`: for a complex with finitely many
  faces, continuity of the coordinates suffices;
* `TopComb.Simplicial.mem_of_subset_support`, `TopComb.Simplicial.mem_of_mem_openStarRealization`:
  vertices whose open stars meet span a face;
* `TopComb.Simplicial.straightLineHomotopy`: two maps `f₀ f₁ : C(Z, |K|)` such that `f₀ z` and
  `f₁ z` lie in a common closed simplex for every `z` are homotopic through
  `(1 - t) f₀ + t f₁`, relative to the set where they agree, provided their supports are locally
  contained in finite sets of vertices. This holds when `K` has finitely many faces
  (`TopComb.Simplicial.homotopicRel_of_finite_faces`) and when `Z` is locally compact
  (`TopComb.Simplicial.homotopicRel_of_weaklyLocallyCompactSpace`).
-/

@[expose] public section

noncomputable section

open Set Topology Filter AbstractSimplicialComplex TauCeti.SetLike
open scoped unitInterval

namespace TopComb.Simplicial

variable {ι : Type*} {K : AbstractSimplicialComplex ι} {Z : Type*} [TopologicalSpace Z]

/-! ### Continuity into a realization -/

/-- **Continuity into a realization, local form.** A map `f : Z → |K|` is continuous when its
barycentric coordinates are continuous and, near every point of `Z`, all its values are supported
on one finite set of vertices. -/
theorem continuous_realization_of_eventually_support_subset {f : Z → K.Realization}
    (hf : ∀ i, Continuous fun z => (f z).1 i)
    (hloc : ∀ z, ∃ τ : Finset ι, ∀ᶠ y in 𝓝 z, (f y).1.support ⊆ τ) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨τ, hτ⟩ := hloc z
  let C : Set K.Realization := {x | (x.1.support : Set ι) ⊆ (τ : Set ι)}
  have hC : IsCompact C := K.isCompact_setOf_support_subset (τ : Set ι) τ.finite_toSet
  have hcont : ContinuousOn f {y | (f y).1.support ⊆ τ} := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g : {y | (f y).1.support ⊆ τ} → C := fun y => ⟨f y, Finset.coe_subset.2 y.2⟩
    have hg : Continuous g := (K.isClosedEmbedding_realization_coe_restrict hC).continuous_iff.2
      (continuous_pi fun i => (hf i).comp continuous_subtype_val)
    exact continuous_subtype_val.comp hg
  exact hcont.continuousAt hτ

/-- **Continuity into a finite realization.** For a complex with finitely many faces, a map into
its realization is continuous exactly when its barycentric coordinates are continuous. -/
theorem continuous_realization_of_finite_faces (hK : K.faces.Finite) {f : Z → K.Realization}
    (hf : ∀ i, Continuous fun z => (f z).1 i) : Continuous f :=
  (K.isClosedEmbedding_realization_coe hK).continuous_iff.2 (continuous_pi hf)

/-- For a complex with finitely many faces, all points of the realization are supported on one
finite set of vertices. -/
theorem exists_finset_support_subset_of_finite_faces (hK : K.faces.Finite) :
    ∃ τ : Finset ι, ∀ x : K.Realization, x.1.support ⊆ τ := by
  have : CompactSpace K.Realization := K.compactSpace_realization_of_finite_faces hK
  obtain ⟨τ, hτ⟩ := exists_finset_support_subset_of_isCompact (K := K) isCompact_univ
  exact ⟨τ, fun x => hτ x (mem_univ x)⟩

/-- On a locally compact space, the values of a map into a realization are supported, near every
point, on one finite set of vertices. -/
theorem eventually_support_subset_of_continuous [WeaklyLocallyCompactSpace Z]
    (f : C(Z, K.Realization)) (z : Z) : ∃ τ : Finset ι, ∀ᶠ y in 𝓝 z, (f y).1.support ⊆ τ := by
  obtain ⟨N, hNc, hN⟩ := exists_compact_mem_nhds z
  obtain ⟨τ, hτ⟩ := exists_finset_support_subset_of_isCompact (hNc.image f.continuous)
  exact ⟨τ, mem_of_superset hN fun y hy => hτ _ (mem_image_of_mem f hy)⟩

/-! ### Faces from supports and open stars -/

/-- A nonempty set of vertices in the support of a point of `|K|` is a face of `K`. -/
theorem mem_of_subset_support (x : K.Realization) {s : Finset ι} (hs : s.Nonempty)
    (h : s ⊆ x.1.support) : s ∈ K :=
  (K.isRelLowerSet_faces (support_mem K x)).2 h hs

/-- **Vertices whose open stars meet span a face.** If a point of `|K|` lies in the open stars
of all vertices of a nonempty finite set `s`, then `s` is a face of `K`. -/
theorem mem_of_mem_openStarRealization (x : K.Realization) {s : Finset ι} (hs : s.Nonempty)
    (h : ∀ i ∈ s, x ∈ K.openStarRealization i) : s ∈ K :=
  mem_of_subset_support x hs fun i hi => (K.mem_openStarRealization_iff_mem_support).1 (h i hi)

/-- The barycentric coordinates of a point of `|K|` lie in the closed simplex of every finite set
of vertices containing its support. -/
theorem mem_convexHull_of_support_subset (x : K.Realization) {s : Finset ι}
    (h : x.1.support ⊆ s) :
    x.1 ∈ convexHull ℝ ((fun v => Finsupp.single v (1 : ℝ)) '' (s : Set ι)) :=
  mem_standardSimplex_iff.2 ⟨Realization.nonneg K x, Realization.sum_eq_one K x, h⟩

/-- A point of `|K|` lies in the closed simplex of a face `s` exactly when its support is
contained in `s`. -/
theorem mem_range_faceInclusion_iff (s : Face K) (x : K.Realization) :
    x ∈ range (faceInclusion K s) ↔ x.1.support ⊆ s.1 := by
  classical
  constructor
  · rintro ⟨y, rfl⟩
    rw [faceInclusion_val]
    exact StandardSimplex.support_subset y
  · intro h
    refine ⟨⟨x.1, ?_⟩, Subtype.ext (faceInclusion_val _ _ _)⟩
    rw [Finset.coe_image]
    exact mem_convexHull_of_support_subset x h

/-! ### Straight lines -/

/-- **The straight line in a closed simplex.** The point `(1 - t) x + t y` of `|K|`, for two
points `x`, `y` whose supports lie in a common face `s`. -/
def realizationSegment (t : I) (x y : K.Realization)
    (h : ∃ s ∈ K, x.1.support ⊆ s ∧ y.1.support ⊆ s) : K.Realization :=
  ⟨(1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1, by
    classical
    obtain ⟨s, hs, hx, hy⟩ := h
    refine mem_realization_iff.2 ⟨s, hs, ?_⟩
    rw [Finset.coe_image]
    exact convex_convexHull ℝ _ (mem_convexHull_of_support_subset x hx)
      (mem_convexHull_of_support_subset y hy) (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 _)⟩

@[simp]
theorem realizationSegment_apply (t : I) (x y : K.Realization)
    (h : ∃ s ∈ K, x.1.support ⊆ s ∧ y.1.support ⊆ s) (i : ι) :
    (realizationSegment t x y h).1 i = (1 - (t : ℝ)) * x.1 i + (t : ℝ) * y.1 i := by
  simp [realizationSegment]

theorem support_realizationSegment_subset (t : I) (x y : K.Realization)
    (h : ∃ s ∈ K, x.1.support ⊆ s ∧ y.1.support ⊆ s) {τ : Finset ι} (hx : x.1.support ⊆ τ)
    (hy : y.1.support ⊆ τ) : (realizationSegment t x y h).1.support ⊆ τ := by
  intro i hi
  rw [Finsupp.mem_support_iff, realizationSegment_apply] at hi
  by_contra hiτ
  have hx0 : x.1 i = 0 := Finsupp.notMem_support_iff.1 fun h => hiτ (hx h)
  have hy0 : y.1 i = 0 := Finsupp.notMem_support_iff.1 fun h => hiτ (hy h)
  simp [hx0, hy0] at hi

theorem realizationSegment_zero (x y : K.Realization)
    (h : ∃ s ∈ K, x.1.support ⊆ s ∧ y.1.support ⊆ s) : realizationSegment 0 x y h = x :=
  Subtype.ext (Finsupp.ext fun i => by simp)

theorem realizationSegment_one (x y : K.Realization)
    (h : ∃ s ∈ K, x.1.support ⊆ s ∧ y.1.support ⊆ s) : realizationSegment 1 x y h = y :=
  Subtype.ext (Finsupp.ext fun i => by simp)

theorem realizationSegment_self (t : I) (x : K.Realization)
    (h : ∃ s ∈ K, x.1.support ⊆ s ∧ x.1.support ⊆ s) : realizationSegment t x x h = x :=
  Subtype.ext (Finsupp.ext fun i => by simp only [realizationSegment_apply]; ring)

/-- **The straight-line homotopy.** Let `f₀ f₁ : C(Z, |K|)` be maps such that, for every `z`,
the points `f₀ z` and `f₁ z` lie in a common closed simplex, and such that near every point of `Z`
the supports of their values lie in one finite set of vertices. Then
`(t, z) ↦ (1 - t) f₀ z + t f₁ z` is a homotopy from `f₀` to `f₁`, fixed on every set `S` where
`f₀` and `f₁` agree. -/
def straightLineHomotopy (f₀ f₁ : C(Z, K.Realization))
    (h : ∀ z, ∃ s ∈ K, (f₀ z).1.support ⊆ s ∧ (f₁ z).1.support ⊆ s)
    (hloc : ∀ z, ∃ τ : Finset ι, ∀ᶠ y in 𝓝 z, (f₀ y).1.support ⊆ τ ∧ (f₁ y).1.support ⊆ τ)
    (S : Set Z) (hS : ∀ z ∈ S, f₀ z = f₁ z) : f₀.HomotopyRel f₁ S where
  toFun p := realizationSegment p.1 (f₀ p.2) (f₁ p.2) (h p.2)
  continuous_toFun := by
    refine continuous_realization_of_eventually_support_subset (fun i => ?_) fun p => ?_
    · simp only [realizationSegment_apply]
      have h₀ : Continuous fun z => (f₀ z).1 i :=
        (continuous_apply i).comp ((continuous_realization_coe K).comp f₀.continuous)
      have h₁ : Continuous fun z => (f₁ z).1 i :=
        (continuous_apply i).comp ((continuous_realization_coe K).comp f₁.continuous)
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (h₀.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul (h₁.comp continuous_snd))
    · obtain ⟨τ, hτ⟩ := hloc p.2
      exact ⟨τ, (continuous_snd.continuousAt.eventually hτ).mono fun q hq =>
        support_realizationSegment_subset _ _ _ _ hq.1 hq.2⟩
  map_zero_left z := realizationSegment_zero _ _ _
  map_one_left z := realizationSegment_one _ _ _
  prop' t z hz := by
    change realizationSegment t (f₀ z) (f₁ z) (h z) = f₀ z
    refine Subtype.ext (Finsupp.ext fun i => ?_)
    rw [realizationSegment_apply, ← hS z hz]
    ring

@[simp]
theorem straightLineHomotopy_apply (f₀ f₁ : C(Z, K.Realization))
    (h : ∀ z, ∃ s ∈ K, (f₀ z).1.support ⊆ s ∧ (f₁ z).1.support ⊆ s)
    (hloc : ∀ z, ∃ τ : Finset ι, ∀ᶠ y in 𝓝 z, (f₀ y).1.support ⊆ τ ∧ (f₁ y).1.support ⊆ τ)
    (S : Set Z) (hS : ∀ z ∈ S, f₀ z = f₁ z) (t : I) (z : Z) (i : ι) :
    (straightLineHomotopy f₀ f₁ h hloc S hS (t, z)).1 i =
      (1 - (t : ℝ)) * (f₀ z).1 i + (t : ℝ) * (f₁ z).1 i :=
  realizationSegment_apply t (f₀ z) (f₁ z) (h z) i

/-- **Straight-line homotopies into a finite realization.** For a complex `K` with finitely many
faces, two maps `f₀ f₁ : C(Z, |K|)` such that `f₀ z` and `f₁ z` lie in a common closed simplex
for every `z` are homotopic relative to every set on which they agree, through
`(1 - t) f₀ + t f₁` (`TopComb.Simplicial.straightLineHomotopy`). -/
theorem homotopicRel_of_finite_faces (hK : K.faces.Finite) (f₀ f₁ : C(Z, K.Realization))
    (h : ∀ z, ∃ s ∈ K, (f₀ z).1.support ⊆ s ∧ (f₁ z).1.support ⊆ s) (S : Set Z)
    (hS : ∀ z ∈ S, f₀ z = f₁ z) : f₀.HomotopicRel f₁ S := by
  obtain ⟨τ, hτ⟩ := exists_finset_support_subset_of_finite_faces hK
  exact ⟨straightLineHomotopy f₀ f₁ h
    (fun _ => ⟨τ, Eventually.of_forall fun y => ⟨hτ _, hτ _⟩⟩) S hS⟩

/-- **Straight-line homotopies on a locally compact space.** For a locally compact space `Z`,
two maps `f₀ f₁ : C(Z, |K|)` such that `f₀ z` and `f₁ z` lie in a common closed simplex for every
`z` are homotopic relative to every set on which they agree, through `(1 - t) f₀ + t f₁`
(`TopComb.Simplicial.straightLineHomotopy`). -/
theorem homotopicRel_of_weaklyLocallyCompactSpace [WeaklyLocallyCompactSpace Z]
    (f₀ f₁ : C(Z, K.Realization))
    (h : ∀ z, ∃ s ∈ K, (f₀ z).1.support ⊆ s ∧ (f₁ z).1.support ⊆ s) (S : Set Z)
    (hS : ∀ z ∈ S, f₀ z = f₁ z) : f₀.HomotopicRel f₁ S := by
  classical
  refine ⟨straightLineHomotopy f₀ f₁ h (fun z => ?_) S hS⟩
  obtain ⟨τ₀, h₀⟩ := eventually_support_subset_of_continuous f₀ z
  obtain ⟨τ₁, h₁⟩ := eventually_support_subset_of_continuous f₁ z
  exact ⟨τ₀ ∪ τ₁, (h₀.and h₁).mono fun y hy =>
    ⟨hy.1.trans Finset.subset_union_left, hy.2.trans Finset.subset_union_right⟩⟩

end TopComb.Simplicial
