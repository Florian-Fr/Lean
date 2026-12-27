module

public import TopComb.Polytopes.IntegralPointSets

/-!
# Diagrams with integral vertices

A finite list of three-dimensional polytopes with integral vertices, given by the lists `V s` of
their vertices, is checked by exact arithmetic:

* `TopComb.Polytopes.IsSeparatedFamily c V σ`: any two of the polytopes are separated by a plane
  that contains only common vertices. The polytopes and their faces then form a complex,
  `TopComb.Polytopes.latticeComplex`.
* `TopComb.Polytopes.IsLatticeDiagram c B V τ`: conditions on the supporting triples of the
  polytopes and of the hull of the points in `B`.
* `TopComb.Polytopes.sUnion_cells_latticeComplex`: **under these conditions the polytopes subdivide
  the hull of the points in `B`**, and `TopComb.Polytopes.isDiagram_latticeComplex`: **the complex
  is a `3`-diagram.**

All conditions are decidable.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Sections 5.3 and 5.4.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

variable {n m : ℕ} {c : Fin n → ℤ × ℤ × ℤ} {V : Fin m → Finset (Fin n)}
  {σ : Fin m → Fin m → ℤ × ℤ × ℤ × ℤ} {B : Finset (Fin n)} {τ : Fin m → ℤ × ℤ × ℤ × ℤ}

/-- **Separated families**: for `s < t` the integral affine function `σ s t` is nonnegative on the
points of `V s` and nonpositive on the points of `V t`, and its zeros in these sets are common
points. -/
def IsSeparatedFamily (c : Fin n → ℤ × ℤ × ℤ) (V : Fin m → Finset (Fin n))
    (σ : Fin m → Fin m → ℤ × ℤ × ℤ × ℤ) : Prop :=
  ∀ s t, s < t → (∀ i ∈ V s, 0 ≤ latticeValue c (σ s t) i) ∧
    (∀ i ∈ V t, latticeValue c (σ s t) i ≤ 0) ∧
    (∀ i ∈ V s, latticeValue c (σ s t) i = 0 → i ∈ V t) ∧
    ∀ i ∈ V t, latticeValue c (σ s t) i = 0 → i ∈ V s

instance : Decidable (IsSeparatedFamily c V σ) := by
  unfold IsSeparatedFamily
  infer_instance

private theorem isFace_inter_of_separated {S T : Finset (Fin n)} (ρ : ℤ × ℤ × ℤ × ℤ)
    (h0 : ∀ i ∈ S, 0 ≤ latticeValue c ρ i) (h1 : ∀ i ∈ T, latticeValue c ρ i ≤ 0)
    (h2 : ∀ i ∈ S, latticeValue c ρ i = 0 → i ∈ T) :
    IsFace (latticeHull c S) (latticeHull c S ∩ latticeHull c T) := by
  have h := convexHull_inter_of_separated (S := latticePoint c '' (S : Set (Fin n)))
    (T := latticePoint c '' (T : Set (Fin n))) ((Finset.finite_toSet _).image _)
    (spaceAffineMap ρ.1 ρ.2.1 ρ.2.2.1 ρ.2.2.2) ?_ ?_ ?_
  · rw [latticeHull, latticeHull, h.1]
    exact h.2
  · rintro _ ⟨i, hi, rfl⟩
    rw [spaceAffineMap_latticePoint]
    exact_mod_cast h0 i hi
  · rintro _ ⟨i, hi, rfl⟩
    rw [spaceAffineMap_latticePoint]
    exact_mod_cast h1 i hi
  · rintro _ ⟨i, hi, rfl⟩ h
    rw [spaceAffineMap_latticePoint] at h
    exact ⟨i, h2 i hi (by exact_mod_cast h), rfl⟩

/-- Two hulls of a separated family meet in a common face. -/
theorem IsSeparatedFamily.isFace_inter (h : IsSeparatedFamily c V σ) (s t : Fin m) :
    IsFace (latticeHull c (V s)) (latticeHull c (V s) ∩ latticeHull c (V t)) := by
  rcases lt_trichotomy s t with hst | rfl | hst
  · obtain ⟨h0, h1, h2, -⟩ := h s t hst
    exact isFace_inter_of_separated _ h0 h1 h2
  · rw [inter_self]
    exact isFace_self _
  · obtain ⟨h0, h1, -, h3⟩ := h t s hst
    have hneg : ∀ i, latticeValue c (-σ t s) i = -latticeValue c (σ t s) i := fun i => by
      simp only [latticeValue, Prod.fst_neg, Prod.snd_neg]
      ring
    refine isFace_inter_of_separated (-σ t s) (fun i hi => ?_) (fun i hi => ?_) fun i hi h' => ?_
    · rw [hneg]
      exact neg_nonneg.2 (h1 i hi)
    · rw [hneg]
      exact neg_nonpos.2 (h0 i hi)
    · rw [hneg, neg_eq_zero] at h'
      exact h3 i hi h'

/-- **The complex of a separated family**: the hulls of the sets `V s` and their faces. -/
noncomputable def latticeComplex (h : IsSeparatedFamily c V σ) :
    GeometricPolyhedralComplex (EuclideanSpace ℝ (Fin 3)) :=
  .generated (range fun s => latticeHull c (V s))
    (by rintro _ ⟨s, rfl⟩; exact isPolytope_latticeHull _)
    (by rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩; exact h.isFace_inter s t)

theorem mem_cells_latticeComplex_iff (h : IsSeparatedFamily c V σ)
    {F : Set (EuclideanSpace ℝ (Fin 3))} :
    F ∈ (latticeComplex h).cells ↔ F.Nonempty ∧ ∃ s, IsFace (latticeHull c (V s)) F := by
  rw [latticeComplex, GeometricPolyhedralComplex.mem_cells_generated]
  simp

theorem finite_cells_latticeComplex (h : IsSeparatedFamily c V σ) :
    (latticeComplex h).cells.Finite :=
  GeometricPolyhedralComplex.finite_cells_generated (finite_range _)

/-- The members of a separated family are cells of the complex. -/
theorem latticeHull_mem_cells (h : IsSeparatedFamily c V σ) (s : Fin m) (hs : (V s).Nonempty) :
    latticeHull c (V s) ∈ (latticeComplex h).cells :=
  (mem_cells_latticeComplex_iff h).2 ⟨latticeHull_nonempty hs, s, isFace_self _⟩

/-- **A cell of the complex** from an integral affine function: the points of `V s` at which a
function that is nonnegative on `V s` vanishes. -/
theorem latticeHull_mem_cells_of_value (h : IsSeparatedFamily c V σ) (s : Fin m)
    {W : Finset (Fin n)} (hW : W.Nonempty) (ρ : ℤ × ℤ × ℤ × ℤ)
    (h0 : ∀ i ∈ V s, 0 ≤ latticeValue c ρ i)
    (h1 : ∀ i, i ∈ W ↔ i ∈ V s ∧ latticeValue c ρ i = 0) :
    latticeHull c W ∈ (latticeComplex h).cells :=
  (mem_cells_latticeComplex_iff h).2 ⟨latticeHull_nonempty hW, s, isFace_latticeHull ρ h0 h1⟩

/-- **The combinatorial conditions for a diagram** based at the hull of the points in `B`:
the hulls of the sets `V s` are three-dimensional and contained in the base; each of their facets
lies in a facet of the base or is a facet of another member; the integral function `τ s` defines a
proper face of the base whose vertices are the points of `V s` in the boundary of the base. -/
structure IsLatticeDiagram (c : Fin n → ℤ × ℤ × ℤ) (B : Finset (Fin n))
    (V : Fin m → Finset (Fin n)) (τ : Fin m → ℤ × ℤ × ℤ × ℤ) : Prop where
  exists_triple : ∀ s, ∃ i ∈ V s, ∃ j ∈ V s, ∃ k ∈ V s, IsFacetTriple c (V s) i j k
  base_triple : ∃ i ∈ B, ∃ j ∈ B, ∃ k ∈ B, IsFacetTriple c B i j k
  inside : ∀ i ∈ B, ∀ j ∈ B, ∀ k ∈ B, IsFacetTriple c B i j k →
    ∀ s, ∀ l ∈ V s, 0 ≤ tripleDet c i j k l
  facets : ∀ s, ∀ i ∈ V s, ∀ j ∈ V s, ∀ k ∈ V s, IsFacetTriple c (V s) i j k →
    (∃ i' ∈ B, ∃ j' ∈ B, ∃ k' ∈ B, IsFacetTriple c B i' j' k' ∧
      ∀ l ∈ planeFilter c (V s) i j k, tripleDet c i' j' k' l = 0) ∨
    ∃ t, t ≠ s ∧ i ∈ V t ∧ j ∈ V t ∧ k ∈ V t ∧ IsFacetTriple c (V t) j i k ∧
      planeFilter c (V t) j i k = planeFilter c (V s) i j k
  boundary : ∀ s, (∀ l ∈ B, 0 ≤ latticeValue c (τ s) l) ∧ (∃ l ∈ B, 0 < latticeValue c (τ s) l) ∧
    (∀ l ∈ B, latticeValue c (τ s) l = 0 → l ∈ V s) ∧
    ∀ i ∈ B, ∀ j ∈ B, ∀ k ∈ B, IsFacetTriple c B i j k → ∀ l ∈ V s, tripleDet c i j k l = 0 →
      l ∈ B ∧ latticeValue c (τ s) l = 0

namespace IsLatticeDiagram

theorem affineDim_base (h : IsLatticeDiagram c B V τ) : affineDim (latticeHull c B) = 3 :=
  let ⟨_, hi, _, hj, _, hk, h1⟩ := h.base_triple
  (h1.affineDim_eq hi hj hk).1

theorem affineDim_cell (h : IsLatticeDiagram c B V τ) (s : Fin m) :
    affineDim (latticeHull c (V s)) = 3 :=
  let ⟨_, hi, _, hj, _, hk, h1⟩ := h.exists_triple s
  (h1.affineDim_eq hi hj hk).1

theorem subset_base (h : IsLatticeDiagram c B V τ) (s : Fin m) :
    latticeHull c (V s) ⊆ latticeHull c B := by
  refine latticeHull_subset (isPolytope_latticeHull B).convex fun l hl => ?_
  refine (mem_latticeHull_iff h.affineDim_base).2 fun i hi j hj k hk h1 => ?_
  rw [planeMap_latticePoint]
  exact_mod_cast h.inside i hi j hj k hk h1 s l hl

end IsLatticeDiagram

theorem interior_nonempty_of_affineDim {W : Finset (Fin n)} (h : affineDim (latticeHull c W) = 3) :
    (interior (latticeHull c W)).Nonempty := by
  have hP := isPolytope_latticeHull (c := c) W
  have hne : (latticeHull c W).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h'
    rw [h'] at h
    simp at h
  have h1 := hne.intrinsicInterior hP.convex
  rwa [intrinsicInterior_eq_interior ((affineSpan_eq_top_iff hne).2 (h.trans (by simp)))] at h1

/-- **The polytopes subdivide the base.** -/
theorem sUnion_cells_latticeComplex [NeZero m] (h : IsSeparatedFamily c V σ)
    (hD : IsLatticeDiagram c B V τ) : ⋃₀ (latticeComplex h).cells = latticeHull c B := by
  refine sUnion_cells_generated_of_facets (isPolytope_latticeHull B) (finite_range _)
    ⟨_, 0, rfl⟩ _ ?_ ?_ _ ?_
  · rintro _ ⟨s, rfl⟩
    exact interior_nonempty_of_affineDim (hD.affineDim_cell s)
  · rintro _ ⟨s, rfl⟩
    exact hD.subset_base s
  · rintro _ ⟨s, rfl⟩ F hF
    obtain ⟨i, hi, j, hj, k, hk, h1, rfl⟩ := exists_isFacetTriple (hD.affineDim_cell s) hF
    rcases hD.facets s i hi j hj k hk h1 with
      ⟨i', hi', j', hj', k', hk', h2, h3⟩ | ⟨t, hts, hi', hj', hk', h2, h3⟩
    · left
      rw [frontier_eq_sUnion_facets (isPolytope_latticeHull B)
        (interior_nonempty_of_affineDim hD.affineDim_base)]
      refine Subset.trans ?_ (subset_sUnion_of_mem (h2.isFacet hi' hj' hk'))
      rw [← h2.eq_setOf.1]
      intro x hx
      refine ⟨hD.subset_base s (hF.1.subset hx), ?_⟩
      refine latticeHull_subset (S := planeMap c i' j' k' ⁻¹' {0})
        ((convex_singleton (0 : ℝ)).affine_preimage _) (fun l hl => ?_) hx
      rw [mem_preimage, planeMap_latticePoint, h3 l hl, Int.cast_zero, mem_singleton_iff]
    · right
      refine ⟨_, ⟨t, rfl⟩, fun heq => ?_, h3 ▸ h2.isFacet hj' hi' hk'⟩
      -- the two members lie on different sides of the common facet
      have heq' : latticeHull c (V t) = latticeHull c (V s) := heq
      obtain ⟨l, hl, hl'⟩ := h1.2
      have h4 := h2.nonneg (heq' ▸ latticePoint_mem hl)
      rw [planeMap_latticePoint, tripleDet_swap] at h4
      have h5 : 0 ≤ -tripleDet c i j k l := by exact_mod_cast h4
      omega

/-- **The complex is a `3`-diagram.** -/
theorem isDiagram_latticeComplex [NeZero m] (h : IsSeparatedFamily c V σ)
    (hD : IsLatticeDiagram c B V τ) : (latticeComplex h).IsDiagram 3 := by
  have hU := sUnion_cells_latticeComplex h hD
  have hB := isPolytope_latticeHull (c := c) B
  have hVne : ∀ s, (V s).Nonempty := fun s =>
    let ⟨i, hi, _⟩ := hD.exists_triple s
    ⟨i, hi⟩
  refine GeometricPolyhedralComplex.isDiagram_of_forall_exists (finite_cells_latticeComplex h)
    ⟨_, latticeHull_mem_cells h 0 (hVne 0)⟩ (hU ▸ hB.convex) (hU ▸ hD.affineDim_base) ?_
  intro C hC
  obtain ⟨-, s, hs⟩ := (mem_cells_latticeComplex_iff h).1 hC
  refine ⟨_, latticeHull_mem_cells h s (hVne s), hs.subset, ?_⟩
  rw [hU]
  obtain ⟨h0, ⟨l₀, hl₀, hl₀'⟩, h1, h2⟩ := hD.boundary s
  let W := B.filter fun l => latticeValue c (τ s) l = 0
  have hW : ∀ l, l ∈ W ↔ l ∈ B ∧ latticeValue c (τ s) l = 0 := fun l => Finset.mem_filter
  have hWB : IsFace (latticeHull c B) (latticeHull c W) := isFace_latticeHull (τ s) h0 hW
  have hWne : latticeHull c W ≠ latticeHull c B := fun heq => by
    refine latticePoint_notMem (V := W) (-τ s) (j := l₀) (fun l hl => ?_) ?_
      (heq ▸ latticePoint_mem hl₀)
    · have := ((hW l).1 hl).2
      simp only [latticeValue, Prod.fst_neg, Prod.snd_neg] at this ⊢
      linarith
    · simp only [latticeValue, Prod.fst_neg, Prod.snd_neg] at hl₀' ⊢
      linarith
  suffices heq : latticeHull c (V s) ∩ (latticeHull c B \ intrinsicInterior ℝ (latticeHull c B)) =
      latticeHull c W from heq ▸ hWB
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hx, hxB, hxi⟩
    have h3 : x ∈ intrinsicFrontier ℝ (latticeHull c B) := by
      rw [← closure_sdiff_intrinsicInterior, hB.isCompact.isClosed.closure_eq]
      exact ⟨hxB, hxi⟩
    rw [intrinsicFrontier_eq_sUnion_facets hB] at h3
    obtain ⟨F, hF, hxF⟩ := h3
    obtain ⟨i, hi, j, hj, k, hk, h4, rfl⟩ := exists_isFacetTriple hD.affineDim_base hF
    rw [← h4.eq_setOf.1] at hxF
    have h5 := setOf_mem_latticeHull_eq_zero (V := V s) (W := planeFilter c (V s) i j k)
      (planeMap c i j k) (fun l hl => by
        rw [planeMap_latticePoint]
        exact_mod_cast hD.inside i hi j hj k hk h4 s l hl) fun l => by
        rw [mem_planeFilter, planeMap_latticePoint, Int.cast_eq_zero]
    have h6 : x ∈ latticeHull c (planeFilter c (V s) i j k) := h5.1.subset ⟨hx, hxF.2⟩
    refine latticeHull_mono (fun l hl => ?_) h6
    obtain ⟨hl, hl'⟩ := mem_planeFilter.1 hl
    exact (hW l).2 (h2 i hi j hj k hk h4 l hl hl')
  · exact subset_inter (latticeHull_mono fun l hl => h1 l ((hW l).1 hl).1 ((hW l).1 hl).2)
      (subset_diff_intrinsicInterior hB hWB hWne)

/-- Different members of a separated family have different hulls. -/
theorem IsSeparatedFamily.latticeHull_injective (h : IsSeparatedFamily c V σ)
    (hV : Function.Injective V) : Function.Injective fun s => latticeHull c (V s) := by
  have key : ∀ s t, s < t → latticeHull c (V s) ≠ latticeHull c (V t) := by
    intro s t hst heq
    obtain ⟨h0, h1, h2, h3⟩ := h s t hst
    refine hst.ne (hV (Finset.Subset.antisymm (fun i hi => h2 i hi ?_) fun i hi => h3 i hi ?_))
    · refine le_antisymm (not_lt.1 fun hlt => ?_) (h0 i hi)
      refine latticePoint_notMem (V := V t) (-σ s t) (j := i) (fun l hl => ?_) ?_
        (heq ▸ latticePoint_mem hi)
      · have := h1 l hl
        simp only [latticeValue, Prod.fst_neg, Prod.snd_neg] at this ⊢
        linarith
      · simp only [latticeValue, Prod.fst_neg, Prod.snd_neg] at hlt ⊢
        linarith
    · refine le_antisymm (h1 i hi) (not_lt.1 fun hlt => ?_)
      exact latticePoint_notMem (V := V s) (σ s t) h0 hlt (heq ▸ latticePoint_mem hi)
  intro s t hst
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact key s t h1 hst
  · exact key t s h1 hst.symm

/-- The three-dimensional cells of the complex are the members of the family. -/
theorem mem_cells_latticeComplex_and_affineDim_iff (h : IsSeparatedFamily c V σ)
    (hD : IsLatticeDiagram c B V τ) {F : Set (EuclideanSpace ℝ (Fin 3))} :
    F ∈ (latticeComplex h).cells ∧ affineDim F = 3 ↔ ∃ s, F = latticeHull c (V s) := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨s, hs⟩ := GeometricPolyhedralComplex.mem_of_affineDim_eq (d := 3)
      (by rintro _ ⟨s, rfl⟩; exact hD.affineDim_cell s) h1 h2
    exact ⟨s, hs.symm⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨i, hi, -⟩ := hD.exists_triple s
    exact ⟨latticeHull_mem_cells h s ⟨i, hi⟩, hD.affineDim_cell s⟩

/-- The number of the three-dimensional cells. -/
theorem ncard_cells_latticeComplex (h : IsSeparatedFamily c V σ) (hD : IsLatticeDiagram c B V τ)
    (hV : Function.Injective V) :
    {F ∈ (latticeComplex h).cells | affineDim F = 3}.ncard = m := by
  have h1 : {F ∈ (latticeComplex h).cells | affineDim F = 3} =
      range fun s => latticeHull c (V s) := by
    ext F
    rw [mem_ofPred_eq, mem_cells_latticeComplex_and_affineDim_iff h hD, mem_range]
    exact exists_congr fun s => eq_comm
  rw [h1, ← Nat.card_coe_set_eq, Nat.card_range_of_injective (h.latticeHull_injective hV),
    Nat.card_fin]

/-- A vertex of the complex that lies in the hull of `W` is one of the points of `W`. -/
theorem exists_eq_latticePoint_of_vertex (h : IsSeparatedFamily c V σ) {W : Finset (Fin n)}
    {v : EuclideanSpace ℝ (Fin 3)} (hv : {v} ∈ (latticeComplex h).cells)
    (hW : latticeHull c W ∈ (latticeComplex h).cells) (hvW : v ∈ latticeHull c W) :
    ∃ i ∈ W, latticePoint c i = v := by
  have h1 := GeometricPolyhedralComplex.isFace_of_subset hv hW (singleton_subset_iff.2 hvW)
  exact extremePoints_convexHull_subset ((isFace_singleton_iff (isPolytope_latticeHull W)).1 h1)

/-- The vertices of the complex are among the given points. -/
theorem vertices_latticeComplex_subset (h : IsSeparatedFamily c V σ) :
    (latticeComplex h).vertices ⊆ range (latticePoint c) := by
  intro x hx
  obtain ⟨-, s, hF⟩ := (mem_cells_latticeComplex_iff h).1
    (GeometricPolyhedralComplex.mem_vertices_iff.1 hx)
  exact image_subset_range _ _ (extremePoints_convexHull_subset
    ((isFace_singleton_iff (isPolytope_latticeHull _)).1 hF))

/-- **The vertices of the complex are the given points**, if for each point there are a member of
the family and an integral affine function that is zero at this point and positive at the other
points of the member. -/
theorem vertices_latticeComplex (h : IsSeparatedFamily c V σ) (s : Fin n → Fin m)
    (ρ : Fin n → ℤ × ℤ × ℤ × ℤ) (h0 : ∀ i, ∀ j ∈ V (s i), 0 ≤ latticeValue c (ρ i) j)
    (h1 : ∀ i j, j ∈ ({i} : Finset (Fin n)) ↔ j ∈ V (s i) ∧ latticeValue c (ρ i) j = 0) :
    (latticeComplex h).vertices = range (latticePoint c) := by
  refine (vertices_latticeComplex_subset h).antisymm ?_
  rintro _ ⟨i, rfl⟩
  have h2 := latticeHull_mem_cells_of_value h (s i) (Finset.singleton_nonempty i) (ρ i) (h0 i)
    (h1 i)
  rw [latticeHull, Finset.coe_singleton, image_singleton, convexHull_singleton] at h2
  exact GeometricPolyhedralComplex.mem_vertices_iff.2 h2

end TopComb.Polytopes
