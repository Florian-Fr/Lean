module

public import TopComb.Polytopes.SimplicialDiagrams
public import TopComb.Polytopes.QuadranglesInTetrahedra

/-!
# A cell complex that is not combinatorially equivalent to a diagram

The circuit `0, 1, 2, 3` of four edges of a tetrahedron bounds the disk that consists of the
triangles `0, 1, 4` and `2, 3, 5` and the quadrangles `1, 2, 5, 4` and `3, 0, 4, 5`, with the
vertices `4`, `5` in the interior of the tetrahedron. The disk cuts the tetrahedron into two balls,
and each ball is divided into the cones over the cells of its boundary, with the apex `6` or `7`.

* `TopComb.Polytopes.twoDiskFaces`: the vertex sets of the cells (`8` vertices, `23` edges, `28`
  cells of dimension two, `12` cells of dimension three) and the empty set.
* `TopComb.GeometricPolyhedralComplex.IsDiagram.not_nonempty_facePoset_orderIso_twoDiskFaces`:
  **no `3`-diagram has this face poset.** So the complex of topological cells has no realization
  with straight cells.

## References

* D. W. Barnette, *Two "simple" 3-spheres*, Discrete Math. 67 (1987), 97–99.
* G. M. Ziegler, *Lectures on Polytopes*, Example 5.12.
-/

@[expose] public section

open Set Convex TopComb.Polytopes

namespace TopComb.Polytopes

/-! ### The face poset -/

/-- The two-dimensional cells of the disk. -/
def twoDiskPlates : Finset (Finset (Fin 8)) := {{0, 1, 4}, {2, 3, 5}, {1, 2, 4, 5}, {0, 3, 4, 5}}

/-- The edges of the disk. -/
def twoDiskPlateEdges : Finset (Finset (Fin 8)) :=
  {{0, 1}, {1, 2}, {2, 3}, {0, 3}, {0, 4}, {1, 4}, {2, 5}, {3, 5}, {4, 5}}

/-- The facets of the tetrahedron. -/
def twoDiskBoundary : Finset (Finset (Fin 8)) := {{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}}

/-- The cells of dimension three: the cones with the apex `6` over the disk and two facets of the
tetrahedron, and the cones with the apex `7` over the disk and the other two facets. -/
def twoDiskCells : Finset (Finset (Fin 8)) :=
  (twoDiskPlates ∪ {{0, 1, 2}, {0, 2, 3}}).image (insert 6) ∪
    (twoDiskPlates ∪ {{0, 1, 3}, {1, 2, 3}}).image (insert 7)

/-- The cells of dimension two. -/
def twoDiskWalls : Finset (Finset (Fin 8)) :=
  twoDiskPlates ∪ twoDiskBoundary ∪ (twoDiskPlateEdges ∪ {{0, 2}}).image (insert 6) ∪
    (twoDiskPlateEdges ∪ {{1, 3}}).image (insert 7)

/-- The cells of dimension one. -/
def twoDiskEdges : Finset (Finset (Fin 8)) :=
  twoDiskPlateEdges ∪ {{0, 2}, {1, 3}} ∪ ({0, 1, 2, 3, 4, 5} : Finset (Fin 8)).image ({6, ·}) ∪
    ({0, 1, 2, 3, 4, 5} : Finset (Fin 8)).image ({7, ·})

/-- **The vertex sets of the cells**, and the empty set. -/
def twoDiskFaces : Finset (Finset (Fin 8)) :=
  {∅} ∪ Finset.univ.image (fun i => {i}) ∪ twoDiskEdges ∪ twoDiskWalls ∪ twoDiskCells

/-- The numbers of cells. -/
theorem card_twoDiskFaces : twoDiskEdges.card = 23 ∧ twoDiskWalls.card = 28 ∧
    twoDiskCells.card = 12 ∧ twoDiskFaces.card = 1 + 8 + 23 + 28 + 12 := by
  decide +kernel

/-- The set of the cells is closed under intersections. -/
theorem inter_mem_twoDiskFaces : ∀ S ∈ twoDiskFaces, ∀ T ∈ twoDiskFaces, S ∩ T ∈ twoDiskFaces := by
  decide +kernel

/-- A cell of dimension two lies in two cells of dimension three, or in one of them if it is a facet
of the tetrahedron. -/
theorem card_filter_twoDiskCells : ∀ S ∈ twoDiskWalls,
    (twoDiskCells.filter (S ⊆ ·)).card = if S ∈ twoDiskBoundary then 1 else 2 := by
  decide +kernel

theorem empty_mem_twoDiskFaces : ∅ ∈ twoDiskFaces := by decide +kernel

theorem singleton_mem_twoDiskFaces : ∀ i, {i} ∈ twoDiskFaces := by decide +kernel

/-- A facet of the tetrahedron lies in one cell of dimension three and in no other cell. -/
theorem exists_twoDiskCell_of_boundary : ∀ S ∈ twoDiskBoundary, ∃ C ∈ twoDiskCells,
    C ∈ twoDiskFaces ∧ S ⊆ C ∧ S ≠ C ∧ ∀ T ∈ twoDiskFaces, S ⊆ T → T = S ∨ T = C := by
  decide +kernel

end TopComb.Polytopes

namespace TopComb.GeometricPolyhedralComplex

open DiagramLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Γ : GeometricPolyhedralComplex E}

/-! ### Labels of the vertices of a complex -/

section Labels

variable {n : ℕ} {𝓕 : Finset (Finset (Fin n))} (e : Γ.FacePoset ≃o {S // S ∈ 𝓕})

/-- The set of a cell given by its label. -/
def labelCell {S : Finset (Fin n)} (hS : S ∈ 𝓕) : Set E := (e.symm ⟨S, hS⟩).1

omit [FiniteDimensional ℝ E] in
theorem labelCell_subset_iff {S T : Finset (Fin n)} (hS : S ∈ 𝓕) (hT : T ∈ 𝓕) :
    labelCell e hS ⊆ labelCell e hT ↔ S ⊆ T :=
  e.symm.le_iff_le (x := ⟨S, hS⟩) (y := ⟨T, hT⟩)

variable (h0 : ∅ ∈ 𝓕) (h1 : ∀ i, {i} ∈ 𝓕)
include h0

omit [FiniteDimensional ℝ E] in
theorem labelCell_mem {S : Finset (Fin n)} (hS : S ∈ 𝓕) (hne : S.Nonempty) :
    labelCell e hS ∈ Γ.cells := by
  refine (e.symm ⟨S, hS⟩).2.resolve_left fun h => ?_
  have h2 : labelCell e hS ⊆ labelCell e h0 := by
    rw [labelCell, h]
    exact empty_subset _
  exact hne.ne_empty (Finset.subset_empty.1 ((labelCell_subset_iff e hS h0).1 h2))

/-- The cells with the labels `{i}` are points. -/
theorem exists_labelCell_eq_singleton (i : Fin n) : ∃ v, labelCell e (h1 i) = {v} := by
  have hi := labelCell_mem e h0 (h1 i) (Finset.singleton_nonempty i)
  obtain ⟨v, hv⟩ := ((Γ.isPolytope hi).isCompact).extremePoints_nonempty (Γ.nonempty hi)
  have hvΓ : {v} ∈ Γ.cells := Γ.mem_of_isFace hi
    ((isFace_singleton_iff (Γ.isPolytope hi)).2 hv) (singleton_nonempty v)
  have h2 : (.ofCell ⟨{v}, hvΓ⟩ : Γ.FacePoset) ≤ e.symm ⟨{i}, h1 i⟩ :=
    singleton_subset_iff.2 hv.1
  have h3 : (e (.ofCell ⟨{v}, hvΓ⟩)).1 ⊆ {i} := e.le_symm_apply.1 h2
  refine ⟨v, ?_⟩
  rcases Finset.subset_singleton_iff.1 h3 with h4 | h4
  · exfalso
    have h5 : (.ofCell ⟨{v}, hvΓ⟩ : Γ.FacePoset) = e.symm ⟨∅, h0⟩ :=
      (e.eq_symm_apply).2 (Subtype.ext h4)
    have h6 : (e.symm ⟨∅, h0⟩ : Γ.FacePoset) ≤ ⊥ := e.symm_apply_le.2 (Finset.empty_subset _)
    rw [← h5] at h6
    exact h6 rfl
  · have h5 : (.ofCell ⟨{v}, hvΓ⟩ : Γ.FacePoset) = e.symm ⟨{i}, h1 i⟩ :=
      (e.eq_symm_apply).2 (Subtype.ext h4)
    exact (congrArg Subtype.val h5).symm

/-- The vertex with the label `i`. -/
noncomputable def labelPoint (i : Fin n) : E := (exists_labelCell_eq_singleton e h0 h1 i).choose

theorem labelCell_singleton (i : Fin n) : labelCell e (h1 i) = {labelPoint e h0 h1 i} :=
  (exists_labelCell_eq_singleton e h0 h1 i).choose_spec

theorem labelPoint_mem_iff (i : Fin n) {S : Finset (Fin n)} (hS : S ∈ 𝓕) :
    labelPoint e h0 h1 i ∈ labelCell e hS ↔ i ∈ S := by
  rw [← singleton_subset_iff, ← labelCell_singleton, labelCell_subset_iff,
    Finset.singleton_subset_iff]

/-- The labelled points of a cell are its vertices. -/
theorem labelPoint_mem_extremePoints {i : Fin n} {S : Finset (Fin n)} (hS : S ∈ 𝓕) (hi : i ∈ S) :
    labelPoint e h0 h1 i ∈ (labelCell e hS).extremePoints ℝ := by
  have hSΓ := labelCell_mem e h0 hS ⟨i, hi⟩
  have hiΓ := labelCell_mem e h0 (h1 i) (Finset.singleton_nonempty i)
  rw [← isFace_singleton_iff (Γ.isPolytope hSΓ), ← labelCell_singleton]
  exact isFace_of_subset hiΓ hSΓ
    ((labelCell_subset_iff e _ _).2 (Finset.singleton_subset_iff.2 hi))

end Labels

/-! ### Affine functions on polytopes -/

omit [FiniteDimensional ℝ E] in
/-- A nonempty face is the zero set of a nonnegative affine function. -/
theorem _root_.TopComb.Polytopes.exists_affineMap_eq_zero_iff {Q F : Set E} (hF : IsFace Q F)
    (hne : F.Nonempty) :
    ∃ g : E →ᵃ[ℝ] ℝ, (∀ x ∈ Q, 0 ≤ g x) ∧ ∀ x ∈ Q, (g x = 0 ↔ x ∈ F) := by
  obtain ⟨l, hl⟩ := hF hne
  obtain ⟨y, hy⟩ := hne
  have hy' := hl.subset hy
  have hg : ∀ x, (AffineMap.const ℝ E (l y) - (l : E →ₗ[ℝ] ℝ).toAffineMap) x = l y - l x :=
    fun x => rfl
  refine ⟨AffineMap.const ℝ E (l y) - (l : E →ₗ[ℝ] ℝ).toAffineMap, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hg]
    exact sub_nonneg.2 (hy'.2 x hx)
  · rw [hg, sub_eq_zero, hl]
    exact ⟨fun h => ⟨hx, fun z hz => h ▸ hy'.2 z hz⟩,
      fun h => le_antisymm (h.2 y hy'.1) (hy'.2 x hx)⟩

/-- **A simplex from its facets.** Let `Q` have dimension three, let `v 0, …, v 3` be points of `Q`
and let `F 0, …, F 3` be faces of `Q` such that `F i` contains `v j` if and only if `j ≠ i`. Then
the points are affinely independent, and every point of `Q` in none of the faces is a combination of
them with positive coefficients of sum `1`. -/
theorem _root_.TopComb.Polytopes.affineIndependent_of_faces {Q : Set E} (hd : affineDim Q = 3)
    {v : Fin 4 → E} (hv : ∀ i, v i ∈ Q) {F : Fin 4 → Set E} (hF : ∀ i, IsFace Q (F i))
    (hvF : ∀ i j, v j ∈ F i ↔ j ≠ i) :
    AffineIndependent ℝ v ∧ ∀ p ∈ Q, (∀ i, p ∉ F i) → ∃ w : Fin 4 → ℝ, (∀ i, 0 < w i) ∧
      w 0 + w 1 + w 2 + w 3 = 1 ∧ p = w 0 • v 0 + w 1 • v 1 + w 2 • v 2 + w 3 • v 3 := by
  have hne : ∀ i, (F i).Nonempty := fun i => by
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨v j, (hvF i j).2 hj⟩
  choose g hg0 hg using fun i => exists_affineMap_eq_zero_iff (hF i) (hne i)
  have hgv : ∀ i j, j ≠ i → g i (v j) = 0 := fun i j h => (hg i _ (hv j)).2 ((hvF i j).2 h)
  have hgi : ∀ i, 0 < g i (v i) := fun i =>
    (hg0 i _ (hv i)).lt_of_ne' fun h => (hvF i i).1 ((hg i _ (hv i)).1 h) rfl
  have hind : AffineIndependent ℝ v := by
    rw [affineIndependent_iff]
    intro s w h1 h2 i hi
    have h3 : s.sum (fun j => w j * g i (v j)) = 0 := by
      have h4 : ∀ x, g i x = (g i).linear x + g i 0 := fun x => by
        have := (g i).map_vadd 0 x
        simpa using this
      have h5 : s.sum (fun j => w j * g i (v j)) =
          (g i).linear (s.sum fun j => w j • v j) + (s.sum w) * g i 0 := by
        rw [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul, h4 (v j)]
        ring
      rw [h5, h1, h2, map_zero, zero_mul, add_zero]
    rw [Finset.sum_eq_single_of_mem i hi fun j _ hj => by rw [hgv i j hj, mul_zero]] at h3
    exact (mul_eq_zero.1 h3).resolve_right (hgi i).ne'
  refine ⟨hind, fun p hp hpF => ?_⟩
  have hspan : affineSpan ℝ (range v) = affineSpan ℝ Q := by
    have hle : affineSpan ℝ (range v) ≤ affineSpan ℝ Q :=
      affineSpan_mono ℝ (range_subset_iff.2 hv)
    refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
      ((affineSpan_nonempty ℝ).2 (range_nonempty v)) hle
    refine Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le hle) ?_
    rw [← affineDim_eq_finrank_direction_affineSpan, hd, direction_affineSpan,
      hind.finrank_vectorSpan (n := 3) (by simp)]
  have h1 : p ∈ affineSpan ℝ (range v) := hspan ▸ subset_affineSpan ℝ _ hp
  obtain ⟨w, hw, hpw⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype h1
  have h2 : ∀ i, g i p = w i * g i (v i) := fun i => by
    rw [hpw, Finset.map_affineCombination _ _ _ hw,
      Finset.affineCombination_eq_linear_combination _ _ _ hw,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => by
        rw [Function.comp_apply, hgv i j hj, smul_zero]]
    rfl
  refine ⟨w, fun i => ?_, by rwa [Fin.sum_univ_four] at hw, ?_⟩
  · have h3 : 0 < g i p := (hg0 i p hp).lt_of_ne' fun h => hpF i ((hg i p hp).1 h)
    exact pos_of_mul_pos_left (h2 i ▸ h3) (hgi i).le
  · rw [hpw, Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_four]

/-! ### The complex has no straight realization -/

section TwoDisk

variable (h : Γ.IsDiagram 3) (e : Γ.FacePoset ≃o {S // S ∈ twoDiskFaces})
include h e

private theorem affineDim_cells {C : Finset (Fin 8)} (hC : C ∈ twoDiskCells)
    (hC' : C ∈ twoDiskFaces) : affineDim (labelCell e hC') = 3 := by
  have hmax : ∀ C ∈ twoDiskCells, C.Nonempty ∧ ∀ T ∈ twoDiskFaces, C ⊆ T → T = C := by
    decide +kernel
  have h1 := labelCell_mem e empty_mem_twoDiskFaces hC' (hmax C hC).1
  obtain ⟨H, hH, hCH, hdH⟩ :=
    exists_superset_affineDim_eq h.finite h.isPolytope.convex h.affineDim_eq h1
  have h2 : e.symm ⟨C, hC'⟩ ≤ (.ofCell ⟨H, hH⟩ : Γ.FacePoset) := hCH
  have h3 := (hmax C hC).2 _ (e (.ofCell ⟨H, hH⟩)).2 (e.symm_apply_le.1 h2)
  have h4 : (.ofCell ⟨H, hH⟩ : Γ.FacePoset) = e.symm ⟨C, hC'⟩ := e.eq_symm_apply.2 (Subtype.ext h3)
  rw [← hdH]
  exact congrArg affineDim (congrArg Subtype.val h4).symm

/-- The cells with the labels of the facets of the tetrahedron lie in the boundary. -/
private theorem isFace_boundary {S : Finset (Fin 8)} (hS : S ∈ twoDiskBoundary)
    (hS' : S ∈ twoDiskFaces) : IsFace (⋃₀ Γ.cells) (labelCell e hS') := by
  obtain ⟨C, hC, hC', hSC, hne, huni⟩ := exists_twoDiskCell_of_boundary S hS
  have hCne : ∀ C ∈ twoDiskCells, C.Nonempty := by decide +kernel
  have hCc : IsCoatom (ofFace (e.symm ⟨C, hC'⟩) : DiagramLattice Γ) :=
    h.isCoatom_ofFace_iff.2 ⟨labelCell_mem e empty_mem_twoDiskFaces hC' (hCne C hC),
      affineDim_cells h e hC hC'⟩
  have hlt : (ofFace (e.symm ⟨S, hS'⟩) : DiagramLattice Γ) < ofFace (e.symm ⟨C, hC'⟩) := by
    have h1 : (e.symm ⟨S, hS'⟩) < e.symm ⟨C, hC'⟩ :=
      e.symm.lt_iff_lt.2 (lt_of_le_of_ne hSC fun h' => hne (congrArg Subtype.val h'))
    exact h1
  have hcell : ∀ H : Γ.FacePoset, e.symm ⟨S, hS'⟩ ≤ H →
      H = e.symm ⟨S, hS'⟩ ∨ H = e.symm ⟨C, hC'⟩ := fun H hH =>
    (huni (e H).1 (e H).2 (e.symm_apply_le.1 hH)).imp
      (fun h' => e.eq_symm_apply.2 (Subtype.ext h')) fun h' => e.eq_symm_apply.2 (Subtype.ext h')
  have hcovBy : (ofFace (e.symm ⟨S, hS'⟩) : DiagramLattice Γ) ⋖ ofFace (e.symm ⟨C, hC'⟩) := by
    refine ⟨hlt, fun x hx hx' => ?_⟩
    cases x with
    | ofFace H =>
      rcases hcell H hx.le with rfl | rfl
      · exact lt_irrefl _ hx
      · exact lt_irrefl _ hx'
    | base => exact hx'.le
    | top => exact hx'.le
  obtain ⟨c, hc, hcC, hSc, -⟩ := h.exists_coatom_of_covBy (by norm_num) hCc hcovBy
  cases c with
  | ofFace H =>
    rcases hcell H hSc with rfl | rfl
    · exact (hCc.1 (hc.2 _ hlt)).elim
    · exact (hcC rfl).elim
  | base => exact (h.face_le_base_iff (by norm_num)).1 hSc
  | top => exact (hc.1 rfl).elim

/-- **The complex has no realization as a diagram.** There is no `3`-diagram whose face poset is
isomorphic to the poset of the vertex sets `TopComb.Polytopes.twoDiskFaces`. -/
private theorem not_orderIso_twoDiskFaces : False := by
  have h0 := empty_mem_twoDiskFaces
  have h1 := singleton_mem_twoDiskFaces
  let v : Fin 8 → E := labelPoint e h0 h1
  let σ : Fin 4 → Fin 8 := ![1, 2, 0, 3]
  let t : Fin 4 → Finset (Fin 8) := ![{0, 2, 3}, {0, 1, 3}, {1, 2, 3}, {0, 1, 2}]
  have ht : ∀ i, t i ∈ twoDiskBoundary ∧ t i ∈ twoDiskFaces ∧ 4 ∉ t i ∧ 5 ∉ t i ∧
      ∀ j, σ j ∈ t i ↔ j ≠ i := by decide +kernel
  have hvQ : ∀ i, v i ∈ ⋃₀ Γ.cells := fun i =>
    ⟨labelCell e (h1 i), labelCell_mem e h0 (h1 i) (Finset.singleton_nonempty i),
      (labelPoint_mem_iff e h0 h1 i (h1 i)).2 (Finset.mem_singleton_self i)⟩
  obtain ⟨hind, hpos⟩ := affineIndependent_of_faces h.affineDim_eq (v := fun i => v (σ i))
    (fun i => hvQ _) (F := fun i => labelCell e (ht i).2.1)
    (fun i => isFace_boundary h e (ht i).1 (ht i).2.1) fun i j =>
      (labelPoint_mem_iff e h0 h1 (σ j) (ht i).2.1).trans ((ht i).2.2.2.2 j)
  obtain ⟨w, hw, hw1, hp⟩ := hpos (v 4) (hvQ 4) fun i h' =>
    (ht i).2.2.1 ((labelPoint_mem_iff e h0 h1 4 (ht i).2.1).1 h')
  obtain ⟨u, hu, hu1, hq⟩ := hpos (v 5) (hvQ 5) fun i h' =>
    (ht i).2.2.2.1 ((labelPoint_mem_iff e h0 h1 5 (ht i).2.1).1 h')
  -- the vertices of the quadrangles lie in planes
  have hplane : ∀ S ∈ twoDiskPlates, ∀ τ : Fin 4 → Fin 8, (∀ i, τ i ∈ S) →
      ¬ AffineIndependent ℝ fun i => v (τ i) := by
    intro S hS τ hτ hi
    have hcone : ∀ S ∈ twoDiskPlates, S ∈ twoDiskFaces ∧ S.Nonempty ∧ insert 6 S ∈ twoDiskFaces ∧
        insert 6 S ∈ twoDiskCells ∧ 6 ∉ S := by decide +kernel
    obtain ⟨hS1, hSne, hS2, hS3, hS4⟩ := hcone S hS
    have h2 : affineDim (labelCell e hS1) < 3 := by
      rw [← affineDim_cells h e hS3 hS2]
      have hc := labelCell_mem e h0 hS2 (Finset.insert_nonempty _ _)
      have hsub : labelCell e hS1 ⊆ labelCell e hS2 :=
        (labelCell_subset_iff e _ _).2 (Finset.subset_insert _ _)
      refine affineDim_lt_of_isFace_ne (Γ.isPolytope hc).convex
        (isFace_of_subset (labelCell_mem e h0 hS1 hSne) hc hsub)
        (Γ.nonempty (labelCell_mem e h0 hS1 hSne)) fun h' => hS4 ?_
      exact (labelCell_subset_iff e hS2 hS1).1 h'.symm.subset (Finset.mem_insert_self _ _)
    have h3 : affineDim (range fun i => v (τ i)) ≤ affineDim (labelCell e hS1) :=
      affineDim_mono (range_subset_iff.2 fun i => (labelPoint_mem_iff e h0 h1 _ hS1).2 (hτ i))
    rw [affineDim, hi.finrank_vectorSpan (n := 3) (by simp)] at h3
    omega
  have key := mem_convexHull_of_coplanar (a := v 0) (b := v 1) (c := v 2) (d := v 3) (p := v 4)
    (q := v 5) (by convert hind using 1; ext i; fin_cases i <;> rfl) hw hu hw1 hu1 hp hq
    (fun h' => hplane {1, 2, 4, 5} (by decide) ![1, 2, 4, 5] (by decide)
      (by convert h' using 1; ext i; fin_cases i <;> rfl))
    (fun h' => hplane {0, 3, 4, 5} (by decide) ![0, 3, 4, 5] (by decide)
      (by convert h' using 1; ext i; fin_cases i <;> rfl))
  -- a vertex of the quadrangle does not lie in the triangle of the others
  have hS : ({1, 2, 4, 5} : Finset (Fin 8)) ∈ twoDiskFaces := by decide +kernel
  have hnot : ∀ i ∈ ({1, 2, 4, 5} : Finset (Fin 8)), ∀ T : Set E, T ⊆ v '' {1, 2, 4, 5} \ {v i} →
      v i ∉ convexHull ℝ T := by
    intro i hi T hT hmem
    have hc := (Γ.isPolytope (labelCell_mem e h0 hS (by decide))).convex
    have h2 := (hc.mem_extremePoints_iff_convex_sdiff.1
      (labelPoint_mem_extremePoints e h0 h1 hS hi)).2
    refine (convexHull_min (fun x hx => ?_) h2 hmem).2 rfl
    obtain ⟨⟨j, hj, rfl⟩, hj'⟩ := hT hx
    exact ⟨(labelPoint_mem_iff e h0 h1 j hS).2 (by simpa using hj), hj'⟩
  have hinj : Function.Injective v := fun i j hij => by
    have h2 : v i ∈ labelCell e (h1 j) := by
      rw [hij]
      exact (labelPoint_mem_iff e h0 h1 j (h1 j)).2 (Finset.mem_singleton_self j)
    exact Finset.mem_singleton.1 ((labelPoint_mem_iff e h0 h1 i (h1 j)).1 h2)
  rcases key with h2 | h2
  · refine hnot 5 (by decide) _ ?_ h2
    rintro _ (rfl | rfl | rfl)
    · exact ⟨⟨1, by simp, rfl⟩, fun h' => absurd (hinj h') (by decide)⟩
    · exact ⟨⟨2, by simp, rfl⟩, fun h' => absurd (hinj h') (by decide)⟩
    · exact ⟨⟨4, by simp, rfl⟩, fun h' => absurd (hinj h') (by decide)⟩
  · refine hnot 4 (by decide) _ ?_ h2
    rintro _ (rfl | rfl | rfl)
    · exact ⟨⟨1, by simp, rfl⟩, fun h' => absurd (hinj h') (by decide)⟩
    · exact ⟨⟨2, by simp, rfl⟩, fun h' => absurd (hinj h') (by decide)⟩
    · exact ⟨⟨5, by simp, rfl⟩, fun h' => absurd (hinj h') (by decide)⟩

omit e in
/-- **No `3`-diagram has the face poset** `TopComb.Polytopes.twoDiskFaces` (G. M. Ziegler, *Lectures
on Polytopes*, Example 5.12). -/
theorem IsDiagram.not_nonempty_facePoset_orderIso_twoDiskFaces :
    ¬ Nonempty (Γ.FacePoset ≃o {S // S ∈ twoDiskFaces}) := fun ⟨e⟩ =>
  not_orderIso_twoDiskFaces h e

end TwoDisk

end TopComb.GeometricPolyhedralComplex
