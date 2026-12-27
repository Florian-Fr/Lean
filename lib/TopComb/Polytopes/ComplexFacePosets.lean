module

public import TopComb.PolyhedralSpheres.Subdivisions
public import TopComb.Polytopes.StarsAndLinks
public import TopComb.Polytopes.VertexFacetIncidence

/-!
# Face posets of polyhedral complexes

A `TopComb.GeometricPolyhedralComplex` consists of nonempty polytopes. Its face poset is obtained by
adding the empty polytope.

* `TopComb.GeometricPolyhedralComplex.FacePoset Γ`: **the face poset** of `Γ`: the empty set and the
  cells, ordered by inclusion. It is a meet-semilattice with the least element `∅`, graded by
  `faceRank F = dim F + 1` (`TopComb.GeometricPolyhedralComplex.FacePoset.instGradeOrder`), and with
  an additional greatest element it is a lattice
  (`TopComb.GeometricPolyhedralComplex.FacePoset.instLatticeWithTop`).
* `TopComb.GeometricPolyhedralComplex.FacePoset.iicOrderIso`: the elements below a cell `P` form the
  face lattice of `P`.
* `TopComb.GeometricPolyhedralComplex.CombinatoriallyEquivalent Γ Δ`: the face posets are
  isomorphic. This holds if and only if the posets of nonempty cells are isomorphic
  (`TopComb.GeometricPolyhedralComplex.combinatoriallyEquivalent_iff`), and isomorphisms preserve
  dimensions (`TopComb.GeometricPolyhedralComplex.FacePoset.faceRank_orderIso`).
* `TopComb.GeometricPolyhedralComplex.dim`: the largest dimension of a cell.
* `TopComb.GeometricPolyhedralComplex.eq_of_subset_of_sUnion`: a complex whose cells belong to `Δ`
  and cover the underlying set of `Δ` is equal to `Δ`.

The underlying set of `Γ` is written `⋃₀ Γ.cells`. With the empty face included, `FacePoset Γ` is
the poset in which shellings (`TopComb.CellShelling.IsShelling`) are considered.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 5.1.
-/

@[expose] public section

open Set Convex TopComb.Polytopes

namespace TopComb.GeometricPolyhedralComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {Γ Δ : GeometricPolyhedralComplex E} {P Q : Set E}

/-! ### Complexes and their cells -/

/-- A complex is determined by its cells. -/
theorem cells_injective :
    Function.Injective (cells : GeometricPolyhedralComplex E → Set (Set E)) := by
  rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ rfl
  rfl

@[ext] theorem ext_cells (h : ∀ P, P ∈ Γ.cells ↔ P ∈ Δ.cells) : Γ = Δ :=
  cells_injective (Set.ext h)

/-- Every point of the underlying set lies in the relative interior of a cell. -/
theorem exists_mem_intrinsicInterior [FiniteDimensional ℝ E] {x : E} (hx : x ∈ ⋃₀ Γ.cells) :
    ∃ P ∈ Γ.cells, x ∈ intrinsicInterior ℝ P := by
  obtain ⟨Q, hQ, hxQ⟩ := hx
  exact ⟨_, minimalFace_mem hQ hxQ, mem_intrinsicInterior_minimalFace (Γ.isPolytope hQ) hxQ⟩

/-- A cell whose relative interior meets a cell `Q` is contained in `Q`. -/
theorem subset_of_mem_intrinsicInterior [FiniteDimensional ℝ E] {x : E} (hP : P ∈ Γ.cells)
    (hQ : Q ∈ Γ.cells) (hx : x ∈ intrinsicInterior ℝ P) (hxQ : x ∈ Q) : P ⊆ Q := by
  have hxP := intrinsicInterior_subset hx
  exact inter_eq_left.1 ((mem_intrinsicInterior_iff (Γ.isPolytope hP) hxP).1 hx _
    (Γ.isFace_inter hP hQ) ⟨hxP, hxQ⟩)

/-- The relative interiors of two different cells are disjoint. -/
theorem eq_of_mem_intrinsicInterior [FiniteDimensional ℝ E] {x : E} (hP : P ∈ Γ.cells)
    (hQ : Q ∈ Γ.cells) (hx : x ∈ intrinsicInterior ℝ P) (hxQ : x ∈ intrinsicInterior ℝ Q) :
    P = Q :=
  (subset_of_mem_intrinsicInterior hP hQ hx (intrinsicInterior_subset hxQ)).antisymm
    (subset_of_mem_intrinsicInterior hQ hP hxQ (intrinsicInterior_subset hx))

/-- **A complex whose cells belong to `Δ` and cover the underlying set of `Δ` is equal to `Δ`.** -/
theorem eq_of_subset_of_sUnion [FiniteDimensional ℝ E] (h : Γ.cells ⊆ Δ.cells)
    (h' : ⋃₀ Δ.cells ⊆ ⋃₀ Γ.cells) : Γ = Δ := by
  refine cells_injective (h.antisymm fun P hP => ?_)
  obtain ⟨x, hx⟩ := (Δ.nonempty hP).intrinsicInterior (convex_of_mem hP)
  obtain ⟨Q, hQ, hxQ⟩ := h' ⟨P, hP, intrinsicInterior_subset hx⟩
  have hPQ := subset_of_mem_intrinsicInterior hP (h hQ) hx hxQ
  exact Γ.mem_of_isFace hQ (isFace_of_subset hP (h hQ) hPQ) (Δ.nonempty hP)

/-- A point is a vertex of the complex if and only if it is a cell. -/
theorem mem_vertices_iff [FiniteDimensional ℝ E] {x : E} : x ∈ Γ.vertices ↔ {x} ∈ Γ.cells := by
  simp only [vertices, mem_iUnion]
  constructor
  · rintro ⟨P, hP, hx⟩
    exact Γ.mem_of_isFace hP (isFace_vertex (Γ.isPolytope hP) ⟨x, hx⟩) (singleton_nonempty x)
  · exact fun h => ⟨_, h, by simp⟩

/-- The vertices of the complex in a cell are the vertices of the cell. -/
theorem vertices_inter [FiniteDimensional ℝ E] (hP : P ∈ Γ.cells) :
    Γ.vertices ∩ P = P.extremePoints ℝ := by
  ext x
  constructor
  · rintro ⟨hx, hxP⟩
    have h := isFace_of_subset (mem_vertices_iff.1 hx) hP (singleton_subset_iff.2 hxP)
    have := h.extremePoints_eq
    rw [extremePoints_singleton] at this
    exact (this.subset (mem_singleton x)).1
  · exact fun hx => ⟨mem_iUnion₂.2 ⟨P, hP, hx⟩, extremePoints_subset hx⟩

/-- Every cell is the convex hull of the vertices of the complex that it contains. -/
theorem convexHull_vertices_inter [FiniteDimensional ℝ E] (hP : P ∈ Γ.cells) :
    convexHull ℝ (Γ.vertices ∩ P) = P := by
  rw [vertices_inter hP]
  exact (Γ.isPolytope hP).convexHull_extremePoints.symm

theorem vertices_subset_sUnion : Γ.vertices ⊆ ⋃₀ Γ.cells :=
  iUnion₂_subset fun P hP _ hx => ⟨P, hP, extremePoints_subset hx⟩

/-- The extreme points of the underlying set are vertices of the complex. -/
theorem extremePoints_sUnion_subset : (⋃₀ Γ.cells).extremePoints ℝ ⊆ Γ.vertices := by
  intro x hx
  obtain ⟨P, hP, hxP⟩ := extremePoints_subset hx
  exact mem_iUnion₂.2 ⟨P, hP, inter_extremePoints_subset_extremePoints_of_subset
    (subset_sUnion_of_mem hP) ⟨hxP, hx⟩⟩

/-- A finite complex has finitely many vertices. -/
theorem finite_vertices (h : Γ.cells.Finite) : Γ.vertices.Finite :=
  h.biUnion fun _ hP => (Γ.isPolytope hP).extremePoints_finite

/-- If the underlying set is convex, then it is the convex hull of the vertices of the complex. -/
theorem convexHull_vertices [FiniteDimensional ℝ E] (h : Convex ℝ (⋃₀ Γ.cells)) :
    convexHull ℝ Γ.vertices = ⋃₀ Γ.cells := by
  refine (convexHull_min vertices_subset_sUnion h).antisymm (sUnion_subset fun P hP => ?_)
  rw [← convexHull_vertices_inter hP]
  exact convexHull_mono inter_subset_left

/-- A finite complex with a convex underlying set subdivides a polytope. -/
theorem isPolytope_sUnion [FiniteDimensional ℝ E] (hfin : Γ.cells.Finite)
    (h : Convex ℝ (⋃₀ Γ.cells)) : IsPolytope (⋃₀ Γ.cells) := by
  classical
  rw [← convexHull_vertices h, ← (finite_vertices hfin).coe_toFinset]
  exact isPolytope_convexHull_finset _

/-! ### The dimension -/

/-- **The dimension of a complex**: the largest dimension of a cell, and `0` if there are no cells.
-/
noncomputable def dim (Γ : GeometricPolyhedralComplex E) : ℕ := sSup (affineDim '' Γ.cells)

theorem bddAbove_affineDim [FiniteDimensional ℝ E] (Γ : GeometricPolyhedralComplex E) :
    BddAbove (affineDim '' Γ.cells) :=
  ⟨Module.finrank ℝ E, by rintro _ ⟨P, -, rfl⟩; exact Submodule.finrank_le _⟩

theorem affineDim_le_dim [FiniteDimensional ℝ E] (hP : P ∈ Γ.cells) : affineDim P ≤ Γ.dim :=
  le_csSup Γ.bddAbove_affineDim (mem_image_of_mem _ hP)

theorem dim_le {d : ℕ} (h : ∀ P ∈ Γ.cells, affineDim P ≤ d) : Γ.dim ≤ d := by
  rcases Γ.cells.eq_empty_or_nonempty with h0 | h0
  · simp [dim, h0]
  · exact csSup_le (h0.image _) (by rintro _ ⟨P, hP, rfl⟩; exact h P hP)

/-- The dimension is attained. -/
theorem exists_affineDim_eq_dim [FiniteDimensional ℝ E] (h : Γ.cells.Nonempty) :
    ∃ P ∈ Γ.cells, affineDim P = Γ.dim :=
  Nat.sSup_mem (h.image _) Γ.bddAbove_affineDim

/-- A nonempty complex that is pure of dimension `d` has dimension `d`. -/
theorem IsPureOfDim.dim_eq [FiniteDimensional ℝ E] {d : ℕ} (h : Γ.IsPureOfDim d)
    (hne : Γ.cells.Nonempty) : Γ.dim = d := by
  refine (dim_le fun P hP => ?_).antisymm ?_
  · obtain ⟨Q, -, hPQ, rfl⟩ := h P hP
    exact affineDim_mono hPQ
  · obtain ⟨P, hP⟩ := hne
    obtain ⟨Q, hQ, -, rfl⟩ := h P hP
    exact affineDim_le_dim hQ

/-! ### The face poset -/

/-- **The face poset of a polyhedral complex**: the empty set and the cells, ordered by inclusion.
-/
abbrev FacePoset (Γ : GeometricPolyhedralComplex E) : Type _ := {F : Set E // F = ∅ ∨ F ∈ Γ.cells}

namespace FacePoset

instance instOrderBot : OrderBot Γ.FacePoset where
  bot := ⟨∅, .inl rfl⟩
  bot_le F := empty_subset F.1

@[simp] theorem coe_bot : ((⊥ : Γ.FacePoset) : Set E) = ∅ := rfl

theorem le_iff {F G : Γ.FacePoset} : F ≤ G ↔ F.1 ⊆ G.1 := Iff.rfl

/-- The cell `P` as an element of the face poset. -/
def ofCell (P : Γ.cells) : Γ.FacePoset := ⟨P.1, .inr P.2⟩

@[simp] theorem coe_ofCell (P : Γ.cells) : (ofCell P).1 = P.1 := rfl

theorem ne_bot_iff {F : Γ.FacePoset} : F ≠ ⊥ ↔ F.1 ∈ Γ.cells := by
  rw [Ne, Subtype.ext_iff, coe_bot]
  exact ⟨fun h => F.2.resolve_left h, fun h h' => (Γ.nonempty h).ne_empty h'⟩

theorem nonempty_iff {F : Γ.FacePoset} : F.1.Nonempty ↔ F.1 ∈ Γ.cells :=
  ⟨fun h => F.2.resolve_left h.ne_empty, fun h => Γ.nonempty h⟩

theorem isPolytope (F : Γ.FacePoset) : IsPolytope F.1 := by
  rcases F.2 with h | h
  · rw [h]
    exact ⟨∅, by simp⟩
  · exact Γ.isPolytope h

/-- The intersection of two elements of the face poset is a face of each of them. -/
theorem isFace_inter (F G : Γ.FacePoset) : IsFace F.1 (F.1 ∩ G.1) := by
  rcases F.2 with h | h
  · rw [h, empty_inter]
    exact isFace_empty ∅
  · rcases G.2 with h' | h'
    · rw [h', inter_empty]
      exact isFace_empty _
    · exact Γ.isFace_inter h h'

theorem isFace_of_le {F G : Γ.FacePoset} (h : F ≤ G) : IsFace G.1 F.1 := by
  have := isFace_inter G F
  rwa [inter_eq_right.2 h] at this

theorem mem_of_isFace (F : Γ.FacePoset) {G : Set E} (hG : IsFace F.1 G) :
    G = ∅ ∨ G ∈ Γ.cells := by
  refine G.eq_empty_or_nonempty.imp_right fun hne => ?_
  exact Γ.mem_of_isFace (nonempty_iff.1 (hne.mono hG.subset)) hG hne

/-- **The face poset is a meet-semilattice**: the meet is the intersection. -/
instance instSemilatticeInf : SemilatticeInf Γ.FacePoset where
  inf F G := ⟨F.1 ∩ G.1, F.mem_of_isFace (F.isFace_inter G)⟩
  inf_le_left _ _ := inter_subset_left
  inf_le_right _ _ := inter_subset_right
  le_inf _ _ _ := subset_inter

@[simp] theorem coe_inf (F G : Γ.FacePoset) : (F ⊓ G).1 = F.1 ∩ G.1 := rfl

/-- The face poset of a finite complex is finite. -/
theorem finite (h : Γ.cells.Finite) : Finite Γ.FacePoset :=
  ((h.insert ∅).subset fun _ hF => hF : {F : Set E | F = ∅ ∨ F ∈ Γ.cells}.Finite)

/-- **The elements of the face poset below `G` form the face lattice of `G`.** -/
def iicOrderIso (G : Γ.FacePoset) : Set.Iic G ≃o FaceLattice G.1 where
  toFun F := ⟨F.1.1, isFace_of_le F.2⟩
  invFun F := ⟨⟨F.1, G.mem_of_isFace F.2⟩, F.2.subset⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp] theorem coe_iicOrderIso (G : Γ.FacePoset) (F : Set.Iic G) :
    (iicOrderIso G F).1 = F.1.1 := rfl

@[simp] theorem coe_iicOrderIso_symm (G : Γ.FacePoset) (F : FaceLattice G.1) :
    ((iicOrderIso G).symm F).1.1 = F.1 := rfl

/-- Every nonempty set of elements of the face poset has a greatest lower bound, the intersection.
-/
theorem exists_isGLB {S : Set Γ.FacePoset} (hS : S.Nonempty) :
    ∃ G : Γ.FacePoset, IsGLB S G ∧ G.1 = ⋂₀ (Subtype.val '' S) := by
  obtain ⟨F, hF⟩ := hS
  have hface : IsFace F.1 (F.1 ∩ ⋂₀ ((fun G : Γ.FacePoset => F.1 ∩ G.1) '' S)) :=
    isFace_sInter F.isPolytope (by rintro _ ⟨G, -, rfl⟩; exact F.isFace_inter G)
  have heq : F.1 ∩ ⋂₀ ((fun G : Γ.FacePoset => F.1 ∩ G.1) '' S) = ⋂₀ (Subtype.val '' S) := by
    ext x
    simp only [mem_inter_iff, mem_sInter, forall_mem_image]
    exact ⟨fun h G hG => (h.2 hG).2, fun h => ⟨h hF, fun G hG => ⟨h hF, h hG⟩⟩⟩
  rw [heq] at hface
  refine ⟨⟨_, F.mem_of_isFace hface⟩, ⟨fun G hG => ?_, fun G hG => ?_⟩, rfl⟩
  · exact sInter_subset_of_mem ⟨G, hG, rfl⟩
  · exact subset_sInter (by rintro _ ⟨H, hH, rfl⟩; exact hG hH)

/-- Every set in the face poset with a greatest element added has a least upper bound. -/
theorem exists_isLUB (S : Set (WithTop Γ.FacePoset)) : ∃ x, IsLUB S x := by
  by_cases h : ∃ G : Γ.FacePoset, (G : WithTop Γ.FacePoset) ∈ upperBounds S
  · obtain ⟨G, hG, -⟩ := exists_isGLB
      (S := {G : Γ.FacePoset | (G : WithTop Γ.FacePoset) ∈ upperBounds S}) h
    refine ⟨G, fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨H, hH⟩ := h
      obtain ⟨F, rfl⟩ := WithTop.ne_top_iff_exists.1
        (ne_top_of_le_ne_top WithTop.coe_ne_top (hH hx))
      exact WithTop.coe_le_coe.2 (hG.2 fun K hK => WithTop.coe_le_coe.1 (hK hx))
    · induction y using WithTop.recTopCoe with
      | top => exact le_top
      | coe K => exact WithTop.coe_le_coe.2 (hG.1 hy)
  · refine ⟨⊤, fun _ _ => le_top, fun y hy => ?_⟩
    induction y using WithTop.recTopCoe with
    | top => exact le_rfl
    | coe K => exact (h ⟨K, hy⟩).elim

/-- **The face poset with a greatest element added is a lattice.** -/
noncomputable instance instLatticeWithTop : Lattice (WithTop Γ.FacePoset) where
  __ := (inferInstance : SemilatticeInf (WithTop Γ.FacePoset))
  sup x y := (exists_isLUB {x, y}).choose
  le_sup_left x y := (exists_isLUB {x, y}).choose_spec.1 (.inl rfl)
  le_sup_right x y := (exists_isLUB {x, y}).choose_spec.1 (.inr rfl)
  sup_le x y z hx hy := (exists_isLUB {x, y}).choose_spec.2 (by
    rintro w (rfl | rfl)
    exacts [hx, hy])

section Grading

variable [FiniteDimensional ℝ E]

/-- The ranks of the elements of the face poset are strictly increasing. -/
theorem faceRank_lt {F G : Γ.FacePoset} (h : F < G) : faceRank F.1 < faceRank G.1 :=
  Polytopes.faceRank_lt G.isPolytope (F := ⟨F.1, isFace_of_le h.le⟩) (G := ⊤) h

theorem faceRank_covBy {F G : Γ.FacePoset} (h : F ⋖ G) : faceRank G.1 = faceRank F.1 + 1 :=
  Polytopes.faceRank_covBy G.isPolytope (F := ⟨F.1, isFace_of_le h.le⟩) (G := ⊤)
    ⟨h.lt, fun H h1 h2 => h.2 (c := ⟨H.1, G.mem_of_isFace H.2⟩) h1 h2⟩

/-- **The face poset is graded** by `faceRank F = dim F + 1`. -/
noncomputable instance instGradeOrder : GradeOrder ℕ Γ.FacePoset where
  grade F := faceRank F.1
  grade_strictMono _ _ h := faceRank_lt h
  covBy_grade _ _ h := Order.covBy_iff_add_one_eq.2 (faceRank_covBy h).symm

@[simp] theorem grade_eq (F : Γ.FacePoset) : grade ℕ F = faceRank F.1 := rfl

variable [FiniteDimensional ℝ F] {Δ : GeometricPolyhedralComplex F}

/-- **Isomorphisms of face posets preserve ranks and dimensions.** -/
theorem faceRank_orderIso (e : Γ.FacePoset ≃o Δ.FacePoset) (G : Γ.FacePoset) :
    faceRank (e G).1 = faceRank G.1 := by
  let e₁ : Set.Iic G ≃o Set.Iic (e G) :=
    { toFun H := ⟨e H.1, e.monotone H.2⟩
      invFun H := ⟨e.symm H.1, e.symm_apply_le.2 H.2⟩
      left_inv H := Subtype.ext (e.symm_apply_apply H.1)
      right_inv H := Subtype.ext (e.apply_symm_apply H.1)
      map_rel_iff' := e.le_iff_le }
  let e' : FaceLattice G.1 ≃o FaceLattice (e G).1 :=
    (iicOrderIso G).symm.trans (e₁.trans (iicOrderIso (e G)))
  have := Polytopes.faceRank_orderIso G.isPolytope (e G).isPolytope e' ⊤
  rwa [e'.map_top] at this

end Grading

end FacePoset

/-! ### Combinatorial equivalence -/

/-- The nonempty cells are the elements of the face poset different from `∅`. -/
def cellsOrderIso (Γ : GeometricPolyhedralComplex E) : Γ.cells ≃o {F : Γ.FacePoset // F ≠ ⊥} where
  toFun P := ⟨.ofCell P, FacePoset.ne_bot_iff.2 P.2⟩
  invFun F := ⟨F.1.1, FacePoset.ne_bot_iff.1 F.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

variable {Δ : GeometricPolyhedralComplex F}

open scoped Classical in
/-- An isomorphism of the posets of cells extends to the face posets. -/
noncomputable def FacePoset.congr (e : Γ.cells ≃o Δ.cells) : Γ.FacePoset ≃o Δ.FacePoset :=
  Equiv.toOrderIso
    { toFun F := if h : F.1 ∈ Γ.cells then .ofCell (e ⟨F.1, h⟩) else ⊥
      invFun F := if h : F.1 ∈ Δ.cells then .ofCell (e.symm ⟨F.1, h⟩) else ⊥
      left_inv F := by
        by_cases h : F.1 ∈ Γ.cells
        · have h' : (FacePoset.ofCell (e ⟨F.1, h⟩)).1 ∈ Δ.cells := (e ⟨F.1, h⟩).2
          simp only [dite_eq_left h, dite_eq_left h']
          exact congrArg FacePoset.ofCell (e.symm_apply_apply ⟨F.1, h⟩)
        · have h' : ((⊥ : Δ.FacePoset) : Set _) ∉ Δ.cells := fun h' => (Δ.nonempty h').ne_empty rfl
          simp only [dite_eq_right h, dite_eq_right h']
          exact (not_not.1 (mt FacePoset.ne_bot_iff.1 h)).symm
      right_inv F := by
        by_cases h : F.1 ∈ Δ.cells
        · have h' : (FacePoset.ofCell (e.symm ⟨F.1, h⟩)).1 ∈ Γ.cells := (e.symm ⟨F.1, h⟩).2
          simp only [dite_eq_left h, dite_eq_left h']
          exact congrArg FacePoset.ofCell (e.apply_symm_apply ⟨F.1, h⟩)
        · have h' : ((⊥ : Γ.FacePoset) : Set _) ∉ Γ.cells := fun h' => (Γ.nonempty h').ne_empty rfl
          simp only [dite_eq_right h, dite_eq_right h']
          exact (not_not.1 (mt FacePoset.ne_bot_iff.1 h)).symm }
    (by
      intro F G hFG
      change (dite _ _ _ : Δ.FacePoset) ≤ dite _ _ _
      by_cases h : F.1 ∈ Γ.cells
      · have h' : G.1 ∈ Γ.cells := FacePoset.nonempty_iff.1 ((Γ.nonempty h).mono hFG)
        rw [dite_eq_left h, dite_eq_left h']
        exact e.monotone (a := ⟨F.1, h⟩) (b := ⟨G.1, h'⟩) hFG
      · rw [dite_eq_right h]
        exact bot_le)
    (by
      intro F G hFG
      change (dite _ _ _ : Γ.FacePoset) ≤ dite _ _ _
      by_cases h : F.1 ∈ Δ.cells
      · have h' : G.1 ∈ Δ.cells := FacePoset.nonempty_iff.1 ((Δ.nonempty h).mono hFG)
        rw [dite_eq_left h, dite_eq_left h']
        exact e.symm.monotone (a := ⟨F.1, h⟩) (b := ⟨G.1, h'⟩) hFG
      · rw [dite_eq_right h]
        exact bot_le)

theorem FacePoset.congr_ofCell (e : Γ.cells ≃o Δ.cells) (P : Γ.cells) :
    FacePoset.congr e (.ofCell P) = .ofCell (e P) :=
  dite_eq_left P.2

/-- An isomorphism of the face posets restricts to the cells. -/
def FacePoset.cellsCongr (e : Γ.FacePoset ≃o Δ.FacePoset) : Γ.cells ≃o Δ.cells where
  toFun P := ⟨(e (.ofCell P)).1, ne_bot_iff.1 fun h =>
    ne_bot_iff.2 P.2 ((map_eq_bot_iff e).1 h)⟩
  invFun P := ⟨(e.symm (.ofCell P)).1, ne_bot_iff.1 fun h =>
    ne_bot_iff.2 P.2 ((map_eq_bot_iff e.symm).1 h)⟩
  left_inv P := by
    exact Subtype.ext (congrArg (fun F : Γ.FacePoset => F.1) (e.symm_apply_apply (.ofCell P)))
  right_inv P := by
    exact Subtype.ext (congrArg (fun F : Δ.FacePoset => F.1) (e.apply_symm_apply (.ofCell P)))
  map_rel_iff' := e.le_iff_le

theorem FacePoset.coe_cellsCongr (e : Γ.FacePoset ≃o Δ.FacePoset) (P : Γ.cells) :
    (cellsCongr e P).1 = (e (.ofCell P)).1 := rfl

/-- **Two polyhedral complexes are combinatorially equivalent** if their face posets are isomorphic.
-/
def CombinatoriallyEquivalent (Γ : GeometricPolyhedralComplex E)
    (Δ : GeometricPolyhedralComplex F) : Prop := Nonempty (Γ.FacePoset ≃o Δ.FacePoset)

/-- Complexes are combinatorially equivalent if and only if their posets of nonempty cells are
isomorphic. -/
theorem combinatoriallyEquivalent_iff :
    CombinatoriallyEquivalent Γ Δ ↔ Nonempty (Γ.cells ≃o Δ.cells) :=
  ⟨fun ⟨e⟩ => ⟨FacePoset.cellsCongr e⟩, fun ⟨e⟩ => ⟨FacePoset.congr e⟩⟩

theorem CombinatoriallyEquivalent.refl (Γ : GeometricPolyhedralComplex E) :
    CombinatoriallyEquivalent Γ Γ := ⟨.refl _⟩

theorem CombinatoriallyEquivalent.symm (h : CombinatoriallyEquivalent Γ Δ) :
    CombinatoriallyEquivalent Δ Γ := h.map OrderIso.symm

theorem CombinatoriallyEquivalent.trans {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Θ : GeometricPolyhedralComplex G} (h : CombinatoriallyEquivalent Γ Δ)
    (h' : CombinatoriallyEquivalent Δ Θ) : CombinatoriallyEquivalent Γ Θ :=
  ⟨h.some.trans h'.some⟩

/-- Isomorphisms of the posets of cells preserve dimensions. -/
theorem affineDim_orderIso [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (e : Γ.cells ≃o Δ.cells)
    (P : Γ.cells) : affineDim (e P).1 = affineDim P.1 := by
  have := FacePoset.faceRank_orderIso (FacePoset.congr e) (.ofCell P)
  rw [FacePoset.congr_ofCell, FacePoset.coe_ofCell, FacePoset.coe_ofCell,
    faceRank_of_nonempty (Δ.nonempty (e P).2), faceRank_of_nonempty (Γ.nonempty P.2)] at this
  omega

/-- Combinatorially equivalent complexes have the same dimension. -/
theorem CombinatoriallyEquivalent.dim_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : CombinatoriallyEquivalent Γ Δ) : Γ.dim = Δ.dim := by
  obtain ⟨e⟩ := combinatoriallyEquivalent_iff.1 h
  refine congrArg sSup (Set.ext fun n => ⟨?_, ?_⟩)
  · rintro ⟨P, hP, rfl⟩
    exact ⟨_, (e ⟨P, hP⟩).2, affineDim_orderIso e ⟨P, hP⟩⟩
  · rintro ⟨P, hP, rfl⟩
    exact ⟨_, (e.symm ⟨P, hP⟩).2, affineDim_orderIso e.symm ⟨P, hP⟩⟩

end TopComb.GeometricPolyhedralComplex
