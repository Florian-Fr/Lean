module

public import TauCeti.Analysis.Convex.SimplicialComplex.Arrangement
public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
public import TauCeti.Analysis.Convex.SimplicialComplex.Restrict
public import TauCeti.Analysis.Convex.Polyhedron.Simplex
public import TauCeti.Topology.PL.Compact
public import TopComb.RegNbhd.Triangulate
public import Mathlib.Analysis.Convex.Caratheodory

@[expose] public section

/-!
# Compact polyhedra and their triangulations

This file covers compact polyhedra in a finite-dimensional real normed space `E`, triangulations
adapted to finitely many subpolyhedra, convex polyhedra and PL maps, and the elementary closure
properties of compact polyhedra.

## Main definitions

* `TopComb.Triangulates K X`: the geometric simplicial complex `K` is finite and `|K| = X`.
* `TopComb.IsCompactPolyhedron X`: `X` admits a finite triangulation.
* `TopComb.IsConvexCell C`: `C` is a compact convex polyhedron (in TauCeti's H-sense).
* `TopComb.subcomplexIn K X`: the simplices of `K` whose convex hull lies in `X`.

## Main results

* `TopComb.exists_isSubdivision_adapted`: a finite complex has a finite subdivision in which every
  simplex lies in each of finitely many convex polyhedra its open simplex meets, and on whose
  simplices finitely many piecewise-affine maps are affine (RS 2.12).
* `TopComb.exists_triangulation_cells`: a finite union of cells has such a triangulation.
* `TopComb.isCompactPolyhedron_iff_cells`: compact polyhedra are exactly finite unions of cells.
* `TopComb.IsCompactPolyhedron.exists_triangulation`: a triangulation of a compact polyhedron in
  which finitely many subpolyhedra are subcomplexes and finitely many PL maps are simplexwise
  affine (RS 2.11, 2.14, domain side).
* `TopComb.IsCompactPolyhedron.union`, `.inter`, `.inter_preimage`, `.image`.
* `TopComb.Triangulates.exists_common`: two triangulations of the same set have a common finite
  subdivision.

## Route

Everything reduces to TauCeti's subdivision of a finite complex along finitely many convex
polyhedra (`Geometry.SimplicialComplex.exists_isSubdivision_convexHull_subset_of_inter_nonempty`)
and to the carrier of a point (`existsUnique_mem_intrinsicInterior`), as in 2612.02152's
`RegNbhd.exists_triangulation` (one convex polytope) and `exists_triangulation_cells`.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapters 1–2.
-/

noncomputable section

open Set Geometry TauCeti

namespace TopComb

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-! ### Definitions -/

/-- `K` triangulates `X`: `K` is a finite geometric simplicial complex with `|K| = X`. -/
def Triangulates (K : SimplicialComplex ℝ E) (X : Set E) : Prop :=
  K.faces.Finite ∧ K.space = X

/-- A compact polyhedron: a subset of `E` that admits a finite triangulation. -/
def IsCompactPolyhedron (X : Set E) : Prop :=
  ∃ K : SimplicialComplex ℝ E, Triangulates K X

/-- A cell: a compact convex polyhedron (an intersection of finitely many closed half-spaces that
is compact). -/
def IsConvexCell (C : Set E) : Prop :=
  IsConvexPolyhedron C ∧ IsCompact C

/-- The subcomplex of `K` of the simplices whose convex hull lies in `X`. -/
def subcomplexIn (K : SimplicialComplex ℝ E) (X : Set E) : SimplicialComplex ℝ E where
  faces := {s | s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ X}
  isRelLowerSet_faces := fun _ hs =>
    ⟨K.nonempty_of_mem_faces hs.1, fun _ hts htne =>
      ⟨K.down_closed hs.1 hts htne, (convexHull_mono (Finset.coe_subset.2 hts)).trans hs.2⟩⟩
  indep := fun hs => K.indep hs.1
  inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1

theorem mem_subcomplexIn_faces {K : SimplicialComplex ℝ E} {X : Set E} {s : Finset E} :
    s ∈ (subcomplexIn K X).faces ↔ s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ X :=
  Iff.rfl

theorem subcomplexIn_le (K : SimplicialComplex ℝ E) (X : Set E) : subcomplexIn K X ≤ K :=
  fun _ hs => hs.1

theorem space_subcomplexIn_subset (K : SimplicialComplex ℝ E) (X : Set E) :
    (subcomplexIn K X).space ⊆ X := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  exact hs.2 hxs

/-- If every point of `X ⊆ |K|` has a carrier simplex inside `X`, then `X` is the space of
`subcomplexIn K X`. -/
theorem space_subcomplexIn_eq {K : SimplicialComplex ℝ E} {X : Set E}
    (h : ∀ x ∈ X, ∃ s ∈ K.faces, x ∈ convexHull ℝ (s : Set E) ∧
      convexHull ℝ (s : Set E) ⊆ X) :
    (subcomplexIn K X).space = X := by
  refine (space_subcomplexIn_subset K X).antisymm fun x hx => ?_
  obtain ⟨s, hs, hxs, hsX⟩ := h x hx
  exact SimplicialComplex.mem_space_iff.2 ⟨s, ⟨hs, hsX⟩, hxs⟩

theorem finite_faces_subcomplexIn {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) (X : Set E) :
    (subcomplexIn K X).faces.Finite :=
  hK.subset fun _ hs => hs.1

/-! ### Simplices are cells -/

section FiniteDimensional

variable [FiniteDimensional ℝ E]

theorem isCell_convexHull {s : Finset E} (hs : AffineIndependent ℝ ((↑) : ↥(s : Set E) → E)) :
    IsConvexCell (convexHull ℝ (s : Set E)) :=
  ⟨hs.isConvexPolyhedron_convexHull, s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)⟩

theorem isCell_of_mem_faces {K : SimplicialComplex ℝ E} {s : Finset E} (hs : s ∈ K.faces) :
    IsConvexCell (convexHull ℝ (s : Set E)) :=
  isCell_convexHull (K.indep hs)

omit [FiniteDimensional ℝ E] in
theorem IsConvexCell.isBounded {C : Set E} (hC : IsConvexCell C) : Bornology.IsBounded C :=
  hC.2.isBounded

omit [FiniteDimensional ℝ E] in
theorem IsConvexCell.inter {C D : Set E} (hC : IsConvexCell C) (hD : IsConvexPolyhedron D) :
    IsConvexCell (C ∩ D) :=
  ⟨hC.1.inter hD, hC.2.inter_right hD.isClosed⟩

/-! ### Adapted subdivisions -/

/-- The open simplex of a face of a complex is nonempty. -/
theorem nonempty_intrinsicInterior_of_mem_faces {K : SimplicialComplex ℝ E} {s : Finset E}
    (hs : s ∈ K.faces) : (intrinsicInterior ℝ (convexHull ℝ (s : Set E))).Nonempty :=
  (Finset.coe_nonempty.2 (K.nonempty_of_mem_faces hs)).convexHull.intrinsicInterior
    (convex_convexHull ℝ _)

/-- **Subdivision along convex polyhedra and piecewise-affine maps** (RS 2.12). A finite complex
`K` has a finite subdivision in which every simplex lies in each of the finitely many convex
polyhedra `D j` that its open simplex meets, and on whose simplices inside `X` finitely many maps,
piecewise affine on `X`, are affine. -/
theorem exists_isSubdivision_adapted {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {J M : Type*} [Finite J] [Finite M] {D : J → Set E} (hD : ∀ j, IsConvexPolyhedron (D j))
    {X : Set E} {f : M → E → F} (hf : ∀ m, IsPiecewiseAffineOn (f m) X) :
    ∃ K' : SimplicialComplex ℝ E, K'.IsSubdivision K ∧ K'.faces.Finite ∧
      (∀ s ∈ K'.faces, ∀ j, (intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∩ D j).Nonempty →
        convexHull ℝ (s : Set E) ⊆ D j) ∧
      ∀ s ∈ K'.faces, convexHull ℝ (s : Set E) ⊆ X →
        ∀ m, ∃ A : E →ᴬ[ℝ] F, EqOn (f m) A (convexHull ℝ (s : Set E)) := by
  classical
  choose n C A hC hcov heq using fun m => isPiecewiseAffineOn_iff.1 (hf m)
  let D' : J ⊕ (Σ m, Fin (n m)) → Set E := Sum.elim D fun p => C p.1 p.2
  have hD' : ∀ j, IsConvexPolyhedron (D' j) := by
    rintro (j | ⟨m, k⟩)
    exacts [hD j, hC m k]
  obtain ⟨K', hK'K, hK'f, hsub⟩ :=
    SimplicialComplex.exists_isSubdivision_convexHull_subset_of_inter_nonempty hK hD'
  refine ⟨K', hK'K, hK'f, fun s hs j hj => hsub s hs (Sum.inl j) hj, fun s hs hsX m => ?_⟩
  obtain ⟨y, hy⟩ := nonempty_intrinsicInterior_of_mem_faces hs
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov m (hsX (intrinsicInterior_subset hy)))
  have hsk : convexHull ℝ (s : Set E) ⊆ C m k := hsub s hs (Sum.inr ⟨m, k⟩) ⟨y, hy, hk⟩
  exact ⟨A m k, (heq m k).mono fun z hz => (show z ∈ X ∩ C m k from ⟨hsX hz, hsk hz⟩)⟩

/-- A complex consisting of one simplex containing a given bounded set. -/
theorem exists_finite_complex_superset {X : Set E} (hX : Bornology.IsBounded X) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ X ⊆ K.space := by
  classical
  obtain ⟨V, hVne, hVind, hXV⟩ := TopComb.RegNbhd.exists_simplex_superset hX
  obtain ⟨K, hKf, hK⟩ := TopComb.RegNbhd.exists_complex_convexHull hVne hVind
  exact ⟨K, hKf, hK ▸ hXV⟩

/-- **Triangulating a finite union of cells** along finitely many convex polyhedra and
piecewise-affine maps. Every simplex lies in each cell and each `D j` that its open simplex meets,
and every piecewise-affine map is affine on every simplex. -/
theorem exists_triangulation_cells {ι J M : Type*} [Finite ι] [Finite J] [Finite M]
    {C : ι → Set E} (hC : ∀ i, IsConvexCell (C i)) {D : J → Set E}
    (hD : ∀ j, IsConvexPolyhedron (D j)) {f : M → E → F}
    (hf : ∀ m, IsPiecewiseAffineOn (f m) (⋃ i, C i)) :
    ∃ K : SimplicialComplex ℝ E, Triangulates K (⋃ i, C i) ∧
      (∀ s ∈ K.faces, ∀ i, (intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∩ C i).Nonempty →
        convexHull ℝ (s : Set E) ⊆ C i) ∧
      (∀ s ∈ K.faces, ∀ j, (intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∩ D j).Nonempty →
        convexHull ℝ (s : Set E) ⊆ D j) ∧
      ∀ s ∈ K.faces, ∀ m, ∃ A : E →ᴬ[ℝ] F, EqOn (f m) A (convexHull ℝ (s : Set E)) := by
  classical
  obtain ⟨K0, hK0f, hXK0⟩ := exists_finite_complex_superset
    (Bornology.isBounded_iUnion.2 fun i => (hC i).isBounded)
  obtain ⟨K', hK'K, hK'f, hsub, haff⟩ := exists_isSubdivision_adapted hK0f
    (J := ι ⊕ J) (D := Sum.elim C D) (by rintro (i | j); exacts [(hC i).1, hD j]) hf
  refine ⟨subcomplexIn K' (⋃ i, C i), ⟨finite_faces_subcomplexIn hK'f _, ?_⟩,
    fun s hs i hi => hsub s hs.1 (Sum.inl i) hi, fun s hs j hj => hsub s hs.1 (Sum.inr j) hj,
    fun s hs m => haff s hs.1 hs.2 m⟩
  refine space_subcomplexIn_eq fun x hx => ?_
  obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
  have hxK : x ∈ K'.space := hK'K.space_eq ▸ hXK0 hx
  obtain ⟨t, ⟨ht, hxt⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hxK
  exact ⟨t, ht, intrinsicInterior_subset hxt,
    (hsub t ht (Sum.inl i) ⟨x, hxt, hxi⟩).trans (subset_iUnion C i)⟩

/-! ### Compact polyhedra are finite unions of cells -/

omit [FiniteDimensional ℝ E] in
theorem Triangulates.isCompactPolyhedron {K : SimplicialComplex ℝ E} {X : Set E}
    (h : Triangulates K X) : IsCompactPolyhedron X :=
  ⟨K, h⟩

omit [FiniteDimensional ℝ E] in
/-- The cells of a finite complex: the convex hulls of its simplices. -/
theorem Triangulates.eq_sUnion_cells {K : SimplicialComplex ℝ E} {X : Set E}
    (h : Triangulates K X) :
    X = ⋃₀ ((fun s : Finset E => convexHull ℝ (s : Set E)) '' K.faces) := by
  rw [← h.2, SimplicialComplex.space, sUnion_image]

/-- **Compact polyhedra are exactly the finite unions of cells.** -/
theorem isCompactPolyhedron_iff_cells {X : Set E} :
    IsCompactPolyhedron X ↔ ∃ S : Set (Set E), S.Finite ∧ (∀ C ∈ S, IsConvexCell C) ∧ X = ⋃₀ S := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨_, hK.1.image _, ?_, hK.eq_sUnion_cells⟩
    rintro _ ⟨s, hs, rfl⟩
    exact isCell_of_mem_faces hs
  · rintro ⟨S, hSf, hS, rfl⟩
    have : Finite S := hSf.to_subtype
    obtain ⟨K, hK, -⟩ := exists_triangulation_cells (C := fun C : S => (C : Set E))
      (fun C => hS C C.2) (J := Empty) (D := Empty.elim) (fun j => j.elim) (M := Empty)
      (F := ℝ) (f := Empty.elim) (fun m => m.elim)
    rw [sUnion_eq_iUnion]
    exact ⟨K, hK⟩

theorem IsConvexCell.isCompactPolyhedron {C : Set E} (hC : IsConvexCell C) : IsCompactPolyhedron C :=
  isCompactPolyhedron_iff_cells.2 ⟨{C}, finite_singleton C, by simpa using hC, by simp⟩

theorem isCompactPolyhedron_empty : IsCompactPolyhedron (∅ : Set E) :=
  isCompactPolyhedron_iff_cells.2 ⟨∅, finite_empty, by simp, by simp⟩

theorem IsCompactPolyhedron.isCompact {X : Set E} (hX : IsCompactPolyhedron X) : IsCompact X := by
  obtain ⟨S, hSf, hS, rfl⟩ := isCompactPolyhedron_iff_cells.1 hX
  exact hSf.isCompact_sUnion fun C hC => (hS C hC).2

theorem IsCompactPolyhedron.isClosed {X : Set E} (hX : IsCompactPolyhedron X) : IsClosed X :=
  hX.isCompact.isClosed

theorem IsCompactPolyhedron.union {X Y : Set E} (hX : IsCompactPolyhedron X)
    (hY : IsCompactPolyhedron Y) : IsCompactPolyhedron (X ∪ Y) := by
  obtain ⟨S, hSf, hS, rfl⟩ := isCompactPolyhedron_iff_cells.1 hX
  obtain ⟨T, hTf, hT, rfl⟩ := isCompactPolyhedron_iff_cells.1 hY
  exact isCompactPolyhedron_iff_cells.2 ⟨S ∪ T, hSf.union hTf,
    fun C hC => hC.elim (hS C) (hT C), (sUnion_union S T).symm⟩

theorem IsCompactPolyhedron.inter {X Y : Set E} (hX : IsCompactPolyhedron X)
    (hY : IsCompactPolyhedron Y) : IsCompactPolyhedron (X ∩ Y) := by
  obtain ⟨S, hSf, hS, rfl⟩ := isCompactPolyhedron_iff_cells.1 hX
  obtain ⟨T, hTf, hT, rfl⟩ := isCompactPolyhedron_iff_cells.1 hY
  refine isCompactPolyhedron_iff_cells.2 ⟨image2 (· ∩ ·) S T, hSf.image2 _ hTf, ?_, ?_⟩
  · rintro _ ⟨C, hC, D, hD, rfl⟩
    exact (hS C hC).inter (hT D hD).1
  · ext x
    simp only [mem_inter_iff, mem_sUnion, mem_image2]
    constructor
    · rintro ⟨⟨C, hC, hxC⟩, D, hD, hxD⟩
      exact ⟨_, ⟨C, hC, D, hD, rfl⟩, hxC, hxD⟩
    · rintro ⟨_, ⟨C, hC, D, hD, rfl⟩, hxC, hxD⟩
      exact ⟨⟨C, hC, hxC⟩, D, hD, hxD⟩

theorem IsCompactPolyhedron.iUnion {ι : Type*} [Finite ι] {X : ι → Set E}
    (hX : ∀ i, IsCompactPolyhedron (X i)) : IsCompactPolyhedron (⋃ i, X i) := by
  choose S hSf hS hXS using fun i => isCompactPolyhedron_iff_cells.1 (hX i)
  refine isCompactPolyhedron_iff_cells.2 ⟨⋃ i, S i, finite_iUnion hSf, ?_, ?_⟩
  · intro C hC
    obtain ⟨i, hi⟩ := mem_iUnion.1 hC
    exact hS i C hi
  · rw [sUnion_iUnion]
    exact iUnion_congr hXS

/-! ### Adapted triangulations of compact polyhedra -/

/-- **Triangulating a compact polyhedron** so that finitely many subpolyhedra are subcomplexes and
finitely many PL maps are affine on every simplex (RS 2.11, 2.12; the domain side of RS 2.14). -/
theorem IsCompactPolyhedron.exists_triangulation {X : Set E} (hX : IsCompactPolyhedron X)
    {ι M : Type*} [Finite ι] [Finite M] {Y : ι → Set E} (hY : ∀ i, IsCompactPolyhedron (Y i))
    (hYX : ∀ i, Y i ⊆ X) {f : M → E → F} (hf : ∀ m, TauCeti.IsPLOn (f m) X) :
    ∃ K : SimplicialComplex ℝ E, Triangulates K X ∧
      (∀ i, Triangulates (subcomplexIn K (Y i)) (Y i)) ∧
      ∀ s ∈ K.faces, ∀ m, ∃ A : E →ᴬ[ℝ] F, EqOn (f m) A (convexHull ℝ (s : Set E)) := by
  obtain ⟨S, hSf, hS, rfl⟩ := isCompactPolyhedron_iff_cells.1 hX
  choose T hTf hT hYT using fun i => isCompactPolyhedron_iff_cells.1 (hY i)
  have : Finite S := hSf.to_subtype
  have : ∀ i, Finite (T i) := fun i => (hTf i).to_subtype
  have hcpt : IsCompact (⋃₀ S) := hSf.isCompact_sUnion fun C hC => (hS C hC).2
  obtain ⟨K, hK, -, hsub, haff⟩ := exists_triangulation_cells (C := fun C : S => (C : Set E))
    (fun C => hS C C.2) (J := Σ i, T i) (D := fun p => (p.2 : Set E))
    (fun p => (hT p.1 p.2 p.2.2).1) (f := f) (fun m => by
      rw [← sUnion_eq_iUnion]
      exact (hf m).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hcpt)
  rw [← sUnion_eq_iUnion] at hK
  refine ⟨K, hK, fun i => ⟨finite_faces_subcomplexIn hK.1 _, ?_⟩, haff⟩
  refine space_subcomplexIn_eq fun x hx => ?_
  have hx' := hx
  rw [hYT i] at hx'
  obtain ⟨D, hD, hxD⟩ := mem_sUnion.1 hx'
  have hxK : x ∈ K.space := hK.2 ▸ hYX i hx
  obtain ⟨t, ⟨ht, hxt⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hxK
  refine ⟨t, ht, intrinsicInterior_subset hxt, ?_⟩
  have := hsub t ht ⟨i, D, hD⟩ ⟨x, hxt, hxD⟩
  rw [hYT i]
  exact this.trans (subset_sUnion_of_mem hD)

/-- **Common subdivision.** Two triangulations of the same set have a common finite
subdivision. -/
theorem Triangulates.exists_common {K L : SimplicialComplex ℝ E} {X : Set E}
    (hK : Triangulates K X) (hL : Triangulates L X) :
    ∃ M : SimplicialComplex ℝ E, Triangulates M X ∧ M.IsSubdivision K ∧ M.IsSubdivision L := by
  have : Finite L.faces := hL.1.to_subtype
  obtain ⟨M, hMK, hMf, hsub, -⟩ := exists_isSubdivision_adapted hK.1
    (D := fun t : L.faces => convexHull ℝ ((t : Finset E) : Set E))
    (fun t => (isCell_of_mem_faces t.2).1) (X := X) (M := Empty) (F := ℝ) (f := Empty.elim)
    (fun m => m.elim)
  refine ⟨M, ⟨hMf, hMK.space_eq.trans hK.2⟩, hMK, ⟨hMK.space_eq.trans (hK.2.trans hL.2.symm),
    fun s hs => ?_⟩⟩
  obtain ⟨y, hy⟩ := nonempty_intrinsicInterior_of_mem_faces hs
  have hyL : y ∈ L.space := by
    rw [hL.2, ← hK.2, ← hMK.space_eq]
    exact SimplicialComplex.convexHull_subset_space hs (intrinsicInterior_subset hy)
  obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 hyL
  exact ⟨t, ht, hsub s hs ⟨t, ht⟩ ⟨y, hy, hyt⟩⟩

/-! ### Preimages and images under PL maps -/

section Target

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The preimage of a compact polyhedron under a PL map, inside a compact polyhedron, is a compact
polyhedron. -/
theorem IsCompactPolyhedron.inter_preimage {X : Set E} (hX : IsCompactPolyhedron X) {f : E → F}
    (hf : TauCeti.IsPLOn f X) {Y : Set F} (hY : IsCompactPolyhedron Y) :
    IsCompactPolyhedron (X ∩ f ⁻¹' Y) := by
  obtain ⟨K, hK, -, haff⟩ := hX.exists_triangulation (ι := Empty) (Y := Empty.elim)
    (fun i => i.elim) (fun i => i.elim) (M := Unit) (f := fun _ => f) (fun _ => hf)
  obtain ⟨T, hTf, hT, rfl⟩ := isCompactPolyhedron_iff_cells.1 hY
  choose A hA using fun s : K.faces => haff s s.2 ()
  have : Finite K.faces := hK.1.to_subtype
  have : Finite T := hTf.to_subtype
  have hcell : ∀ p : K.faces × T, IsConvexCell (convexHull ℝ ((p.1 : Finset E) : Set E) ∩
      A p.1 ⁻¹' (p.2 : Set F)) := fun p =>
    (isCell_of_mem_faces p.1.2).inter ((hT p.2 p.2.2).1.preimage (A p.1))
  convert IsCompactPolyhedron.iUnion fun p => (hcell p).isCompactPolyhedron using 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_sUnion, mem_iUnion, Prod.exists]
  constructor
  · rintro ⟨hxX, D, hD, hfx⟩
    rw [← hK.2] at hxX
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hxX
    exact ⟨⟨s, hs⟩, ⟨D, hD⟩, hxs, by rw [← hA ⟨s, hs⟩ hxs]; exact hfx⟩
  · rintro ⟨s, D, hxs, hfx⟩
    refine ⟨hK.2 ▸ SimplicialComplex.convexHull_subset_space s.2 hxs, D, D.2, ?_⟩
    rw [hA s hxs]
    exact hfx

/-- The convex hull of a finite set is a compact polyhedron (Carathéodory). -/
theorem isCompactPolyhedron_convexHull_finset (u : Finset F) :
    IsCompactPolyhedron (convexHull ℝ (u : Set F)) := by
  classical
  have hfin : {t : Finset F | t ⊆ u ∧ AffineIndependent ℝ ((↑) : ↥(t : Set F) → F)}.Finite :=
    (u.powerset.finite_toSet).subset fun t ht => Finset.mem_coe.2 (Finset.mem_powerset.2 ht.1)
  have : Finite {t : Finset F | t ⊆ u ∧ AffineIndependent ℝ ((↑) : ↥(t : Set F) → F)} :=
    hfin.to_subtype
  convert IsCompactPolyhedron.iUnion (ι := {t : Finset F | t ⊆ u ∧
      AffineIndependent ℝ ((↑) : ↥(t : Set F) → F)})
    (fun t => (isCell_convexHull t.2.2).isCompactPolyhedron) using 1
  rw [convexHull_eq_union]
  ext x
  simp only [mem_iUnion, Finset.coe_subset, exists_prop, Subtype.exists, mem_ofPred_eq]
  constructor
  · rintro ⟨t, htu, hti, hx⟩
    exact ⟨t, ⟨htu, hti⟩, hx⟩
  · rintro ⟨t, ⟨htu, hti⟩, hx⟩
    exact ⟨t, htu, hti, hx⟩

/-- The image of a compact polyhedron under a PL map is a compact polyhedron. -/
theorem IsCompactPolyhedron.image {X : Set E} (hX : IsCompactPolyhedron X) {f : E → F}
    (hf : TauCeti.IsPLOn f X) : IsCompactPolyhedron (f '' X) := by
  classical
  obtain ⟨K, hK, -, haff⟩ := hX.exists_triangulation (ι := Empty) (Y := Empty.elim)
    (fun i => i.elim) (fun i => i.elim) (M := Unit) (f := fun _ => f) (fun _ => hf)
  choose A hA using fun s : K.faces => haff s s.2 ()
  have : Finite K.faces := hK.1.to_subtype
  convert IsCompactPolyhedron.iUnion fun s : K.faces =>
    isCompactPolyhedron_convexHull_finset ((s : Finset E).image (A s)) using 1
  rw [← hK.2, SimplicialComplex.space, image_iUnion₂, iUnion_subtype]
  refine iUnion₂_congr fun s hs => ?_
  rw [Finset.coe_image, (hA ⟨s, hs⟩).image_eq]
  exact (A ⟨s, hs⟩).toAffineMap.image_convexHull _

end Target

end FiniteDimensional

end TopComb
