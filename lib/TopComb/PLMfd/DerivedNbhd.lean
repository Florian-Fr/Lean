module

public import TopComb.PLMfd.Derived
public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier

@[expose] public section

/-!
# Simplicial neighbourhoods and fullness after derived subdivision

## Main definitions

* `TopComb.simplicialNbhd K Y`: the union of the closed simplices of `K` that meet `Y`.

## Main results

* `TopComb.isCompactPolyhedron_simplicialNbhd`, `TopComb.subset_simplicialNbhd`: a simplicial
  neighbourhood of `Y ⊆ |K|` is a compact polyhedron containing `Y`.
* `TopComb.simplicialNbhd_mem_nhdsWithin`: it is a neighbourhood of every point of `Y` within `|K|`.
* `TopComb.derived_full`: **after a derived subdivision, a subcomplex is full** (RS 3.3). A point of a
  derived simplex that lies in the subcomplex lies in the face spanned by the vertices of the
  simplex that lie in the subcomplex.

## Route

Fullness: a point `x` of the derived simplex of a chain has a derived representation supported on
the chain (`mem_convexHull_image_chain_iff`). Its largest face `s` is the carrier of `x` in `K`
(`IsRep.mem_intrinsicInterior`). If `x ∈ |L|`, then `s ∈ L` (TauCeti's
`disjoint_intrinsicInterior_space_of_not_mem`), so every face of the support lies in `L`, and its
derived point in `|L|`.
-/

noncomputable section

open Set Geometry TauCeti TopComb.RegNbhd

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **simplicial neighbourhood** of `Y` in `K`: the union of the closed simplices meeting
`Y`. -/
def simplicialNbhd (K : SimplicialComplex ℝ E) (Y : Set E) : Set E :=
  ⋃ s ∈ {s | s ∈ K.faces ∧ (convexHull ℝ (s : Set E) ∩ Y).Nonempty}, convexHull ℝ (s : Set E)

theorem mem_simplicialNbhd {K : SimplicialComplex ℝ E} {Y : Set E} {x : E} :
    x ∈ simplicialNbhd K Y ↔ ∃ s ∈ K.faces, (convexHull ℝ (s : Set E) ∩ Y).Nonempty ∧
      x ∈ convexHull ℝ (s : Set E) := by
  simp only [simplicialNbhd, mem_iUnion₂, mem_ofPred_eq, exists_prop, and_assoc]

theorem simplicialNbhd_subset_space (K : SimplicialComplex ℝ E) (Y : Set E) :
    simplicialNbhd K Y ⊆ K.space := fun _ hx => by
  obtain ⟨s, hs, -, hxs⟩ := mem_simplicialNbhd.1 hx
  exact SimplicialComplex.convexHull_subset_space hs hxs

theorem subset_simplicialNbhd (K : SimplicialComplex ℝ E) {Y : Set E} (hY : Y ⊆ K.space) :
    Y ⊆ simplicialNbhd K Y := fun y hy => by
  obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 (hY hy)
  exact mem_simplicialNbhd.2 ⟨s, hs, ⟨y, hys, hy⟩, hys⟩

variable [FiniteDimensional ℝ E]

/-- A simplicial neighbourhood in a finite complex is a compact polyhedron. -/
theorem isCompactPolyhedron_simplicialNbhd {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    (Y : Set E) : IsCompactPolyhedron (simplicialNbhd K Y) := by
  have hfin : {s | s ∈ K.faces ∧ (convexHull ℝ (s : Set E) ∩ Y).Nonempty}.Finite :=
    hK.subset fun _ hs => hs.1
  have : Finite {s | s ∈ K.faces ∧ (convexHull ℝ (s : Set E) ∩ Y).Nonempty} := hfin.to_subtype
  rw [simplicialNbhd, biUnion_eq_iUnion]
  exact IsCompactPolyhedron.iUnion fun s =>
    (isCell_of_mem_faces (show (s : Finset E) ∈ K.faces from s.2.1)).isCompactPolyhedron

omit [FiniteDimensional ℝ E] in
/-- A simplicial neighbourhood of `Y` is a neighbourhood of every point of `Y` within `|K|`. -/
theorem simplicialNbhd_mem_nhdsWithin {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {Y : Set E} {y : E} (hy : y ∈ Y) : simplicialNbhd K Y ∈ nhdsWithin y K.space := by
  set O := ⋃ s ∈ {s | s ∈ K.faces ∧ ¬(convexHull ℝ (s : Set E) ∩ Y).Nonempty},
    convexHull ℝ (s : Set E)
  have hO : IsClosed O := by
    refine Set.Finite.isClosed_biUnion (hK.subset fun s (hs : s ∈ K.faces ∧ _) => hs.1)
      fun s _ => ?_
    exact (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hyO : y ∉ O := fun h => by
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 h
    exact hs.2 ⟨y, hys, hy⟩
  refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (hO.isOpen_compl.mem_nhds hyO))
    fun x ⟨hxK, hxO⟩ => ?_
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hxK
  by_cases hsY : (convexHull ℝ (s : Set E) ∩ Y).Nonempty
  · exact mem_simplicialNbhd.2 ⟨s, hs, hsY, hxs⟩
  · exact absurd (mem_iUnion₂.2 ⟨s, ⟨hs, hsY⟩, hxs⟩) hxO

/-! ### Fullness after a derived subdivision -/

variable [DecidableEq E] {K L : SimplicialComplex ℝ E} {Fs : Finset (Finset E)} {b : Finset E → E}
  (hFs : ∀ s, s ∈ Fs ↔ s ∈ K.faces)
  (hb : ∀ s ∈ K.faces, b s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))

omit [FiniteDimensional ℝ E] [DecidableEq E] in
include hb in
/-- The derived point of a face lies in a subcomplex exactly when the face does. -/
theorem derivedPoint_mem_space_iff (hLK : L ≤ K) {s : Finset E} (hs : s ∈ K.faces) :
    b s ∈ L.space ↔ s ∈ L.faces := by
  constructor
  · intro h
    by_contra hsL
    exact Set.disjoint_left.1 (SimplicialComplex.disjoint_intrinsicInterior_space_of_not_mem hLK
      hs hsL) (hb s hs) h
  · intro hsL
    exact SimplicialComplex.convexHull_subset_space hsL (intrinsicInterior_subset (hb s hs))

omit [FiniteDimensional ℝ E] in
open scoped Classical in
include hFs hb in
/-- **After a derived subdivision, every subcomplex is full** (RS 3.3): a point of the derived
simplex of a chain `c` that lies in `|L|` lies in the simplex spanned by the derived points of the
faces of `c` that belong to `L`. -/
theorem derived_full (hLK : L ≤ K) {c : Finset (Finset E)} (hc : IsChainIn Fs c) {x : E}
    (hx : x ∈ convexHull ℝ ((c.image b : Finset E) : Set E)) (hxL : x ∈ L.space) :
    x ∈ convexHull ℝ (((c.filter fun s => s ∈ L.faces).image b : Finset E) : Set E) := by
  obtain ⟨W, hW, hWc⟩ := (mem_convexHull_image_chain_iff hFs hb hc).1 hx
  obtain ⟨s, hs0, htop⟩ := hW.exists_top
  have hsK : s ∈ K.faces := (hFs s).1 (hW.supp s hs0)
  have hxs := hW.mem_intrinsicInterior (fun u hu => (hFs u).1 hu) hb hs0 htop
  have hsL : s ∈ L.faces := by
    by_contra hsL
    exact Set.disjoint_left.1 (SimplicialComplex.disjoint_intrinsicInterior_space_of_not_mem hLK
      hsK hsL) hxs hxL
  have hc' : IsChainIn Fs (c.filter fun s => s ∈ L.faces) :=
    hc.mono (Finset.filter_subset _ _) ⟨s, Finset.mem_filter.2 ⟨hWc s hs0, hsL⟩⟩
  refine (mem_convexHull_image_chain_iff hFs hb hc').2 ⟨W, hW, fun u hu => ?_⟩
  exact Finset.mem_filter.2 ⟨hWc u hu, L.down_closed hsL (htop u hu) (K.nonempty_of_mem_faces
    ((hFs u).1 (hW.supp u hu)))⟩

end TopComb
