module

public import TopComb.CellShelling.Basic
public import TopComb.LexShelling.SimplicialComplexes
public import TopComb.Polytope.BoundarySphere
public import TopComb.Polytopes.FaceLattice

/-!
# Shellings of simplicial complexes and of simplicial polytopes

The faces of an abstract simplicial complex, with the empty face, form the poset
`TopComb.LexShelling.FaceOrEmpty K`. Its shellings in the sense of face posets are the usual
shellings, where `F j` meets the union of the earlier facets in facets of its boundary: every order
of the facets of the boundary of a simplex is a shelling of the boundary.

For a simplicial polytope `P`, the boundary complex on the vertices of `P` and the proper faces of
`P`, in the face lattice, have the same shellings.

## Main results

* `isShelling_ofFn_iff`: **a list of the facets of a simplicial complex is a shelling of the poset
  of faces if and only if it is a shelling of the simplicial complex.**
* `isShellable_faceOrEmpty_iff`: shellability of the two kinds is the same.
* `exists_faceLattice_embedding`: the faces of the boundary complex of a simplicial polytope are the
  proper faces of the polytope.
* `isShelling_boundaryComplex_iff`: **the shellings of the boundary of a simplicial polytope** as a
  polytope and as a simplicial complex are the same.

## References

* A. Björner, *Posets, regular CW complexes and Bruhat order*, European J. Combin. 5 (1984), 7–16.
* A. Björner, M. Wachs, *On lexicographically shellable posets*, Trans. Amer. Math. Soc. 277 (1983),
  323–341.
-/

@[expose] public section

open OrderDual TopComb.LexShelling Set TauCeti.SetLike

universe u

namespace TopComb.CellShelling

section Simplicial

variable {ι : Type u} {K : PreAbstractSimplicialComplex ι} {t : ℕ} {F : Fin t → Face K}

/-- **Shellings of simplicial complexes.** Let `F 1, …, F t`, `t ≥ 1`, be faces of a finite
simplicial complex such that every face lies in one of them. The list is a shelling of the poset of
the faces, with the empty face, if and only if it is a shelling of the simplicial complex. -/
theorem isShelling_ofFn_iff (hK : K.faces.Finite) (h0 : 0 < t) (hF : ∀ σ ∈ K, ∃ j, σ ⊆ (F j).1) :
    IsShelling (univ : Set (FaceOrEmpty K)) (List.ofFn fun j => ⟨(F j).1, Or.inr (F j).2⟩) ↔
      IsNonpureShellingOrder fun j => (F j).1 := by
  rw [isShelling_univ_iff, List.map_ofFn]
  exact isRecursiveAtomOrder_facets_iff hK h0 hF

/-- A finite simplicial complex with a nonempty face is shellable if and only if the poset of its
faces, with the empty face, has a shelling. -/
theorem isShellable_faceOrEmpty_iff (hK : K.faces.Finite) (hne : K ≠ ⊥) :
    IsShellable (univ : Set (FaceOrEmpty K)) ↔ IsNonpureShellable K := by
  rw [← isCLShellable_dualFaces_iff hK hne]
  have := finite_dualFaces hK
  constructor
  · rintro ⟨l, hl⟩
    exact isCLShellable_iff.mpr ⟨_, isShelling_univ_iff.mp hl⟩
  · intro h
    obtain ⟨l, hl⟩ := isCLShellable_iff.mp h
    obtain ⟨l', rfl⟩ : ∃ l' : List (FaceOrEmpty K), l'.map dualFace = l := by
      have : ∀ x ∈ l, x ∈ range (dualFace : FaceOrEmpty K → DualFaces K) := fun x hx =>
        exists_eq_dualFace ((hl.isAtomList.2 x).mp hx).lt.ne'
      rwa [← Set.mem_range, Set.range_list_map]
    exact ⟨l', isShelling_univ_iff.mpr hl⟩

end Simplicial

/-! ### Simplicial polytopes -/

section Polytope

open Polytope Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- **The faces of a simplicial polytope.** The convex hull is an isomorphism of the poset of the
faces of the boundary complex, with the empty face, onto the poset of the faces of `P` that are
different from `P`. -/
theorem exists_faceLattice_embedding (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hne : P.Nonempty) : ∃ φ : FaceOrEmpty (boundaryComplex P) ↪o FaceLattice P,
      (∀ σ, (φ σ).1 = convexHull ℝ (σ.1 : Set E)) ∧ φ '' univ = Iio ⊤ := by
  have hface : ∀ σ : FaceOrEmpty (boundaryComplex P), Convex.IsFace P (convexHull ℝ (σ.1 : Set E)) ∧
      convexHull ℝ (σ.1 : Set E) ≠ P := by
    rintro ⟨σ, rfl | hσ⟩
    · rw [Finset.coe_empty, convexHull_empty]
      exact ⟨(⊥ : FaceLattice P).2, hne.ne_empty.symm⟩
    · exact ⟨(isFace_convexHull hP hsimp hσ).1, (isFace_convexHull hP hsimp hσ).2.1⟩
  have hle : ∀ σ τ : FaceOrEmpty (boundaryComplex P),
      convexHull ℝ (σ.1 : Set E) ⊆ convexHull ℝ (τ.1 : Set E) ↔ σ ≤ τ := by
    rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩
    refine ⟨fun h => ?_, fun h => convexHull_mono (Finset.coe_subset.mpr h)⟩
    rcases hσ with rfl | hσ
    · exact Finset.empty_subset τ
    rcases hτ with rfl | hτ
    · obtain ⟨v, hv⟩ := hσ.1
      have := h (subset_convexHull ℝ _ hv)
      rw [Finset.coe_empty, convexHull_empty] at this
      exact this.elim
    · exact (convexHull_subset_convexHull_iff hP hσ hτ).mp h
  refine ⟨OrderEmbedding.ofMapLEIff (fun σ => ⟨_, (hface σ).1⟩) hle, fun σ => rfl, ?_⟩
  ext F
  rw [image_univ, mem_Iio, lt_top_iff_ne_top]
  constructor
  · rintro ⟨σ, rfl⟩ h
    exact (hface σ).2 (congrArg Subtype.val h)
  · intro h
    rcases F.1.eq_empty_or_nonempty with hF | hF
    · refine ⟨⟨∅, Or.inl rfl⟩, Subtype.ext ?_⟩
      change convexHull ℝ ((∅ : Finset E) : Set E) = F.1
      rw [hF, Finset.coe_empty, convexHull_empty]
    · exact ⟨⟨faceVertices P F.1, Or.inr (faceVertices_mem_boundaryComplex hP F.2 hF fun h' =>
        h (Subtype.ext h'))⟩, Subtype.ext (convexHull_faceVertices hP F.2)⟩

/-- **Shellings of the boundary of a simplicial polytope.** Let `P` be a simplicial polytope and let
`σ 1, …, σ t`, `t ≥ 1`, be faces of the boundary complex such that every face lies in one of them.
The faces `conv (σ j)` of `P` form a shelling of the boundary of `P`, in the face lattice, if and
only if the sets `σ j` form a shelling of the simplicial complex. -/
theorem isShelling_boundaryComplex_iff (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hne : P.Nonempty) {t : ℕ} {F : Fin t → Face (boundaryComplex P)} (h0 : 0 < t)
    (hF : ∀ σ ∈ boundaryComplex P, ∃ j, σ ⊆ (F j).1) {G : Fin t → FaceLattice P}
    (hG : ∀ j, (G j).1 = convexHull ℝ ((F j).1 : Set E)) :
    IsShelling (Iio (⊤ : FaceLattice P)) (List.ofFn G) ↔
      IsNonpureShellingOrder fun j => (F j).1 := by
  obtain ⟨φ, hφ, himg⟩ := exists_faceLattice_embedding hP hsimp hne
  have : List.ofFn G = (List.ofFn fun j => (⟨(F j).1, Or.inr (F j).2⟩ :
      FaceOrEmpty (boundaryComplex P))).map φ := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun j => Subtype.ext ((hG j).trans (hφ ⟨(F j).1, _⟩).symm))
  rw [this, isShelling_map_iff φ isLowerSet_univ himg (IsLowerSet.Iio _),
    isShelling_ofFn_iff (finite_boundaryComplex hP) h0 hF]

end Polytope

end TopComb.CellShelling
