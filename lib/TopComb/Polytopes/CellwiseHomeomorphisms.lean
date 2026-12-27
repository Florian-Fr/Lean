module

public import TopComb.PolyhedralSpheres.Subdivisions
public import TopComb.Polytopes.SimplexwiseAffineMaps

/-!
# Piecewise linear homeomorphisms of isomorphic polyhedral complexes

Let `Γ` and `Γ'` be finite geometric polyhedral complexes. An isomorphism `e` of the posets of
their cells is induced by a piecewise linear homeomorphism of the underlying spaces that maps every
cell `P` of `Γ` onto the cell `e P` of `Γ'`. For the proof one chooses points in the relative
interiors of the cells. The chains of cells give the barycentric subdivisions of the two complexes
(`TopComb.GeometricPolyhedralComplex.pulledSubdivision`), and `e` maps the simplices of the first
subdivision to those of the second one.

* `TopComb.GeometricPolyhedralComplex.exists_plEquiv_of_orderIso`: **isomorphic finite polyhedral
  complexes are piecewise linearly homeomorphic, cell by cell**.

A piecewise linear homeomorphism is a `TopComb.PLEquiv`: a homeomorphism that is, like its inverse,
affine on each of finitely many convex polyhedra that cover the set.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 12.2–12.4.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 2.2.
-/

@[expose] public section

open Set Geometry TauCeti.AbstractSimplicialComplex

namespace TopComb.GeometricPolyhedralComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Γ : GeometricPolyhedralComplex E}
  {Γ' : GeometricPolyhedralComplex F}

/-- A cell contains a relative interior point of another cell if and only if it contains the cell.
-/
theorem mem_iff_subset_of_mem_intrinsicInterior [FiniteDimensional ℝ E] {P Q : Set E} {x : E}
    (hP : P ∈ Γ.cells) (hQ : Q ∈ Γ.cells) (hx : x ∈ intrinsicInterior ℝ Q) : x ∈ P ↔ Q ⊆ P := by
  have hxQ := intrinsicInterior_subset hx
  refine ⟨fun h => ?_, fun h => h hxQ⟩
  exact inter_eq_left.1 ((mem_intrinsicInterior_iff (Γ.isPolytope hQ) hxQ).1 hx _
    (Γ.isFace_inter hQ hP) ⟨hxQ, h⟩)

/-- Points in the relative interiors of the cells exist. -/
theorem exists_forall_mem_intrinsicInterior [FiniteDimensional ℝ E]
    (Γ : GeometricPolyhedralComplex E) :
    ∃ c : Set E → E, ∀ P ∈ Γ.cells, c P ∈ intrinsicInterior ℝ P := by
  have h : ∀ P ∈ Γ.cells, ∃ x, x ∈ intrinsicInterior ℝ P := fun P hP =>
    (Γ.nonempty hP).intrinsicInterior (convex_of_mem hP)
  choose! c hc using h
  exact ⟨c, hc⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- **Isomorphic finite polyhedral complexes are piecewise linearly homeomorphic, cell by cell**: an
isomorphism `e` of the posets of cells is induced by a piecewise linear homeomorphism of the
underlying spaces that maps every cell `P` onto the cell `e P`. -/
theorem exists_plEquiv_of_orderIso (hfin : Γ.cells.Finite) (e : Γ.cells ≃o Γ'.cells) :
    ∃ h : PLEquiv (⋃₀ Γ.cells) (⋃₀ Γ'.cells), ∀ P : Γ.cells,
      (fun x => (h.toHomeomorph x : F)) '' {x | x.1 ∈ P.1} = (e P).1 := by
  classical
  obtain ⟨c, hc⟩ := Γ.exists_forall_mem_intrinsicInterior
  obtain ⟨c', hc'⟩ := Γ'.exists_forall_mem_intrinsicInterior
  set K := pulledSubdivision Γ c (isPointChoice_of_mem_intrinsicInterior hc) with hKdef
  set L := pulledSubdivision Γ' c' (isPointChoice_of_mem_intrinsicInterior hc') with hLdef
  have hK : ∀ s, s ∈ K.faces ↔ ∃ σ ∈ orderComplex Γ.cells, σ.image (fun P : Γ.cells => c P) = s :=
    fun s => mem_pulledSubdivision_iff_orderComplex hc
  have hL : ∀ s, s ∈ L.faces ↔
      ∃ σ ∈ orderComplex Γ'.cells, σ.image (fun P : Γ'.cells => c' P) = s :=
    fun s => mem_pulledSubdivision_iff_orderComplex hc'
  -- the map of the vertices
  have hcinj : Function.Injective fun P : Γ.cells => c P := fun P Q h =>
    Subtype.ext (injOn_of_mem_intrinsicInterior hc P.2 Q.2 h)
  have hcinj' : Function.Injective fun P : Γ'.cells => c' P := fun P Q h =>
    Subtype.ext (injOn_of_mem_intrinsicInterior hc' P.2 Q.2 h)
  obtain ⟨φ, hφ⟩ : ∃ φ : E → F, ∀ P : Γ.cells, φ (c P) = c' (e P) :=
    ⟨Function.extend (fun P : Γ.cells => c P) (fun P => c' (e P)) 0,
      fun P => hcinj.extend_apply _ _ P⟩
  have hφim : ∀ σ : Finset Γ.cells, (σ.image fun P : Γ.cells => c P).image φ =
      (σ.image e).image fun P : Γ'.cells => c' P := fun σ => by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun P _ => hφ P
  have hσ : ∀ σ : Finset Γ.cells, σ ∈ orderComplex Γ.cells → σ.image e ∈ orderComplex Γ'.cells := by
    intro σ hσ
    obtain ⟨h1, h2⟩ := mem_orderComplex_iff.1 hσ
    refine mem_orderComplex_iff.2 ⟨h1.image _, ?_⟩
    rw [Finset.coe_image]
    rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ -
    exact (h2.total hP hQ).imp (fun h => e.monotone h) fun h => e.monotone h
  have hσ' : ∀ σ : Finset Γ'.cells, σ ∈ orderComplex Γ'.cells →
      σ.image e.symm ∈ orderComplex Γ.cells := by
    intro σ hσ
    obtain ⟨h1, h2⟩ := mem_orderComplex_iff.1 hσ
    refine mem_orderComplex_iff.2 ⟨h1.image _, ?_⟩
    rw [Finset.coe_image]
    rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ -
    exact (h2.total hP hQ).imp (fun h => e.symm.monotone h) fun h => e.symm.monotone h
  have hKfin : K.faces.Finite := finite_pulledSubdivision _ hfin
  obtain ⟨f, hfPL, hfinj, -, hfim⟩ := Polytopes.exists_simplexwise_affine (L := L) hKfin (φ := φ)
    (by
      intro s hs t ht v hv w hw hvw
      obtain ⟨σ, -, rfl⟩ := (hK s).1 hs
      obtain ⟨τ, -, rfl⟩ := (hK t).1 ht
      obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨Q, -, rfl⟩ := Finset.mem_image.1 hw
      rw [hφ, hφ] at hvw
      rw [e.injective (hcinj' hvw)])
    (by
      intro s hs
      obtain ⟨σ, h, rfl⟩ := (hK s).1 hs
      rw [hφim]
      exact (hL _).2 ⟨_, hσ σ h, rfl⟩)
  have hspace : K.space = ⋃₀ Γ.cells := space_pulledSubdivision _
  -- the image of a cell
  have hcell : ∀ P : Γ.cells, f '' P.1 = (e P).1 := fun P => by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [eq_biUnion_pulledSubdivision (isPointChoice_of_mem_intrinsicInterior hc) P.2] at hx
      obtain ⟨s, ⟨hs, hsP⟩, hxs⟩ := mem_iUnion₂.1 hx
      have h1 : f x ∈ convexHull ℝ (φ '' s) := hfim s hs ▸ mem_image_of_mem f hxs
      refine convexHull_min ?_ (convex_of_mem (e P).2) h1
      obtain ⟨σ, -, rfl⟩ := (hK s).1 hs
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
      have h2 : Q ≤ P := (mem_iff_subset_of_mem_intrinsicInterior P.2 Q.2 (hc Q Q.2)).1
        (hsP (subset_convexHull ℝ _ hv))
      rw [hφ]
      exact e.monotone h2 (intrinsicInterior_subset (hc' _ (e Q).2))
    · intro y hy
      rw [eq_biUnion_pulledSubdivision (isPointChoice_of_mem_intrinsicInterior hc') (e P).2] at hy
      obtain ⟨t, ⟨ht, htP⟩, hyt⟩ := mem_iUnion₂.1 hy
      obtain ⟨τ, hτ, rfl⟩ := (hL t).1 ht
      have hs := (hK _).2 ⟨_, hσ' τ hτ, rfl⟩
      have h1 : (((τ.image e.symm).image fun P : Γ.cells => c P).image φ) =
          τ.image fun P : Γ'.cells => c' P := by
        rw [hφim, Finset.image_image (f := e.symm), show ⇑e ∘ ⇑e.symm = id from
          funext e.apply_symm_apply, Finset.image_id]
      have h2 := hfim _ hs
      rw [← Finset.coe_image, h1] at h2
      rw [← h2] at hyt
      refine image_mono (convexHull_min ?_ (convex_of_mem P.2)) hyt
      intro v hv
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hQ
      have h3 : R ≤ e P := (mem_iff_subset_of_mem_intrinsicInterior (e P).2 R.2 (hc' R R.2)).1
        (htP (subset_convexHull ℝ _ (Finset.mem_coe.2
          (Finset.mem_image_of_mem (fun P : Γ'.cells => c' P) hR))))
      have h4 : e.symm R ≤ P := e.symm_apply_le.2 h3
      exact h4 (intrinsicInterior_subset (hc _ (e.symm R).2))
  have himage : f '' ⋃₀ Γ.cells = ⋃₀ Γ'.cells := by
    ext y
    constructor
    · rintro ⟨x, ⟨P, hP, hx⟩, rfl⟩
      exact ⟨_, (e ⟨P, hP⟩).2, hcell ⟨P, hP⟩ ▸ mem_image_of_mem f hx⟩
    · rintro ⟨Q, hQ, hy⟩
      have h1 := hcell (e.symm ⟨Q, hQ⟩)
      rw [e.apply_symm_apply] at h1
      exact image_mono (subset_sUnion_of_mem (e.symm ⟨Q, hQ⟩).2) (h1.ge hy)
  rw [hspace] at hfPL hfinj
  refine ⟨PLEquiv.ofInjOn' ⟨K, hKfin, hspace⟩ hfPL hfinj himage, fun P => ?_⟩
  rw [← hcell P]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (PLEquiv.ofInjOn'_apply _ _ _ _ x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, subset_sUnion_of_mem P.2 hx⟩, hx, PLEquiv.ofInjOn'_apply _ _ _ _ _⟩

end TopComb.GeometricPolyhedralComplex
