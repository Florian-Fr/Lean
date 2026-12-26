module

public import TopComb.Polytope.BoundaryComplex
public import TopComb.Polytope.Image
public import TopComb.FaceNumbers.CohenMacaulay

/-!
# The boundary complex under injective affine maps

Let `g` be an injective affine map between finite-dimensional normed spaces and `P` a polytope.

* `TopComb.SimplicialPolytopes.extremePoints_image`: the vertices of `g '' P` are the images of the
  vertices of `P`.
* `TopComb.SimplicialPolytopes.boundaryComplex_image`: the boundary complex of `g '' P` is the image
  of the boundary complex of `P`.
* `TopComb.SimplicialPolytopes.isSimplicial_image_iff`: `g '' P` is simplicial if and only if `P`
  is.
* `TopComb.SimplicialPolytopes.exists_image_eq`: each nonempty set whose affine span has dimension
  `d` is the image of a subset of `ℝ^d` under an injective affine map. So a polytope of dimension
  `d` can be replaced by a polytope in `ℝ^d`.
-/

@[expose] public section

open Set PreAbstractSimplicialComplex TopComb.Polytope

namespace TopComb.SimplicialPolytopes

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : Set E}

/-- The vertices of a polytope are its faces with one point. -/
theorem mem_extremePoints_iff_isFace (hP : Convex.IsPolytope P) {x : E} :
    x ∈ P.extremePoints ℝ ↔ Convex.IsFace P {x} := by
  rw [hP.isFace_iff_isExtreme (convex_singleton x), isExtreme_singleton]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem affineIndependent_image_iff (g : E →ᵃ[ℝ] F) (hg : Function.Injective g) {s : Set E} :
    AffineIndependent ℝ ((↑) : g '' s → F) ↔ AffineIndependent ℝ ((↑) : s → E) := by
  rw [← g.affineIndependent_iff hg,
    ← affineIndependent_equiv (Equiv.Set.image g s hg)]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem finrank_vectorSpan_image (g : E →ᵃ[ℝ] F) (hg : Function.Injective g) (P : Set E) :
    Module.finrank ℝ (vectorSpan ℝ (g '' P)) = Module.finrank ℝ (vectorSpan ℝ P) := by
  rw [← AffineMap.map_vectorSpan]
  exact (Submodule.equivMapOfInjective _ ((g.linear_injective_iff).2 hg) _).finrank_eq.symm

section Image

variable (hP : Convex.IsPolytope P) (g : E →ᵃ[ℝ] F) (hg : Function.Injective g)
include hP hg

theorem mem_extremePoints_image_iff {x : E} :
    g x ∈ (g '' P).extremePoints ℝ ↔ x ∈ P.extremePoints ℝ := by
  rw [mem_extremePoints_iff_isFace hP,
    mem_extremePoints_iff_isFace (isPolytope_image_affineMap hP g)]
  constructor
  · intro h
    have h1 := isFace_inter_preimage hP g h
    have h2 : g x ∈ g '' P := h.subset (mem_singleton _)
    have h3 : P ∩ g ⁻¹' {g x} = {x} := by
      ext y
      constructor
      · exact fun hy => hg hy.2
      · rintro rfl
        exact ⟨hg.mem_set_image.mp h2, rfl⟩
    rwa [h3] at h1
  · intro h
    have h1 := isFace_image_of_injective hP h g hg
    rwa [image_singleton] at h1

/-- The vertices of the image of a polytope. -/
theorem extremePoints_image : (g '' P).extremePoints ℝ = g '' P.extremePoints ℝ := by
  ext y
  constructor
  · intro h
    obtain ⟨x, -, rfl⟩ := extremePoints_subset h
    exact ⟨x, (mem_extremePoints_image_iff hP g hg).mp h, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (mem_extremePoints_image_iff hP g hg).mpr hx

/-- The boundary complex of the image of a polytope. -/
theorem boundaryComplex_image [DecidableEq F] :
    boundaryComplex (g '' P) = (boundaryComplex P).map g := by
  classical
  ext τ
  refine Iff.trans ?_ mem_map_iff.symm
  constructor
  · rintro ⟨hne, hV, G, hG, hGP, hτ⟩
    have h1 : (τ : Set F) ⊆ g '' P := hV.trans extremePoints_subset
    obtain ⟨σ, hσ, rfl⟩ := Finset.subset_set_image_iff.mp h1
    refine ⟨σ, ⟨Finset.image_nonempty.mp hne, fun x hx => ?_, _, isFace_inter_preimage hP g hG,
      fun h => hGP ?_, fun x hx => ⟨hσ hx, hτ (Finset.mem_image_of_mem g hx)⟩⟩, rfl⟩
    · exact (mem_extremePoints_image_iff hP g hg).mp (hV (Finset.mem_image_of_mem g hx))
    · refine hG.subset.antisymm ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (h.symm ▸ hx : x ∈ P ∩ g ⁻¹' G).2
  · rintro ⟨σ, ⟨hne, hV, G, hG, hGP, hσ⟩, rfl⟩
    refine ⟨hne.image g, ?_, g '' G, isFace_image_of_injective hP hG g hg, fun h => hGP
      (hg.image_injective h), ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (mem_extremePoints_image_iff hP g hg).mpr (hV hx)
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact mem_image_of_mem g (hσ hx)

/-- The image of a polytope under an injective affine map is simplicial if and only if the polytope
is simplicial. -/
theorem isSimplicial_image_iff : IsSimplicial (g '' P) ↔ IsSimplicial P := by
  constructor
  · intro h G hG hGP
    have h1 := h _ (isFace_image_of_injective hP hG g hg) fun h => hGP (hg.image_injective h)
    rw [extremePoints_image hP g hg, ← image_inter hg] at h1
    exact (affineIndependent_image_iff g hg).mp h1
  · intro h G hG hGP
    have h1 := h _ (isFace_inter_preimage hP g hG) fun h => hGP (hG.subset.antisymm (by
      rintro _ ⟨x, hx, rfl⟩
      exact (h.symm ▸ hx : x ∈ P ∩ g ⁻¹' G).2))
    have h2 := (affineIndependent_image_iff g hg).mpr h1
    refine h2.mono ?_
    rintro y ⟨hy, hyG⟩
    rw [extremePoints_image hP g hg] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact mem_image_of_mem g ⟨hx, extremePoints_subset hx, hyG⟩

/-- The `h`-numbers of the boundary complex do not change under an injective affine map. -/
theorem hNumber_boundaryComplex_image (n i : ℕ) :
    (boundaryComplex (g '' P)).hNumber n i = (boundaryComplex P).hNumber n i := by
  classical
  rw [boundaryComplex_image hP g hg]
  exact FaceNumbers.hNumber_map (boundaryComplex P) ⟨g, hg⟩ n i

end Image

/-- Each nonempty set whose affine span has dimension `d` is the image of a subset of `ℝ^d` under an
injective affine map, which is a polytope if the set is a polytope. -/
theorem exists_image_eq (hne : P.Nonempty) {d : ℕ}
    (hd : Module.finrank ℝ (vectorSpan ℝ P) = d) :
    ∃ (g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] E) (P' : Set (EuclideanSpace ℝ (Fin d))),
      Function.Injective g ∧ g '' P' = P ∧ (Convex.IsPolytope P → Convex.IsPolytope P') := by
  classical
  obtain ⟨p₀, hp₀⟩ := hne
  have e : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] vectorSpan ℝ P :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin, hd])
  let g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] E :=
    ((vectorSpan ℝ P).subtype ∘ₗ e.toLinearMap).toAffineMap + AffineMap.const ℝ _ p₀
  have hg : ∀ x, g x = (e x : E) + p₀ := fun x => rfl
  have hinj : Function.Injective g := fun x y h => by
    rw [hg, hg] at h
    exact e.injective (Subtype.ext (add_right_cancel h))
  have hsurj : ∀ S ⊆ P, g '' (g ⁻¹' S) = S := fun S hS => by
    refine image_preimage_eq_of_subset fun y hy => ?_
    refine ⟨e.symm ⟨y - p₀, vsub_mem_vectorSpan ℝ (hS hy) hp₀⟩, ?_⟩
    rw [hg, LinearEquiv.apply_symm_apply]
    exact sub_add_cancel y p₀
  refine ⟨g, g ⁻¹' P, hinj, hsurj P Subset.rfl, ?_⟩
  rintro ⟨S, hS⟩
  have h1 : (S : Set E) ⊆ P := hS ▸ subset_convexHull ℝ _
  refine ⟨S.preimage g hinj.injOn, ?_⟩
  refine hinj.image_injective ?_
  rw [hsurj P Subset.rfl, Finset.coe_preimage, AffineMap.image_convexHull, hsurj _ h1, hS]

end TopComb.SimplicialPolytopes
