module

public import TopComb.PLMfd.PLEquiv
public import TopComb.Polytopes.AffineIsomorphism

/-!
# Simplexwise affine maps of geometric simplicial complexes

Let `K` and `L` be finite geometric simplicial complexes in finite-dimensional spaces, and let `φ`
be a map that is injective on the vertices of `K` and maps the simplices of `K` to simplices of `L`.
The affine extensions of `φ` to the simplices of `K` fit together to an injective piecewise linear
map of the underlying space of `K`.

* `TopComb.Polytopes.exists_simplexwise_affine`: **the simplexwise affine extension**, which is
  piecewise linear in the sense of `TauCeti.IsPLOn`, injective, and maps the simplex of `s` onto the
  simplex of `φ(s)`.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer, 1972,
  Chapter 2.
-/

@[expose] public section

open Set Geometry

namespace TopComb.Polytopes

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Affine maps that agree on a set agree on its convex hull. -/
theorem eqOn_convexHull_of_eqOn {f g : E →ᵃ[ℝ] F} {S : Set E} (h : EqOn f g S) :
    EqOn f g (convexHull ℝ S) := fun _ hx =>
  AffineMap.eqOn_affineSpan h (convexHull_subset_affineSpan S hx)

omit [FiniteDimensional ℝ F] in
/-- **The simplexwise affine extension of an injective vertex map.** If `φ` is injective on the
vertices of the finite geometric simplicial complex `K` and maps the vertex sets of the simplices
of `K` to vertex sets of simplices of `L`, then there is a piecewise linear map that is injective
on the underlying space of `K` and maps the simplex with the vertex set `s` affinely onto the
simplex with the vertex set `φ(s)`. -/
theorem exists_simplexwise_affine [DecidableEq F] {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} (hK : K.faces.Finite) {φ : E → F}
    (hinj : ∀ s ∈ K.faces, ∀ t ∈ K.faces, ∀ v ∈ s, ∀ w ∈ t, φ v = φ w → v = w)
    (hφ : ∀ s ∈ K.faces, s.image φ ∈ L.faces) :
    ∃ f : E → F, TauCeti.IsPLOn f K.space ∧ InjOn f K.space ∧
      (∀ s ∈ K.faces, ∃ A : E →ᴬ[ℝ] F, EqOn f A (convexHull ℝ s) ∧ EqOn A φ s) ∧
      ∀ s ∈ K.faces, f '' convexHull ℝ s = convexHull ℝ (φ '' s) := by
  classical
  -- the affine maps on the simplices and their left inverses
  have hA : ∀ s : K.faces, ∃ A : E →ᴬ[ℝ] F, EqOn A φ (s : Finset E) := fun s => by
    obtain ⟨g, hg⟩ := exists_affineMap_eq (K.indep s.2) fun v : (s : Finset E) => φ v
    exact ⟨⟨g, g.continuous_of_finiteDimensional⟩, fun v hv => hg ⟨v, hv⟩⟩
  choose A hA using hA
  have hAinj : ∀ s : K.faces, InjOn (A s) (convexHull ℝ ((s : Finset E) : Set E)) := fun s => by
    have hinv : ∀ w : ((s : Finset E).image φ : Finset F), ∃ v ∈ (s : Finset E), φ v = w := fun w =>
      Finset.mem_image.1 w.2
    choose ψ hψs hψ using hinv
    obtain ⟨g, hg⟩ := exists_affineMap_eq (L.indep (hφ s s.2)) ψ
    have h1 : EqOn (g.comp (A s).toAffineMap) (AffineMap.id ℝ E) ((s : Finset E) : Set E) := by
      intro v hv
      have hv' : φ v ∈ (s : Finset E).image φ := Finset.mem_image_of_mem φ hv
      have h2 : g (φ v) = v := (hg ⟨φ v, hv'⟩).trans
        (hinj s s.2 s s.2 _ (hψs _) v hv (hψ ⟨φ v, hv'⟩))
      change g (A s v) = v
      rw [hA s hv, h2]
    intro x hx y hy hxy
    have h2 := eqOn_convexHull_of_eqOn h1 hx
    have h3 := eqOn_convexHull_of_eqOn h1 hy
    change g (A s x) = x at h2
    change g (A s y) = y at h3
    rw [← h2, ← h3, hxy]
  -- the affine maps agree on common faces
  have hcomm : ∀ (s t : K.faces) (x : E),
      x ∈ convexHull ℝ ((s : Finset E) ∩ (t : Finset E) : Set E) →
        A s x = A t x := fun s t x hx => by
    have h1 : EqOn (A s).toAffineMap (A t).toAffineMap
        ((s : Finset E) ∩ (t : Finset E) : Set E) := fun v hv => (hA s hv.1).trans (hA t hv.2).symm
    exact eqOn_convexHull_of_eqOn h1 hx
  let f : E → F := fun x => if h : ∃ s : K.faces, x ∈ convexHull ℝ ((s : Finset E) : Set E) then
    A h.choose x else 0
  have hf : ∀ s : K.faces, EqOn f (A s) (convexHull ℝ ((s : Finset E) : Set E)) := fun s x hx => by
    have h : ∃ s : K.faces, x ∈ convexHull ℝ ((s : Finset E) : Set E) := ⟨s, hx⟩
    simp only [f, h, ↓reduceDIte]
    exact hcomm _ _ _ (K.inter_subset_convexHull h.choose.2 s.2 ⟨h.choose_spec, hx⟩)
  have himA : ∀ (s : K.faces) (T : Set E), T ⊆ (s : Finset E) →
      A s '' convexHull ℝ T = convexHull ℝ (φ '' T) := fun s T hT => by
    have h1 : (A s).toAffineMap '' convexHull ℝ T = convexHull ℝ ((A s).toAffineMap '' T) :=
      AffineMap.image_convexHull _ _
    have h2 : (A s).toAffineMap '' T = φ '' T := image_congr fun v hv => hA s (hT hv)
    rw [← h2, ← h1]
    rfl
  have him : ∀ s : K.faces, f '' convexHull ℝ ((s : Finset E) : Set E) =
      convexHull ℝ (φ '' (s : Finset E)) := fun s => by
    rw [(hf s).image_eq, himA s _ Subset.rfl]
  have : Finite K.faces := hK.to_subtype
  have hcov : K.space ⊆ ⋃ s : K.faces, convexHull ℝ ((s : Finset E) : Set E) := fun x hx => by
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact mem_iUnion.2 ⟨⟨s, hs⟩, hxs⟩
  refine ⟨f, (TauCeti.isPiecewiseAffineOn_of_finite
    (fun s : K.faces => (K.indep s.2).isConvexPolyhedron_convexHull) hcov
    fun s => (hf s).mono inter_subset_right).isPLOn, ?_, fun s hs => ⟨A ⟨s, hs⟩, hf ⟨s, hs⟩,
      hA ⟨s, hs⟩⟩, fun s hs => him ⟨s, hs⟩⟩
  intro x hx y hy hxy
  obtain ⟨s, hxs⟩ := mem_iUnion.1 (hcov hx)
  obtain ⟨t, hyt⟩ := mem_iUnion.1 (hcov hy)
  -- the common value lies in the simplex of the common vertices
  have himage : φ '' (s : Finset E) ∩ φ '' (t : Finset E) =
      φ '' ((s : Finset E) ∩ (t : Finset E) : Set E) := by
    ext z
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, w, hw, h⟩
      obtain rfl := hinj t t.2 s s.2 w hw v hv h
      exact ⟨w, ⟨hv, hw⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv.1, rfl⟩, v, hv.2, rfl⟩
  have h1 : f x ∈ convexHull ℝ (φ '' ((s : Finset E) ∩ (t : Finset E) : Set E)) := by
    rw [← himage]
    have h2 := L.inter_subset_convexHull (hφ s s.2) (hφ t t.2)
    simp only [Finset.coe_image] at h2
    exact h2 ⟨him s ▸ mem_image_of_mem f hxs, hxy ▸ him t ▸ mem_image_of_mem f hyt⟩
  rw [← himA s _ inter_subset_left] at h1
  obtain ⟨z, hz, hzx⟩ := h1
  have hzs := convexHull_mono inter_subset_left hz
  have hzt := convexHull_mono inter_subset_right hz
  have h2 : z = x := hAinj s hzs hxs (hzx.trans (hf s hxs))
  have h3 : z = y := hAinj t hzt hyt
    ((hcomm s t z hz).symm.trans (hzx.trans (hxy.trans (hf t hyt))))
  exact h2.symm.trans h3

end TopComb.Polytopes
