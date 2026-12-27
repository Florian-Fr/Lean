module

public import TopComb.Dimension.SpernerInvariance
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Homeomorphisms of convex sets and the relative interior

* `TopComb.mem_intrinsicInterior_of_homeomorph`: **a homeomorphism between two convex sets in
  finite-dimensional spaces maps relative interior points to relative interior points.** This
  follows from the invariance of domain (`TopComb.SpernerInvariance.isOpen_image`) and the
  invariance of dimension.
* `TopComb.finrank_vectorSpan_eq_of_homeomorph`: homeomorphic convex sets have the same dimension.

## References

* L. E. J. Brouwer, *Beweis der Invarianz des n-dimensionalen Gebiets*, Math. Ann. 71 (1911),
  305–313.
-/

@[expose] public section

open Set Module

namespace TopComb

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {X : Set E} {Y : Set F}

/-- The coordinate form of a homeomorphism `h : X ≃ₜ Y` near a relative interior point `x` of `X`:
a continuous injective map `g` of an open set of the direction space of `X` to the direction space
of `Y`. -/
private theorem exists_coordinates (h : X ≃ₜ Y) {x : X} (hx : x.1 ∈ intrinsicInterior ℝ X)
    {q : F} (hq : q ∈ Y) :
    ∃ (U : Set (vectorSpan ℝ X)) (g : vectorSpan ℝ X → vectorSpan ℝ Y), IsOpen U ∧
      ContinuousOn g U ∧ InjOn g U ∧
      (∃ v ∈ U, (g v : F) + q = h x) ∧ ∀ v ∈ U, (g v : F) + q ∈ Y := by
  classical
  obtain ⟨z, hz, hzx⟩ := hx
  obtain ⟨O, hO, hOz⟩ := isOpen_induced_iff.1 (isOpen_interior
    (s := ((↑) ⁻¹' X : Set (affineSpan ℝ X))))
  have hmem : ∀ v : vectorSpan ℝ X, (v : E) + x ∈ O → (v : E) + x ∈ X := fun v hv => by
    have h1 : (v : E) + x ∈ affineSpan ℝ X := by
      rw [← vadd_eq_add]
      exact AffineSubspace.vadd_mem_of_mem_direction ((direction_affineSpan ℝ X).ge v.2)
        (subset_affineSpan ℝ X x.2)
    have h2 : (⟨(v : E) + x, h1⟩ : affineSpan ℝ X) ∈
        interior ((↑) ⁻¹' X : Set (affineSpan ℝ X)) := by
      rw [← hOz]
      exact hv
    exact interior_subset (s := ((↑) ⁻¹' X : Set (affineSpan ℝ X))) h2
  have hdir : ∀ y : Y, (y : F) - q ∈ vectorSpan ℝ Y := fun y => vsub_mem_vectorSpan ℝ y.2 hq
  let g : vectorSpan ℝ X → vectorSpan ℝ Y := fun v =>
    if hv : (v : E) + x ∈ X then ⟨(h ⟨_, hv⟩ : F) - q, hdir _⟩ else 0
  have hg : ∀ (v : vectorSpan ℝ X) (hv : (v : E) + x ∈ X), (g v : F) + q = h ⟨_, hv⟩ :=
    fun v hv => by simp only [g, hv, ↓reduceDIte, sub_add_cancel]
  have hcont : Continuous fun v : vectorSpan ℝ X => (v : E) + x := by fun_prop
  refine ⟨{v | (v : E) + x ∈ O}, g, hO.preimage hcont, ?_, ?_, ⟨0, ?_, ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk (f := fun v : {v : vectorSpan ℝ X | (v : E) + x ∈ O} =>
      (h ⟨_, hmem v.1 v.2⟩ : F) - q) ?_ (fun _ => hdir _) |>.congr fun v => ?_
    · exact (continuous_subtype_val.comp (h.continuous.comp ((hcont.comp
        continuous_subtype_val).subtype_mk _))).sub continuous_const
    · exact Subtype.ext (eq_sub_of_add_eq (hg v.1 (hmem v.1 v.2))).symm
  · intro v hv w hw hvw
    have h1 := (hg v (hmem v hv)).symm.trans ((congrArg (fun u : vectorSpan ℝ Y => (u : F) + q)
      hvw).trans (hg w (hmem w hw)))
    exact Subtype.ext (add_right_cancel (congrArg Subtype.val (h.injective (Subtype.ext h1))))
  · have h1 : z ∈ ((↑) ⁻¹' O : Set (affineSpan ℝ X)) := hOz ▸ hz
    simpa [← hzx] using h1
  · have h0 : ((0 : vectorSpan ℝ X) : E) + x ∈ X := by simp
    rw [hg 0 h0]
    congr 2
    exact Subtype.ext (by simp)
  · intro v hv
    rw [hg v (hmem v hv)]
    exact (h _).2

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private theorem finrank_vectorSpan_le (hX : Convex ℝ X) (h : X ≃ₜ Y) (hne : X.Nonempty) :
    finrank ℝ (vectorSpan ℝ X) ≤ finrank ℝ (vectorSpan ℝ Y) := by
  obtain ⟨x, hx⟩ := hne.intrinsicInterior hX
  obtain ⟨U, g, hU, hg, hinj, ⟨v, hv, -⟩, -⟩ :=
    exists_coordinates h (x := ⟨x, intrinsicInterior_subset hx⟩) hx
      (h ⟨x, intrinsicInterior_subset hx⟩).2
  exact SpernerInvariance.finrank_le_of_injOn hU ⟨v, hv⟩ hg hinj

/-- **Homeomorphic convex sets have the same dimension.** -/
theorem finrank_vectorSpan_eq_of_homeomorph (hX : Convex ℝ X) (hY : Convex ℝ Y) (h : X ≃ₜ Y) :
    finrank ℝ (vectorSpan ℝ X) = finrank ℝ (vectorSpan ℝ Y) := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · have hY' : Y = ∅ := eq_empty_of_forall_notMem fun y hy => (h.symm ⟨y, hy⟩).2
    subst hY'
    rw [vectorSpan_empty, vectorSpan_empty, finrank_bot, finrank_bot]
  · obtain ⟨x, hx⟩ := hne
    exact (finrank_vectorSpan_le hX h ⟨x, hx⟩).antisymm
      (finrank_vectorSpan_le hY h.symm ⟨_, (h ⟨x, hx⟩).2⟩)

/-- **A homeomorphism between convex sets maps relative interior points to relative interior
points.** -/
theorem mem_intrinsicInterior_of_homeomorph (hX : Convex ℝ X) (hY : Convex ℝ Y) (h : X ≃ₜ Y)
    {x : X} (hx : x.1 ∈ intrinsicInterior ℝ X) : (h x).1 ∈ intrinsicInterior ℝ Y := by
  have hq := (h x).2
  obtain ⟨U, g, hU, hg, hinj, ⟨v, hv, hvx⟩, hUY⟩ := exists_coordinates h hx hq
  have hopen := SpernerInvariance.isOpen_image
    (finrank_vectorSpan_eq_of_homeomorph hX hY h) hU hg hinj
  have hdir : ∀ y : affineSpan ℝ Y, (y : F) - h x ∈ vectorSpan ℝ Y := fun y => by
    rw [← direction_affineSpan, ← vsub_eq_sub]
    exact AffineSubspace.vsub_mem_direction y.2 (subset_affineSpan ℝ Y hq)
  have hθ : Continuous fun y : affineSpan ℝ Y => (⟨(y : F) - h x, hdir y⟩ : vectorSpan ℝ Y) :=
    (continuous_subtype_val.sub continuous_const).subtype_mk _
  refine ⟨⟨h x, subset_affineSpan ℝ Y hq⟩, mem_interior.2 ⟨_, ?_, hopen.preimage hθ, v, hv, ?_⟩,
    rfl⟩
  · rintro y ⟨w, hw, hwy⟩
    have h1 := hUY w hw
    rw [hwy] at h1
    simpa using h1
  · exact Subtype.ext (eq_sub_of_add_eq hvx)

end TopComb
