module

public import TopComb.Polytopes.BeyondFaces
public import TopComb.Polytopes.FacetInequalities

/-!
# Normalized functionals of facets

Let `x₀` be a relative interior point of a polytope `P`. For every facet `F` there is a functional
`f` with `f (x - x₀) ≤ 1` on `P` and equality exactly on `F`. On the directions of the affine hull
of `P` it is unique; these functionals are the vertices of the polar polytope with respect to `x₀`.

* `TopComb.Polytopes.IsNormalizedAt P x₀ F f`: the normalized functional of a facet.
* `TopComb.Polytopes.exists_isNormalizedAt`, `TopComb.Polytopes.IsNormalizedAt.apply_eq`: existence
  and uniqueness.
* `TopComb.Polytopes.IsNormalizedAt.add_smul_mem_affineSpan_iff`: the line `x₀ + t • c` meets the
  affine hull of `F` for `t * f c = 1`.

In the face lattice the facets are the elements `F ⋖ ⊤`. For a polytope that consists of one point
this is the empty face, and every functional is normalized for it.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 8.2.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x₀ c x y : E}

/-- The functional `f` is **normalized** for the facet `F` of `P` with respect to the point `x₀`:
`f (x - x₀) ≤ 1` holds on `P`, with equality exactly on `F`. -/
def IsNormalizedAt (P : Set E) (x₀ : E) (F : Set E) (f : StrongDual ℝ E) : Prop :=
  (∀ x ∈ P, f (x - x₀) ≤ 1) ∧ F = {x ∈ P | f (x - x₀) = 1}

/-- A line that meets the affine hull of a facet does so in the point `x₀ + t • c` with
`t * f c = 1`. -/
theorem IsNormalizedAt.add_smul_mem_affineSpan_iff {F : Set E} {f : StrongDual ℝ E}
    (hf : IsNormalizedAt P x₀ F f) (hF : IsFacet P F) (hx₀ : x₀ ∈ affineSpan ℝ P)
    (hc : c ∈ (affineSpan ℝ P).direction) (hfin : FiniteDimensional ℝ E) {t : ℝ} :
    x₀ + t • c ∈ affineSpan ℝ F ↔ t * f c = 1 := by
  have h1 : ∀ z ∈ affineSpan ℝ F, f (z - x₀) = 1 := fun z hz => by
    have := eq_of_mem_affineSpan (l := f.toLinearMap) (c := f x₀ + 1) (F := F) (fun x hx => by
      have := (hf.2 ▸ hx : x ∈ {x ∈ P | f (x - x₀) = 1}).2
      rw [map_sub] at this
      change f x = _
      linarith) hz
    change f z = _ at this
    rw [map_sub, this]
    ring
  constructor
  · intro h
    simpa using h1 _ h
  · intro h
    -- the point `z` of the affine hull of `P` with `f (z - x₀) = 1` lies in the affine hull of `F`
    obtain ⟨y, hy⟩ := hF.2.1
    have hyF := hf.2 ▸ hy
    have hx₀F : x₀ ∉ affineSpan ℝ F := fun h' => by simpa using h1 _ h'
    have hle : affineSpan ℝ F ≤ affineSpan ℝ P := affineSpan_mono ℝ hF.1.subset
    have hzP : x₀ + t • c ∈ affineSpan ℝ P := by
      rw [add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hc) hx₀
    -- the affine hull of `F` is a hyperplane in the affine hull of `P`
    have hdir : (affineSpan ℝ F).direction =
        (affineSpan ℝ P).direction ⊓ LinearMap.ker f.toLinearMap := by
      refine Submodule.eq_of_le_of_finrank_le (le_inf (AffineSubspace.direction_le hle) ?_) ?_
      · intro v hv
        have hy' := subset_affineSpan ℝ F hy
        have h2 := h1 _ (AffineSubspace.vadd_mem_of_mem_direction hv hy')
        have h3 := h1 _ hy'
        rw [vadd_eq_add, add_sub_assoc, map_add, h3] at h2
        change f v = 0
        linarith
      · have h2 := hF.2.2.2
        rw [affineDim_eq_finrank_direction_affineSpan,
          affineDim_eq_finrank_direction_affineSpan] at h2
        have h3 : (affineSpan ℝ P).direction ⊓ LinearMap.ker f.toLinearMap <
            (affineSpan ℝ P).direction := by
          refine lt_of_le_of_ne inf_le_left fun h4 => ?_
          have h5 : y - x₀ ∈ (affineSpan ℝ P).direction :=
            AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ P hyF.1) hx₀
          rw [← h4] at h5
          have h6 : f (y - x₀) = 0 := h5.2
          exact one_ne_zero (hyF.2.symm.trans h6)
        have := Submodule.finrank_lt_finrank_of_lt h3
        omega
    have hy' := subset_affineSpan ℝ F hy
    have h2 : x₀ + t • c - y ∈ (affineSpan ℝ F).direction := by
      rw [hdir]
      refine ⟨AffineSubspace.vsub_mem_direction hzP (subset_affineSpan ℝ P hyF.1), ?_⟩
      change f (x₀ + t • c - y) = 0
      have h3 : x₀ + t • c - y = t • c - (y - x₀) := by abel
      rw [h3, map_sub, hyF.2, map_smul, smul_eq_mul, h, sub_self]
    have h3 := AffineSubspace.vadd_mem_of_mem_direction h2 hy'
    rwa [vadd_eq_add, sub_add_cancel] at h3

variable [FiniteDimensional ℝ E]

/-- With respect to a relative interior point every facet has a normalized functional. -/
theorem exists_isNormalizedAt (hP : IsPolytope P) (hx₀ : x₀ ∈ intrinsicInterior ℝ P)
    {F : FaceLattice P} (hF : F ⋖ ⊤) : ∃ f, IsNormalizedAt P x₀ F.1 f := by
  rcases F.1.eq_empty_or_nonempty with hE | hne
  · refine ⟨0, by simp, ?_⟩
    simp [hE]
  · obtain ⟨l, b, hl, hFl⟩ := exists_functional_of_isFace F.2 hne
    have hx₀P := intrinsicInterior_subset hx₀
    have hlt : l x₀ < b := (hl x₀ hx₀P).lt_of_ne fun h => by
      have h1 := forall_eq_of_mem_intrinsicInterior hP (isFace_self P) hx₀ hl h
      exact hF.ne (Subtype.ext (hFl.trans (Subset.antisymm (fun x hx => hx.1)
        fun x hx => ⟨hx, h1 x hx⟩)))
    have hpos := sub_pos.2 hlt
    refine ⟨(b - l x₀)⁻¹ • l, fun x hx => ?_, ?_⟩
    · change (b - l x₀)⁻¹ * l (x - x₀) ≤ 1
      rw [inv_mul_le_iff₀ hpos, map_sub, mul_one]
      linarith [hl x hx]
    · rw [hFl]
      ext x
      refine and_congr_right fun _ => ?_
      change _ ↔ (b - l x₀)⁻¹ * l (x - x₀) = 1
      rw [inv_mul_eq_iff_eq_mul₀ hpos.ne', map_sub, mul_one]
      exact ⟨fun h => by rw [h], fun h => by linarith⟩

/-- The affine function `x ↦ f (x - x₀) - 1`. For the normalized functional `f` of a facet it is not
positive on `P` and zero exactly on the facet. -/
noncomputable def shiftedFunctional (x₀ : E) (f : StrongDual ℝ E) : E →ᴬ[ℝ] ℝ :=
  functionalSub f (f x₀ + 1)

omit [FiniteDimensional ℝ E] in
theorem shiftedFunctional_apply (f : StrongDual ℝ E) (x : E) :
    shiftedFunctional x₀ f x = f (x - x₀) - 1 := by
  rw [shiftedFunctional, functionalSub_apply, map_sub]
  ring

/-- The values of a normalized functional on the directions of the affine hull of `P` depend on the
facet only. -/
theorem IsNormalizedAt.apply_eq (hP : IsPolytope P) (hx₀ : x₀ ∈ affineSpan ℝ P)
    {F : FaceLattice P} (hF : F ⋖ ⊤) {f g : StrongDual ℝ E} (hf : IsNormalizedAt P x₀ F.1 f)
    (hg : IsNormalizedAt P x₀ F.1 g) (hc : c ∈ (affineSpan ℝ P).direction) : f c = g c := by
  have hne : P.Nonempty := (affineSpan_nonempty ℝ).1 ⟨x₀, hx₀⟩
  rcases (isCoatom_iff hP hne).1 (covBy_top_iff.1 hF) with h | ⟨h, -⟩
  · have hz : ∀ {f}, IsNormalizedAt P x₀ F.1 f → F.1 = {x ∈ P | shiftedFunctional x₀ f x = 0} := by
      intro f hf
      rw [hf.2]
      ext x
      simp [shiftedFunctional_apply, sub_eq_zero]
    obtain ⟨t, -, ht⟩ := eq_smul_of_isFacet h (h := shiftedFunctional x₀ f)
      (h' := shiftedFunctional x₀ g)
      (fun x hx => by rw [shiftedFunctional_apply]; linarith [hf.1 x hx])
      (fun x hx => by rw [shiftedFunctional_apply]; linarith [hg.1 x hx]) (hz hf) (hz hg)
    have h1 := ht x₀ hx₀
    have h2 := ht (c + x₀) (AffineSubspace.vadd_mem_of_mem_direction hc hx₀)
    simp only [shiftedFunctional_apply, sub_self, map_zero, add_sub_cancel_right] at h1 h2
    have h3 : t = 1 := by linarith
    rw [h3] at h2
    linarith
  · rw [affineDim_eq_finrank_direction_affineSpan, Submodule.finrank_eq_zero] at h
    rw [h, Submodule.mem_bot] at hc
    rw [hc, map_zero, map_zero]

/-- The normalized functional of another facet is strictly smaller than `1` at the relative interior
points of a facet. -/
theorem IsNormalizedAt.lt_one_of_mem_intrinsicInterior (hP : IsPolytope P) {F H : FaceLattice P}
    (hF : F ⋖ ⊤) (hH : H ⋖ ⊤) (hne : H ≠ F) {h : StrongDual ℝ E} (hh : IsNormalizedAt P x₀ H.1 h)
    (hy : y ∈ intrinsicInterior ℝ F.1) : h (y - x₀) < 1 := by
  have hyF := intrinsicInterior_subset hy
  refine (hh.1 y (F.2.subset hyF)).lt_of_ne fun h1 => ?_
  have h2 := forall_eq_of_mem_intrinsicInterior hP F.2 hy (l := h) (c := h x₀ + 1)
    (fun x hx => by have := hh.1 x hx; rw [map_sub] at this; linarith)
    (by rw [map_sub] at h1; linarith)
  have h3 : F ≤ H := fun x hx => by
    rw [hh.2]
    refine ⟨F.2.subset hx, ?_⟩
    rw [map_sub, h2 x hx]
    ring
  exact hne ((hF.eq_or_eq h3 hH.le).resolve_right hH.ne)

end TopComb.Polytopes
