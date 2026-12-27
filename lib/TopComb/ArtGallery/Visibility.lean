module

public import TopComb.Incidences.KSets
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Visibility in a planar art gallery

An *art gallery* is a compact set `X` in the plane. A point `x` *sees* a point `y` if the segment
between `x` and `y` is contained in `X`. The set of the points that are seen by `x` is the
*visibility region* of `x`.

No condition on the boundary of `X` is used. The condition "`X` has no holes" is the connectedness
of the complement of `X`, and this enters only in the following form: if the four sides of a convex
quadrilateral are contained in `X`, then the diagonals are contained in `X`. The proof uses a
continuous function `N` that has the value `1` exactly on the four sides, is at most `1` on the
diagonals and unbounded in the plane. On the complement of a bounded set `X` this function takes
values greater than `1`. If a point of a diagonal does not belong to `X`, then `N` takes a value
less than `1` on the complement as well, and by the intermediate value theorem also the value `1`.
So the Jordan curve theorem is not needed, not even for polygons.

## Main definitions

* `TopComb.ArtGallery.visibilityRegion X x`: the points `y` for which the segment between `x` and
  `y` is contained in `X`.

## Main results

* `TopComb.ArtGallery.mem_visibilityRegion_comm`: the relation is symmetric.
* `TopComb.ArtGallery.isClosed_visibilityRegion`: the visibility regions of a closed set are closed.
* `TopComb.ArtGallery.segment_subset_of_collinear`: on a line the relation is transitive.
* `TopComb.ArtGallery.segment_subset_of_sides_subset`: **the diagonals of a quadrilateral** with
  sides in a bounded set with connected complement.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 10.3.
* G. Kalai, J. Matoušek, *Guarding galleries where every point sees a large area*, Israel J. Math.
  101 (1997), 125–140.
-/

@[expose] public section

open Set

namespace TopComb.ArtGallery

section Basic

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {x y z : E}

/-- **The visibility region** of the point `x` in the gallery `X`: the set of the points `y` that
are seen by `x`, that is, for which the segment between `x` and `y` is contained in `X`. -/
def visibilityRegion (X : Set E) (x : E) : Set E := {y | segment ℝ x y ⊆ X}

theorem mem_visibilityRegion_iff : y ∈ visibilityRegion X x ↔ segment ℝ x y ⊆ X := Iff.rfl

/-- A point sees another point if and only if it is seen by this point. -/
theorem mem_visibilityRegion_comm : y ∈ visibilityRegion X x ↔ x ∈ visibilityRegion X y := by
  rw [mem_visibilityRegion_iff, segment_symm, mem_visibilityRegion_iff]

/-- Only points of the gallery are seen. -/
theorem visibilityRegion_subset (X : Set E) (x : E) : visibilityRegion X x ⊆ X :=
  fun y hy => hy (right_mem_segment ℝ x y)

/-- Every point of the gallery sees itself. -/
theorem self_mem_visibilityRegion (hx : x ∈ X) : x ∈ visibilityRegion X x := by
  rwa [mem_visibilityRegion_iff, segment_same, singleton_subset_iff]

/-- A point outside of the gallery sees no point. -/
theorem visibilityRegion_eq_empty (hx : x ∉ X) : visibilityRegion X x = ∅ :=
  eq_empty_of_forall_notMem fun y hy => hx (hy (left_mem_segment ℝ x y))

/-- **Visibility on a line.** If `x`, `y`, `z` lie on a line and `x` sees `y` and `y` sees `z`, then
`x` sees `z`. -/
theorem segment_subset_of_collinear (h : Collinear ℝ {x, y, z}) (h1 : segment ℝ x y ⊆ X)
    (h2 : segment ℝ y z ⊆ X) : segment ℝ x z ⊆ X := by
  obtain ⟨p, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).1 h
  obtain ⟨a, rfl⟩ := hv x (by simp)
  obtain ⟨b, rfl⟩ := hv y (by simp)
  obtain ⟨c, rfl⟩ := hv z (by simp)
  have key (s t : ℝ) : segment ℝ (s • v +ᵥ p) (t • v +ᵥ p) =
      (AffineMap.lineMap p (p + v) : ℝ →ᵃ[ℝ] E) '' uIcc s t := by
    rw [← segment_eq_uIcc, image_segment]
    simp [AffineMap.lineMap_apply]
  rw [key] at h1 h2 ⊢
  refine (image_mono (uIcc_subset_uIcc_union_uIcc (b := b))).trans ?_
  rw [image_union]
  exact union_subset h1 h2

/-- The visibility regions of a closed gallery are closed. -/
theorem isClosed_visibilityRegion [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] (hX : IsClosed X) (x : E) : IsClosed (visibilityRegion X x) := by
  have h : visibilityRegion X x =
      ⋂ t ∈ Icc (0 : ℝ) 1, (fun y => (1 - t) • x + t • y) ⁻¹' X := by
    ext y
    simp only [mem_iInter, mem_preimage, mem_visibilityRegion_iff, segment_eq_image,
      image_subset_iff]
    rfl
  rw [h]
  exact isClosed_biInter fun t _ => hX.preimage (by fun_prop)

end Basic

section Quadrilateral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}

private theorem exists_smul_eq_max {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (e : E) (x : ℝ) :
    0 ≤ max (x / a) (-x / b) ∧
      (x • e = max (x / a) (-x / b) • a • e ∨ x • e = max (x / a) (-x / b) • -(b • e)) := by
  rcases le_total 0 x with hx | hx
  · have h1 : -x / b ≤ x / a := (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le).trans
      (div_nonneg hx ha.le)
    rw [max_eq_left h1, smul_smul, div_mul_cancel₀ _ ha.ne']
    exact ⟨div_nonneg hx ha.le, .inl rfl⟩
  · have h1 : x / a ≤ -x / b := (div_nonpos_of_nonpos_of_nonneg hx ha.le).trans
      (div_nonneg (by linarith) hb.le)
    rw [max_eq_right h1, smul_neg, smul_smul (-x / b) b, div_mul_cancel₀ _ hb.ne', neg_smul,
      neg_neg]
    exact ⟨div_nonneg (by linarith) hb.le, .inr rfl⟩

/-- **The diagonals of a quadrilateral.** Let `X` be a bounded set in a plane whose complement is
connected. Let the segments between `o + a e₁`, `o - b e₁` and between `o + c e₂`, `o - d e₂`,
`a, b, c, d > 0`, be the diagonals of a convex quadrilateral. If the four sides are contained in
`X`, then the first diagonal is contained in `X`. -/
theorem segment_subset_of_sides_subset (hE : Module.finrank ℝ E = 2)
    (hX : Bornology.IsBounded X) (hc : IsPreconnected Xᶜ) {o e₁ e₂ : E}
    (he : LinearIndependent ℝ ![e₁, e₂]) {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc0 : 0 < c)
    (hd : 0 < d) (h1 : segment ℝ (o + a • e₁) (o + c • e₂) ⊆ X)
    (h2 : segment ℝ (o + a • e₁) (o + -(d • e₂)) ⊆ X)
    (h3 : segment ℝ (o + -(b • e₁)) (o + c • e₂) ⊆ X)
    (h4 : segment ℝ (o + -(b • e₁)) (o + -(d • e₂)) ⊆ X) :
    segment ℝ (o + a • e₁) (o + -(b • e₁)) ⊆ X := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  let B := basisOfLinearIndependentOfCardEqFinrank he (by rw [hE, Fintype.card_fin])
  have hB (x y : ℝ) : B.repr (x • e₁ + y • e₂) = Finsupp.single 0 x + Finsupp.single 1 y := by
    have h5 : e₁ = B 0 := by simp [B]
    have h6 : e₂ = B 1 := by simp [B]
    rw [h5, h6, map_add, map_smul, map_smul, B.repr_self, B.repr_self]
    simp
  let u (z : E) : ℝ := B.coord 0 (z - o)
  let v (z : E) : ℝ := B.coord 1 (z - o)
  have hu (x y : ℝ) : u (o + (x • e₁ + y • e₂)) = x := by simp [u, hB]
  have hv (x y : ℝ) : v (o + (x • e₁ + y • e₂)) = y := by simp [v, hB]
  have huv (z : E) : z = o + (u z • e₁ + v z • e₂) := by
    have h5 := B.sum_repr (z - o)
    rw [Fin.sum_univ_two] at h5
    simp only [B, coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h5
    exact (add_eq_of_eq_sub' h5).symm
  let N (z : E) : ℝ := max (u z / a) (-u z / b) + max (v z / c) (-v z / d)
  have hu' : Continuous u :=
    (B.coord 0).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  have hv' : Continuous v :=
    (B.coord 1).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  have hN : Continuous N := by
    simp only [N]
    fun_prop
  -- the points with the value `1` lie on the sides
  have hside (z : E) (hz : N z = 1) : z ∈ X := by
    obtain ⟨g1, g2⟩ := exists_smul_eq_max ha hb e₁ (u z)
    obtain ⟨g3, g4⟩ := exists_smul_eq_max hc0 hd e₂ (v z)
    have hmem (p q : E) (hp : u z • e₁ = max (u z / a) (-u z / b) • p)
        (hq : v z • e₂ = max (v z / c) (-v z / d) • q) : z ∈ segment ℝ (o + p) (o + q) := by
      refine ⟨_, _, g1, g3, hz, ?_⟩
      rw [smul_add, smul_add, ← hp, ← hq, add_add_add_comm, ← add_smul]
      change N z • o + _ = z
      rw [hz, one_smul]
      exact (huv z).symm
    rcases g2 with g2 | g2 <;> rcases g4 with g4 | g4
    · exact h1 (hmem _ _ g2 g4)
    · exact h2 (hmem _ _ g2 g4)
    · exact h3 (hmem _ _ g2 g4)
    · exact h4 (hmem _ _ g2 g4)
  intro z hz
  by_contra hzX
  -- the value at a point of the diagonal
  have hz1 : N z < 1 := by
    refine lt_of_le_of_ne ?_ fun h => hzX (hside z h)
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
    have h5 : s • (o + a • e₁) + t • (o + -(b • e₁)) =
        o + ((s * a - t * b) • e₁ + (0 : ℝ) • e₂) := by
      have h6 : s • o + t • o = o := by rw [← add_smul, hst, one_smul]
      rw [smul_add, smul_add, add_add_add_comm, h6, zero_smul, add_zero, sub_smul, smul_neg,
        ← sub_eq_add_neg, smul_smul, smul_smul]
    simp only [N, h5, hu, hv, zero_div, neg_zero, max_self, add_zero]
    refine max_le ((div_le_one ha).2 ?_) ((div_le_one hb).2 ?_) <;> nlinarith
  -- a point of the complement with a large value
  obtain ⟨M, hM⟩ : BddAbove (N '' X) :=
    (hX.isCompact_closure.image hN).bddAbove.mono (image_mono subset_closure)
  let w : E := o + ((a * (max M 1 + 1)) • e₁ + (0 : ℝ) • e₂)
  have hw : max M 1 < N w := by
    simp only [N, w, hu, hv, zero_div, neg_zero, max_self, add_zero]
    refine lt_max_of_lt_left ?_
    rw [mul_div_cancel_left₀ _ ha.ne']
    linarith
  have hwX : w ∈ Xᶜ := fun h => not_lt.2 (hM ⟨w, h, rfl⟩) ((le_max_left _ _).trans_lt hw)
  obtain ⟨p, hp, hp1⟩ := hc.intermediate_value hzX hwX hN.continuousOn
    ⟨hz1.le, ((le_max_right M 1).trans_lt hw).le⟩
  exact hp (hside p hp1)

end Quadrilateral

end TopComb.ArtGallery
