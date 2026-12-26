module

public import TopComb.LengthSpaces.TriangleGluing
import TopComb.LengthSpaces.Midpoints
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Unions of CAT(κ) spaces along a convex subset

Let a metric space `X` be the union of two closed subsets `A`, `B` that are CAT(κ) spaces for the
distance of `X`, and let every point between two points of `A ∩ B` at distance less than `π / √κ`
lie in `A ∩ B`. Then `X` is a CAT(κ) space, provided that points of `A` and `B` at distance less
than `π / √κ` are joined by a shortest path (`isCATSpace_of_isClosed_union`). This contains the
gluing theorem of Yu. G. Reshetnyak; see D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry* (2001), Theorem 9.1.21, and M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive
Curvature* (1999), Chapter II.11. The gluing of two spaces is in `TopComb.LengthSpaces.Reshetnyak`.

The shortest path exists if `A ∩ B` is complete and the distance of `x ∈ A` and `z ∈ B` is the
infimum of `d(x, c) + d(c, z)` for `c ∈ A ∩ B` (`exists_dist_add_dist_eq`); no local compactness is
needed. For the proof one takes points `c` such that `d(x, c) + d(c, z)` is close to `d(x, z)` and
`d(x, c)` is close to a limit. If two of them were far apart, the comparison with a symmetric
quadrilateral in the model plane would give a path from `x` to `z` through their midpoint that is
too short.

## Main results

* `IsConvexBelow κ C`: `C` contains the points between two of its points at distance less than
  `π / √κ`.
* `exists_dist_add_dist_eq`
* `isCATSpace_of_isClosed_union`, `isCATSpace_of_isComplete_inter`
-/

@[expose] public section

open Real Set Filter TauCeti
open scoped Topology

namespace TopComb.LengthSpaces

variable {X : Type*} [MetricSpace X] {κ : ℝ} {A B C : Set X}

/-- A set `C` is **convex below `π / √κ`** if it contains every point between two of its points at
distance less than `π / √κ`. For `κ ≤ 0` there is no condition on the distance. -/
def IsConvexBelow (κ : ℝ) (C : Set X) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, √κ * dist x y < π → ∀ m, dist x m + dist m y = dist x y → m ∈ C

theorem isConvexBelow_of_subsingleton (κ : ℝ) (hC : C.Subsingleton) : IsConvexBelow κ C := by
  intro x hx y hy _ m hm
  rw [hC hy hx, dist_self] at hm
  rwa [← dist_eq_zero.1 (le_antisymm (by linarith [dist_nonneg (x := m) (y := x)]) dist_nonneg :
    dist x m = 0)]

/-- In a geodesic space geodesically convex sets are convex below `π / √κ`. -/
theorem IsGeodConvex.isConvexBelow [IsGeodesicSpace X] (hC : IsGeodConvex C) (κ : ℝ) :
    IsConvexBelow κ C := fun x hx y hy _ m hm => by
  obtain ⟨γ, hγ, t, ht, rfl⟩ := exists_isGeodesicSegment_apply_eq hm
  exact hC.apply_mem hγ hx hy ht

/-- The image of a CAT(κ) space under an isometric embedding satisfies the triangle comparison,
provided that it is convex below `π / √κ`. -/
theorem isCATOn_range_of_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y}
    [IsCATSpace κ X] (hf : Isometry f) (hC : IsConvexBelow κ (range f)) :
    IsCATOn κ (range f) := by
  refine ⟨?_, ?_⟩
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ h
    rw [hf.dist_eq] at h
    obtain ⟨γ, hγ⟩ := (IsCATSpace.isCATOn (κ := κ) univ).exists_isGeodesicSegment (mem_univ x)
      (mem_univ y) h
    exact ⟨f ∘ γ, hγ.comp_isometry hf⟩
  · rintro _ _ _ m ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨z, rfl⟩ hm h
    obtain ⟨m, rfl⟩ := hC _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ (isModelTriangle_dist h).lt₂ m hm
    simp only [hf.dist_eq] at hm h ⊢
    exact (IsCATSpace.isCATOn univ).dist_le (mem_univ x) (mem_univ y) (mem_univ z) hm h

/-- The triangle comparison in a subspace, for the distances of the ambient space. -/
private theorem dist_le_of_mem [IsCATSpace κ A] {x y z m : X} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hmA : m ∈ A)
    (hm : dist x m + dist m y = dist x y) (h : √κ * (dist x y + dist y z + dist z x) < 2 * π) :
    dist z m ≤ cevianDist κ (dist z x) (dist z y) (dist x m) (dist m y) :=
  (IsCATSpace.isCATOn (κ := κ) (univ : Set A)).dist_le (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (z := ⟨z, hz⟩)
  (m := ⟨m, hmA⟩)
    (mem_univ _) (mem_univ _) (mem_univ _) hm h

private theorem exists_segment_of_mem [IsCATSpace κ A] {x y : X} (hx : x ∈ A) (hy : y ∈ A)
    (h : √κ * dist x y < π) :
    ∃ γ : ℝ → X, IsGeodesicSegment γ x y := by
  obtain ⟨γ, hγ⟩ := (IsCATSpace.isCATOn (κ := κ) (univ : Set A)).exists_isGeodesicSegment
    (mem_univ ⟨x, hx⟩)
    (mem_univ ⟨y, hy⟩) h
  exact ⟨_, hγ.comp_isometry isometry_subtype_coe⟩

/-! ### Angles in a union -/

/-- The assumptions of the gluing theorem in a form that is symmetric in `A` and `B`. -/
private structure Glued (κ : ℝ) (A B : Set X) : Prop where
  closed₁ : IsClosed A
  closed₂ : IsClosed B
  union : ∀ x, x ∈ A ∨ x ∈ B
  conv : IsConvexBelow κ (A ∩ B)
  cat₁ : IsCATSpace κ A
  cat₂ : IsCATSpace κ B
  seg : ∀ x y : X, √κ * dist x y < π → ∃ γ : ℝ → X, IsGeodesicSegment γ x y

namespace Glued

private theorem symm (h : Glued κ A B) : Glued κ B A :=
  ⟨h.closed₂, h.closed₁, fun x => (h.union x).symm, by rw [inter_comm]; exact h.conv, h.cat₂,
  h.cat₁, h.seg⟩

/-- A shortest path from `A` to `B` meets the intersection. -/
private theorem cross (h : Glued κ A B) {σ : ℝ → X} {d : ℝ} (hd : 0 ≤ d)
    (hσ : IsShortestOn σ (Icc 0 d))
    (h0 : σ 0 ∈ A) (h1 : σ d ∈ B) : ∃ s ∈ Icc 0 d, σ s ∈ A ∩ B := by
  have hc : IsPreconnected (σ '' Icc 0 d) :=
    isPreconnected_Icc.image σ hσ.isLocalGeodesicOn.continuousOn
  obtain ⟨_, ⟨s, hs, rfl⟩, hs'⟩ := isPreconnected_closed_iff.1 hc A B h.closed₁ h.closed₂
    (fun x _ => h.union x) ⟨_, mem_image_of_mem σ ⟨le_rfl, hd⟩, h0⟩
    ⟨_, mem_image_of_mem σ ⟨hd, le_rfl⟩, h1⟩
  exact ⟨s, hs, hs'⟩

private theorem dist_of_mem {σ : ℝ → X} {x z : X} (hσ : IsShortestOn σ (Icc 0 (dist x z)))
    (h0 : σ 0 = x)
    (h1 : σ (dist x z) = z) {s : ℝ} (hs : s ∈ Icc 0 (dist x z)) :
    dist x (σ s) = s ∧ dist x (σ s) + dist (σ s) z = dist x z := by
  have h2 := hσ.dist_zero hs
  have h3 := hσ s hs _ ⟨dist_nonneg, le_rfl⟩
  rw [h0] at h2
  rw [h1, abs_sub_comm, abs_of_nonneg (by linarith [hs.2])] at h3
  exact ⟨h2, by linarith⟩

private theorem exists_between (h : Glued κ A B) {x z : X} (hx : x ∈ A) (hz : z ∈ B)
    (hd : √κ * dist x z < π) :
    ∃ c ∈ A ∩ B, dist x c + dist c z = dist x z := by
  obtain ⟨γ, hγ⟩ := h.seg x z hd
  obtain ⟨σ, s1, s0, sz, -⟩ := exists_isShortestOn hγ
  obtain ⟨s, hs, hs'⟩ := h.cross dist_nonneg s1 (by rwa [s0]) (by rwa [sz])
  exact ⟨σ s, hs', (dist_of_mem s1 s0 sz hs).2⟩

/-- The set `A` is convex below `π / √κ`. -/
private theorem conv₁ (h : Glued κ A B) : IsConvexBelow κ A := by
  intro x hx y hy hd m hm
  by_contra hmA
  have hmB := (h.union m).resolve_left hmA
  have hle {t : ℝ} (ht : t ≤ dist x y) : √κ * t < π :=
    (mul_le_mul_of_nonneg_left ht (sqrt_nonneg κ)).trans_lt hd
  obtain ⟨c, hc, hc'⟩ := h.exists_between hx hmB (hle (by linarith [dist_nonneg (x := m) (y := y)]))
  obtain ⟨c', hcc, hcc'⟩ := h.exists_between hy hmB (hle (by
    rw [dist_comm]; linarith [dist_nonneg (x := x) (y := m)]))
  have h1 := dist_triangle4 x c c' y
  have h2 := dist_triangle c m c'
  rw [dist_comm c' y] at h1
  rw [dist_comm m c'] at h2
  rw [dist_comm y m] at hcc'
  refine hmA (h.conv c hc c' hcc (hle ?_) m ?_).1
  · linarith [dist_nonneg (x := x) (y := c), dist_nonneg (x := y) (y := c')]
  · rw [dist_comm m c']; linarith

private theorem angleLE (h : Glued κ A B) {p x y : X} (hp : p ∈ A) (hx : x ∈ A) (hy : y ∈ A) :
    AngleLE κ p x y := by
  have := h.cat₁
  have hc : IsCATOn κ (range ((↑) : A → X)) :=
    isCATOn_range_of_isometry isometry_subtype_coe (by rw [Subtype.range_coe]; exact h.conv₁)
  rw [Subtype.range_coe] at hc
  exact hc.angleLE h.conv₁ hp hx hy

/-- The angle at a point of the intersection. -/
private theorem angleLE_apex (h : Glued κ A B) {c y z : X} (hc : c ∈ A ∩ B) (hy : y ∈ A)
    (hz : z ∈ B) :
    AngleLE κ c y z := by
  intro γ η hγ hη h0 h0' h1 h1' hcy hcz hper
  obtain ⟨c', hc', hyz⟩ := h.exists_between hy hz (isModelTriangle_dist_left hper).lt₃
  refine AngleLE.add_apex h.seg hyz (h.angleLE hc.1 hy hc'.1) (h.symm.angleLE hc.2 hz hc'.2)
    (fun hy' hz' hcc => pi_le_triangleAngle_add h.seg hyz hy' hz' hcc ?_ (h.angleLE hc'.1 hy hc.1)
      (h.symm.angleLE hc'.2 hz hc.2)) γ η hγ hη h0 h0' h1 h1' hcy hcz hper
  refine lt_of_eq_of_lt ?_ hper
  rw [dist_comm y c, dist_comm z y, dist_comm z c]; ring

/-- The angle at a point of `A` for points of `A` and `B`. -/
private theorem angleLE_base (h : Glued κ A B) {x y z : X} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ B) :
    AngleLE κ x y z := by
  intro γ η hγ hη h0 h0' h1 h1' hxy hxz hper
  obtain ⟨s, hs, hc⟩ := h.cross dist_nonneg hη (by rwa [h0']) (by rwa [h1'])
  obtain ⟨d1, d2⟩ := dist_of_mem hη h0' h1' hs
  rcases hs.1.eq_or_lt with hs0 | hs0
  · rw [← hs0, h0'] at hc
    exact h.angleLE_apex hc hy hz γ η hγ hη h0 h0' h1 h1' hxy hxz hper
  exact AngleLE.trans_foot d2 (h.angleLE hx hy hc.1)
    (fun hz' hy' => pi_le_triangleAngle_add h.seg d2
    (by rwa [dist_comm, d1]) hz' hy' hper (h.angleLE hc.1 hx hy) (h.angleLE_apex hc hy hz).symm)
    hper (by rwa [d1]) hxy hγ hη h0 h0' h1 (by rw [d1])

/-- The angle at a point of `B` for two points of `A`. -/
private theorem angleLE_tip (h : Glued κ A B) {x y z : X} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ B) :
    AngleLE κ z x y := by
  intro γ η hγ hη h0 h0' h1 h1' hzx hzy hper
  obtain ⟨s, hs, hc⟩ := h.symm.cross dist_nonneg hη (by rwa [h0']) (by rwa [h1'])
  obtain ⟨d1, d2⟩ := dist_of_mem hη h0' h1' hs
  rcases hs.1.eq_or_lt with hs0 | hs0
  · rw [← hs0, h0'] at hc
    exact h.angleLE hc.2 hx hy γ η hγ hη h0 h0' h1 h1' hzx hzy hper
  exact AngleLE.trans_foot d2 (h.symm.angleLE_base hz hc.1 hx).symm (fun hy' hx' =>
    pi_le_triangleAngle_add h.seg d2 (by rwa [dist_comm, d1]) hy' hx' hper
      (h.angleLE_apex hc.symm hx hz).symm (h.angleLE hc.2 hy hx))
    hper (by rwa [d1]) hzx hγ hη h0 h0' h1 (by rw [d1])

private theorem isCATSpace (h : Glued κ A B) : IsCATSpace κ X := by
  refine isCATSpace_of_angleLE h.seg fun p x y => ?_
  rcases h.union p with hp | hp <;> rcases h.union x with hx | hx <;> rcases h.union y with hy | hy
  · exact h.angleLE hp hx hy
  · exact h.angleLE_base hp hx hy
  · exact (h.angleLE_base hp hy hx).symm
  · exact h.symm.angleLE_tip hx hy hp
  · exact h.angleLE_tip hx hy hp
  · exact (h.symm.angleLE_base hp hy hx).symm
  · exact h.symm.angleLE_base hp hx hy
  · exact h.symm.angleLE hp hx hy

end Glued

/-- **Unions of CAT(κ) sets.** Let `X` be the union of closed sets `A` and `B` that are CAT(κ)
spaces for the distance of `X`, and let `A ∩ B` be convex below `π / √κ`. If points of `A` and `B`
at distance less than `π / √κ` are joined by a geodesic segment, then `X` is a CAT(κ) space. -/
theorem isCATSpace_of_isClosed_union (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    (hC : IsConvexBelow κ (A ∩ B)) [IsCATSpace κ A] [IsCATSpace κ B]
    (hseg : ∀ x ∈ A, ∀ z ∈ B, √κ * dist x z < π → ∃ γ : ℝ → X, IsGeodesicSegment γ x z) :
    IsCATSpace κ X := by
  have hu (x : X) : x ∈ A ∨ x ∈ B := by have := mem_univ x; rwa [← hAB] at this
  refine Glued.isCATSpace ⟨hA, hB, hu, hC, inferInstance, inferInstance, fun x y hd => ?_⟩
  rcases hu x with hx | hx <;> rcases hu y with hy | hy
  · exact exists_segment_of_mem hx hy hd
  · exact hseg x hx y hy hd
  · obtain ⟨γ, hγ⟩ := hseg y hy x hx (by rwa [dist_comm])
    exact ⟨_, hγ.reverse⟩
  · exact exists_segment_of_mem hx hy hd

/-! ### The shortest path through the intersection -/

/-- Two isosceles triangles with sides `ℓ`, `ℓ`, `2P` and `l`, `l`, `2P` in the model plane, on
different sides of the common base: the heights `X`, `Z` have sum less than `ℓ + l`. The assumptions
on `X` and `Z` say that they are at most the heights. -/
private theorem kite {ℓ l P Y Z : ℝ} (hP : 0 < P) (h₁ : P ≤ ℓ) (h₂ : P ≤ l) (hY : 0 ≤ Y)
    (hZ : 0 ≤ Z)
    (hl : √κ * (ℓ + l) < π) (hY' : √κ * Y ≤ π) (hZ' : √κ * Z ≤ π)
    (e₁ : curvatureCosine κ P * hav κ Y ≤ hav κ ℓ - hav κ P)
    (e₂ : curvatureCosine κ P * hav κ Z ≤ hav κ l - hav κ P) : Y + Z < ℓ + l := by
  by_contra! hge
  have s0 := sqrt_nonneg κ
  have hcs : 0 ≤ curvatureCosine κ P := cs_nonneg hP.le (by nlinarith)
  have hlt : √κ * (Y + Z) < π := by
    by_contra! hcon
    have hκ : 0 < κ := by
      by_contra! h0
      rw [sqrt_eq_zero_of_nonpos h0, zero_mul] at hcon
      exact hcon.not_gt pi_pos
    have f (r : ℝ) := mul_hav κ r
    have g₁ : curvatureCosine κ ℓ ≤ curvatureCosine κ P * curvatureCosine κ Y := by
      nlinarith [mul_le_mul_of_nonneg_left e₁ hκ.le, f ℓ, f P, f Y]
    have g₂ : curvatureCosine κ l ≤ curvatureCosine κ P * curvatureCosine κ Z := by
      nlinarith [mul_le_mul_of_nonneg_left e₂ hκ.le, f l, f P, f Z]
    have g₃ : curvatureCosine κ Y ≤ -curvatureCosine κ Z := by
      rw [curvatureCosine_of_pos hκ, curvatureCosine_of_pos hκ, ← cos_pi_sub]
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith) hY' (by linarith)
    have g₄ : -curvatureCosine κ l < curvatureCosine κ ℓ := by
      rw [curvatureCosine_of_pos hκ, curvatureCosine_of_pos hκ, ← cos_pi_sub]
      exact cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg s0 (hP.le.trans h₁))
        (by linarith [mul_nonneg s0 (hP.le.trans h₂)]) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left g₃ hcs]
  have hYZ : 0 < curvatureSine κ (Y + Z) := sn_pos (by linarith) hlt
  -- the identity for the diagonal
  have key {ℓ l Y Z : ℝ} (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hl0 : 0 ≤ l) (hℓ0 : 0 ≤ ℓ) (hge : ℓ + l ≤ Y + Z)
      (hlt : √κ * (Y + Z) < π) (hYZ : 0 < curvatureSine κ (Y + Z))
      (e₁ : curvatureCosine κ P * hav κ Y ≤ hav κ ℓ - hav κ P)
      (e₂ : curvatureCosine κ P * hav κ Z ≤ hav κ l - hav κ P) : hav κ P ≤ hav κ (ℓ - Y) := by
    have sY : 0 ≤ curvatureSine κ Y := sn_nonneg hY (by nlinarith)
    have sZ : 0 ≤ curvatureSine κ Z := sn_nonneg hZ (by nlinarith)
    have i₁ := stewart_aux κ ℓ Y Z
    have i₂ := stewart_aux' κ 0 Y Z
    have i₃ := mul_two_mul_sn_half κ Y Z
    have i₄ : hav κ l ≤ hav κ (ℓ - (Y + Z)) := by
      rw [hav_sub_comm]
      exact hav_le_hav hl0 (by linarith) (by nlinarith)
    simp only [zero_sub, hav_neg, curvatureSine_zero_right, zero_mul, add_zero, hav_zero_right,
      mul_zero,
      zero_add] at i₂
    rw [← i₂] at i₁ i₃
    rw [cs_eq_one_sub] at e₁ e₂
    refine le_of_mul_le_mul_left ?_ hYZ
    have j₁ := mul_le_mul_of_nonneg_left e₁ sZ
    have j₂ := mul_le_mul_of_nonneg_left e₂ sY
    have j₃ := mul_le_mul_of_nonneg_left i₄ sY
    have j₄ : (curvatureSine κ Z * hav κ Y + curvatureSine κ Y * hav κ Z) * (1 - 2 * κ * hav κ P) =
        curvatureSine κ Z * hav κ Y + curvatureSine κ Y * hav κ Z -
          (curvatureSine κ Y + curvatureSine κ Z - curvatureSine κ (Y + Z)) * hav κ P := by
      linear_combination -2 * hav κ P * i₃
    linarith
  -- a height is less than `ℓ + P`
  have far {ℓ Y : ℝ} (h₁ : P ≤ ℓ) (hℓ : √κ * (ℓ + P) < π) (hY' : √κ * Y ≤ π)
      (e₁ : curvatureCosine κ P * hav κ Y ≤ hav κ ℓ - hav κ P) : Y < ℓ + P := by
    by_contra! hcon
    have i₁ := hav_add_add_hav_sub κ (ℓ + P) P
    have i₂ := hav_add_sub_hav_sub κ (ℓ + P) P
    rw [add_sub_cancel_right] at i₁ i₂
    have i₃ := mul_le_mul_of_nonneg_left (hav_le_hav (by linarith) hcon hY') hcs
    have i₄ : 0 < curvatureSine κ (ℓ + P) * curvatureSine κ P :=
      mul_pos (sn_pos (by linarith) hℓ) (sn_pos hP (by nlinarith))
    rw [cs_eq_one_sub] at i₃ e₁
    linarith
  have k₁ := key hY hZ (by linarith) (by linarith) hge hlt hYZ e₁ e₂
  have k₂ := key hZ hY (by linarith) (by linarith) (by linarith) (by rwa [add_comm Z])
    (by rwa [add_comm Z]) e₂ e₁
  have f₁ := far h₁ (by nlinarith) hY' e₁
  have f₂ := far h₂ (by nlinarith) hZ' e₂
  have a₁ : |ℓ - Y| ≤ ℓ + l := abs_le.2 ⟨by linarith, by linarith⟩
  have a₂ : |l - Z| ≤ ℓ + l := abs_le.2 ⟨by linarith, by linarith⟩
  have pi' {t : ℝ} (ht : t ≤ ℓ + l) : √κ * t ≤ π := (mul_le_mul_of_nonneg_left ht s0).trans hl.le
  rw [← hav_abs κ (ℓ - Y), hav_le_hav_iff hP.le (abs_nonneg _) (pi' (by linarith)) (pi' a₁)] at k₁
  rw [← hav_abs κ (l - Z), hav_le_hav_iff hP.le (abs_nonneg _) (pi' (by linarith)) (pi' a₂)] at k₂
  rcases le_abs.1 k₁ with k₁ | k₁ <;> rcases le_abs.1 k₂ with k₂ | k₂ <;> linarith

private theorem exists_tendsto_ultrafilter {ι : Type*} (𝒱 : Ultrafilter ι) {f : ι → ℝ} {M : ℝ}
    (h0 : ∀ i, 0 ≤ f i) (hM : ∀ i, f i ≤ M) : ∃ l, 0 ≤ l ∧ Tendsto f 𝒱 (𝓝 l) := by
  obtain ⟨l, hl, hl'⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒱.map f)
    (le_principal_iff.2 (Filter.mem_map.2 (univ_mem' fun i => (⟨h0 i, hM i⟩ : f i ∈ Icc 0 M))))
  exact ⟨l, hl.1, hl'⟩

/-- The comparison for the midpoint `m` of `c` and `c'`. -/
private theorem cs_mul_hav_le [IsCATSpace κ A] {x c c' m : X} (hx : x ∈ A) (hc : c ∈ A)
    (hc' : c' ∈ A) (hmA : m ∈ A) (h1 : dist c m = dist c c' / 2) (h2 : dist m c' = dist c c' / 2)
    (hpos : 0 < dist c c')
    (hp : √κ * (dist c c' + dist c' x + dist x c) < 2 * π) :
    √κ * dist x m ≤ π ∧ curvatureCosine κ (dist c c' / 2) * hav κ (dist x m) ≤
      (hav κ (dist x c) + hav κ (dist x c')) / 2 - hav κ (dist c c' / 2) := by
  have hm : dist c m + dist m c' = dist c c' := by linarith
  have hle := dist_le_of_mem hc hc' hx hmA hm hp
  have hT := isModelTriangle_dist_add hm hp
  have hst := hT.stewart dist_nonneg dist_nonneg
  have hd : √κ * (dist c c' / 2) ≤ π / 2 := by
    have := (isModelTriangle_dist hp).lt₂
    linarith
  have hle' : √κ * dist x m ≤ π := (mul_le_mul_of_nonneg_left hle (sqrt_nonneg κ)).trans
    (sqrt_mul_cevianDist_le _ _ _ _ _)
  refine ⟨hle', ?_⟩
  have h3 := hav_le_hav dist_nonneg hle (sqrt_mul_cevianDist_le _ _ _ _ _)
  have h4 := mul_le_mul_of_nonneg_left h3 (cs_nonneg (κ := κ) (by positivity) hd)
  rw [h1, h2, sn_add] at hst
  rw [h1, h2] at h4
  have h5 : 0 < curvatureSine κ (dist c c' / 2) := sn_pos (by positivity) (by linarith [pi_pos])
  refine h4.trans (le_of_mul_le_mul_left (le_of_eq ?_) h5)
  rw [add_halves] at hst
  have h6 : hav κ (dist c c' / 2) = curvatureSine κ (dist c c' / 2 / 2) ^ 2 := rfl
  rw [h6]
  linear_combination hst / 2

/-- **The shortest path from `A` to `B` through a complete convex set.** Let `A` and `B` be CAT(κ)
spaces for the distance of `X`, and let `C ⊆ A ∩ B` be complete and convex below `π / √κ`. If
`d(x, z) < π / √κ` is the infimum of `d(x, c) + d(c, z)` for `c ∈ C`, where `x ∈ A` and `z ∈ B`,
then the infimum is attained. -/
theorem exists_dist_add_dist_eq [IsCATSpace κ A] [IsCATSpace κ B] (hCA : C ⊆ A) (hCB : C ⊆ B)
    (hC : IsComplete C) (hconv : IsConvexBelow κ C) {x z : X} (hx : x ∈ A) (hz : z ∈ B)
    (hd : √κ * dist x z < π)
    (hinf : ∀ ε > 0, ∃ c ∈ C, dist x c + dist c z < dist x z + ε) :
    ∃ c ∈ C, dist x c + dist c z = dist x z := by
  choose c hcC hc using fun n : ℕ => hinf (1 / ((n : ℝ) + 1)) (by positivity)
  have hsum : Tendsto (fun n => dist x (c n) + dist (c n) z) atTop (𝓝 (dist x z)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => dist_triangle _ _ _) fun n => (hc n).le
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hone (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  have b₁ (n : ℕ) : dist x (c n) ≤ dist x z +
    1 := by linarith [hc n, hone n, dist_nonneg (x := c n) (y := z)]
  have b₂ (n : ℕ) : dist (c n) z ≤ dist x z +
    1 := by linarith [hc n, hone n, dist_nonneg (x := x) (y := c n)]
  let 𝒰 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := by rw [← Nat.cofinite_eq_atTop]; exact
    Filter.hyperfilter_le_cofinite
  obtain ⟨ℓ, hℓ0, hℓ⟩ := exists_tendsto_ultrafilter 𝒰 (fun n => dist_nonneg) b₁
  obtain ⟨l, hl0, hl⟩ := exists_tendsto_ultrafilter 𝒰 (fun n => dist_nonneg) b₂
  have hL : ℓ + l = dist x z := tendsto_nhds_unique (hℓ.add hl) (hsum.mono_left h𝒰)
  have hcau : Cauchy (map c 𝒰) := by
    rw [cauchy_map_iff']
    refine tendsto_uniformity_iff_dist_tendsto_zero.2
      ((tendsto_iff_ultrafilter _ _ _).2 fun 𝒱 h𝒱 => ?_)
    have p₁ : Tendsto Prod.fst (𝒱 : Filter (ℕ × ℕ)) 𝒰 := tendsto_fst.mono_left h𝒱
    have p₂ : Tendsto Prod.snd (𝒱 : Filter (ℕ × ℕ)) 𝒰 := tendsto_snd.mono_left h𝒱
    have q₁ := hℓ.comp p₁
    have q₂ := hℓ.comp p₂
    have r₁ := hl.comp p₁
    have r₂ := hl.comp p₂
    have tri₁ (i : ℕ × ℕ) : dist (c i.1) (c i.2) ≤ dist x (c i.1) + dist x (c i.2) :=
      dist_triangle_left _ _ _
    have tri₂ (i : ℕ × ℕ) : dist (c i.1) (c i.2) ≤ dist (c i.1) z + dist (c i.2) z :=
      dist_triangle_right _ _ _
    obtain ⟨δ, hδ0, hδ⟩ := exists_tendsto_ultrafilter 𝒱 (f := fun i => dist (c i.1) (c i.2))
      (fun i => dist_nonneg)
      (M := (dist x z + 1) + (dist x z + 1)) fun i => (tri₁ i).trans (add_le_add (b₁ _) (b₁ _))
    rcases hδ0.eq_or_lt with h0 | hpos
    · rwa [h0]
    exfalso
    have dℓ : δ ≤ ℓ + ℓ := le_of_tendsto_of_tendsto' hδ (q₁.add q₂) tri₁
    have dl : δ ≤ l + l := le_of_tendsto_of_tendsto' hδ (r₁.add r₂) tri₂
    have s0 := sqrt_nonneg κ
    have hδπ : √κ * δ < π := (mul_le_mul_of_nonneg_left (by linarith) s0).trans_lt hd
    -- the midpoints
    have hmid (i : ℕ × ℕ) : ∃ m : X, √κ * dist (c i.1) (c i.2) < π → m ∈ C ∧ dist (c i.1) m =
      dist (c i.1) (c i.2) / 2 ∧
        dist m (c i.2) = dist (c i.1) (c i.2) / 2 := by
      by_cases hi : √κ * dist (c i.1) (c i.2) < π
      · obtain ⟨γ, hγ⟩ := exists_segment_of_mem (κ := κ) (A := A) (hCA (hcC i.1)) (hCA (hcC i.2)) hi
        have h1 := hγ.dist_half
        exact ⟨γ (1 / 2), fun _ => ⟨hconv _ (hcC _) _ (hcC _) hi _
          (hγ.dist_add_dist ⟨by norm_num, by norm_num⟩),
          h1.1, h1.2⟩⟩
      · exact ⟨x, fun h => absurd h hi⟩
    choose m hm using hmid
    have evm : ∀ᶠ i in (𝒱 : Filter (ℕ × ℕ)), √κ * dist (c i.1) (c i.2) < π :=
      (tendsto_order.1 (hδ.const_mul √κ)).2 _ hδπ
    have evp : ∀ᶠ i in (𝒱 : Filter (ℕ × ℕ)), 0 < dist (c i.1) (c i.2) :=
      (tendsto_order.1 hδ).1 _ hpos
    have ev₁ : ∀ᶠ i in (𝒱 : Filter (ℕ × ℕ)),
        √κ * (dist (c i.1) (c i.2) + dist (c i.2) x + dist x (c i.1)) < 2 * π := by
      have := ((hδ.add q₂).add q₁).const_mul √κ
      refine ((tendsto_order.1 this).2 (2 * π) ?_).mono fun i hi => by
        simpa only [Function.comp_apply, dist_comm x (c i.2)] using hi
      have := mul_le_mul_of_nonneg_left (show δ + ℓ + ℓ ≤ 2 * dist x z by linarith) s0
      linarith
    have ev₂ : ∀ᶠ i in (𝒱 : Filter (ℕ × ℕ)),
        √κ * (dist (c i.1) (c i.2) + dist (c i.2) z + dist z (c i.1)) < 2 * π := by
      have := ((hδ.add r₂).add r₁).const_mul √κ
      refine ((tendsto_order.1 this).2 (2 * π) ?_).mono fun i hi => by
        simpa only [Function.comp_apply, dist_comm z (c i.1)] using hi
      have := mul_le_mul_of_nonneg_left (show δ + l + l ≤ 2 * dist x z by linarith) s0
      linarith
    let f₁ : ℕ × ℕ → ℝ := fun i => min (dist x (m i)) (2 * (dist x z + 1) + 1)
    let f₂ : ℕ × ℕ → ℝ := fun i => min (dist z (m i)) (2 * (dist x z + 1) + 1)
    obtain ⟨Y, hY0, hY⟩ := exists_tendsto_ultrafilter 𝒱 (f := f₁)
      (fun i => le_min dist_nonneg (by positivity))
      fun i => min_le_right _ _
    obtain ⟨Z, hZ0, hZ⟩ := exists_tendsto_ultrafilter 𝒱 (f := f₂)
      (fun i => le_min dist_nonneg (by positivity))
      fun i => min_le_right _ _
    have hY : Tendsto (fun i => dist x (m i)) 𝒱 (𝓝 Y) :=
      hY.congr' (evm.mono fun i hi => min_eq_left (by
      have h1 := dist_triangle x (c i.1) (m i)
      rw [(hm i hi).2.1] at h1
      linarith [b₁ i.1, b₁ i.2, tri₁ i]))
    have hZ : Tendsto (fun i => dist z (m i)) 𝒱 (𝓝 Z) :=
      hZ.congr' (evm.mono fun i hi => min_eq_left (by
      have h1 := dist_triangle z (c i.1) (m i)
      rw [(hm i hi).2.1, dist_comm z (c i.1)] at h1
      linarith [b₂ i.1, b₂ i.2, tri₂ i]))
    have hh := continuous_hav κ
    have hcs : Continuous (curvatureCosine κ) := (contDiff_curvatureCosine κ).continuous
    have comb₁ := (evm.and (evp.and ev₁)).mono fun i hi =>
      cs_mul_hav_le (A := A) hx (hCA (hcC i.1)) (hCA (hcC i.2)) (hCA (hm i hi.1).1) (hm i hi.1).2.1
      (hm i hi.1).2.2 hi.2.1
      hi.2.2
    have comb₂ := (evm.and (evp.and ev₂)).mono fun i hi =>
      cs_mul_hav_le (A := B) hz (hCB (hcC i.1)) (hCB (hcC i.2)) (hCB (hm i hi.1).1) (hm i hi.1).2.1
      (hm i hi.1).2.2 hi.2.1
      hi.2.2
    have r₁' : Tendsto (fun i : ℕ × ℕ => dist z (c i.1)) 𝒱 (𝓝 l) := r₁.congr fun i => dist_comm _ _
    have r₂' : Tendsto (fun i : ℕ × ℕ => dist z (c i.2)) 𝒱 (𝓝 l) := r₂.congr fun i => dist_comm _ _
    have hδ2 := hδ.div_const 2
    have e₁ := le_of_tendsto_of_tendsto (((hcs.tendsto _).comp hδ2).mul ((hh.tendsto _).comp hY))
      (((((hh.tendsto _).comp q₁).add ((hh.tendsto _).comp q₂)).div_const 2).sub
      ((hh.tendsto _).comp hδ2))
      (comb₁.mono fun i hi => hi.2)
    have e₂ := le_of_tendsto_of_tendsto (((hcs.tendsto _).comp hδ2).mul ((hh.tendsto _).comp hZ))
      (((((hh.tendsto _).comp r₁').add ((hh.tendsto _).comp r₂')).div_const 2).sub
      ((hh.tendsto _).comp hδ2))
      (comb₂.mono fun i hi => hi.2)
    rw [add_self_div_two] at e₁ e₂
    have := kite (κ := κ) (half_pos hpos) (by linarith) (by linarith) hY0 hZ0 (by rwa [hL])
      (le_of_tendsto (hY.const_mul √κ) (comb₁.mono fun i hi => hi.1))
      (le_of_tendsto (hZ.const_mul √κ) (comb₂.mono fun i hi => hi.1)) e₁ e₂
    have h3 : dist x z ≤ Y + Z := ge_of_tendsto' (hY.add hZ) fun i => dist_triangle_right _ _ _
    linarith
  obtain ⟨y, hyC, hy⟩ := hC _ hcau (le_principal_iff.2 (Filter.mem_map.2 (univ_mem' hcC)))
  have hy : Tendsto c 𝒰 (𝓝 y) := hy
  exact ⟨y, hyC, tendsto_nhds_unique ((tendsto_const_nhds.dist hy).add (hy.dist tendsto_const_nhds))
    (hsum.mono_left h𝒰)⟩

/-- **The gluing theorem inside a metric space.** Let `X` be the union of closed sets `A` and `B`
that are CAT(κ) spaces for the distance of `X`, let `A ∩ B` be complete and convex below `π / √κ`,
and let the distance of points `x ∈ A` and `z ∈ B` be the infimum of `d(x, c) + d(c, z)` for
`c ∈ A ∩ B`. Then `X` is a CAT(κ) space. -/
theorem isCATSpace_of_isComplete_inter (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    (hC : IsConvexBelow κ (A ∩ B)) (hC' : IsComplete (A ∩ B)) [IsCATSpace κ A] [IsCATSpace κ B]
    (hinf : ∀ x ∈ A, ∀ z ∈ B, ∀ ε > 0, ∃ c ∈ A ∩ B, dist x c + dist c z < dist x z + ε) :
    IsCATSpace κ X := by
  refine isCATSpace_of_isClosed_union hA hB hAB hC fun x hx z hz hd => ?_
  obtain ⟨c, hc, h⟩ := exists_dist_add_dist_eq (A := A) (B := B) inter_subset_left
    inter_subset_right hC' hC hx
    hz hd (hinf x hx z hz)
  have hle {t : ℝ} (ht : t ≤ dist x z) : √κ * t < π :=
    (mul_le_mul_of_nonneg_left ht (sqrt_nonneg κ)).trans_lt hd
  obtain ⟨γ, hγ⟩ := exists_segment_of_mem (κ := κ) (A := A) hx hc.1
    (hle (by linarith [dist_nonneg (x := c) (y := z)]))
  obtain ⟨σ, hσ⟩ := exists_segment_of_mem (κ := κ) (A := B) hc.2 hz
    (hle (by linarith [dist_nonneg (x := x) (y := c)]))
  obtain ⟨τ, hτ, -⟩ := exists_isGeodesicSegment_through hγ hσ h
  exact ⟨τ, hτ⟩

end TopComb.LengthSpaces
