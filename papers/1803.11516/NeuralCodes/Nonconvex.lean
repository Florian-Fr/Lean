module

public import NeuralCodes.Examples
public import NeuralCodes.GoodRealization
public import Mathlib.Analysis.Convex.Topology

/-!
# The non-convex code of Proposition 2.16 and Example 5.13

Use the paper's numbering in this description. In any open convex realization, take a
segment in `U₁` from a point with codeword `123` to one with codeword `145`. The two open
sets `U₃` and `U₄` cover it, so they overlap at a point `z` on the segment. But the pairwise
intersections of `U₂`, `U₅` and `U₃ ∩ U₄` all equal `U₂₃₄₅`. By the segment lemma below,
`z` belongs to this common intersection, which is disjoint from `U₁`.
-/

@[expose] public section

open Set Filter Topology
open AffineMap (lineMap homothety)

namespace NeuralCodes

/-- A segment joining `A` to `B` can meet `C` only in the common intersection if the three
open convex sets have a point in common and agree in pairs inside `C`. -/
private theorem segment_inter_core {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A B C : Set V} (oA : IsOpen A) (oB : IsOpen B) (oC : IsOpen C)
    (cA : Convex ℝ A) (cB : Convex ℝ B) (cC : Convex ℝ C)
    (hAC : A ∩ C ⊆ B) (hBC : B ∩ C ⊆ A) (hne : (A ∩ B ∩ C).Nonempty)
    {x y z : V} (hx : x ∈ A) (hy : y ∈ B) (hz : z ∈ segment ℝ x y) (hzC : z ∈ C) :
    z ∈ A ∩ B := by
  obtain ⟨p, hp, hpC⟩ := hne
  -- Take the last point q of the closed core along the segment from p to z.
  let S := Icc (0 : ℝ) 1 ∩ (lineMap p z) ⁻¹' closure (A ∩ B)
  have hc : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_closure.preimage
      (continuous_const.lineMap continuous_const continuous_id))
  have h0 : (0 : ℝ) ∈ S := ⟨left_mem_Icc.mpr zero_le_one, by
    simpa using (show p ∈ closure (A ∩ B) from subset_closure hp)⟩
  obtain ⟨r, ⟨hr, hq⟩, hmax⟩ := hc.exists_isMaxOn ⟨0, h0⟩ continuous_id.continuousOn
  let q := lineMap p z r
  have hqC : q ∈ C := cC.lineMap_mem hpC hzC hr
  -- Sufficiently small positive steps from q toward x and y belong to the core.
  have near (w : V) : ∀ᶠ t : ℝ in 𝓝[>] 0, lineMap q w t ∈ C := by
    have ht : Continuous (lineMap q w : ℝ → V) :=
      continuous_const.lineMap continuous_const continuous_id
    exact ((oC.preimage ht).eventually_mem (by simpa using hqC)).filter_mono nhdsWithin_le_nhds
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht, hxt, hyt⟩ := (small.and ((near x).and (near y))).exists
  have hxA : lineMap q x t ∈ A := interior_subset
    (cA.openSegment_closure_interior_subset_interior (closure_mono inter_subset_left hq)
      (oA.interior_eq.symm ▸ hx) (lineMap_mem_openSegment ℝ q x ht))
  have hyB : lineMap q y t ∈ B := interior_subset
    (cB.openSegment_closure_interior_subset_interior (closure_mono inter_subset_right hq)
      (oB.interior_eq.symm ▸ hy) (lineMap_mem_openSegment ℝ q y ht))
  -- Applying the same homothety to the entire segment puts its image in A ∩ B.
  have hzt : lineMap q z t ∈ A ∩ B := by
    have him := mem_image_of_mem (homothety q t) hz
    rw [image_segment] at him
    exact (cA.inter cB).segment_subset ⟨hxA, hAC ⟨hxA, hxt⟩⟩ ⟨hBC ⟨hyB, hyt⟩, hyB⟩ him
  dsimp [q] at hzt
  rw [AffineMap.lineMap_lineMap_left] at hzt
  have hr' : 1 - (1 - t) * (1 - r) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · nlinarith [ht.1, hr.1, hr.2]
    · nlinarith [ht.2, hr.2]
  have hle : 1 - (1 - t) * (1 - r) ≤ r := hmax ⟨hr', subset_closure hzt⟩
  have he : r = 1 := by nlinarith [ht.1, hr.2]
  simpa [he] using hzt

/-- **Example 5.13**, non-convexity (Lienkaemper–Shiu–Woodstock). -/
theorem example_5_13_not_isConvex : ¬ example513.IsConvex := by
  rintro ⟨d, R, hR⟩
  have pat : ∀ w ∈ example513,
      (0 ∈ w → 2 ∈ w ∨ 3 ∈ w) ∧
      (1 ∈ w → 2 ∈ w → 3 ∈ w → 4 ∈ w) ∧
      (4 ∈ w → 2 ∈ w → 3 ∈ w → 1 ∈ w) ∧
      (0 ∈ w → 1 ∈ w → 4 ∉ w) := by decide +kernel
  have fields (p : E d) (hp : p ∈ R.X) :
      (p ∈ R.U 0 → p ∈ R.U 2 ∨ p ∈ R.U 3) ∧
      (p ∈ R.U 1 → p ∈ R.U 2 → p ∈ R.U 3 → p ∈ R.U 4) ∧
      (p ∈ R.U 4 → p ∈ R.U 2 → p ∈ R.U 3 → p ∈ R.U 1) ∧
      (p ∈ R.U 0 → p ∈ R.U 1 → p ∉ R.U 4) := by
    simpa only [R.mem_codeAt] using pat _ (R.codeAt_mem hp)
  obtain ⟨x, -, hxc⟩ := R.exists_codeAt_eq (c := {0, 1, 2}) (by decide)
  obtain ⟨y, -, hyc⟩ := R.exists_codeAt_eq (c := {0, 3, 4}) (by decide)
  obtain ⟨p, -, hpc⟩ := R.exists_codeAt_eq (c := {1, 2, 3, 4}) (by decide)
  have hx : x ∈ R.U 0 ∧ x ∈ R.U 1 ∧ x ∈ R.U 2 := by
    simp only [← R.mem_codeAt, hxc]
    decide
  have hy : y ∈ R.U 0 ∧ y ∈ R.U 3 ∧ y ∈ R.U 4 := by
    simp only [← R.mem_codeAt, hyc]
    decide
  have hp : p ∈ R.U 1 ∩ R.U 4 ∩ (R.U 2 ∩ R.U 3) := by
    simp only [mem_inter_iff, ← R.mem_codeAt, hpc]
    decide
  have hseg := (hR 0).2.segment_subset hx.1 hy.1
  have hcover : segment ℝ x y ⊆ R.U 2 ∪ R.U 3 :=
    fun w hw => (fields w (R.subset 0 (hseg hw))).1 (hseg hw)
  obtain ⟨z, hz, hzC⟩ := (convex_segment x y).isPreconnected _ _ (hR 2).1 (hR 3).1 hcover
    ⟨x, left_mem_segment .., hx.2.2⟩ ⟨y, right_mem_segment .., hy.2.1⟩
  have hAC : R.U 1 ∩ (R.U 2 ∩ R.U 3) ⊆ R.U 4 :=
    fun w hw => (fields w (R.subset 1 hw.1)).2.1 hw.1 hw.2.1 hw.2.2
  have hBC : R.U 4 ∩ (R.U 2 ∩ R.U 3) ⊆ R.U 1 :=
    fun w hw => (fields w (R.subset 4 hw.1)).2.2.1 hw.1 hw.2.1 hw.2.2
  have hzAB := segment_inter_core (hR 1).1 (hR 4).1 ((hR 2).1.inter (hR 3).1)
    (hR 1).2 (hR 4).2 ((hR 2).2.inter (hR 3).2) hAC hBC ⟨p, hp⟩ hx.2.1 hy.2.2 hz hzC
  exact (fields z (R.subset 0 (hseg hz))).2.2.2 (hseg hz) hzAB.1 hzAB.2

/-- **Proposition 2.16** (Lienkaemper–Shiu–Woodstock). The five-neuron code has a good
cover and is not convex. -/
theorem proposition_2_16 : example513.IsGoodCover ∧ ¬ example513.IsConvex :=
  ⟨theorem_3_13.mp (proposition_2_18.mpr example_5_13_containsMandatory),
    example_5_13_not_isConvex⟩

/-- **Example 5.13.** Local greatness does not imply convexity. -/
theorem example_5_13_locallyGreat_not_isConvex :
    example513.LocallyGreat ∧ ¬ example513.IsConvex :=
  ⟨example_5_13, example_5_13_not_isConvex⟩

end NeuralCodes
