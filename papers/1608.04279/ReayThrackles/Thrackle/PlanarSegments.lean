module

public import ReayThrackles.Thrackle.PlanarAlgebra
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Endpoint selection in a straight-line thrackle

A segment is selected by an endpoint if all other incident segments lie strictly
clockwise from it. Opposite half-plane separation shows that every segment is selected
at one endpoint. This is the segment part of Theorem 4.3 of arXiv:1608.04279.
-/

noncomputable section

namespace ReayThrackles

/-- Collinear segments sharing only their initial endpoint extend in opposite directions. -/
theorem exists_neg_smul_of_segment_nonincidence {u v x : PlanarPoint} (huv : u ≠ v)
    (hvx : v ∉ segment ℝ u x) (hxv : x ∉ segment ℝ u v)
    (hcross : planeCross (v - u) (x - u) = 0) :
    ∃ t : ℝ, t < 0 ∧ x - u = t • (v - u) := by
  obtain ⟨t, ht⟩ := exists_smul_eq_of_planeCross_eq_zero (sub_ne_zero.mpr huv.symm) hcross
  refine ⟨t, ?_, ht⟩
  by_contra! ht0
  by_cases ht1 : t ≤ 1
  · apply hxv
    rw [segment_eq_image']
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    change u + t • (v - u) = x
    rw [← ht]
    abel
  · have htpos : 0 < t := lt_trans zero_lt_one (lt_of_not_ge ht1)
    apply hvx
    rw [segment_eq_image']
    refine ⟨t⁻¹, ⟨inv_nonneg.mpr ht0, (inv_le_one₀ htpos).mpr (le_of_not_ge ht1)⟩, ?_⟩
    change u + t⁻¹ • (x - u) = v
    rw [ht, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]
    abel

/-- Two segments that obstruct selection at opposite endpoints cannot meet. -/
theorem disjoint_of_opposite_segment_blockers {u v x y : PlanarPoint} (huv : u ≠ v)
    (hvx : v ∉ segment ℝ u x) (hxv : x ∉ segment ℝ u v)
    (huy : u ∉ segment ℝ v y) (hyu : y ∉ segment ℝ v u)
    (hcrossx : 0 ≤ planeCross (v - u) (x - u))
    (hcrossy : 0 ≤ planeCross (u - v) (y - v)) :
    Disjoint (segment ℝ u x) (segment ℝ v y) := by
  rw [Set.disjoint_left]
  intro z hzx hzy
  obtain ⟨a, ha, hza⟩ := (Set.mem_image _ _ _).mp (by
    simpa only [segment_eq_image'] using hzx)
  obtain ⟨b, hb, hzb⟩ := (Set.mem_image _ _ _).mp (by
    simpa only [segment_eq_image'] using hzy)
  have hane : a ≠ 0 := by
    intro he
    have hzu : z = u := by simpa [he] using hza.symm
    exact huy (hzu ▸ hzy)
  have hbne : b ≠ 0 := by
    intro he
    have hzv : z = v := by simpa [he] using hzb.symm
    exact hvx (hzv ▸ hzx)
  have ha0 : 0 < a := lt_of_le_of_ne ha.1 hane.symm
  have hb0 : 0 < b := lt_of_le_of_ne hb.1 hbne.symm
  have hzy' : planeCross (v - u) (y - v) ≤ 0 := by
    have he : u - v = -(v - u) := by abel
    rw [he, planeCross_neg_left] at hcrossy
    linarith
  have hcross : a * planeCross (v - u) (x - u) =
      b * planeCross (v - u) (y - v) := by
    have he : a • (x - u) = (v - u) + b • (y - v) := by
      rw [← add_sub_cancel_left u (a • (x - u)), hza,
        ← hzb]
      abel
    have hh := congrArg (planeCross (v - u)) he
    simpa only [planeCross_smul_right, planeCross_add_right, planeCross_self, zero_add]
      using hh
  have hcx : planeCross (v - u) (x - u) = 0 := by
    have hn := mul_nonpos_of_nonneg_of_nonpos hb.1 hzy'
    nlinarith
  have hcy : planeCross (u - v) (y - v) = 0 := by
    have hz : planeCross (v - u) (y - v) = 0 := by nlinarith
    have he : u - v = -(v - u) := by abel
    rw [he, planeCross_neg_left, hz, neg_zero]
  obtain ⟨t, ht, hxt⟩ := exists_neg_smul_of_segment_nonincidence huv hvx hxv hcx
  obtain ⟨s, hs, hys⟩ := exists_neg_smul_of_segment_nonincidence huv.symm huy hyu hcy
  have hab : (a * t + b * s) • (v - u) = (1 : ℝ) • (v - u) := by
    calc
      _ = a • (t • (v - u)) - b • (s • (u - v)) := by module
      _ = a • (x - u) - b • (y - v) := by rw [← hxt, ← hys]
      _ = v - u := by rw [← add_sub_cancel_left u (a • (x - u)), hza, ← hzb]; abel
      _ = _ := by rw [one_smul]
  have hab' : a * t + b * s = 1 :=
    smul_left_injective ℝ (sub_ne_zero.mpr huv.symm) hab
  have hat := mul_nonpos_of_nonneg_of_nonpos ha.1 ht.le
  have hbs := mul_nonpos_of_nonneg_of_nonpos hb.1 hs.le
  linarith

/-- A segment represented by its two endpoints. -/
def planarSegment (p : Bool → PlanarPoint) : Set PlanarPoint :=
  segment ℝ (p false) (p true)

theorem planarSegment_eq (p : Bool → PlanarPoint) (b : Bool) :
    planarSegment p = segment ℝ (p b) (p (!b)) := by
  cases b
  · rfl
  · exact segment_symm ℝ _ _

theorem mem_planarSegment_endpoint (p : Bool → PlanarPoint) (b : Bool) :
    p b ∈ planarSegment p := by
  rw [planarSegment_eq p b]
  exact left_mem_segment ℝ _ _

/-- The strict clockwise selection rule for a family of segments. -/
def SegmentSelected {ι : Type*} (p : ι → Bool → PlanarPoint) (i : ι) (b : Bool) : Prop :=
  ∀ (j : ι) (c : Bool), i ≠ j → p j c = p i b →
    planeCross (p i (!b) - p i b) (p j (!c) - p j c) < 0

/-- The selection rule gives at most one selected segment at a vertex. -/
theorem SegmentSelected.eq_of_endpoint_eq {ι : Type*} {p : ι → Bool → PlanarPoint}
    {i j : ι} {b c : Bool} (hi : SegmentSelected p i b) (hj : SegmentSelected p j c)
    (heq : p i b = p j c) : i = j := by
  by_contra hij
  have hx := hi j c hij heq.symm
  have hy := hj i b (fun he => hij he.symm) heq
  rw [planeCross_swap] at hx
  linarith

/-- Every segment is selected at one of its endpoints.

The nonincidence assumption excludes a second endpoint from a pair of segments that
already share an endpoint. The pairwise transversal hypothesis of a convex thrackle
implies this assumption.
-/
theorem exists_segmentSelected {ι : Type*} (p : ι → Bool → PlanarPoint)
    (hne : ∀ i, p i false ≠ p i true)
    (hmeet : ∀ i j, (planarSegment (p i) ∩ planarSegment (p j)).Nonempty)
    (hproper : ∀ i j, i ≠ j → ∀ b c, p i b = p j c →
      p i (!b) ∉ planarSegment (p j)) (i : ι) : ∃ b, SegmentSelected p i b := by
  by_contra! h
  have hf : ¬SegmentSelected p i false := h false
  have ht : ¬SegmentSelected p i true := h true
  simp only [SegmentSelected, not_forall] at hf ht
  obtain ⟨j, c, hij, hejc, hx⟩ := hf
  obtain ⟨k, d, hik, hekd, hy⟩ := ht
  have hvx : p i true ∉ segment ℝ (p i false) (p j (!c)) := by
    simpa only [Bool.not_false, planarSegment_eq (p j) c, hejc] using
      hproper i j hij false c hejc.symm
  have hxv : p j (!c) ∉ segment ℝ (p i false) (p i true) := by
    exact hproper j i hij.symm c false hejc
  have huy : p i false ∉ segment ℝ (p i true) (p k (!d)) := by
    simpa only [Bool.not_true, planarSegment_eq (p k) d, hekd] using
      hproper i k hik true d hekd.symm
  have hyu : p k (!d) ∉ segment ℝ (p i true) (p i false) := by
    simpa only [planarSegment_eq (p i) true, Bool.not_true] using
      hproper k i hik.symm d true hekd
  have hdis := disjoint_of_opposite_segment_blockers (hne i) hvx hxv huy hyu
    (by simpa only [Bool.not_false, hejc] using le_of_not_gt hx)
    (by simpa only [Bool.not_true, hekd] using le_of_not_gt hy)
  obtain ⟨z, hzj, hzk⟩ := hmeet j k
  exact Set.disjoint_left.mp hdis
    (by simpa only [planarSegment_eq (p j) c, hejc] using hzj)
    (by simpa only [planarSegment_eq (p k) d, hekd] using hzk)

/-- A straight-line thrackle has at most as many segments as endpoints.

This is the segment case of Theorem 4.3 of arXiv:1608.04279, with the geometric
intersection conditions expressed directly.
-/
theorem card_le_of_planarSegment_family {ι : Type*} [Fintype ι]
    (p : ι → Bool → PlanarPoint) (V : Finset PlanarPoint)
    (hV : ∀ i b, p i b ∈ V) (hne : ∀ i, p i false ≠ p i true)
    (hmeet : ∀ i j, (planarSegment (p i) ∩ planarSegment (p j)).Nonempty)
    (hproper : ∀ i j, i ≠ j → ∀ b c, p i b = p j c →
      p i (!b) ∉ planarSegment (p j)) : Fintype.card ι ≤ V.card := by
  classical
  choose b hb using exists_segmentSelected p hne hmeet hproper
  let f : ι → V := fun i => ⟨p i (b i), hV i (b i)⟩
  have hf : Function.Injective f := by
    intro i j hij
    exact (hb i).eq_of_endpoint_eq (hb j) (congrArg Subtype.val hij)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

end ReayThrackles
