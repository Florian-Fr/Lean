module

public import Drawable.GeometryDefs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Thickening

/-! # Finite encircling configurations

A disk avoiding one side of a straight boundary and containing its midpoint must be tangent
to that boundary. Compactness of the possible disk centers turns this observation into finite
encircling sets, as used in the proof of Theorem 4.6 of arXiv:2004.01049.
-/

@[expose] public section

noncomputable section

open Set Metric

namespace Drawable

/-- A small open rectangle on the clockwise side of a line through `O`. -/
def halfPatch (O e : P) (r : ℝ) : Set P :=
  {x | ∃ u, |u| < r ∧ ∃ v, -r < v ∧ v < 0 ∧ x = frame O e u v}

/-- Avoiding a one-sided neighborhood of a point forces a unit disk through that point
 to have the uniquely determined tangent center. -/
theorem tangent_of_avoids_halfPatch {O e c : P} {r : ℝ} (he : ‖e‖ = 1) (hr : 0 < r)
    (hc : dist c O ≤ 1) (havoid : ∀ x ∈ halfPatch O e r, 1 ≤ dist x c) :
    c = O + perp e := by
  have hb (u : ℝ) (hu : |u| < r) : 1 ≤ dist (frame O e u 0) c := by
    by_contra! h
    let t := min r (1 - dist (frame O e u 0) c) / 2
    have ht : 0 < t := half_pos (lt_min hr (by linarith))
    have htr : t < r := by dsimp [t]; linarith [min_le_left r (1 - dist (frame O e u 0) c)]
    have htd : t < 1 - dist (frame O e u 0) c := by
      dsimp [t]
      linarith [min_le_right r (1 - dist (frame O e u 0) c)]
    have hv := havoid (frame O e u (-t)) ⟨u, hu, -t, by linarith, by linarith, rfl⟩
    have htri := dist_triangle (frame O e u (-t)) (frame O e u 0) c
    rw [frame_dist O e he, sub_zero, abs_neg, abs_of_pos ht] at htri
    linarith
  have hdist : dist O c = 1 := by
    have h := hb 0 (by simpa using hr)
    simp only [frame_zero_zero] at h
    rw [dist_comm] at hc
    exact le_antisymm hc h
  let x := along e (c - O)
  let y := across e (c - O)
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    have h := dist_frame_coordinates O e c he 0 0
    simp only [frame_zero_zero, hdist, one_pow, zero_sub, neg_sq] at h
    exact h.symm
  have hbsq (u : ℝ) (hu : |u| < r) : 1 ≤ (u - x) ^ 2 + y ^ 2 := by
    have h := hb u hu
    have hsq := dist_frame_coordinates O e c he u 0
    change dist (frame O e u 0) c ^ 2 = (u - x) ^ 2 + (0 - y) ^ 2 at hsq
    nlinarith
  have hx : x = 0 := by
    rcases lt_trichotomy x 0 with h | h | h
    · let t := min r (-x) / 2
      have ht : 0 < t := half_pos (lt_min hr (by linarith))
      have htr : t < r := by dsimp [t]; linarith [min_le_left r (-x)]
      have htx : t < -x := by dsimp [t]; linarith [min_le_right r (-x)]
      have hs := hbsq (-t) (by simpa [abs_of_pos ht] using htr)
      nlinarith [mul_pos ht (show 0 < -2 * x - t by linarith)]
    · exact h
    · let t := min r x / 2
      have ht : 0 < t := half_pos (lt_min hr h)
      have htr : t < r := by dsimp [t]; linarith [min_le_left r x]
      have htx : t < x := by dsimp [t]; linarith [min_le_right r x]
      have hs := hbsq t (by simpa [abs_of_pos ht] using htr)
      nlinarith [mul_pos ht (show 0 < 2 * x - t by linarith)]
  have hy0 : 0 ≤ y := by
    by_contra! h
    let t := min r (-y) / 2
    have ht : 0 < t := half_pos (lt_min hr (by linarith))
    have htr : t < r := by dsimp [t]; linarith [min_le_left r (-y)]
    have hty : t < -y := by dsimp [t]; linarith [min_le_right r (-y)]
    have hd := havoid (frame O e 0 (-t))
      ⟨0, by simpa using hr, -t, by linarith, by linarith, rfl⟩
    have hsq := dist_frame_coordinates O e c he 0 (-t)
    change dist (frame O e 0 (-t)) c ^ 2 = (0 - x) ^ 2 + (-t - y) ^ 2 at hsq
    nlinarith [mul_pos ht (show 0 < -2 * y - t by linarith)]
  have hy : y = 1 := by rw [hx] at hxy; nlinarith
  calc
    c = frame O e x y := (frame_coordinates O e c he).symm
    _ = O + perp e := by rw [hx, hy]; simp [frame]

/-- Every open disk containing the basepoint meets either one-sided rectangle. -/
theorem halfPatch_inter_ball {O e c : P} {r : ℝ} (he : ‖e‖ = 1) (hr : 0 < r)
    (hc : dist c O < 1) : ∃ x ∈ halfPatch O e r, dist x c < 1 := by
  by_contra! h
  have ht := tangent_of_avoids_halfPatch he hr hc.le h
  rw [ht, dist_eq_norm, add_sub_cancel_left, norm_perp, he] at hc
  exact lt_irrefl 1 hc

/-- A finite family of one-sided rectangles meets every disk whose closed disk contains
one of the basepoints, provided the tangent disk at each basepoint contains another basepoint. -/
theorem halfPatches_hit {ι : Type*} (p e : ι → P) (he : ∀ i, ‖e i‖ = 1)
    (hnext : ∀ i, ∃ j, dist (p i + perp (e i)) (p j) < 1)
    {r : ℝ} (hr : 0 < r) {c : P} {i : ι} (hc : dist c (p i) ≤ 1) :
    ∃ j, ∃ x ∈ halfPatch (p j) (e j) r, dist x c < 1 := by
  by_contra! h
  have ht := tangent_of_avoids_halfPatch (he i) hr hc (h i)
  obtain ⟨j, hj⟩ := hnext i
  obtain ⟨x, hx, hxc⟩ := halfPatch_inter_ball (he j) hr (ht ▸ hj)
  exact (h j x hx).not_gt hxc

/-- Open neighborhoods of a finite collection of basepoints. -/
def patchNeighborhood {ι : Type*} (p : ι → P) (r : ℝ) : Set P := ⋃ i, ball (p i) r

/-- Compactness extracts a finite encircling cloud from one-sided rectangles. The same cloud
works for both open and closed unit disks. -/
theorem finite_encircling_cloud {ι : Type*} [Finite ι] [Nonempty ι]
    (p e : ι → P) (he : ∀ i, ‖e i‖ = 1)
    (hnext : ∀ i, ∃ j, dist (p i + perp (e i)) (p j) < 1)
    {r : ℝ} (hr : 0 < r) {S : Set P} (hS : ∀ i, halfPatch (p i) (e i) r ⊆ S) :
    ∃ F : Finset P, F.Nonempty ∧ (F : Set P) ⊆ S ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ c y, y ∈ patchNeighborhood p ρ → dist y c ≤ 1 →
        ∃ x ∈ F, dist x c < 1 := by
  classical
  let K : Set P := ⋃ i, closedBall (p i) 1
  have hK : IsCompact K := isCompact_iUnion (fun i => isCompact_closedBall (p i) 1)
  have hcover : K ⊆ ⋃ x ∈ S, ball x 1 := by
    intro c hc
    obtain ⟨i, hi⟩ := mem_iUnion.mp hc
    obtain ⟨j, x, hx, hxc⟩ := halfPatches_hit p e he hnext hr hi
    exact mem_iUnion₂.mpr ⟨x, hS j hx, by simpa [dist_comm] using hxc⟩
  obtain ⟨T, hTS, hTfin, hTcover⟩ := hK.elim_finite_subcover_image
    (fun _ _ => isOpen_ball) hcover
  let F := hTfin.toFinset
  have hFT : (F : Set P) = T := by simp [F]
  have hFcover : K ⊆ ⋃ x ∈ (F : Set P), ball x 1 := by rwa [hFT]
  have hFne : F.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hi : p i ∈ K := mem_iUnion.mpr ⟨i, by simp⟩
    obtain ⟨x, hx, _⟩ := mem_iUnion₂.mp (hFcover hi)
    exact ⟨x, hx⟩
  obtain ⟨ρ, hρ, hthick⟩ := hK.exists_thickening_subset_open
    (isOpen_biUnion fun _ _ => isOpen_ball) hFcover
  refine ⟨F, hFne, by rwa [hFT], ρ, hρ, ?_⟩
  intro c y hy hyc
  obtain ⟨i, hiy⟩ := mem_iUnion.mp hy
  have hcK : c ∈ thickening ρ K := by
    apply mem_thickening_iff.mpr
    refine ⟨c + (p i - y), mem_iUnion.mpr ⟨i, ?_⟩, ?_⟩
    · rw [mem_closedBall, dist_eq_norm]
      have heq : c + (p i - y) - p i = c - y := by abel
      rw [heq, ← dist_eq_norm, dist_comm]
      exact hyc
    · rw [dist_eq_norm]
      have heq : c - (c + (p i - y)) = y - p i := by abel
      rw [heq, ← dist_eq_norm]
      exact hiy
  obtain ⟨x, hx, hxc⟩ := mem_iUnion₂.mp (hthick hcK)
  exact ⟨x, hx, by simpa [mem_ball, dist_comm] using hxc⟩

/-- A cloud that hits disks strictly also encircles for either endpoint convention. -/
theorem encirclesWith_of_strong {K : P → Set P} {F : Finset P} {U : Set P}
    (hinner : ∀ c, ball c 1 ⊆ K c) (houter : ∀ c, K c ⊆ closedBall c 1)
    (h : ∀ c y, y ∈ U → dist y c ≤ 1 → ∃ x ∈ F, dist x c < 1) :
    EncirclesWith K (F : Set P) U := by
  intro c hc
  apply Set.disjoint_left.mpr
  intro y hy hyU
  obtain ⟨x, hx, hxc⟩ := h c y hyU (houter c hy)
  exact Set.disjoint_left.mp hc (hinner c hxc) hx

end Drawable
