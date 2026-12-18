module

public import GeodesicComplexity.OctaWalk

@[expose] public section

/-! # A short unfolding for arbitrary pairs of points

Choose one zero of each coordinate that changes sign along a shortest path. Consider the
zeros in time order, breaking ties arbitrarily. Folding the path and reflecting the tail at
each selected zero bounds the distance of the unfolded endpoints by the length of the path.
This applies to points on the edges and vertices as well as to face interiors.
-/

noncomputable section

open Set unitInterval

namespace GeodesicComplexity.Octahedron

private lemma geodesic_add (γ : GX Surface) {a b : I} (hab : a ≤ b) :
    dist (γ.1 a) (γ.1 b) + dist (γ.1 b) (γ.1 1) = dist (γ.1 a) (γ.1 1) := by
  obtain ⟨D, hD⟩ := γ.2
  rw [hD, hD, hD, abs_of_nonpos (sub_nonpos.mpr (show (a : ℝ) ≤ b from hab))]
  change D * _ + D * |(b : ℝ) - 1| = D * |(a : ℝ) - 1|
  rw [abs_of_nonpos (sub_nonpos.mpr b.2.2), abs_of_nonpos (sub_nonpos.mpr a.2.2)]
  ring

private lemma order_contacts (γ : GX Surface) (t : Fin 3 → I)
    (S : Finset (Fin 3)) (a : I)
    (ht : ∀ i ∈ S, a ≤ t i ∧ fold (γ.1 (t i)) i = 0) :
    ∃ l : List (Fin 3), l.Nodup ∧ (∀ i, i ∈ l ↔ i ∈ S) ∧
      dist (fold (γ.1 a)) (unfoldList l (fold (γ.1 1))) ≤ dist (γ.1 a) (γ.1 1) := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨[], List.nodup_nil, by simp, dist_fold_le _ _⟩
    obtain ⟨i, hi, hearly⟩ := S.exists_min_image t hS
    obtain ⟨ha, hzero⟩ := ht i hi
    obtain ⟨l, hnd, hl, hd⟩ := ih (S.erase i) (Finset.erase_ssubset hi) (t i) (by
      intro j hj
      have hm := (Finset.mem_erase.mp hj).2
      exact ⟨hearly _ hm, (ht _ hm).2⟩)
    refine ⟨i :: l, List.nodup_cons.mpr ⟨by simp [hl], hnd⟩, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · simp [hj, hi]
      · simp [hj, hl]
    · let z := unfoldList l (fold (γ.1 1))
      have hs : ∑ j, fold (γ.1 (t i)) j = ∑ j, z j := by
        simp only [z, sum_fold, sum_unfoldList]
      have he := dist_bounce i hs
      rw [bounce_fixed hzero] at he
      change dist (fold (γ.1 a)) (bounce i z) ≤ _
      refine (dist_triangle _ (fold (γ.1 (t i))) _).trans ?_
      rw [he, ← geodesic_add γ ha]
      exact add_le_add (dist_fold_le _ _) hd

/-- For the octahedron of Section 3.3 of arXiv:2508.19362 there is an unfolding across the
sign-changing coordinates whose straight length is at most the intrinsic distance. -/
theorem exists_short_order (x y : Surface) :
    ∃ l : List (Fin 3), l.Nodup ∧ (∀ i, i ∈ l ↔ flips x y i) ∧
      dist (fold x) (unfoldList l (fold y)) ≤ dist x y := by
  classical
  obtain ⟨γ, hγ⟩ := exists_geodesic x y
  change (γ.1 0, γ.1 1) = (x, y) at hγ
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hγ
  let S := Finset.univ.filter (flips (γ.1 0) (γ.1 1))
  have hx (i : Fin 3) : ∃ t : I, i ∈ S → fold (γ.1 t) i = 0 := by
    by_cases hi : i ∈ S
    · have hflip := (Finset.mem_filter.mp hi).2
      have hc : Continuous (fun t : I => coord (γ.1 t) i) :=
        (continuous_apply i).comp (continuous_coord.comp γ.1.continuous)
      rcases mul_neg_iff.mp hflip with ⟨h, h'⟩ | ⟨h, h'⟩
      · obtain ⟨t, _, he⟩ := intermediate_value_Icc' (zero_le_one' I) hc.continuousOn
          (show (0 : ℝ) ∈ Icc (coord (γ.1 1) i) (coord (γ.1 0) i) from ⟨h'.le, h.le⟩)
        exact ⟨t, fun _ => fold_zero he⟩
      · obtain ⟨t, _, he⟩ := intermediate_value_Icc (zero_le_one' I) hc.continuousOn
          (show (0 : ℝ) ∈ Icc (coord (γ.1 0) i) (coord (γ.1 1) i) from ⟨h.le, h'.le⟩)
        exact ⟨t, fun _ => fold_zero he⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose t ht using hx
  obtain ⟨l, hnd, hl, hd⟩ := order_contacts γ t S 0 fun i hi => ⟨(t i).2.1, ht _ hi⟩
  exact ⟨l, hnd, by simpa [S] using hl, hd⟩

end GeodesicComplexity.Octahedron
