module

public import GeodesicComplexity.OctaFold
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

/-! # Realization of the six unfoldings between opposite octahedron faces

Each contact splits off one reflection. The remaining two coordinates at the reflected
endpoint are nonnegative, so a straight segment meets the prescribed side of the triangle.
The argument includes boundary points and allows consecutive contacts to coincide.
-/

noncomputable section

namespace GeodesicComplexity.Octahedron

private theorem split_bounce (i : Fin 3) (x y : Vec)
    (hx : ∀ j, 0 ≤ x j) (hy : 0 ≤ y i) (hpos : ∀ j, j ≠ i → 0 ≤ bounce i y j)
    (hs : (∑ j, x j) = ∑ j, y j) :
    ∃ u : Vec, (∑ j, u j) = (∑ j, x j) ∧ (∀ j, 0 ≤ u j) ∧ u i = 0 ∧
      dist x u + dist u y = dist x (bounce i y) := by
  have hi : bounce i y i ≤ 0 := by simp [bounce_apply, hy]
  have hc : Continuous (fun v : Vec => v i) := PiLp.continuous_apply _ _ _
  obtain ⟨u, hu, he⟩ := (convex_segment x (bounce i y)).isPreconnected.intermediate_value
    (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (bounce i y i) (x i) from ⟨hi, hx i⟩)
  change u i = 0 at he
  have hu' : (∑ j, u j) = ∑ j, x j := by
    obtain ⟨a, b, _, _, hab, rfl⟩ := hu
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_bounce, ← hs, ← add_mul, hab, one_mul]
  refine ⟨u, hu', ?_, he, ?_⟩
  · intro j
    by_cases hj : j = i
    · exact hj.symm ▸ le_of_eq he.symm
    obtain ⟨a, b, ha, hb, _, rfl⟩ := hu
    exact add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hpos j hj))
  · have hd := dist_bounce i (hu'.trans hs)
    rw [bounce_fixed he] at hd
    rw [← hd]
    exact dist_add_dist_of_mem_segment hu

private theorem image_signs (p : Equiv.Perm (Fin 3)) (y : Vec) (hy : ∀ j, 0 ≤ y j) :
    0 ≤ bounce (p 1) (bounce (p 2) y) (p 0) ∧
    (∀ j, j ≠ p 0 → 0 ≤ imagePoint p y j) ∧
    0 ≤ bounce (p 2) y (p 1) ∧
    (∀ j, j ≠ p 1 → 0 ≤ bounce (p 1) (bounce (p 2) y) j) ∧
    (∀ j, j ≠ p 2 → 0 ≤ bounce (p 2) y j) := by
  have h0 := hy (p 0)
  have h1 := hy (p 1)
  have h2 := hy (p 2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [bounce_apply]; linarith
  · intro j
    obtain ⟨i, rfl⟩ := p.surjective j
    fin_cases i <;> simp [imagePoint, bounce_apply] <;> linarith
  · simp [bounce_apply]; linarith
  · intro j
    obtain ⟨i, rfl⟩ := p.surjective j
    fin_cases i <;> simp [bounce_apply] <;> linarith
  · intro j hj
    simpa [bounce_apply, hj] using add_nonneg (hy j) h2

/-- For the six unfoldings of Section 3.3 of arXiv:2508.19362, every prescribed order of
contacts admits a broken line in the folded face with the straight unfolded length. -/
theorem realize (p : Equiv.Perm (Fin 3)) (x y : Vec)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hs : (∑ i, x i) = ∑ i, y i) :
    ∃ u v w : Vec,
      (∑ j, u j) = (∑ j, x j) ∧ (∑ j, v j) = (∑ j, x j) ∧ (∑ j, w j) = (∑ j, x j) ∧
      (∀ j, 0 ≤ u j) ∧ (∀ j, 0 ≤ v j) ∧ (∀ j, 0 ≤ w j) ∧
      u (p 0) = 0 ∧ v (p 1) = 0 ∧ w (p 2) = 0 ∧
      dist x u + dist u v + dist v w + dist w y = dist x (imagePoint p y) := by
  obtain ⟨hi, hi', hj, hj', hk'⟩ := image_signs p y hy
  obtain ⟨u, hu, hpu, hu0, hdu⟩ := split_bounce (p 0) x (bounce (p 1) (bounce (p 2) y))
    hx hi hi' (by rw [sum_bounce, sum_bounce, hs])
  obtain ⟨v, hv, hpv, hv0, hdv⟩ := split_bounce (p 1) u (bounce (p 2) y)
    hpu hj hj' (by rw [sum_bounce, hu, hs])
  obtain ⟨w, hw, hpw, hw0, hdw⟩ := split_bounce (p 2) v y hpv (hy _) hk' (hv.trans (hu.trans hs))
  refine ⟨u, v, w, hu, hv.trans hu, hw.trans (hv.trans hu), hpu, hpv, hpw, hu0, hv0, hw0, ?_⟩
  rw [add_assoc, hdw, add_assoc, hdv, hdu]
  rfl

end GeodesicComplexity.Octahedron
