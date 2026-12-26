module

public import TopComb.Strainers.Dimension

/-!
# Packing and precompactness for finite-dimensional Alexandrov spaces

In an `n`-dimensional Alexandrov space the `n`-dimensional volume of balls is positive and finite
(`TopComb.Strainers.Dimension`). So the packing estimate of `TopComb.AlexandrovVolume` holds in
terms of the dimension (`IsAlexandrov.card_mul_radialVolume_le_of_dimH_eq`), and the family of all
Alexandrov spaces of curvature at least `κ`, dimension at most `n` and diameter at most `D` is
uniformly totally bounded (`uniformlyTotallyBounded_of_dimH_le`). By
`TopComb.MetricConvergence.uniformlyTotallyBounded_iff_isCompact_closure` the classes of these
spaces have a compact closure in the Gromov–Hausdorff space. Compare D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Sections 10.6.2, 10.7 and 10.8.
-/

public section

open Set Filter Metric TopComb.AlexandrovSpaces TopComb.AlexandrovVolume TopComb.MetricConvergence
  MeasureTheory Measure

namespace TopComb.Strainers

section Space

variable {X : Type*} [MetricSpace X] {κ : ℝ} [H : IsAlexandrov κ X] {n : ℕ}

include H

variable (κ) in
/-- **The packing estimate**: if a ball of radius `R` in an `n`-dimensional Alexandrov space of
curvature at least `κ` contains `N` points with pairwise distances at least `ε`, then `N` is at most
the quotient of the volumes of the balls of radii `2R + ε / 2` and `ε / 2` in the `n`-dimensional
space of constant curvature `κ`. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.card_mul_radialVolume_le_of_dimH_eq
    (hn : dimH (univ : Set X) = n) (hn0 : n ≠ 0) {p : X} {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (s : Finset X) (hs : ∀ x ∈ s, dist x p ≤ R)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε ≤ dist x y) :
    s.card * radialVolume κ n (ε / 2) ≤ radialVolume κ n (2 * R + ε / 2) := by
  borelize X
  exact H.card_mul_radialVolume_le κ hn0 one_pos (H.measure_ball_pos κ hn p one_pos).ne'
    (H.measure_ball_lt_top κ hn p 1).ne hR hε s hs hsep

end Space

section Family

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)] {κ D : ℝ} {n : ℕ}
  [h : ∀ i, IsAlexandrov κ (X i)]

include h

/-- **A precompact family**: the Alexandrov spaces of curvature at least `κ`, diameter at most `D`
and dimension `n` are uniformly totally bounded. -/
theorem uniformlyTotallyBounded_of_dimH_eq (hD : ∀ i, ∀ x y : X i, dist x y ≤ D)
    (hn : ∀ i, dimH (univ : Set (X i)) = n) : UniformlyTotallyBounded X := by
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨⟨D, hD⟩, fun ε hε => ⟨1, fun i => ?_⟩⟩
    have := (h i).subsingleton_of_dimH_eq_zero (by simpa using hn i)
    rcases isEmpty_or_nonempty (X i) with hi | ⟨⟨p⟩⟩
    · exact ⟨∅, by simp, fun x => isEmptyElim x⟩
    · exact ⟨{p}, by simp, fun x => ⟨p, by simp, by simp [Subsingleton.elim x p, hε.le]⟩⟩
  let _ : ∀ i, MeasurableSpace (X i) := fun i => borel (X i)
  have : ∀ i, BorelSpace (X i) := fun i => ⟨rfl⟩
  have hX (i : ι) : Nonempty (X i) := by
    by_contra hi
    rw [not_nonempty_iff] at hi
    have := hn i
    rw [univ_eq_empty_iff.2 hi, dimH_empty] at this
    exact hn0 (by exact_mod_cast this.symm)
  refine uniformlyTotallyBounded_of_isAlexandrov (κ := κ) hn0 hD (fun i => ?_) fun i => ?_
  · obtain ⟨p⟩ := hX i
    exact (((h i).measure_ball_pos κ (hn i) p one_pos).trans_le (measure_mono (subset_univ _))).ne'
  · exact ((h i).measure_lt_top_of_isBounded κ (hn i)
      (Metric.isBounded_iff.2 ⟨D, fun x _ y _ => hD i x y⟩)).ne

/-- **A precompact family**: the Alexandrov spaces of curvature at least `κ`, diameter at most `D`
and dimension at most `n` are uniformly totally bounded. -/
theorem uniformlyTotallyBounded_of_dimH_le (hD : ∀ i, ∀ x y : X i, dist x y ≤ D)
    (hn : ∀ i, dimH (univ : Set (X i)) ≤ n) : UniformlyTotallyBounded X := by
  refine ⟨⟨D, hD⟩, fun ε hε => ?_⟩
  have h1 (k : ℕ) : UniformlyTotallyBounded
      fun i : {i // dimH (univ : Set (X i)) = k} => X i :=
    uniformlyTotallyBounded_of_dimH_eq (κ := κ) (n := k) (fun i => hD i) fun i => i.2
  choose N hN using fun k => (h1 k).2 ε hε
  refine ⟨∑ k ∈ Finset.range (n + 1), N k, fun i => ?_⟩
  obtain ⟨k, hk⟩ := ((h i).exists_dimH_eq).resolve_left
    ((hn i).trans_lt (ENNReal.natCast_lt_top n)).ne
  have hkn : k ≤ n := by have := hn i; rw [hk] at this; exact_mod_cast this
  obtain ⟨s, hs, hs'⟩ := hN k ⟨i, hk⟩
  exact ⟨s, hs.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hkn))), hs'⟩

end Family

end TopComb.Strainers
