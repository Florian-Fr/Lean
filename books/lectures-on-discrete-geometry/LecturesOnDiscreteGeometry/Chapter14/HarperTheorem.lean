module

public import TopComb.MeasureConcentration.CubeIsoperimetry

/-!
# Chapter 14: The isoperimetric inequality for the Hamming cube

J. Matoušek, *Lectures on Discrete Geometry*, Section 14.2, p. 335.
-/

public section

open Finset TopComb

open scoped symmDiff

namespace LecturesOnDiscreteGeometry

variable {n : ℕ}

/-- **The neighbourhood of a ball** (p. 335). In `{0, 1}^n` the words at distance at most `t` from
the `r`-ball around `v` form the `(r + t)`-ball around `v`. -/
theorem page_335_ball_neighbourhood (v : Fin n → Bool) (r t : ℕ) :
    ({x | ∃ b, hammingDist b v ≤ r ∧ hammingDist x b ≤ t} : Finset (Fin n → Bool)) =
      ({x | hammingDist x v ≤ r + t} : Finset (Fin n → Bool)) := by
  ext x
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun ⟨b, hb, hx⟩ => ?_, fun h => ?_⟩
  · have := hammingDist_triangle x b v
    omega
  · rcases le_total (hammingDist x v) r with h1 | h1
    · exact ⟨x, h1, by simp⟩
    · obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq h1
      refine ⟨fun i => if i ∈ T then x i else v i, ?_, ?_⟩
      · refine (card_le_card fun i hi => ?_).trans hcard.le
        by_contra hiT
        simp [hiT] at hi
      · have h2 : hammingDist x (fun i => if i ∈ T then x i else v i) ≤
            ((univ.filter fun i => x i ≠ v i) \ T).card := by
          refine card_le_card fun i hi => ?_
          by_cases hiT : i ∈ T
          · simp [hiT] at hi
          · simpa [hiT] using hi
        rw [card_sdiff_of_subset hT, hcard] at h2
        have h3 : hammingDist x v = (univ.filter fun i => x i ≠ v i).card := rfl
        omega

/-- **The isoperimetric inequality for the Hamming cube, Harper's theorem** (p. 335). Let `B` be the
`r`-ball around `v` in `{0, 1}^n`, and let `A ⊆ {0, 1}^n` be a set with `P[A] ≥ P[B]`. Then
`P[A_t] ≥ P[B_t]` for the sets `A_t` and `B_t` of the words at distance at most `t` from `A` and
from `B`. -/
theorem page_335_harper {A : Finset (Fin n → Bool)} (v : Fin n → Bool) {r : ℕ}
    (hA : (({x | hammingDist x v ≤ r} : Finset (Fin n → Bool)).card : ℝ) / 2 ^ n ≤
      (A.card : ℝ) / 2 ^ n) (t : ℕ) :
    (({x | ∃ b, hammingDist b v ≤ r ∧ hammingDist x b ≤ t} : Finset (Fin n → Bool)).card : ℝ) /
        2 ^ n ≤
      (({x | ∃ a ∈ A, hammingDist x a ≤ t} : Finset (Fin n → Bool)).card : ℝ) / 2 ^ n := by
  rw [div_le_div_iff_of_pos_right (by positivity), Nat.cast_le] at hA ⊢
  rw [page_335_ball_neighbourhood]
  exact card_hammingDist_ball_le v hA t

/-- **Harper's theorem for sets of all sizes** (p. 335). The points of the cube are the subsets of a
finite linearly ordered set `S`, and the distance of two sets is the number of elements of their
symmetric difference. Let `𝒜` be an initial segment of the simplicial order. Then no family of
subsets of `S` with at least as many members has a smaller `t`-neighbourhood. -/
theorem page_335_harper_segments {α : Type*} [LinearOrder α] {S : Finset α}
    {𝒜 ℬ : Finset (Finset α)} (hA : IsSimplicialSegment S 𝒜) (hB : ℬ ⊆ S.powerset)
    (hcard : 𝒜.card ≤ ℬ.card) (t : ℕ) :
    (S.powerset.filter fun x => ∃ a ∈ 𝒜, (x ∆ a).card ≤ t).card ≤
      (S.powerset.filter fun x => ∃ b ∈ ℬ, (x ∆ b).card ≤ t).card := by
  have h : ∀ 𝒞 ⊆ S.powerset, S.powerset.filter (fun x => ∃ a ∈ 𝒞, (x ∆ a).card ≤ t) =
      (cubeNeighbourhood S)^[t] 𝒞 := fun 𝒞 h𝒞 => by
    ext x
    rw [mem_filter, mem_powerset, mem_iterate_cubeNeighbourhood h𝒞]
  rw [h 𝒜 hA.1, h ℬ hB]
  exact card_iterate_cubeNeighbourhood_le hA hB hcard t

/-- **Concentration for the cube from Harper's theorem** (p. 335). Let `A ⊆ {0, 1}^n` be a set with
`P[A] ≥ 1/2`. Then `1 - P[A_t] ≤ e^(-2 t² / n)` for every natural number `t`. The exponent is four
times that of Theorem 14.2.3. -/
theorem page_335_cube_sharp {A : Finset (Fin n → Bool)} (hA : 1 / 2 ≤ (A.card : ℝ) / 2 ^ n)
    (t : ℕ) :
    1 - (({x | ∃ a ∈ A, hammingDist x a ≤ t} : Finset (Fin n → Bool)).card : ℝ) / 2 ^ n ≤
      Real.exp (-2 * (t : ℝ) ^ 2 / n) := by
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : 2 ^ n ≤ 2 * A.card := by
    rw [le_div_iff₀ hpos] at hA
    have h2 : (2 : ℝ) ^ n ≤ 2 * A.card := by linarith
    exact_mod_cast h2
  have h2 := card_hammingDist_le_exp h1 t
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Bool)))
    fun x => ∀ a ∈ A, t < hammingDist x a
  simp only [not_forall, not_lt, exists_prop, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at h3
  have h4 : (({x | ∀ a ∈ A, t < hammingDist x a} : Finset (Fin n → Bool)).card : ℝ) +
      ({x | ∃ a ∈ A, hammingDist x a ≤ t} : Finset (Fin n → Bool)).card = 2 ^ n := by
    exact_mod_cast h3
  rw [sub_le_iff_le_add, ← div_self hpos.ne', ← h4, add_div, h4]
  gcongr
  rwa [div_le_iff₀ hpos]

end LecturesOnDiscreteGeometry
