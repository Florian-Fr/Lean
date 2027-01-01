module

public import TopComb.FacetTransversals.OddPolytopes

/-!
# An eight-point profile

Three pentads supplement ten triangles. These sets have transversal number
at least four. The hierarchical lift therefore gives the lower bound of
Theorem 5.7 of arXiv:2407.19693, also for simplicial polytopes.
-/

@[expose] public section

open Finset

namespace TopComb.FacetTransversals

variable {b k : ℕ}

/-- A rational divided difference at integer locations. -/
def rationalDiff (z : Fin b → ℚ) (U : Finset (Fin b)) : ℚ :=
  ∑ i ∈ U, z i / ∏ j ∈ U.erase i, ((i.val : ℚ) - j.val)

theorem cast_rationalDiff (z : Fin b → ℚ) (U : Finset (Fin b)) :
    ↑(rationalDiff z U) =
      difference (fun i : Fin b => (i.val : ℝ)) (fun i => (z i : ℝ)) U := by
  simp [rationalDiff, difference]

theorem local_of_rat {z : Fin b → ℚ} {a : ℚ} {U : Finset (Fin b)}
    (hcard : #U = 3 ∨ #U = 5) (h : a * rationalDiff z U < 0)
    (hp : ∀ i ∉ U, 0 < a *
      (rationalDiff z (insert i U) * ∏ j ∈ U, ((i.val : ℚ) - j.val))) :
    LocalPiece (fun i => (z i : ℝ)) U a := by
  refine ⟨hcard, ?_, fun i hi => ?_⟩
  · rw [← cast_rationalDiff]
    exact_mod_cast h
  rw [← cast_rationalDiff]
  exact_mod_cast hp i hi

/-- Local heights, in order from left to right. -/
def eight : Fin 8 → ℚ := ![-38, 91, -11, -48, -70, -54, -37, -44]

/-- Ten triangles and three five-element sets, with signs. -/
def pieces : List (Finset (Fin 8) × ℚ) :=
  [({0, 1, 2}, 1), ({0, 2, 3}, 1), ({0, 3, 4}, 1), ({1, 2, 3}, -1),
    ({1, 3, 5}, -1), ({1, 5, 6}, -1), ({1, 6, 7}, -1), ({3, 4, 5}, -1),
    ({4, 5, 7}, 1), ({5, 6, 7}, 1), ({0, 2, 4, 5, 6}, 1), ({0, 2, 4, 6, 7}, 1),
    ({2, 3, 4, 6, 7}, 1)]

set_option maxHeartbeats 1200000 in
theorem pieces_valid : ∀ p ∈ pieces, LocalPiece (fun i => (eight i : ℝ)) p.1 p.2 := by
  have h : ∀ p ∈ pieces, (#p.1 = 3 ∨ #p.1 = 5) ∧ p.2 * rationalDiff eight p.1 < 0 ∧
      ∀ i ∉ p.1, 0 < p.2 *
        (rationalDiff eight (insert i p.1) * ∏ j ∈ p.1, ((i.val : ℚ) - j.val)) := by
    decide +kernel
  exact fun p hp => local_of_rat (h p hp).1 (h p hp).2.1 (h p hp).2.2

set_option maxHeartbeats 1200000 in
/-- Every set of fewer than four positions misses one of the listed sets. -/
theorem eight_profile : PieceProfile (fun i => (eight i : ℝ)) 4 := by
  have h : ∀ x y z : Fin 8, ∃ p ∈ pieces, Disjoint p.1 {x, y, z} := by
    decide +kernel
  intro S hS
  obtain ⟨T, hs, _, ht⟩ := exists_subsuperset_card_eq (subset_univ S)
    (show #S ≤ 3 by omega) (by decide)
  obtain ⟨x, y, z, _, _, _, rfl⟩ := card_eq_three.1 ht
  obtain ⟨p, hp, hd⟩ := h x y z
  exact ⟨p.1, p.2, pieces_valid p hp, hd.mono_right hs⟩

/-- The eight-point profile gives ratio at least one half in every odd
dimension at least five. -/
theorem polytopeRatio_odd_half (hk : 2 ≤ k) :
    PolytopeRatioAtLeast (2 * k + 1) (1 / 2) := by
  convert polytopeRatio_of_profile hk (by decide) (by decide) eight_profile using 1
  norm_num

/-- **Dimension five**, Theorem 5.7 of arXiv:2407.19693. -/
theorem sphereRatio_five : SphereRatioAtLeast 5 (1 / 2) :=
  (polytopeRatio_odd_half (k := 2) (by decide)).sphere

end TopComb.FacetTransversals
