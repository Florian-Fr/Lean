module

public import TopComb.RipsOperations.Upper
public import TopComb.OperationStability.Stability

/-!
# Gromov–Hausdorff bounds from the first square

The comparison following Theorems C and D of arXiv:2503.17130.
Applying stability to the image of the degree-one square certifies
a distance of at least π/6. Half the interleaving distance from
reduced homology is at most π/10 in every degree.
-/

@[expose] public section

noncomputable section

open Real Metric GromovHausdorff TauCeti
open TopComb.OperationStability

namespace TopComb.RipsOperations

variable {n : ℕ} {X Y : Type} [MetricSpace X] [MetricSpace Y]

/-- The two round models are nonempty compact metric spaces. -/
theorem round_spaces (P : Projective X n) (B : Bouquet n Y) :
    (Nonempty X ∧ CompactSpace X) ∧ (Nonempty Y ∧ CompactSpace Y) := by
  have h : Nonempty (Surface n) := inferInstance
  refine ⟨⟨h.map (P.coord.symm ∘ RealProjectiveSpace.mk n), P.coord.symm.compactSpace⟩, ?_⟩
  clear P h
  induction B with
  | circle S =>
    exact ⟨(inferInstance : Nonempty (Surface 1)).map S.coord.symm, S.coord.symm.compactSpace⟩
  | @attach j A C W _ _ _ x y _ S G ih =>
    have : CompactSpace A := ih.2
    have : CompactSpace C := S.coord.symm.compactSpace
    refine ⟨⟨G.left x⟩, isCompact_univ_iff.mp ?_⟩
    have eq : Set.univ = Set.range G.left ∪ Set.range G.right :=
      Set.Subset.antisymm (fun w _ => G.cover w) (Set.subset_univ _)
    rw [eq]
    exact (isCompact_range G.isometry_left.continuous).union
      (isCompact_range G.isometry_right.continuous)

/-- Stability and the square obstruction give a lower bound for the extended distance. -/
theorem projective_lower (hn : 2 ≤ n) (P : Projective X n) (B : Bouquet n Y) :
    ENNReal.ofReal (π / 6) ≤ correspondenceEGHDist X Y := by
  rw [show π / 6 = π / 3 / 2 by ring, ENNReal.ofReal_div_of_pos two_pos,
    ENNReal.ofReal_ofNat, ENNReal.div_le_iff (by norm_num) (by norm_num), mul_comm]
  exact (square_distance hn P B).trans (sqOne.image_stability X Y)

/-- The same bound for the real Gromov–Hausdorff distance on compact spaces. -/
theorem projective_ghDist (hn : 2 ≤ n) (P : Projective X n) (B : Bouquet n Y) :
    letI := (round_spaces P B).1.1
    letI := (round_spaces P B).1.2
    letI := (round_spaces P B).2.1
    letI := (round_spaces P B).2.2
    π / 6 ≤ ghDist X Y := by
  obtain ⟨⟨hx, cx⟩, hy, cy⟩ := round_spaces P B
  have h := projective_lower hn P B
  rw [correspondenceEGHDist_eq_ofReal_ghDist] at h
  exact (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ ghDist X Y from dist_nonneg)).mp h

/-- Quantitative separation of the lower bounds from the two stability inequalities. -/
theorem half_distance_comparison (hn : 2 ≤ n) (P : Projective X n) (B : Bouquet n Y) (m : ℕ) :
    dI (homology X m) (homology Y m) / 2 ≤ ENNReal.ofReal (π / 10) ∧
      ENNReal.ofReal (π / 10) < ENNReal.ofReal (π / 6) ∧
      ENNReal.ofReal (π / 6) ≤ dI (squareImage X) (squareImage Y) / 2 := by
  rw [show π / 10 = π / 5 / 2 by ring, show π / 6 = π / 3 / 2 by ring,
    ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
  refine ⟨ENNReal.div_le_div_right (homology_distance (by omega) P B m).1 _,
    ?_, ENNReal.div_le_div_right (square_distance hn P B) _⟩
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_div_of_pos two_pos,
    ← ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  linarith [pi_pos]

end TopComb.RipsOperations
