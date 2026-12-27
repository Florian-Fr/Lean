module

public import TopComb.Incidences.SzemerediTrotter
public import TopComb.Incidences.UnitDistances
public import TopComb.OrdinaryPoints.PointConfigurations

/-!
# Chapter 4: Incidences, unit distances, distinct distances and ordinary lines

J. Matoušek, *Lectures on Discrete Geometry*, Section 4.1, pp. 41–44.

Lines are affine subspaces of the plane with a direction of dimension one. The bounds have explicit
constants.
-/

public section

open Finset Module

namespace LecturesOnDiscreteGeometry

open scoped Classical in
/-- **Theorem 4.1.1** (p. 41), the upper bound in the theorem of Szemerédi and Trotter. Between `m`
points and `n` lines in the plane there are at most `2^(5/3) (m n)^(2/3) + 4 m + n` incidences. -/
theorem theorem_4_1_1_upper (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hL : ∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) :
    (#{q ∈ P ×ˢ L | q.1 ∈ q.2} : ℝ) ≤
      (2 : ℝ) ^ (5 / 3 : ℝ) * (#P * #L : ℝ) ^ (2 / 3 : ℝ) + 4 * #P + #L :=
  TopComb.Incidences.szemeredi_trotter P L hL

open scoped Classical in
/-- **As many points as lines** (p. 66). Between `n` points and `n` lines in the plane
there are at most `2^(5/3) n^(4/3) + 5 n` incidences. -/
theorem page_66_incidences {n : ℕ} (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hL : ∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) (hP : #P = n) (hLn : #L = n) :
    (#{q ∈ P ×ˢ L | q.1 ∈ q.2} : ℝ) ≤ (2 : ℝ) ^ (5 / 3 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) + 5 * n := by
  have h := theorem_4_1_1_upper P L hL
  have h1 : ((n : ℝ) * n) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (4 / 3 : ℝ) := by
    rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  rw [hP, hLn, h1] at h
  linarith

/-- **Unit distances** (p. 42). Among `n` points in the plane there are at most
`2^(5/3) n^(4/3) + 6 n` unordered pairs of points with distance one. -/
theorem page_42_unit_distances (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    (#{z ∈ P.sym2 | Sym2.lift ⟨dist, dist_comm⟩ z = 1} : ℝ) ≤
      (2 : ℝ) ^ (5 / 3 : ℝ) * (#P : ℝ) ^ (4 / 3 : ℝ) + 6 * #P :=
  TopComb.Incidences.card_distPairs_le P one_pos

/-- **Distinct distances** (p. 42). There is a constant `c > 0` such that any `n ≥ 2` points in the
plane determine at least `c n^(2/3)` different distances. -/
theorem page_42_distinct_distances : ∃ c : ℝ, 0 < c ∧ ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
    2 ≤ #P → c * (#P : ℝ) ^ (2 / 3 : ℝ) ≤ #(P.offDiag.image fun q => dist q.1 q.2) := by
  refine ⟨1 / 40, by norm_num, fun P hP => ?_⟩
  have h := TopComb.Incidences.card_sub_one_le_card_distances_mul P
  unfold TopComb.Incidences.distances at h
  set D : ℝ := (#(P.offDiag.image fun q => dist q.1 q.2) : ℝ)
  have hn : (2 : ℝ) ≤ #P := by exact_mod_cast hP
  set n : ℝ := (#P : ℝ)
  have h1 : (1 : ℝ) ≤ n ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h2 : n ^ (1 / 3 : ℝ) * n ^ (2 / 3 : ℝ) = n := by
    rw [← Real.rpow_add (by linarith)]
    norm_num
  have h3 : (2 : ℝ) ^ (8 / 3 : ℝ) ≤ 8 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (8 / 3 : ℝ) ≤ 3)).trans
      (by norm_num)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have h4 : n / 2 ≤ D * (20 * n ^ (1 / 3 : ℝ)) := by
    refine le_trans (by linarith) (h.trans (mul_le_mul_of_nonneg_left ?_ hD))
    nlinarith
  have h5 : n ^ (1 / 3 : ℝ) * (n ^ (2 / 3 : ℝ)) ≤ n ^ (1 / 3 : ℝ) * (40 * D) := by
    rw [h2]
    linarith
  have h6 := le_of_mul_le_mul_left h5 (by linarith)
  linarith

/-- **Sylvester's problem** (p. 44). If finitely many points in the plane do not all lie on a line,
then some line contains exactly two of them; there are even at least `3 n / 7` such lines for `n`
points. -/
theorem page_44_sylvester {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S.Finite)
    (h : ¬ Collinear ℝ S) :
    (∃ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), finrank ℝ ℓ.direction = 1 ∧
      ((ℓ : Set (EuclideanSpace ℝ (Fin 2))) ∩ S).ncard = 2) ∧
    3 * S.ncard ≤ 7 * {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) |
      finrank ℝ ℓ.direction = 1 ∧ ((ℓ : Set (EuclideanSpace ℝ (Fin 2))) ∩ S).ncard = 2}.ncard := by
  have h1 := TopComb.kelly_moser hS
    (coplanar_of_finrank_eq_two (k := ℝ) S (by simp)) h
  refine ⟨?_, h1⟩
  have h2 : 0 < S.ncard := by
    rw [Set.ncard_pos hS]
    by_contra h3
    exact h (Set.not_nonempty_iff_eq_empty.1 h3 ▸ collinear_empty ℝ _)
  by_contra h3
  rw [show {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) | finrank ℝ ℓ.direction = 1 ∧
    ((ℓ : Set (EuclideanSpace ℝ (Fin 2))) ∩ S).ncard = 2} = ∅ from
      Set.not_nonempty_iff_eq_empty.1 h3, Set.ncard_empty] at h1
  omega

end LecturesOnDiscreteGeometry
