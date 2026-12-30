module

public import TopComb.TowerSize.Ranks
public import TopComb.TowerBases.Resolving

/-!
# Sharpness of the bound for second relations

Dey–Russold, arXiv:2505.08755, Proposition 48. The family has
`3*m` grades and `2*m²` Hasse edges. The exact counts are independent
of the choice of a minimal resolution of the degree-zero chain module.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerSize

open TopComb.TowerBases

namespace Level

variable {m : ℕ} {k : Type} [Field k] {R : Resolution (chains m k)}

theorem first_total (h : Minimal R) : Nat.card R.rel.Labels = m * (m-1) := by
  rw [← sum_born, sum]
  simp [relation h]

theorem second_total (h : Minimal R) : Nat.card R.syz.Labels = m * (m-1)^2 := by
  rw [← sum_born, sum]
  simp [syzygy h]

/-- The product of the generator count and the Hasse edge count is between
twice and eight times the number of second relations. -/
theorem sharp (h : Minimal R) (hm : 2 ≤ m) :
    2 * Nat.card R.syz.Labels ≤ Nat.card R.graded.Labels * edges (Level m) ∧
    Nat.card R.graded.Labels * edges (Level m) ≤ 8 * Nat.card R.syz.Labels := by
  rw [generators h, hasse, second_total h]
  have h₁ := Nat.pow_le_pow_left (Nat.sub_le m 1) 2
  have h₂ := Nat.pow_le_pow_left (show m ≤ 2*(m-1) by omega) 2
  constructor
  · nlinarith only [Nat.mul_le_mul_left m h₁]
  · nlinarith only [Nat.mul_le_mul_left m h₂]

/-- **Proposition 48.** A one-vertex tower with no edge events realizes the
worst-case order of growth in Theorem 25(2) over every field. -/
theorem proposition48 (k : Type) [Field k] (m : ℕ) (hm : 2 ≤ m) :
    Nat.card (Level m) = 3*m ∧ edges (Level m) = 2*m^2 ∧
    ∃ R : Resolution ((oneVertex m).chains k 0), Minimal R ∧
      Nat.card R.graded.Labels = m ∧ Nat.card R.rel.Labels = m*(m-1) ∧
      Nat.card R.syz.Labels = m*(m-1)^2 ∧
      2 * Nat.card R.syz.Labels ≤ Nat.card R.graded.Labels * edges (Level m) ∧
      Nat.card R.graded.Labels * edges (Level m) ≤ 8 * Nat.card R.syz.Labels := by
  obtain ⟨R,h⟩ := minimal_resolution ((oneVertex m).chains_finite k 0)
  exact ⟨nodes m, hasse m, R,h,generators h,first_total h,second_total h,sharp h hm⟩

end Level

end TopComb.TowerSize
