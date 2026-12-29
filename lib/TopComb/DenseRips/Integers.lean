module

public import TopComb.DenseRips.Lattice
public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith

/-!
# The integer lattice with the taxicab metric

For distances in the integers the open criterion can be applied one gap
at a time. The dimension bound gives the improved threshold of Corollary 4
of Wang and Zhou, arXiv:2406.08664.
-/

@[expose] public section

open Set Module TopComb.Nerve
open scoped ENNReal

namespace TopComb.DenseRips

/-- Real coordinate space with the ℓᵖ norm. -/
abbrev Space (p : ℝ≥0∞) (n : ℕ) := PiLp p fun _ : Fin n => ℝ

/-- The standard integer lattice in the coordinate space. -/
def grid (p : ℝ≥0∞) (n : ℕ) : Set (Space p n) :=
  {x | ∀ i, ∃ z : ℤ, x i = (z : ℝ)}

theorem grid_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    grid p n = affineLattice (PiLp.basisFun p ℝ (Fin n)) 0 := by
  ext x
  simp only [grid, affineLattice, mem_ofPred_eq, sub_zero, Basis.mem_span_iff_repr_mem,
    PiLp.basisFun_repr, Set.mem_range]
  exact forall_congr' fun _ => exists_congr fun _ => eq_comm

theorem grid_locallyFinite (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    LocallyFiniteSites (grid p n) := by
  rw [grid_eq]
  exact locallyFinite_affineLattice _ _

theorem rank_space (p : ℝ≥0∞) (n : ℕ) : finrank ℝ (Space p n) = n := by
  rw [finrank_eq_card_basis (PiLp.basisFun p ℝ (Fin n)), Fintype.card_fin]

theorem grid_round (p : ℝ≥0∞) (n : ℕ) (x : Space p n) :
    ∃ y ∈ grid p n, ∀ i, dist (x i) (y i) ≤ 1 / 2 := by
  let y : Space p n := WithLp.toLp p fun i => (round (x i) : ℝ)
  exact ⟨y, fun i => ⟨round (x i), rfl⟩,
    fun i => by rw [Real.dist_eq]; exact abs_sub_round (x i)⟩

theorem covers_one (n : ℕ) : Covers (grid 1 n) (n / 2 : ℝ) := by
  intro x
  obtain ⟨y, hy, hd⟩ := grid_round 1 n x
  refine ⟨y, hy, ?_⟩
  rw [PiLp.dist_eq_of_L1]
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i)).trans
    (by simp [div_eq_mul_inv])

theorem grid_dist_int {n : ℕ} (x y : grid 1 n) : ∃ m : ℤ, dist x y = (m : ℝ) := by
  choose i hi using x.property
  choose j hj using y.property
  refine ⟨∑ k, |i k - j k|, ?_⟩
  rw [Subtype.dist_eq, PiLp.dist_eq_of_L1, Int.cast_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Real.dist_eq, hi, hj, Int.cast_abs, Int.cast_sub]

/-- The scale Kₙ of Corollary 4. -/
noncomputable def cutoff (n : ℕ) : ℝ := max (n : ℝ) (n * ((n : ℝ) - 1) / 2)

theorem grid_gap {n : ℕ} (m : ℤ) (hm : cutoff n < (m : ℝ) + 1) :
    (∀ r, (m : ℝ) ≤ r → r < (m : ℝ) + 1 →
      ContractibleSpace (Poly (vietorisRipsLe (grid 1 n) r))) ∧
    (∀ r, (m : ℝ) < r → r ≤ (m : ℝ) + 1 →
      ContractibleSpace (Poly (vietorisRipsLt (grid 1 n) r))) := by
  have h := max_lt_iff.mp hm
  have hmn : (n : ℤ) < m + 1 := by exact_mod_cast h.1
  have hmp : 0 ≤ (m : ℝ) := by
    have : 0 ≤ m := by omega
    exact_mod_cast this
  refine gap_contractible (covers_one n) ?_ (by linarith [h.1]) ?_
  · intro x y hxy
    obtain ⟨k, hk⟩ := grid_dist_int x y
    rw [hk] at hxy ⊢
    have hkm : k < m + 1 := by exact_mod_cast hxy
    exact_mod_cast (show k ≤ m by omega)
  · have hj := jung_le_dimension (Space 1 n)
    rw [rank_space] at hj
    refine lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_right hj hmp) _) ?_
    rw [div_mul_eq_mul_div, ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
    nlinarith [h.2]

/-- **Corollary 4 of arXiv:2406.08664.** For the integer lattice in the ℓ¹ metric
the complexes are contractible for scales r > max(n, n(n−1)/2) in the open convention
and for r ≥ max(n, n(n−1)/2) in the closed convention. -/
theorem grid_one (n : ℕ) (r : ℝ) :
    (cutoff n < r → ContractibleSpace (Poly (vietorisRipsLt (grid 1 n) r))) ∧
    (cutoff n ≤ r → ContractibleSpace (Poly (vietorisRipsLe (grid 1 n) r))) := by
  constructor
  · intro hr
    have h := Int.le_ceil r
    have h' := Int.ceil_lt_add_one r
    refine (grid_gap (n := n) (⌈r⌉ - 1) ?_).2 r ?_ ?_ <;> push_cast <;> linarith
  · intro hr
    have h := Int.lt_floor_add_one r
    exact (grid_gap ⌊r⌋ (hr.trans_lt h)).1 r (Int.floor_le r) h

end TopComb.DenseRips
