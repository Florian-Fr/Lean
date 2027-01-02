module

public import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
public import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond
public import TopComb.GeometryOfNumbers.LatticePointInequality

/-!
# Minkowski's second theorem for convex bodies that are not symmetric

Let `K` be a compact convex set with interior points in an `n`-dimensional Euclidean space, let `Λ`
be a lattice, and let `λ_1 ≤ ⋯ ≤ λ_n` be the successive minima of `(K - K) / 2` with respect to `Λ`.

* `volume_real_le_halfDifference`: the volume of `K` is at most the volume of `(K - K) / 2`, by the
  Brunn–Minkowski inequality;
* `volume_mul_prod_successiveMin_le`, `le_volume_mul_prod_successiveMin`: **Minkowski's second
  theorem** `2 ^ n / n! ≤ vol K / det Λ * ∏ i, λ_i ≤ 2 ^ n`;
* `ncard_inter_lattice_le_prod_add`: **the bound** `#(K ∩ Λ) ≤ ∏ i, (2 / λ_i + i)`.

## References

* A. Freyer, E. Lucas, *Interpolating between volume and lattice point enumerator with successive
  minima*, Monatshefte für Mathematik 198 (2022), 717–740, (1.2).
* J. Wang, F. Xue, *Bounds for lattice points in terms of volume and successive minima*
  (arXiv:2610.41125), Section 1.
-/

@[expose] public section

open Finset Function MeasureTheory Module
open scoped Pointwise NNReal

namespace TopComb.GeometryOfNumbers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K : Set E} {n : ℕ}

/-- The volume of a compact nonempty set `K` is at most the volume of `(K - K) / 2`. -/
theorem volume_real_le_halfDifference (hc : IsCompact K) (hne : K.Nonempty) :
    volume.real K ≤ volume.real (halfDifference K) := by
  have hc' := isCompact_halfDifference hc
  rcases eq_or_ne (finrank ℝ E) 0 with h0 | h0
  · have := finrank_zero_iff.1 h0
    have h1 (S : Set E) (hS : S.Nonempty) : S = Set.univ :=
      Set.eq_univ_of_forall fun x => by
        obtain ⟨y, hy⟩ := hS
        rwa [Subsingleton.elim x y]
    rw [h1 K hne, h1 (halfDifference Set.univ)]
    exact ⟨_, ⟨0, ⟨0, trivial, 0, trivial, sub_zero _⟩, smul_zero _⟩⟩
  have h1 : (2⁻¹ : ℝ) • K + (2⁻¹ : ℝ) • (-K) = halfDifference K := by
    rw [halfDifference, sub_eq_add_neg, smul_add]
  have h2 := TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le h0 hne hne.neg
    hc.neg.measurableSet.nullMeasurableSet (c := 2⁻¹) (d := 2⁻¹) (by norm_num) (by norm_num)
    (by rw [h1]; exact hc'.measure_lt_top.ne)
  have h3 : volume.real (-K) = volume.real K :=
    congrArg ENNReal.toReal (Measure.measure_neg volume K)
  rw [h1, h3, ← add_mul, show (2⁻¹ + 2⁻¹ : ℝ) = 1 by norm_num, one_mul] at h2
  exact (Real.rpow_le_rpow_iff measureReal_nonneg measureReal_nonneg (by positivity)).1 h2

variable (hc : IsCompact K) (hK : Convex ℝ K) (hi : (interior K).Nonempty) (hn : finrank ℝ E = n)
include hc hK hi hn

/-- **Minkowski's second theorem**, the upper bound: `vol K / det Λ * ∏ i, λ_i ≤ 2 ^ n`. -/
theorem volume_mul_prod_successiveMin_le (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] : volume.real K / ZLattice.covolume Λ *
      ∏ j : Fin n, (successiveMin Λ (halfDifference K) j : ℝ) ≤ 2 ^ n := by
  subst hn
  let C : ConvexBody E := ⟨halfDifference K, convex_halfDifference hK, isCompact_halfDifference hc,
    ⟨0, mem_of_mem_nhds (halfDifference_mem_nhds hi)⟩⟩
  have h1 := ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume Λ volume (K := C)
    fun x hx => by
      obtain ⟨_, ⟨p, hp, q, hq, rfl⟩, rfl⟩ := hx
      exact ⟨q - p, ⟨q, hq, p, hp, rfl⟩, by simp [← smul_neg]⟩
  have h2 (j : Fin (finrank ℝ E)) :
      ZLattice.successiveMin Λ C j = successiveMin Λ (halfDifference K) j :=
    (coe_successiveMin Λ C j).symm
  simp only [h2] at h1
  have h3 := ZLattice.covolume_pos Λ volume
  rw [div_mul_eq_mul_div, div_le_iff₀ h3]
  refine le_trans ?_ h1
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (volume_real_le_halfDifference hc (hi.mono interior_subset))
    (prod_nonneg fun _ _ => NNReal.coe_nonneg _)

/-- **Minkowski's second theorem**, the lower bound: `2 ^ n / n! ≤ vol K / det Λ * ∏ i, λ_i`. -/
theorem le_volume_mul_prod_successiveMin (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] : 2 ^ n / (n.factorial : ℝ) ≤ volume.real K / ZLattice.covolume Λ *
      ∏ j : Fin n, (successiveMin Λ (halfDifference K) j : ℝ) := by
  obtain ⟨A, hA, hV, -, -, ha⟩ := exists_isFullyShifted_reduction hc hK hi hn Λ
  rw [← hV]
  have h1 := hA.sectionVolume_mul_prod_le ∅
  rw [card_empty, Nat.factorial_zero, Nat.cast_one, one_mul, sectionVolume_empty hA.zero_mem,
    one_mul, compl_empty, Fintype.card_fin] at h1
  have hpos (j : Fin n) : (0 : ℝ) < successiveMin Λ (halfDifference K) j := by
    exact_mod_cast successiveMin_halfDifference_pos hc hK hi (j.2.trans_eq hn.symm)
  have h2 : ∏ j : Fin n, (2 / (successiveMin Λ (halfDifference K) j : ℝ)) ≤
      n.factorial * volume.real A :=
    (prod_le_prod₀ (fun j _ => (div_pos two_pos (hpos j)).le) fun j _ => ha j).trans h1
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
    div_le_iff₀ (prod_pos fun j _ => hpos j)] at h2
  rw [div_le_iff₀ (by exact_mod_cast n.factorial_pos)]
  linarith

/-- **The bound for the number of lattice points in terms of the successive minima**:
`#(K ∩ Λ) ≤ ∏ i, (2 / λ_i + i)`. -/
theorem ncard_inter_lattice_le_prod_add (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] : ((K ∩ Λ).ncard : ℝ) ≤
      ∏ j : Fin n, (2 / (successiveMin Λ (halfDifference K) j : ℝ) + (j + 1)) := by
  have hpos (j : Fin n) : (0 : ℝ) < successiveMin Λ (halfDifference K) j := by
    exact_mod_cast successiveMin_halfDifference_pos hc hK hi (j.2.trans_eq hn.symm)
  have h1 : ∏ j : Fin n, (1 + ((j : ℝ) + 1) * successiveMin Λ (halfDifference K) j / 2) =
      (∏ j : Fin n, (successiveMin Λ (halfDifference K) j : ℝ)) *
        ((∏ j : Fin n, (2 / (successiveMin Λ (halfDifference K) j : ℝ) + (j + 1))) / 2 ^ n) := by
    have h2 : (2 : ℝ) ^ n = ∏ _j : Fin n, 2 := by simp
    rw [h2, ← prod_div_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    have := (hpos j).ne'
    field_simp
  refine (ncard_inter_lattice_le hc hK hi hn Λ).trans ?_
  rw [h1, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (volume_mul_prod_successiveMin_le hc hK hi hn Λ)
    (div_nonneg (prod_nonneg fun j _ => ?_) (by positivity))).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have := hpos j
  positivity

end TopComb.GeometryOfNumbers
