module

public import TverbergConstraints.MixedRainbow
public import TopComb.Tverberg.AffineColored
public import TopComb.Tverberg.Constraints.Colored

@[expose] public section

/-!
# Type B colored Tverberg partitions

Corollary 8 of arXiv:0911.3512 specializes the mixed-color bound to `ℓ = 0`.
The prime-power case follows from the constraint argument of Theorem 5.4
of arXiv:1401.0690. Each color contributes `2r - 1` vertices to the selected
simplex. Its dimension meets the bound for `k` constraints.
-/

noncomputable section

open Finset TopComb

namespace TverbergConstraints

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

variable {α : Type*} {r d k N : ℕ}

/-- Integral form of the parameter bound in Corollary 8 of arXiv:0911.3512.
It also applies when `k = d + 1`. -/
theorem typeB_parameter :
    ((r : ℤ) - 1) * ((d : ℤ) - k + 1) < k ↔ (r : ℤ) * ((d : ℤ) - k + 1) ≤ d := by
  rw [Int.lt_iff_add_one_le]
  constructor <;> intro h <;> linarith

/-- The ratio in Corollary 8 of arXiv:0911.3512 has positive denominator for `k ≤ d`. -/
theorem typeB_parameter_rat (hk : k ≤ d) :
    ((r : ℤ) - 1) * ((d : ℤ) - k + 1) < k ↔ (r : ℚ) ≤ d / ((d : ℚ) - k + 1) := by
  have hkd : (k : ℚ) ≤ d := by exact_mod_cast hk
  rw [typeB_parameter, le_div_iff₀ (by linarith : 0 < (d : ℚ) - k + 1)]
  exact_mod_cast Iff.rfl

/-- Type B for continuous maps on the whole simplex, by the prime-power
rainbow theorem of arXiv:1401.0690, Section 5. The color classes may have
more than `2r - 1` vertices. -/
theorem typeB_rainbow_simplex (hpp : IsPrimePow r) (col : Fin (N + 1) → Fin k)
    (hlarge : ∀ t, 2 * r - 1 ≤ (univ.filter fun v => col v = t).card)
    (hbound : ((r : ℤ) - 1) * ((d : ℤ) - k + 1) < k)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), IsTvPartition f σ ∧
      ∀ i, Set.InjOn col (σ i : Set (Fin (N + 1))) := by
  obtain ⟨S, hS, hcounts⟩ := exists_subset_color_counts col (fun _ => 2 * r - 1) hlarge
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hS
  have hdeg := (mixed_mass_condition_iff (d := d) (k := k) hpp.two_le 0).mp (by omega)
  rw [add_right_comm d, zero_add, ← hS] at hdeg
  obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S.card ≠ 0)
  obtain ⟨e, he⟩ := simplex_labeling hM
  have hclass (t : Fin k) : (univ.filter fun v => (col ∘ e) v = t).card < 2 * r := by
    have hc := hcounts t
    rw [← he, filter_map, card_map] at hc
    have hr := hpp.two_le
    exact hc.trans_lt (by omega)
  obtain ⟨τ, ht, hrain⟩ := exists_rainbow_tvPartition hpp
    (by omega : (r - 1) * (d + 1 + k) ≤ M) (col ∘ e) hclass (f ∘ pushVert e)
    (hf.comp (continuous_pushVert e).continuousOn fun _ hx => pushVert_mem_Simplex e hx)
  refine ⟨fun i => (τ i).map e, ⟨fun i => (ht.1 i).map,
    fun i j hij => (disjoint_map e).mpr (ht.2.1 i j hij), ht.2.2.push e⟩, ?_⟩
  intro i v hv w hw h
  obtain ⟨v', hv', rfl⟩ := mem_map.mp hv
  obtain ⟨w', hw', rfl⟩ := mem_map.mp hw
  exact congrArg e (hrain i hv' hw' h)

variable [Fintype α]

/-- Affine type B colored Tverberg theorem with the integral bound of Corollary 8
of arXiv:0911.3512 and prime-power multiplicity. Locations may coincide. -/
theorem typeB_rainbow (hpp : IsPrimePow r) (p : α → E d) (col : α → Fin k)
    (hlarge : ∀ t, 2 * r - 1 ≤ (univ.filter fun v => col v = t).card)
    (hbound : ((r : ℤ) - 1) * ((d : ℤ) - k + 1) < k) :
    ∃ A : Fin r → Finset α, (∀ i, (A i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ (∀ i, Set.InjOn col (A i : Set α)) ∧
      (⋂ i, convexHull ℝ (p '' (A i : Set α))).Nonempty := by
  have hr := hpp.two_le
  have hk : 0 < k := by
    by_contra! h
    have hdeg := (mixed_mass_condition_iff (d := d) (k := k) hr 0).mp (by omega)
    simp [Nat.eq_zero_of_le_zero h] at hdeg
  have hpos : (univ : Finset α).card ≠ 0 := by
    have := (hlarge ⟨0, hk⟩).trans (card_le_card (filter_subset _ _))
    omega
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  obtain ⟨e, he⟩ := simplex_labeling hN
  have hclass (t : Fin k) : 2 * r - 1 ≤ (univ.filter fun v => (col ∘ e) v = t).card := by
    have hc := hlarge t
    rw [← he, filter_map, card_map] at hc
    exact hc
  obtain ⟨A, -, hA⟩ := affine_rainbow_hulls univ p col e he
    (typeB_rainbow_simplex hpp (col ∘ e) hclass hbound)
  exact ⟨A, hA⟩

/-- Complete type B rainbow sets to transversals. Each of the `r` sets has
exactly `k` labels, one per color, and the hulls have a common point. -/
theorem typeB_complete (hpp : IsPrimePow r) (p : α → E d) (col : α → Fin k)
    (hlarge : ∀ t, 2 * r - 1 ≤ (univ.filter fun v => col v = t).card)
    (hbound : ((r : ℤ) - 1) * ((d : ℤ) - k + 1) < k) :
    ∃ A : Fin r → Finset α, (∀ i, (A i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ (∀ i, (A i).card = k) ∧
      (∀ i t, ((A i).filter fun v => col v = t).card = 1) ∧
      (⋂ i, convexHull ℝ (p '' (A i : Set α))).Nonempty := by
  classical
  obtain ⟨σ, hne, hdisj, hrain, y, hy⟩ := typeB_rainbow hpp p col hlarge hbound
  have hcard (t : Fin k) : r ≤ (univ.filter fun v => col v = t).card :=
    le_trans (by have := hpp.two_le; omega) (hlarge t)
  obtain ⟨A, hsub, hd, hA⟩ := exists_rainbow_completion col hcard σ hrain hdisj
  refine ⟨A, fun i => (hne i).mono (hsub i), hd, ?_, hA, y, Set.mem_iInter.mpr fun i => ?_⟩
  · intro i
    rw [card_eq_sum_card_fiberwise (f := col) (t := univ) (fun _ _ => mem_univ _)]
    simp [hA]
  · exact convexHull_mono (Set.image_mono (show (σ i : Set α) ⊆ A i from hsub i))
      (Set.mem_iInter.mp hy i)

end TverbergConstraints
