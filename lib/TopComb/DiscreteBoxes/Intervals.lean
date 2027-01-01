module

public import TopComb.DiscreteBoxes.NerveBounds

/-!
# Four intervals

The intervals `[0,2]`, `[1,4]`, `[2,4]`, `[3,4]` illustrate the role of the exponent in
Theorem 3.2 and of individual feasibility in Theorem 1.4 of arXiv:2404.14308.
-/

@[expose] public section

open Finset

namespace TopComb.DiscreteBoxes

private def intervals (i : Fin 4) : Set (Fin 1 → ℝ) :=
  Set.univ.pi fun _ => Set.Icc (i.val : ℝ) (if i = 0 then 2 else 4 : ℝ)

private theorem intervals_box (i : Fin 4) : Piercing.IsIntervalProduct (intervals i) :=
  ⟨_, fun _ => Set.ordConnected_Icc, rfl⟩

private theorem intervals_injective : Function.Injective intervals := by
  have le (i j : Fin 4) (h : intervals j ⊆ intervals i) : i ≤ j := by
    have hj : (fun _ => (j.val : ℝ)) ∈ intervals j := by
      refine Set.mem_univ_pi.2 fun _ => ⟨le_rfl, ?_⟩
      split
      · subst j
        norm_num
      exact_mod_cast (show j.val ≤ 4 by omega)
    have := (Set.mem_univ_pi.1 (h hj) 0).1
    exact_mod_cast this
  exact fun i j h => le_antisymm (le i j h.ge) (le j i h.le)

private theorem three_mem (i : Fin 4) (hi : i ≠ 0) :
    (fun _ => (3 : ℝ)) ∈ intervals i := by
  refine Set.mem_univ_pi.2 fun _ => ⟨?_, ?_⟩
  · exact_mod_cast (show i.val ≤ 3 by omega)
  simp [hi]
  norm_num

/-- For `d = 1`, Theorem 3.2 of arXiv:2404.14308 prints exponent `1/(2d-1) = 1`,
so the stated fraction is `α`. Five of six pairs meet a two-point set but every
subfamily with a common point has size less than `(5/6) · 4`. -/
theorem exists_intervals_fractional_obstruction :
    ∃ (B : Fin 4 → Set (Fin 1 → ℝ)) (S : Set (Fin 1 → ℝ)), S.Finite ∧
      Function.Injective B ∧ (∀ i, Piercing.IsIntervalProduct (B i)) ∧
      (5 / 6 : ℝ) * (4 : ℕ).choose 2 ≤
        {s : Finset (Fin 4) | #s = 2 ∧ ∃ x ∈ S, ∀ v ∈ s, x ∈ B v}.ncard ∧
      ∀ t : Finset (Fin 4), (∃ x ∈ S, ∀ v ∈ t, x ∈ B v) → (#t : ℝ) < 5 / 6 * 4 := by
  let S : Set (Fin 1 → ℝ) := {fun _ => 2, fun _ => 3}
  refine ⟨intervals, S, by simp [S], intervals_injective, intervals_box, ?_, ?_⟩
  · let P : Finset (Finset (Fin 4)) := (univ.powersetCard 2).erase {0, 3}
    have hP : (P : Set (Finset (Fin 4))).ncard = 5 := by
      rw [Set.ncard_coe_finset]
      decide
    refine le_trans (b := ((P : Set (Finset (Fin 4))).ncard : ℝ))
      (by rw [hP]; norm_num [Nat.choose]) (Nat.cast_le.2 (Set.ncard_le_ncard ?_))
    intro s hs
    obtain ⟨hne, hs'⟩ := mem_erase.1 hs
    have h := (mem_powersetCard.1 hs').2
    refine ⟨h, ?_⟩
    by_cases h0 : 0 ∈ s
    · have h3 : 3 ∉ s := fun h3 => hne (eq_of_subset_of_card_le
        (insert_subset h0 (singleton_subset_iff.2 h3)) (by rw [h]; decide)).symm
      refine ⟨fun _ => 2, by simp [S], fun i hi => Set.mem_univ_pi.2 fun _ => ⟨?_, ?_⟩⟩
      · have : i ≠ 3 := fun he => h3 (he ▸ hi)
        exact_mod_cast (show i.val ≤ 2 by omega)
      split <;> norm_num
    exact ⟨fun _ => 3, by simp [S], fun i hi => three_mem i (fun he => h0 (he ▸ hi))⟩
  · rintro t ⟨x, _, hx⟩
    have ht : t ≠ univ := by
      rintro rfl
      have h0 : x 0 ≤ 2 := (Set.mem_univ_pi.1 (hx 0 (mem_univ _)) 0).2
      have h3 : (3 : ℝ) ≤ x 0 := by
        simpa using (Set.mem_univ_pi.1 (hx 3 (mem_univ _)) 0).1
      linarith
    have ht' : #t ≤ 3 := Nat.le_of_lt_succ (by simpa using t.card_lt_iff_ne_univ.2 ht)
    have : (#t : ℝ) ≤ 3 := by exact_mod_cast ht'
    linarith

/-- The individual intersection hypothesis in the piercing form of Theorem 1.4
of arXiv:2404.14308. Three of four intervals contain the unique permitted point,
and the fourth cannot be pierced from the permitted set. -/
theorem exists_intervals_piercing_obstruction :
    ∃ (B : Fin 4 → Set (Fin 1 → ℝ)) (S : Set (Fin 1 → ℝ)),
      Function.Injective B ∧ (∀ i, Piercing.IsIntervalProduct (B i)) ∧
      (∀ s : Finset (Fin 4), #s = 4 → ∃ t ⊆ s, #t = 3 ∧ ∃ x ∈ S, ∀ v ∈ t, x ∈ B v) ∧
      ¬ ∃ N : Set (Fin 1 → ℝ), N ⊆ S ∧ ∀ v, ∃ x ∈ N, x ∈ B v := by
  refine ⟨intervals, {fun _ => 3}, intervals_injective, intervals_box, ?_, ?_⟩
  · intro s hs
    have := s.eq_univ_of_card (by simpa using hs)
    subst s
    exact ⟨univ.erase 0, erase_subset _ _, by decide, _, rfl,
      fun i hi => three_mem i (mem_erase.1 hi).1⟩
  rintro ⟨N, hN, h⟩
  obtain ⟨x, hx, hxB⟩ := h 0
  have h0 : x 0 ≤ 2 := (Set.mem_univ_pi.1 hxB 0).2
  rw [Set.mem_singleton_iff.1 (hN hx)] at h0
  norm_num at h0

end TopComb.DiscreteBoxes
