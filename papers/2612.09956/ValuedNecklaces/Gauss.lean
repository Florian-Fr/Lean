module

public import ValuedNecklaces.Arrangements
public import ValuedNecklaces.Universal

/-!
# Gauss necklaces

Theorem 4.7 of arXiv:2612.09956: a necklace in which each of `k` colors occurs exactly twice has a
flipping sequence of fair bisections with at most `k + 1` cuts. The sequence is given by a
sequence of arrangements of the beads in `k + 2` boxes (`exists_boxPath`): the first part of the
bisection consists of the beads in the boxes of even number. Since `cutNumber` is an infimum,
`theorem_4_7_exists` states the existence of the sequence directly.
-/

@[expose] public section

open Finset TopComb.FairDivision TopComb.Necklace

namespace ValuedNecklaces

variable {X κ : Type*} [LinearOrder X] [DecidableEq κ] {S : Finset X} {lo hi : ℕ}

/-- The arrangements of a sequence and the colors that are moved, indexed by the steps. -/
theorem BoxPath.exists_sequence [Nonempty κ] {b : X → κ} {T : Finset κ} {ρ τ : X → ℕ}
    (h : BoxPath b S lo hi T ρ τ) : ∃ (R : ℕ → X → ℕ) (c : ℕ → κ), R 0 = ρ ∧
      (∀ i ≤ #T, IsArrangement b S lo hi (R i)) ∧
      (∀ i < #T, IsMove b S (c i) (R i) (R (i + 1))) ∧ Set.InjOn c (Set.Iio #T) ∧
      ∀ i < #T, c i ∈ T := by
  induction h with
  | @nil ρ h =>
    exact ⟨fun _ => ρ, fun _ => Classical.arbitrary κ, rfl, fun _ _ => h, by simp, by simp,
      by simp⟩
  | @cons ρ σ τ c T h hm hc hp ih =>
    obtain ⟨R, c', h0, h1, h2, h3, h4⟩ := ih
    rw [card_insert_of_notMem hc]
    refine ⟨fun i => Nat.casesOn i ρ R, fun i => Nat.casesOn i c c', rfl, ?_, ?_, ?_, ?_⟩
    · rintro (_ | i) hi
      · exact h
      · exact h1 i (by omega)
    · rintro (_ | i) hi
      · change IsMove b S c ρ (R 0)
        rwa [h0]
      · exact h2 i (by omega)
    · rintro (_ | i) hi (_ | j) hj hij
      · rfl
      · exact absurd ((show c = c' j from hij) ▸ h4 j (Nat.lt_of_succ_lt_succ hj)) hc
      · exact absurd ((show c' i = c from hij) ▸ h4 i (Nat.lt_of_succ_lt_succ hi)) hc
      · rw [h3 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) hij]
    · rintro (_ | i) hi
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (h4 i (by omega))

/-- **Theorem 4.7** of arXiv:2612.09956: a Gauss necklace, in which every one of the `k` colors
occurs exactly twice, satisfies `cut(N) ≤ k + 1`. -/
theorem theorem_4_7 {n : ℕ} [Fintype κ] (b : Fin n → κ) (hb : ∀ c, #{e | b e = c} = 2) :
    cutNumber b ≤ Fintype.card κ + 1 := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have h : {r | ∃ m x y, IsFairFlippingSequence b r m x y} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨m, x, -⟩
      exact hκ.false (b (x 0))
    rw [cutNumber, h, Nat.sInf_empty]
    exact Nat.zero_le _
  have hsurj : univ.image b = univ := by
    ext c
    obtain ⟨e, he⟩ := card_pos.1 (by rw [hb c]; exact two_pos)
    simpa using ⟨e, (mem_filter.1 he).2⟩
  obtain ⟨ρ, τ, hp⟩ := exists_boxPath (b := b) (Fintype.card κ) univ 0 (by rw [hsurj, card_univ])
    fun e _ => hb (b e)
  obtain ⟨R, c, -, harr, hmove, hinj, -⟩ := hp.exists_sequence
  rw [hsurj, card_univ] at harr hmove hinj
  set k := Fintype.card κ with hk
  have hn : n = 2 * k := by
    have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (f := b) (t := univ)
      fun _ _ => mem_coe.2 (mem_univ _)
    rw [sum_congr rfl fun c _ => hb c, sum_const, card_univ, card_univ, Fintype.card_fin] at h
    rw [h, smul_eq_mul, mul_comm]
  have hkpos : 0 < k := Fintype.card_pos
  -- the two beads that are moved in the step `i`, the first one from a box of even number
  have hpair : ∀ i, ∃ x y : Fin n, i < k → ({e | b e = c i} : Finset (Fin n)) = {x, y} ∧
      R i x % 2 = 0 ∧ R i y % 2 = 1 := by
    intro i
    by_cases hi : i < k
    · obtain ⟨x, y, hxy, hset⟩ := card_eq_two.1 (hb (c i))
      have hx : b x = c i := (mem_filter.1 (hset ▸ mem_insert_self x {y} :
        x ∈ ({e | b e = c i} : Finset (Fin n)))).2
      have hy : b y = c i := (mem_filter.1 (hset ▸ mem_insert_of_mem (mem_singleton_self y) :
        y ∈ ({e | b e = c i} : Finset (Fin n)))).2
      have hpar := (harr i hi.le).parity x (mem_univ _) y (mem_univ _) hxy (hx.trans hy.symm)
      rcases Nat.mod_two_eq_zero_or_one (R i x) with h | h
      · exact ⟨x, y, fun _ => ⟨hset, h, by omega⟩⟩
      · exact ⟨y, x, fun _ => ⟨by rw [hset, pair_comm], by omega, h⟩⟩
    · exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, fun h => absurd h hi⟩
  choose x y hxy using hpair
  have hbx : ∀ i < k, b (x i) = c i := fun i hi => (mem_filter.1 ((hxy i hi).1 ▸
    mem_insert_self (x i) {y i} : x i ∈ ({e | b e = c i} : Finset (Fin n)))).2
  have hby : ∀ i < k, b (y i) = c i := fun i hi => (mem_filter.1 ((hxy i hi).1 ▸
    mem_insert_of_mem (mem_singleton_self _) : y i ∈ ({e | b e = c i} : Finset (Fin n)))).2
  have hmatch : IsFlipMatching k x y := by
    refine ⟨fun i hi j hj h => ?_, fun i hi j hj h => ?_, fun i hi j hj h => ?_⟩
    · exact hinj hi hj (by rw [← hbx i hi, ← hbx j hj, h])
    · exact hinj hi hj (by rw [← hby i hi, ← hby j hj, h])
    · obtain rfl : i = j := hinj hi hj (by rw [← hbx i hi, ← hby j hj, h])
      have := (hxy i hi).2
      rw [h] at this
      omega
  -- a bead changes its box only in the step of its color
  have hstay : ∀ e j, j < k → b e = c j → ∀ i i', i ≤ i' → i' ≤ k → (i' ≤ j ∨ j < i) →
      R i' e = R i e := by
    intro e j hj he i i' hii'
    induction i', hii' using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ l hl ih =>
      intro hlk hjl
      have hne : b e ≠ c l := fun h => by
        have := hinj (Set.mem_Iio.2 hj) (Set.mem_Iio.2 hlk) (he.symm.trans h)
        omega
      rw [((hmove l hlk) e (mem_univ _)).1 hne]
      exact ih (by omega) (by omega)
  have hflip : ∀ e j, j < k → b e = c j → R (j + 1) e % 2 ≠ R j e % 2 := fun e j hj he => by
    have := ((hmove j hj) e (mem_univ _)).2 he
    omega
  have hset : ∀ i ≤ k, ∀ e, e ∈ flipSet k x y i ↔ R i e % 2 = 0 := by
    intro i hi e
    have hcolors : (range k).image c = univ := by
      refine eq_univ_of_card _ ?_
      rw [card_image_of_injOn fun i hi j hj h => hinj (mem_range.1 (mem_coe.1 hi))
        (mem_range.1 (mem_coe.1 hj)) h, card_range]
    obtain ⟨j, hj, hje⟩ := mem_image.1 (hcolors ▸ mem_univ (b e) : b e ∈ (range k).image c)
    have hj := mem_range.1 hj
    have he : e ∈ ({x j, y j} : Finset (Fin n)) :=
      (hxy j hj).1 ▸ mem_filter.2 ⟨mem_univ e, hje.symm⟩
    obtain ⟨-, hx0, hy1⟩ := hxy j hj
    have hval : ∀ e, b e = c j → (i ≤ j → R i e = R j e) ∧ (j < i → R i e = R (j + 1) e) :=
      fun e he => ⟨fun h => (hstay e j hj he i j h hj.le (Or.inl le_rfl)).symm,
        fun h => hstay e j hj he (j + 1) i h hi (Or.inr (Nat.lt_succ_self j))⟩
    rcases mem_insert.1 he with rfl | he
    · rw [hmatch.left_mem_iff hi hj]
      have h1 := hval _ (hbx j hj)
      have h2 := hflip _ j hj (hbx j hj)
      rcases le_or_gt i j with h | h
      · rw [h1.1 h]; omega
      · rw [h1.2 h]; omega
    · obtain rfl := mem_singleton.1 he
      rw [hmatch.right_mem_iff hi hj]
      have h1 := hval _ (hby j hj)
      have h2 := hflip _ j hj (hby j hj)
      rcases le_or_gt i j with h | h
      · rw [h1.1 h]; omega
      · rw [h1.2 h]; omega
  refine Nat.sInf_le ⟨k, x, y, hmatch, hn, (forall_isFair_iff hmatch hn).2 fun i hi => by
    rw [hbx i hi, hby i hi], fun i hi => ?_⟩
  refine numCuts_le_of_monotone (h := R i)
    (fun e e' h => (harr i hi).mono e (mem_univ _) e' (mem_univ _) h)
    (fun e => by simpa using (harr i hi).ge e (mem_univ _)) fun e e' h => ?_
  rw [side, side]
  congr 1
  rw [hset i hi, hset i hi, h]

/-- **Theorem 4.7** of arXiv:2612.09956, existential form: a nonempty Gauss necklace, in which every
one of the `k` colors occurs exactly twice, has a flipping sequence of fair bisections with at most
`k + 1` cuts. -/
theorem theorem_4_7_exists {n : ℕ} [Fintype κ] (hn : 0 < n) (b : Fin n → κ)
    (hb : ∀ c, #{e | b e = c} = 2) :
    ∃ m x y, IsFairFlippingSequence b (Fintype.card κ + 1) m x y :=
  (cutNumber_le_iff hn fun c => by simp [hb c]).1 (theorem_4_7 b hb)

end ValuedNecklaces
