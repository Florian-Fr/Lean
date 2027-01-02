module

public import ValuedNecklaces.Universal
public import ValuedNecklaces.Windows

/-!
# Bracelets

Proposition 4.6 of arXiv:2612.09956: a necklace with `2 m` beads has a flipping sequence of fair
bisections with at most `r` cuts if and only if its beads can be arranged in a bracelet such that
every circular interval of `m` beads is a part of a fair bisection with at most `r` cuts. A bracelet
is a sequence `z` of beads with the period `2 m` in which `z 0, …, z (2 m - 1)` are different.
-/

@[expose] public section

noncomputable section

open Finset TopComb.FairDivision TopComb.Necklace

namespace ValuedNecklaces

variable {n m r : ℕ} {κ : Type*} [DecidableEq κ] {b : Fin n → κ}

/-- **The family `𝓕_{N,r}`** (Section 4.4 of arXiv:2612.09956): the sets of beads that are a part
of a fair bisection with at most `r` cuts. -/
def IsPart (b : Fin n → κ) (r : ℕ) (A : Finset (Fin n)) : Prop :=
  ∃ p : Fin n → Fin 2, IsFair b p ∧ numCuts p ≤ r ∧ ∃ i, bundle p i = A

theorem numCuts_side_compl (A : Finset (Fin n)) : numCuts (side Aᶜ) = numCuts (side A) := by
  have h : side Aᶜ = (Equiv.swap 0 1) ∘ side A := by
    funext e
    simp only [side, Function.comp_apply, mem_compl]
    split_ifs <;> simp_all
  rw [h, numCuts_comp (Equiv.injective _)]

theorem isFair_side_compl {A : Finset (Fin n)} : IsFair b (side Aᶜ) ↔ IsFair b (side A) := by
  rw [isFair_side_iff, isFair_side_iff, compl_compl]
  exact forall_congr' fun c => eq_comm

theorem isPart_iff {A : Finset (Fin n)} :
    IsPart b r A ↔ IsFair b (side A) ∧ numCuts (side A) ≤ r := by
  constructor
  · rintro ⟨p, h1, h2, i, rfl⟩
    have h3 : bundle p 1 = (bundle p 0)ᶜ := by rw [← bundle_side_one, side_bundle_zero]
    revert i
    rw [Fin.forall_fin_two, h3, isFair_side_compl, numCuts_side_compl, side_bundle_zero]
    exact ⟨⟨h1, h2⟩, h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, h1, h2, 0, bundle_side_zero A⟩

theorem flipSet_comp {X Y : Type*} [DecidableEq X] [DecidableEq Y] (z : X → Y) (x y : ℕ → X)
    (i : ℕ) : flipSet m (fun j => z (x j)) (fun j => z (y j)) i = (flipSet m x y i).image z := by
  rw [flipSet, flipSet, image_union, image_image, image_image]
  rfl

/-- **Proposition 4.6** of arXiv:2612.09956: `cut(N) ≤ r` if and only if the beads of `N` can be
arranged in a bracelet `z 0, …, z (2 m - 1)`, with indices modulo `2 m`, such that every circular
interval `{z j, …, z (j + m - 1)}` is a part of a fair bisection with at most `r` cuts. -/
theorem proposition_4_6 (hm : 0 < m) (hn : n = 2 * m) (hb : ∀ c, 2 ∣ #{e | b e = c}) :
    cutNumber b ≤ r ↔ ∃ z : ℕ → Fin n, (∀ j, z (j + 2 * m) = z j) ∧
      Set.InjOn z (Set.Iio (2 * m)) ∧ ∀ j, IsPart b r ((Ico j (j + m)).image z) := by
  rw [cutNumber_le_iff (by omega) hb]
  constructor
  · rintro ⟨m', x, y, h⟩
    obtain rfl : m' = m := by have := h.card; omega
    let z : ℕ → Fin n := fun j => if j % (2 * m') < m' then x (j % (2 * m')) else
      y (j % (2 * m') - m')
    have hz : ∀ j, z (j + 2 * m') = z j := fun j => by simp only [z, Nat.add_mod_right]
    have hzx : ∀ j < m', z j = x j := fun j hj => by
      simp only [z, Nat.mod_eq_of_lt (by omega : j < 2 * m'), ite_eq_left hj]
    have hzy : ∀ j < m', z (m' + j) = y j := fun j hj => by
      simp only [z, Nat.mod_eq_of_lt (by omega : m' + j < 2 * m')]
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    -- the circular intervals are the sets of the flipping sequence
    have hset : ∀ i ≤ m', (Ico i (i + m')).image z = flipSet m' x y i := by
      intro i hi
      ext e
      rw [mem_image, mem_flipSet]
      constructor
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨h1, h2⟩ := mem_Ico.1 hj
        rcases lt_or_ge j m' with h3 | h3
        · exact Or.inr ⟨j, h1, h3, (hzx j h3).symm⟩
        · refine Or.inl ⟨j - m', by omega, ?_⟩
          rw [← hzy _ (by omega), Nat.add_sub_cancel' h3]
      · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, hjm, rfl⟩)
        · exact ⟨m' + j, mem_Ico.2 ⟨by omega, by omega⟩, hzy j (by omega)⟩
        · exact ⟨j, mem_Ico.2 ⟨hj, by omega⟩, hzx j hjm⟩
    have hset' : ∀ i ≤ m', (Ico (m' + i) (m' + i + m')).image z = flipSet m' y x i := by
      intro i hi
      ext e
      rw [mem_image, mem_flipSet]
      constructor
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨h1, h2⟩ := mem_Ico.1 hj
        rcases lt_or_ge j (2 * m') with h3 | h3
        · refine Or.inr ⟨j - m', by omega, by omega, ?_⟩
          rw [← hzy _ (by omega), Nat.add_sub_cancel' (by omega)]
        · refine Or.inl ⟨j - 2 * m', by omega, ?_⟩
          rw [← hzx _ (by omega), ← hz, Nat.sub_add_cancel h3]
      · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, hjm, rfl⟩)
        · exact ⟨j + 2 * m', mem_Ico.2 ⟨by omega, by omega⟩, by rw [hz, hzx j (by omega)]⟩
        · exact ⟨m' + j, mem_Ico.2 ⟨by omega, by omega⟩, hzy j hjm⟩
    have hper : ∀ j, (Ico (j + 2 * m') (j + 2 * m' + m')).image z = (Ico j (j + m')).image z := by
      intro j
      rw [show j + 2 * m' + m' = j + m' + 2 * m' by ring, ← image_add_right_Ico, image_image]
      exact image_congr fun i _ => hz i
    refine ⟨z, hz, fun i hi j hj hij => ?_, fun j => ?_⟩
    · have hi : i < 2 * m' := hi
      have hj : j < 2 * m' := hj
      have hcase : ∀ i < 2 * m', i < m' ∧ z i = x i ∨ m' ≤ i ∧ z i = y (i - m') := fun i hi => by
        rcases lt_or_ge i m' with h3 | h3
        · exact Or.inl ⟨h3, hzx i h3⟩
        · exact Or.inr ⟨h3, by rw [← hzy _ (by omega), Nat.add_sub_cancel' h3]⟩
      rcases hcase i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hcase j hj with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        rw [h2, h4] at hij
      · exact h.matching.left h1 h3 hij
      · exact absurd hij (h.matching.ne i h1 _ (by omega))
      · exact absurd hij.symm (h.matching.ne j h3 _ (by omega))
      · have := h.matching.right (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) hij
        omega
    · induction j using Nat.strong_induction_on with
      | _ j ih =>
        rcases lt_or_ge j (2 * m') with h1 | h1
        · rw [isPart_iff]
          rcases lt_or_ge j m' with h2 | h2
          · rw [hset j h2.le]
            exact ⟨h.fair j h2.le, h.cuts j h2.le⟩
          · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h2
            have hi : i ≤ m' := by omega
            rw [hset' i hi, ← compl_flipSet h.matching h.card hi, isFair_side_compl,
              numCuts_side_compl]
            exact ⟨h.fair i hi, h.cuts i hi⟩
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
          rw [hper]
          exact ih i (by omega)
  · rintro ⟨z, -, hinj, hz⟩
    have hmatch : IsFlipMatching m (fun j => z (0 + j)) fun j => z (0 + m + j) := by
      refine ⟨fun i hi j hj h => ?_, fun i hi j hj h => ?_, fun i hi j hj h => ?_⟩
      · have hi := Set.mem_Iio.1 hi
        have hj := Set.mem_Iio.1 hj
        have := hinj (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) h
        omega
      · have hi := Set.mem_Iio.1 hi
        have hj := Set.mem_Iio.1 hj
        have := hinj (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) h
        omega
      · have := hinj (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) h
        omega
    have hpart : ∀ i ≤ m,
        IsFair b (side (flipSet m (fun j => z (0 + j)) (fun j => z (0 + m + j)) i)) ∧
        numCuts (side (flipSet m (fun j => z (0 + j)) (fun j => z (0 + m + j)) i)) ≤ r := by
      intro i hi
      rw [flipSet_comp z, flipSet_window hi, zero_add]
      exact isPart_iff.1 (hz i)
    exact ⟨m, _, _, hmatch, hn, fun i hi => (hpart i hi).1, fun i hi => (hpart i hi).2⟩

end ValuedNecklaces
