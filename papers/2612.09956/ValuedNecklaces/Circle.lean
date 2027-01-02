module

public import ValuedNecklaces.Defs
public import ValuedNecklaces.Windows
public import Mathlib.Algebra.Order.Interval.Finset.Basic

/-!
# From the circle to the line

Corollary 4.2 and the reduction in Section 5 of arXiv:2612.09956. The beads `0, …, n - 1` of a
necklace are the residues modulo `n`, and `residue hn j` is the bead of the natural number `j`. A
division of the numbers `p, …, p + 3 m - 1` into two sets of `m` consecutive numbers and the rest
gives a division of `3 m` beads with at most four cuts (`exists_three_arcs`).
-/

@[expose] public section

noncomputable section

open Finset TopComb.FairDivision TopComb.Necklace

namespace ValuedNecklaces

variable {n m p g : ℕ}

/-- The bead `j mod n` of a necklace with `n` beads. -/
def residue (hn : 0 < n) (j : ℕ) : Fin n := ⟨j % n, Nat.mod_lt j hn⟩

theorem residue_add (hn : 0 < n) (j : ℕ) : residue hn (j + n) = residue hn j :=
  Fin.ext (Nat.add_mod_right j n)

theorem injOn_residue (hn : 0 < n) (p : ℕ) : Set.InjOn (residue hn) (Ico p (p + n)) := by
  intro i hi j hj hij
  have hi := mem_Ico.1 (mem_coe.1 hi)
  have hj := mem_Ico.1 (mem_coe.1 hj)
  have h1 : i % n = j % n := congrArg Fin.val hij
  rcases le_total i j with h2 | h2
  · have h4 := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' h2).1 h1) (by omega)
    omega
  · have h4 := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' h2).1 h1.symm) (by omega)
    omega

theorem exists_residue_eq (hn : 0 < n) (p : ℕ) (x : Fin n) :
    ∃ j ∈ Ico p (p + n), residue hn j = x := by
  have h : image (residue hn) (Ico p (p + n)) = univ := by
    refine eq_univ_of_card _ ?_
    rw [card_image_of_injOn (injOn_residue hn p), Nat.card_Ico, Fintype.card_fin]
    omega
  simpa only [mem_image] using (h ▸ mem_univ x : x ∈ image (residue hn) (Ico p (p + n)))

/-- The number in `{p, …, p + n - 1}` whose residue is the bead `x`. -/
def lift (hn : 0 < n) (p : ℕ) (x : Fin n) : ℕ := (exists_residue_eq hn p x).choose

theorem lift_mem (hn : 0 < n) (p : ℕ) (x : Fin n) : lift hn p x ∈ Ico p (p + n) :=
  (exists_residue_eq hn p x).choose_spec.1

theorem residue_lift (hn : 0 < n) (p : ℕ) (x : Fin n) : residue hn (lift hn p x) = x :=
  (exists_residue_eq hn p x).choose_spec.2

theorem lift_residue (hn : 0 < n) {j : ℕ} (hj : j ∈ Ico p (p + n)) :
    lift hn p (residue hn j) = j :=
  injOn_residue hn p (mem_coe.2 (lift_mem hn p _)) (mem_coe.2 hj) (residue_lift hn p _)

theorem lift_zero (hn : 0 < n) (x : Fin n) : lift hn 0 x = x := by
  have h1 : residue hn x = x := Fin.ext (Nat.mod_eq_of_lt x.2)
  have h2 := lift_residue (p := 0) hn (j := x) (mem_Ico.2 ⟨Nat.zero_le _, by omega⟩)
  rwa [h1] at h2

/-! ### Values of sets of residues -/

section Image

variable {X Y : Type*} [DecidableEq Y] {f : X → Y} {S : Finset X}

theorem maxValue_image (v : Y → ℝ) : maxValue v (S.image f) = maxValue (fun x => v (f x)) S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [image_empty, maxValue_empty, maxValue_empty]
  · rw [maxValue, maxValue, dite_eq_left hS, dite_eq_left (hS.image f), sup'_image]
    rfl

theorem lowValue_image (v : Y → ℝ) (hf : Set.InjOn f S) :
    lowValue v (S.image f) = lowValue (fun x => v (f x)) S := by
  rw [lowValue, lowValue, maxValue_image, sum_image hf]

end Image

theorem window_add (q n : ℕ) : window m (q + n) = (window m q).image (· + n) := by
  rw [window, window, image_add_right_Ico]
  congr 1
  omega

theorem sum_window_add {c : ℕ → ℝ} (hper : ∀ i, c (i + n) = c i) (q : ℕ) :
    ∑ i ∈ window m (q + n), c i = ∑ i ∈ window m q, c i := by
  rw [window_add, sum_image fun _ _ _ _ h => Nat.add_right_cancel h]
  exact sum_congr rfl fun i _ => hper i

theorem lowValue_window_add {c : ℕ → ℝ} (hper : ∀ i, c (i + n) = c i) (q : ℕ) :
    lowValue c (window m (q + n)) = lowValue c (window m q) := by
  rw [window_add, lowValue_image c fun _ _ _ _ h => Nat.add_right_cancel h]
  exact congrArg (lowValue · _) (funext hper)

/-! ### Divisions of the circle -/

section Divisions

variable {ι : Type*} [DecidableEq ι] {ℓ : ℕ → ι} {S : ι → Finset ℕ}

/-- The bundles of the division of the residues that is given by a division `ℓ` of the numbers
`p, …, p + n - 1` into the sets `S i`. -/
theorem bundle_lift (hn : 0 < n) (hS : ∀ i j, j ∈ S i ↔ j ∈ Ico p (p + n) ∧ ℓ j = i) (i : ι) :
    bundle (fun x => ℓ (lift hn p x)) i = (S i).image (residue hn) := by
  ext x
  rw [mem_bundle, mem_image]
  constructor
  · exact fun h => ⟨lift hn p x, (hS i _).2 ⟨lift_mem hn p x, h⟩, residue_lift hn p x⟩
  · rintro ⟨j, hj, rfl⟩
    rw [lift_residue hn ((hS i j).1 hj).1]
    exact ((hS i j).1 hj).2

/-- The division of the residues has sets with the same numbers of elements and the same values. -/
theorem card_isEF1_lift (hn : 0 < n) (hS : ∀ i j, j ∈ S i ↔ j ∈ Ico p (p + n) ∧ ℓ j = i)
    (a : Fin n → ℝ) (hEF : IsEF1 (fun i => a (residue hn i)) S) :
    (∀ i, #(bundle (fun x => ℓ (lift hn p x)) i) = #(S i)) ∧
      IsEF1 a (bundle fun x => ℓ (lift hn p x)) := by
  have hinj : ∀ i, Set.InjOn (residue hn) (S i) := fun i =>
    (injOn_residue hn p).mono fun j hj => mem_coe.2 ((hS i j).1 (mem_coe.1 hj)).1
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · rw [bundle_lift hn hS, card_image_of_injOn (hinj i)]
  · rw [bundle_lift hn hS, bundle_lift hn hS, lowValue_image a (hinj j), sum_image (hinj i)]
    exact hEF i j

end Divisions

theorem card_windowCompl (hg : g ≤ m) : #(windowCompl m p g) = m := by
  rw [windowCompl, window, card_sdiff_of_subset (Ico_subset_Ico (by omega) (by omega)),
    Nat.card_Ico, Nat.card_Ico]
  omega

theorem card_window : #(window m p) = m := by
  rw [window, Nat.card_Ico]
  omega

/-- **Two arcs and the rest** (Section 5 of arXiv:2612.09956): let the numbers `p, …, p + 3 m - 1`
be divided into the sets `{p, …, p + m - 1}`, `{p + m + g, …, p + 2 m + g - 1}` and the rest. If
these sets are envy-free up to one term, then the corresponding division of the residues modulo `3
m` has at most four cuts. -/
theorem exists_three_arcs (hn : 0 < 3 * m) (a : Fin (3 * m) → ℝ) (hg : g ≤ m)
    (hEF : IsEF1 (fun i => a (residue hn i))
      ![window m p, window m (p + m + g), windowCompl m (p + m) g]) :
    ∃ P : Fin (3 * m) → Fin 3, (∀ i, #(bundle P i) = m) ∧ IsEF1 a (bundle P) ∧ numCuts P ≤ 4 := by
  let ℓ : ℕ → Fin 3 := fun j => if j ∈ window m p then 0 else
    if j ∈ window m (p + m + g) then 1 else 2
  have hS : ∀ i j, j ∈ ![window m p, window m (p + m + g), windowCompl m (p + m) g] i ↔
      j ∈ Ico p (p + 3 * m) ∧ ℓ j = i := by
    refine Fin.forall_fin_succ.2 ⟨fun j => ?_, Fin.forall_fin_two.2 ⟨fun j => ?_, fun j => ?_⟩⟩
    · change j ∈ window m p ↔ _
      simp only [ℓ, mem_window, mem_Ico]
      split_ifs <;> simp <;> omega
    · change j ∈ window m (p + m + g) ↔ _
      simp only [ℓ, mem_window, mem_Ico]
      split_ifs <;> simp <;> omega
    · change j ∈ windowCompl m (p + m) g ↔ _
      simp only [ℓ, mem_window, mem_windowCompl, mem_Ico]
      split_ifs <;> simp <;> omega
  obtain ⟨h1, h2⟩ := card_isEF1_lift hn hS a hEF
  refine ⟨_, fun i => (h1 i).trans ?_, h2, ?_⟩
  · revert i
    exact Fin.forall_fin_succ.2 ⟨card_window, Fin.forall_fin_two.2
      ⟨card_window, card_windowCompl hg⟩⟩
  let C : Finset ℕ := ({p, p + m, p + m + g, p + 2 * m + g} : Finset ℕ).image (· % (3 * m))
  refine (numCuts_le_of_forall C fun i hi hiC => ?_).trans (card_image_le.trans card_le_four)
  have hi' : i < 3 * m := by omega
  have h1 := lift_mem hn p ⟨i, hi'⟩
  have h2 : lift hn p ⟨i, hi'⟩ % (3 * m) = i := congrArg Fin.val (residue_lift hn p ⟨i, hi'⟩)
  set j := lift hn p ⟨i, hi'⟩
  have h3 : (j + 1) % (3 * m) = i + 1 := by
    rw [Nat.add_mod, h2, Nat.mod_eq_of_lt (by omega : 1 < 3 * m), Nat.mod_eq_of_lt hi]
  have h4 : ∀ q ∈ ({p, p + m, p + m + g, p + 2 * m + g} : Finset ℕ), j + 1 ≠ q :=
    fun q hq h => hiC (mem_image.2 ⟨q, hq, h ▸ h3⟩)
  have h5 : j + 1 ≠ p + 3 * m := fun h => hiC (mem_image.2 ⟨p, by simp, by
    rw [← h3, h, Nat.add_mod_right]⟩)
  rw [mem_Ico] at h1
  have h6 : lift hn p ⟨i + 1, hi⟩ = j + 1 := by
    have h7 : residue hn (j + 1) = ⟨i + 1, hi⟩ := Fin.ext h3
    rw [← h7]
    exact lift_residue hn (mem_Ico.2 ⟨by omega, by omega⟩)
  have e1 := h4 p (by simp)
  have e2 := h4 (p + m) (by simp)
  have e3 := h4 (p + m + g) (by simp)
  have e4 := h4 (p + 2 * m + g) (by simp)
  change ℓ j = ℓ (lift hn p ⟨i + 1, hi⟩)
  rw [h6]
  simp only [ℓ, mem_window]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- **Corollary 4.2** of arXiv:2612.09956: for a sequence of `2 m` nonnegative numbers there is a
`g ≤ m` such that the interval `{g, …, g + m - 1}` and its complement are envy-free up to one term.
This is a fair bisection with at most two cuts of a necklace with `2 m` beads of one color. -/
theorem corollary_4_2 (m : ℕ) (a : Fin (2 * m) → ℝ) (ha : 0 ≤ a) :
    ∃ g ≤ m, ∃ P : Fin (2 * m) → Fin 2,
      (∀ x, P x = 0 ↔ (x : ℕ) ∈ Ico g (g + m)) ∧ (∀ i, #(bundle P i) = m) ∧
        IsEF1 a (bundle P) ∧ numCuts P ≤ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h : ∀ B : Finset (Fin (2 * 0)), B = ∅ := fun B => by
      ext x; exact absurd x.2 (by omega)
    refine ⟨0, le_rfl, fun _ => 0, fun x => absurd x.2 (by omega),
      fun i => by rw [h (bundle _ i), card_empty], fun i j => ?_, ?_⟩
    · rw [h (bundle _ i), h (bundle _ j), lowValue, maxValue_empty, sum_empty, sub_zero]
    · rw [numCuts, h (filter _ _), card_empty]; omega
  have hn : 0 < 2 * m := by omega
  have hc : 0 ≤ fun i => a (residue hn i) := fun i => ha _
  obtain ⟨g, hg, hEF⟩ := lemma_4_1 hc (isFlipMatching_window m 0)
  rw [flipSet_window hg, flipSet_windowCompl hg] at hEF
  let ℓ : ℕ → Fin 2 := fun j => if j ∈ window m (0 + g) then 0 else 1
  have hS : ∀ i j, j ∈ ![window m (0 + g), windowCompl m 0 g] i ↔
      j ∈ Ico 0 (0 + 2 * m) ∧ ℓ j = i := by
    refine Fin.forall_fin_two.2 ⟨fun j => ?_, fun j => ?_⟩
    · change j ∈ window m (0 + g) ↔ _
      simp only [ℓ, mem_window, mem_Ico]
      split_ifs <;> simp <;> omega
    · change j ∈ windowCompl m 0 g ↔ _
      simp only [ℓ, mem_window, mem_windowCompl, mem_Ico]
      split_ifs <;> simp <;> omega
  obtain ⟨h1, h2⟩ := card_isEF1_lift hn hS a hEF
  refine ⟨g, hg, _, fun x => ?_, fun i => (h1 i).trans ?_, h2, ?_⟩
  · simp only [ℓ, lift_zero, mem_window, mem_Ico]
    split_ifs <;> simp <;> omega
  · revert i
    exact Fin.forall_fin_two.2 ⟨card_window, card_windowCompl hg⟩
  · refine (numCuts_le_of_forall {g, g + m} fun i hi hiC => ?_).trans card_le_two
    rw [mem_insert, mem_singleton, not_or] at hiC
    simp only [ℓ, lift_zero, mem_window]
    split_ifs <;> first | rfl | (exfalso; omega)

end ValuedNecklaces
