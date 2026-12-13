module

public import IntersectionPatterns.CyclicGaps
public import TopComb.Kneser.Stable

/-!
# Stable sets are stable on average

Section 6 of arXiv:1607.01003 remarks after the definition of sets that are `t`-stable on
average: "Any `t`-stable set is `t`-stable on average." This file proves the remark for the
library's `s`-stable sets (`TopComb.IsStable`, any two distinct elements at cyclic distance at
least `s`) and nonempty `σ`: `avgStable_of_isStable`.

The proof: a longest gap of `σ` is an arc of `g` vertices missing `σ`; read from the end of that
arc, the elements of `σ` sit at `k` distinct positions in `[g, n - 1]` with consecutive positions
at least `s` apart, so `n - 1 - g ≥ (k - 1) s`, which is `(k - 1)(s - 1) ≤ n - k - g`.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace IntersectionPatterns

/-- `k` natural numbers in `[lo, hi]` that are pairwise at least `s` apart span at least
`(k - 1) s`. -/
theorem card_sub_one_mul_le (S : Finset ℕ) (s lo hi : ℕ) (hne : S.Nonempty)
    (hlo : ∀ a ∈ S, lo ≤ a) (hhi : ∀ a ∈ S, a ≤ hi)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a < b → a + s ≤ b) :
    (S.card - 1) * s + lo ≤ hi := by
  induction S using Finset.strongInduction generalizing hi with
  | H S ih =>
    obtain ⟨M, hM, hMmax⟩ := S.exists_max_image id hne
    by_cases h1 : S.card = 1
    · rw [h1]; simpa using (hlo M hM).trans (hhi M hM)
    have hcard : 2 ≤ S.card := by
      have := hne.card_pos; omega
    set T := S.erase M with hT
    have hTne : T.Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hM]; omega
    obtain ⟨M', hM', hM'max⟩ := T.exists_max_image id hTne
    have hM'S : M' ∈ S := Finset.mem_of_mem_erase hM'
    have hM'ne : M' ≠ M := Finset.ne_of_mem_erase hM'
    have hlt : M' < M := lt_of_le_of_ne (hMmax M' hM'S) hM'ne
    have hrec := ih T (Finset.erase_ssubset hM) hTne (fun a ha => hlo a (Finset.mem_of_mem_erase ha))
      (fun a ha => hM'max a ha) (fun a ha b hb => hsep a (Finset.mem_of_mem_erase ha) b
        (Finset.mem_of_mem_erase hb)) (hi := M')
    have hsepM := hsep M' hM'S M hM hlt
    have hTc : T.card = S.card - 1 := Finset.card_erase_of_mem hM
    rw [hTc] at hrec
    have : (S.card - 1) * s = (S.card - 1 - 1) * s + s := by
      rw [← Nat.succ_mul]; congr 1; omega
    have := hhi M hM
    omega

/-- The library's cyclic distance `(j + n - i) % n` is the forward distance `fwd i j`. -/
theorem fwd_eq_mod {n : ℕ} (i j : Fin n) : fwd i j = (j.val + n - i.val) % n := by
  have hi := i.isLt; have hj := j.isLt
  unfold fwd
  split_ifs with h
  · rw [show j.val + n - i.val = (j.val - i.val) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

/-- Forward distances add along the cycle when the target lies further ahead. -/
theorem fwd_add_fwd {n : ℕ} {x a b : Fin n} (h : fwd x a < fwd x b) :
    fwd x a + fwd a b = fwd x b := by
  have := x.isLt; have := a.isLt; have := b.isLt
  unfold fwd at h ⊢; split_ifs at h ⊢ <;> omega

/-- The largest gap is realized by an arc missing `σ`. -/
theorem exists_disjoint_cycArc_maxGap {m : ℕ} [NeZero m] (σ : Finset (Fin m)) :
    ∃ x : Fin m, Disjoint (cycArc x (maxGap σ)) σ := by
  have hne : ((range (m + 1)).filter fun ℓ => ∃ x : Fin m, Disjoint (cycArc x ℓ) σ).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      ⟨0, Finset.disjoint_left.mpr fun y hy => absurd (mem_cycArc.mp hy) (Nat.not_lt_zero _)⟩⟩⟩
  obtain ⟨ℓ, hℓ, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
  unfold maxGap
  rw [hsup]
  exact (Finset.mem_filter.mp hℓ).2

/-- The largest gap has at most `m` vertices. -/
theorem maxGap_le {m : ℕ} (σ : Finset (Fin m)) : maxGap σ ≤ m := by
  unfold maxGap
  refine Finset.sup_le fun ℓ hℓ => ?_
  have := Finset.mem_range.mp (Finset.mem_filter.mp hℓ).1
  simp only [id]; omega

/-- **Any `t`-stable set is `t`-stable on average** (Section 6 of arXiv:1607.01003), for the
library's `s`-stable sets and nonempty `σ`. -/
theorem avgStable_of_isStable {n s : ℕ} {σ : Finset (Fin n)} (hσ : σ.Nonempty)
    (hs : IsStable s σ) : AvgStable (s : ℚ) σ := by
  obtain ⟨a₀, -⟩ := id hσ
  have : NeZero n := ⟨fun h => by subst h; exact a₀.elim0⟩
  obtain ⟨x, hx⟩ := exists_disjoint_cycArc_maxGap σ
  set g := maxGap σ with hg
  have hgn := maxGap_le σ
  -- the positions of the elements of `σ`, read forward from `x`
  set S := σ.image (fwd x) with hS
  have hinj : Set.InjOn (fwd x) σ := fun a _ b _ h => fwd_inj h
  have hSc : S.card = σ.card := Finset.card_image_of_injOn hinj
  have hlo : ∀ p ∈ S, g ≤ p := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    by_contra h
    exact Finset.disjoint_left.mp hx (mem_cycArc.mpr (by omega)) ha
  have hhi : ∀ p ∈ S, p ≤ n - 1 := by
    intro p hp
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hp
    have := fwd_lt x a; omega
  have hsep : ∀ p ∈ S, ∀ q ∈ S, p < q → p + s ≤ q := by
    intro p hp q hq hpq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    have hab : a ≠ b := fun h => by subst h; exact lt_irrefl _ hpq
    have h1 := hs a ha b hb hab
    rw [← fwd_eq_mod] at h1
    have := fwd_add_fwd hpq
    omega
  have key := card_sub_one_mul_le S s g (n - 1) (hσ.image _) hlo hhi hsep
  rw [hSc] at key
  have hk : 1 ≤ σ.card := hσ.card_pos
  unfold AvgStable
  rw [← hg]
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have key' : ((σ.card - 1 : ℕ) : ℚ) * s + g ≤ ((n - 1 : ℕ) : ℚ) := by exact_mod_cast key
  rw [Nat.cast_sub hk, Nat.cast_sub hn, Nat.cast_one] at key'
  nlinarith

end IntersectionPatterns
