module

public import TopComb.ColourfulDepth.Counting
public import Mathlib.Tactic.Choose

/-!
# Lower bound for the number of edges of an octahedral system

For each remaining covered colour choose one piece covering it. Among the chosen
pieces, distinct single-colour pieces cover distinct colours. The link count
for these pieces therefore uses the coordinate projection estimate.
-/

@[expose] public section
noncomputable section
namespace TopComb.ColourfulDepth
open Finset Function
open scoped Classical

variable {n : ℕ} {f : System n} {i a : Fin n} {s : Finset (Fin n)}

/-- Covered colours, counting at least two in a piece with at least `2n` edges. -/
def weight (f : System n) : ℕ :=
  if size f < 2 * n then (covered f).card else max (covered f).card 2

theorem assign (i : Fin n) (S : Finset (Fin n)) (C : Fin n → Finset (Fin n))
    (h : ∀ j ∈ S, ∃ b, j ∈ C b) :
    ∃ (O : Finset (Fin n)) (c : Fin n → Fin n),
      S ⊆ O.biUnion C ∧ Set.InjOn c O ∧ ∀ b ∈ O, c b ∈ C b := by
  have : Nonempty (Fin n) := ⟨i⟩
  choose! r hr using h
  let O := S.image r
  have hO : ∀ b ∈ O, ∃ j ∈ S, r j = b := fun _ hb => mem_image.mp hb
  choose! c hc hc' using hO
  refine ⟨O, c, fun j hj => mem_biUnion.mpr ⟨r j, mem_image_of_mem r hj, hr j hj⟩,
    fun b hb d hd e => ?_, fun b hb => ?_⟩
  · exact (hc' b hb).symm.trans ((congrArg r e).trans (hc' d hd))
  · have hh := hr _ (hc b hb)
    rw [hc' b hb] at hh
    exact hh

private theorem select_bound (ho : Oct s f) (hi : i ∈ covered f)
    (ha : ∀ b, size (slice f i a) ≤ size (slice f i b))
    (ht : size (slice f i a) ≤ n - (2 : ℤ))
    (h : ∀ j ∈ (covered f).erase i, ∃ b, j ∈ covered (piece f i a b))
    (ih : ∀ b, (covered (piece f i a b)).Nonempty →
      ((covered (piece f i a b)).card : ℤ) * (n - (2 : ℤ)) + 2 ≤ size (piece f i a b)) :
    ((covered f).card : ℤ) * (n - (2 : ℤ)) + 2 ≤ size f := by
  let g := piece f i a
  obtain ⟨O, c, hO, hc, hcov⟩ := assign i _ (fun b => covered (g b)) h
  let P := O.filter fun b => weight (g b) < 2
  have hP : P ⊆ O := filter_subset _ _
  have hle (b : Fin n) : (covered (g b)).card ≤ weight (g b) := by
    unfold weight
    split
    · exact le_rfl
    · exact le_max_left _ _
  have hn (b : Fin n) (hb : b ∈ O) : (covered (g b)).Nonempty := ⟨_, hcov b hb⟩
  refine sum_bound hP (fun b => weight (g b)) (pos_of_covered hi a) ht ha ?_ ?_ ?_ ?_ ?_
  · have := (card_le_card hO).trans card_biUnion_le
    rw [card_erase_add_one hi |>.symm]
    exact Nat.add_le_add_right (this.trans (sum_le_sum fun b _ => hle b)) _
  · exact fun b hb => (card_pos.mpr (hn b (hP hb))).trans_le (hle b)
  · intro b hb
    obtain ⟨hb, hh⟩ := mem_sdiff.mp hb
    exact le_of_not_gt fun e => hh (mem_filter.mpr ⟨hb, e⟩)
  · intro b hb
    change (weight (g b) : ℤ) * _ + _ ≤ size (g b)
    have hh := ih b (hn b hb)
    change _ ≤ size (g b) at hh
    unfold weight
    split_ifs with hs
    · exact hh
    rcases le_total 2 (covered (g b)).card with he|he
    · rw [max_eq_left he]
      exact hh
    rw [max_eq_right he]
    push_cast
    linarith
  · apply incidence P c _ _ _ (hc.mono hP) (fun _ _ => filter_subset _ _)
    · intro b hb x hx y hy
      have hw := (mem_filter.mp hb).2
      have he : (covered (g b)).card ≤ 1 := Nat.le_of_lt_succ ((hle b).trans_lt hw)
      have hsub : covered (g b) ⊆ {c b} :=
        fun _ hk => mem_singleton.mpr (card_le_one.mp he _ hk _ (hcov b (hP hb)))
      have hs : size (g b) < 2 * n := by
        by_contra he'
        rw [weight, ite_eq_right he'] at hw
        exact hw.not_ge (le_max_right _ _)
      exact agree_links ((ho.piece_mem i a b).reduce.ignores hsub) hs hx hy
    · obtain ⟨x, hx⟩ := mem_covered.mp hi a
      exact ⟨_, mem_slice.mpr hx⟩

/-- Theorem 2 of arXiv:1402.3413 in the sum-of-umbrellas representation. -/
theorem Oct.lower (hn : 2 ≤ n) (ho : Oct s f) (hne : (covered f).Nonempty) :
    ((covered f).card : ℤ) * (n - (2 : ℤ)) + 2 ≤ size f := by
  induction hcard : (covered f).card using Nat.strong_induction_on generalizing f s
  rename_i k ih
  obtain ⟨i, hi⟩ := hne
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨a, _, ha⟩ := exists_min_image univ (fun b => size (slice f i b)) univ_nonempty
  have hmin := fun b => ha b (mem_univ _)
  have hk : (k : ℤ) ≤ n := by
    rw [← hcard]
    exact_mod_cast (card_le_univ (covered f)).trans (Fintype.card_fin n).le
  have hkn := mul_le_mul_of_nonneg_right hk (by omega : (0:ℤ) ≤ (n:ℤ)-2)
  by_cases ht : size (slice f i a) ≤ n - (2 : ℤ)
  · by_cases h : ∀ j ∈ (covered f).erase i, ∃ b, j ∈ covered (piece f i a b)
    · rw [← hcard]
      apply select_bound ho hi hmin ht h
      intro b hb
      have hlt := (card_le_card (covered_piece f i a b)).trans_lt
        (card_lt_card (erase_ssubset hi))
      exact ih _ (by omega) (ho.piece_mem i a b) hb rfl
    push Not at h
    obtain ⟨j, hj, hj'⟩ := h
    obtain ⟨hji,hj⟩ := mem_erase.mp hj
    linarith [ho.big hj hji hj']
  · have ha' : (n:ℤ) - 1 ≤ size (slice f i a) := by omega
    have hb := size_of_const f i (fun b => ha'.trans (hmin b))
    linarith

end TopComb.ColourfulDepth
