module

public import TopComb.ColorfulHelly.SetDimension
public import TopComb.ColorfulHelly.MinimalConvexSet
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Counting in the proof of Theorem 1.7

* `le_card_powersetCard`: a set with `n` elements has at least `n` subsets with `s` elements if
  `1 ≤ s ≤ n - 1`.
* `exists_hitting_set`: `h` nonempty sets have a transversal set of `h` elements.
* `exists_sets_of_extremePoints`: the case of Theorem 1.7 of arXiv:2609.36242 in which the minimal
  retaining set has full dimension.
-/

@[expose] public section

open Finset Module TopComb

namespace DimensionalHelly

variable {κ : Type*} [DecidableEq κ]

theorem le_choose {n : ℕ} : ∀ {s : ℕ}, 1 ≤ s → s < n → n ≤ n.choose s := by
  induction n with
  | zero => intro s _ h; omega
  | succ n ih =>
    intro s h1 h2
    obtain ⟨q, rfl⟩ : ∃ q, s = q + 1 := ⟨s - 1, by omega⟩
    rw [Nat.choose_succ_succ]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp [add_comm]
    · have h3 := ih hq (by omega)
      have h4 : 0 < n.choose (q + 1) := Nat.choose_pos (by omega)
      change n + 1 ≤ n.choose q + n.choose (q + 1)
      omega

omit [DecidableEq κ] in
theorem le_card_powersetCard {R : Finset κ} {s : ℕ} (h1 : 1 ≤ s) (h2 : s < #R) :
    #R ≤ #(powersetCard s R) := by
  rw [card_powersetCard]; exact le_choose h1 h2

/-- At most `h` nonempty subsets of `R` have a transversal set with `h` elements. -/
theorem exists_hitting_set {𝓕 : Finset (Finset κ)} {R : Finset κ} {h : ℕ}
    (h𝓕 : ∀ I ∈ 𝓕, I ⊆ R ∧ I.Nonempty) (hc : #𝓕 ≤ h) (hR : h ≤ #R) :
    ∃ H ⊆ R, #H = h ∧ ∀ I ∈ 𝓕, ∃ x ∈ I, x ∈ H := by
  rcases 𝓕.eq_empty_or_nonempty with rfl | ⟨I₀, hI₀⟩
  · obtain ⟨H, hH, hc⟩ := exists_subset_card_eq hR
    exact ⟨H, hH, hc, by simp⟩
  have : Nonempty κ := ⟨(h𝓕 I₀ hI₀).2.choose⟩
  have hex : ∀ I ∈ 𝓕, ∃ x, x ∈ I := fun I hI => (h𝓕 I hI).2
  choose! f hf using hex
  obtain ⟨H, hH1, hH2, hH3⟩ := exists_subsuperset_card_eq (s := 𝓕.image f) (t := R)
    (image_subset_iff.2 fun I hI => (h𝓕 I hI).1 (hf I hI)) (card_image_le.trans hc) hR
  exact ⟨H, hH2, hH3, fun I hI => ⟨f I, hf I hI, hH1 (mem_image_of_mem f hI)⟩⟩

/-- Let `Q` be a compact convex set of dimension `d`, and let every extreme point of `Q` lie in
some set `K I`, where `I` is an `s`-subset of `R`. If there are at least `d + 1` sets `I`, then
`d + 1` of the sets `Q ∩ K I` have a nonnegative sum of dimensions. -/
theorem exists_sets_of_extremePoints {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} (hc : IsCompact Q) (hQ : Convex ℝ Q) (hne : Q.Nonempty)
    {d : ℕ} (hd : finrank ℝ (vectorSpan ℝ Q) = d) {K : Finset κ → Set E}
    {𝓡 : Finset (Finset κ)} (h𝓡 : d + 1 ≤ #𝓡) (h : ∀ v ∈ Q.extremePoints ℝ, ∃ I ∈ 𝓡, v ∈ K I) :
    ∃ 𝓘 ⊆ 𝓡, #𝓘 = d + 1 ∧ 0 ≤ ∑ I ∈ 𝓘, setDim (Q ∩ K I) := by
  classical
  obtain ⟨T, hT, hTc, hind⟩ := exists_affineIndependent_extremePoints hc hQ hne hd
  choose! f hf𝓡 hfK using h
  -- the assigned sets and further sets
  obtain ⟨𝓘, h1, h2, h3⟩ := exists_subsuperset_card_eq (s := T.image f) (t := 𝓡) (n := d + 1)
    (image_subset_iff.2 fun v hv => hf𝓡 v (hT hv)) (by rw [← hTc]; exact card_image_le) h𝓡
  refine ⟨𝓘, h2, h3, ?_⟩
  have hfib : ∑ I ∈ 𝓘, #{v ∈ T | f v = I} = #T :=
    (card_eq_sum_card_fiberwise fun v hv => h1 (mem_image_of_mem f hv)).symm
  have hle : ∑ I ∈ 𝓘, ((#{v ∈ T | f v = I} : ℤ) - 1) ≤ ∑ I ∈ 𝓘, setDim (Q ∩ K I) := by
    refine sum_le_sum fun I _ => card_sub_one_le_setDim
      (hind.mono (coe_subset.2 (filter_subset _ T))) fun v hv => ?_
    obtain ⟨hvT, rfl⟩ := mem_filter.1 hv
    exact ⟨extremePoints_subset (hT hvT), hfK v (hT hvT)⟩
  rw [sum_sub_distrib, ← Nat.cast_sum, hfib, hTc, sum_const, h3] at hle
  simpa using hle

end DimensionalHelly
