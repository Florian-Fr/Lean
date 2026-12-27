module

public import TopComb.Cuttings.HyperplaneCuttings

@[expose] public section

/-!
# Lower bounds for the size of cuttings

Every cell of the arrangement of the hyperplanes meets the interior of a member of a cutting. If the
interior of a member is met by `m` of the hyperplanes, then it meets at most as many cells as an
arrangement of `m` hyperplanes has. So the size of a cutting is at least the number of all cells
divided by `∑ i ≤ d, C(⌊n / r⌋, i)`.

* `TopComb.Cuttings.ncard_regions_meeting_le`: the number of the cells that meet a convex open set.
* `TopComb.Cuttings.IsCutting.ncard_regions_le`: **the number of cells is at most
  `t ∑ i ≤ d, C(⌊n / r⌋, i)`** for a `1/r`-cutting with `t` members.
* `TopComb.Cuttings.IsCutting.sq_div_four_le_card`: **a `1/r`-cutting for `n ≥ r ≥ 1` lines in
  general position in the plane has at least `r ^ 2 / 4` members.**

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  p. 71.
-/

open Module Filter Topology

namespace TopComb.Cuttings

open AffineArrangement

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {h : ι → E →ᵃ[ℝ] ℝ}

theorem ncard_regions_le_sum {κ : Type*} [Fintype κ] (f : κ → E →ᵃ[ℝ] ℝ) :
    (regions f).ncard ≤ ∑ j ∈ Finset.range (finrank ℝ E + 1), (Fintype.card κ).choose j := by
  have h1 := ncard_faces_dim_le f (le_refl (finrank ℝ E))
  rw [Nat.sub_self, Nat.choose_zero_right, one_mul, Nat.sub_zero] at h1
  refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) h1
  rintro σ ⟨x, hx, rfl⟩
  refine ⟨⟨x, rfl⟩, ?_⟩
  have h2 : faceSpan f (fun i => SignType.sign (f i x)) = ⊤ := by
    ext y
    simp [mem_faceSpan, hx]
  rw [faceDim, h2, AffineSubspace.direction_top, finrank_top]

/-- **The cells that meet a convex set** `U`: if at most `m` of the hyperplanes meet `U`, then `U`
meets at most `∑ i ≤ d, C(m, i)` cells. -/
theorem ncard_regions_meeting_le {U : Set E} (hU : Convex ℝ U) (J : Finset ι) {m : ℕ}
    (hm : J.card ≤ m) (hJ : ∀ i ∉ J, ∀ x ∈ U, h i x ≠ 0) :
    {σ | ∃ x ∈ U, (∀ i, h i x ≠ 0) ∧ (fun i => SignType.sign (h i x)) = σ}.ncard ≤
      ∑ j ∈ Finset.range (finrank ℝ E + 1), m.choose j := by
  classical
  have h1 := ncard_regions_le_sum fun i : J => h i
  rw [Fintype.card_coe] at h1
  refine le_trans (Set.ncard_le_ncard_of_injOn (fun σ (i : J) => σ i) ?_ ?_ (Set.toFinite _))
    (h1.trans (Finset.sum_le_sum fun j _ => Nat.choose_le_choose j hm))
  · rintro _ ⟨x, -, hx, rfl⟩
    exact ⟨x, fun i => hx i, rfl⟩
  · rintro _ ⟨x, hxU, hx, rfl⟩ _ ⟨y, hyU, hy, rfl⟩ heq
    funext i
    by_cases hi : i ∈ J
    · exact congrFun heq ⟨i, hi⟩
    · have hc := (h i).continuous_of_finiteDimensional.continuousOn (s := U)
      rcases lt_or_gt_of_ne (hx i) with h2 | h2 <;> rcases lt_or_gt_of_ne (hy i) with h3 | h3
      · rw [sign_neg h2, sign_neg h3]
      · obtain ⟨z, hz, hz0⟩ := hU.isPreconnected.intermediate_value hxU hyU hc ⟨h2.le, h3.le⟩
        exact absurd hz0 (hJ i hi z hz)
      · obtain ⟨z, hz, hz0⟩ := hU.isPreconnected.intermediate_value hyU hxU hc ⟨h3.le, h2.le⟩
        exact absurd hz0 (hJ i hi z hz)
      · rw [sign_pos h2, sign_pos h3]

variable [Fintype ι] {r : ℝ} {𝒞 : Finset (Set E)}

/-- **A lower bound for the size of a cutting**: the arrangement of `n` hyperplanes has at most
`t ∑ i ≤ d, C(⌊n / r⌋, i)` cells, if there is a `1/r`-cutting with `t` members. -/
theorem IsCutting.ncard_regions_le (h𝒞 : IsCutting (fun i => {x | h i x = 0}) Finset.univ r 𝒞) :
    (regions h).ncard ≤ 𝒞.card *
      ∑ j ∈ Finset.range (finrank ℝ E + 1), ⌊(Fintype.card ι : ℝ) / r⌋₊.choose j := by
  classical
  obtain ⟨s, -, hs, hsC⟩ := h𝒞.exists_sides
  let M : Set E → Set (ι → SignType) := fun Δ =>
    {σ | ∃ x ∈ interior Δ, (∀ i, h i x ≠ 0) ∧ (fun i => SignType.sign (h i x)) = σ}
  have h1 : regions h ⊆ ⋃ Δ ∈ 𝒞, M Δ := by
    rintro _ ⟨x, hx, rfl⟩
    -- a point of the cell that avoids the sides of the cutting
    have hopen : IsOpen {y | ∀ i, 0 < h i x * h i y} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt continuous_const (continuous_const.mul (h i).continuous_of_finiteDimensional)
    obtain ⟨y, hy, hys⟩ := exists_mem_isOpen_forall_ne_zero (f := id) s hs hopen
      (x := x) fun i => mul_self_pos.2 (hx i)
    obtain ⟨Δ, hΔ, hyΔ⟩ := hsC {y} isPreconnected_singleton ⟨y, rfl⟩ fun g hg z hz => by
      rw [Set.mem_singleton_iff.1 hz]
      exact hys g hg
    refine Set.mem_iUnion₂.2 ⟨Δ, hΔ, y, hyΔ rfl, fun i h0 => ?_, ?_⟩
    · have h2 := hy i
      rw [h0, mul_zero] at h2
      exact lt_irrefl _ h2
    · funext i
      have h2 := hy i
      rcases lt_or_gt_of_ne (hx i) with h3 | h3
      · rw [sign_neg h3, sign_neg (neg_of_mul_pos_right h2 h3.le)]
      · rw [sign_pos h3, sign_pos ((mul_pos_iff_of_pos_left h3).1 h2)]
  calc _ ≤ (⋃ Δ ∈ 𝒞, M Δ).ncard := Set.ncard_le_ncard h1 (Set.toFinite _)
    _ ≤ ∑ Δ ∈ 𝒞, (M Δ).ncard := Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ _Δ ∈ 𝒞, _ := Finset.sum_le_sum fun Δ hΔ =>
      ncard_regions_meeting_le (h𝒞.1 Δ hΔ).convex.interior
        (meetingInterior (fun i => {x | h i x = 0}) Finset.univ Δ) (Nat.le_floor (h𝒞.4 Δ hΔ))
          fun i hi x hx h0 => hi (mem_meetingInterior.2 ⟨Finset.mem_univ i, x, h0, hx⟩)
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]

/-- **The lower bound for the plane, for many cells**: if `n` lines have at least `C(n, 2) + n + 1`
cells and `1 ≤ r ≤ n`, then every `1/r`-cutting has at least `r ^ 2 / 4` members. -/
theorem IsCutting.sq_div_four_le_card_of_le_ncard_regions (hd : finrank ℝ E = 2)
    (hh : ∑ j ∈ Finset.range (2 + 1), (Fintype.card ι).choose j ≤ (regions h).ncard)
    (hr : 1 ≤ r) (hrn : r ≤ Fintype.card ι)
    (h𝒞 : IsCutting (fun i => {x | h i x = 0}) Finset.univ r 𝒞) : r ^ 2 / 4 ≤ 𝒞.card := by
  have h1 := hh.trans h𝒞.ncard_regions_le
  rw [hd] at h1
  set n := Fintype.card ι
  set m := ⌊(n : ℝ) / r⌋₊
  have hr0 : 0 < r := by linarith
  have hm : (m : ℝ) ≤ n / r := Nat.floor_le (by positivity)
  have hq : 1 ≤ (n : ℝ) / r := (one_le_div hr0).2 hrn
  have hsum : ∀ k : ℕ, ((∑ j ∈ Finset.range (2 + 1), k.choose j : ℕ) : ℝ) =
      ((k : ℝ) ^ 2 + k + 2) / 2 := fun k => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    push_cast [Nat.cast_choose_two]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one]
    ring
  have h2 : (((n : ℝ) ^ 2 + n + 2) / 2) ≤ 𝒞.card * (((m : ℝ) ^ 2 + m + 2) / 2) := by
    rw [← hsum, ← hsum]
    exact_mod_cast h1
  have h3 : ((m : ℝ) ^ 2 + m + 2) / 2 ≤ 2 * (n / r) ^ 2 := by
    have h4 : (m : ℝ) ^ 2 ≤ (n / r) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm 2
    nlinarith
  have hn : 0 < (n : ℝ) := by linarith
  have h5 : (n : ℝ) ^ 2 / 2 ≤ 𝒞.card * (2 * (n / r) ^ 2) :=
    le_trans (by linarith) (h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)))
  have h6 : (𝒞.card : ℝ) * (2 * (n / r) ^ 2) = (2 * 𝒞.card / r ^ 2) * (n : ℝ) ^ 2 := by
    field_simp
  rw [h6] at h5
  have h7 : 1 / 2 ≤ 2 * (𝒞.card : ℝ) / r ^ 2 := by
    by_contra! hlt
    nlinarith [pow_pos hn 2]
  rw [le_div_iff₀ (by positivity)] at h7
  linarith

/-- **The lower bound for the plane** (J. Matoušek, *Lectures on Discrete Geometry*, p. 71): for
`1 ≤ r ≤ n` every `1/r`-cutting for `n` lines in general position has at least `r ^ 2 / 4`
members. -/
theorem IsCutting.sq_div_four_le_card (hd : finrank ℝ E = 2) (hh : IsGeneralPosition h)
    (hr : 1 ≤ r) (hrn : r ≤ Fintype.card ι)
    (h𝒞 : IsCutting (fun i => {x | h i x = 0}) Finset.univ r 𝒞) : r ^ 2 / 4 ≤ 𝒞.card :=
  h𝒞.sq_div_four_le_card_of_le_ncard_regions hd (by rw [hh.ncard_regions, hd]) hr hrn

end TopComb.Cuttings
