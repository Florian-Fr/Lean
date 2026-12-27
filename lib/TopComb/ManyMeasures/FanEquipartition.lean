module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.ManyMeasures.FanMeasure

/-!
# Equipartitions by convex fans with a prescribed apex

Let `μ` be a finite measure on `ℝ^d` that is absolutely continuous, let `n ≥ 2`, and let `A` be an
affine subspace of codimension two. There is a convex `n`-fan about `A` whose parts have equal
measure: if some closed half-space bounded by a hyperplane through `A` has measure at most `1 / n`
of the total, then by continuity some half-space has measure exactly `1 / n` of the total, and the
opposite half-space is divided into `n - 1` sectors of equal measure. Otherwise every sector of
measure `1 / n` of the total has an angle below `π`, and the first half-hyperplane is arbitrary.

* `exists_angles_of_quasiPeriodic`: the choice of the angles for a monotone continuous function `G`
  with `G (θ + 2π) = G θ + T`.
* `exists_isConvexFan_measureReal_eq`: the equipartition by a convex fan.
* `exists_isConvexFan_of_card_lt`: the apex contains `d - 1` prescribed points.
-/

public section

open Set Real MeasureTheory Module
open scoped RealInnerProductSpace

namespace TopComb.ManyMeasures

/-- Let `G` be monotone and continuous with `G (θ + 2π) = G θ + T` and `T > 0`. For `n ≥ 2` there
are angles `θ₀ < … < θₙ = θ₀ + 2π` with differences at most `π` at which `G` increases in equal
steps. -/
theorem exists_angles_of_quasiPeriodic {G : ℝ → ℝ} {T : ℝ} {n : ℕ} (hG : Monotone G)
    (hGc : Continuous G) (hT : 0 < T) (hGT : ∀ θ, G (θ + 2 * π) = G θ + T) (hn : 2 ≤ n) :
    ∃ θ : Fin (n + 1) → ℝ, StrictMono θ ∧ θ (Fin.last n) = θ 0 + 2 * π ∧
      (∀ i : Fin n, θ i.succ - θ i.castSucc ≤ π) ∧
      ∀ i : Fin n, G (θ i.succ) - G (θ i.castSucc) = T / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by lia : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hT0 : 0 < T / n := div_pos hT hn0
  have hTn : n * (T / n) = T := mul_div_cancel₀ T hn0.ne'
  have hT2 : 2 * (T / n) ≤ T := by nlinarith
  -- values at the angles determine the order
  have hval : ∀ θ : Fin (n + 1) → ℝ, (∀ i, G (θ i) = G (θ 0) + (i : ℕ) * (T / n)) →
      StrictMono θ ∧ ∀ i : Fin n, G (θ i.succ) - G (θ i.castSucc) = T / n := by
    intro θ h
    constructor
    · intro i j hij
      apply hG.reflect_lt
      rw [h i, h j]
      have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
      have := mul_lt_mul_of_pos_right this hT0
      linarith
    · intro i
      rw [h i.succ, h i.castSucc, Fin.val_succ, Fin.val_castSucc]
      push_cast
      ring
  -- the intermediate value theorem between two values
  have hivt : ∀ s t u : ℝ, s ≤ t → G s ≤ u → u ≤ G t → ∃ x, (s ≤ x ∧ x ≤ t) ∧ G x = u :=
    fun s t u hst h1 h2 => intermediate_value_Icc hst hGc.continuousOn ⟨h1, h2⟩
  by_cases hφ : ∀ θ, T / n < G (θ + π) - G θ
  · have hex : ∀ i : Fin (n + 1), ∃ x, G x = G 0 + (i : ℕ) * (T / n) ∧ (i = 0 → x = 0) ∧
        (i = Fin.last n → x = 2 * π) := by
      intro i
      rcases eq_or_ne i 0 with rfl | hi
      · refine ⟨0, by simp, fun _ => rfl, fun h => ?_⟩
        have := congrArg Fin.val h
        simp at this
        lia
      rcases eq_or_ne i (Fin.last n) with rfl | hi'
      · refine ⟨2 * π, ?_, fun h => absurd h hi, fun _ => rfl⟩
        rw [Fin.val_last, hTn, ← hGT, zero_add]
      · have h1 : ((i : ℕ) : ℝ) ≤ n := by exact_mod_cast i.is_le
        have h2 := hGT 0
        rw [zero_add] at h2
        obtain ⟨x, -, hx⟩ := hivt 0 (2 * π) (G 0 + (i : ℕ) * (T / n)) two_pi_pos.le
          (le_add_of_nonneg_right (by positivity))
          (by rw [h2]; linarith [mul_le_mul_of_nonneg_right h1 hT0.le])
        exact ⟨x, hx, fun h => absurd h hi, fun h => absurd h hi'⟩
    choose θ h1 h2 h3 using hex
    have h4 : θ 0 = 0 := h2 0 rfl
    obtain ⟨h5, h6⟩ := hval θ (by rwa [h4])
    refine ⟨θ, h5, by rw [h3 _ rfl, h4, zero_add], fun i => ?_, h6⟩
    by_contra! h7
    have h8 := hφ (θ i.castSucc)
    have h9 : G (θ i.castSucc + π) ≤ G (θ i.succ) := hG (by linarith)
    linarith [h6 i]
  · push Not at hφ
    obtain ⟨s, hs⟩ := hφ
    obtain ⟨t, ht⟩ : ∃ t, G (t + π) - G t = T / n := by
      refine mem_range_of_exists_le_of_exists_ge (by fun_prop) ⟨s, hs⟩ ⟨s + π, ?_⟩
      have h1 := hGT s
      rw [show s + π + π = s + 2 * π by ring]
      linarith
    have h0l : (0 : Fin (n + 1)) ≠ Fin.last n := fun h => by
      have := congrArg Fin.val h
      simp at this
      lia
    have hex : ∀ i : Fin (n + 1), ∃ x, G x = G t + (i : ℕ) * (T / n) ∧ (i = 0 → x = t) ∧
        ((i : ℕ) = 1 → x = t + π) ∧ (i = Fin.last n → x = t + 2 * π) ∧
        (i ≠ 0 → t + π ≤ x) ∧ x ≤ t + 2 * π := by
      intro i
      rcases eq_or_ne i 0 with rfl | hi
      · exact ⟨t, by simp, fun _ => rfl, fun h => by simp at h, fun h => absurd h h0l,
          fun h => absurd rfl h, by linarith [pi_pos]⟩
      rcases eq_or_ne i (Fin.last n) with rfl | hi'
      · refine ⟨t + 2 * π, ?_, fun h => absurd h hi, fun h => ?_, fun _ => rfl,
          fun _ => by linarith [pi_pos], le_rfl⟩
        · rw [Fin.val_last, hTn, hGT]
        · rw [Fin.val_last] at h
          lia
      rcases eq_or_ne (i : ℕ) 1 with hi1 | hi1
      · refine ⟨t + π, ?_, fun h => absurd h hi, fun _ => rfl, fun h => absurd h hi',
          fun _ => le_rfl, by linarith [pi_pos]⟩
        rw [hi1]
        push_cast
        linarith
      · have h1 : ((i : ℕ) : ℝ) ≤ n := by exact_mod_cast i.is_le
        have h2 : (1 : ℝ) ≤ (i : ℕ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h => hi (Fin.ext h)
        obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := hivt (t + π) (t + 2 * π) (G t + (i : ℕ) * (T / n))
          (by linarith [pi_pos])
          (by linarith [mul_le_mul_of_nonneg_right h2 hT0.le])
          (by rw [hGT]; linarith [mul_le_mul_of_nonneg_right h1 hT0.le])
        exact ⟨x, hx, fun h => absurd h hi, fun h => absurd h hi1, fun h => absurd h hi',
          fun _ => hx1, hx2⟩
    choose θ h1 h2 h3 h4 h5 h6 using hex
    have h7 : θ 0 = t := h2 0 rfl
    obtain ⟨h8, h9⟩ := hval θ (by rwa [h7])
    refine ⟨θ, h8, by rw [h4 _ rfl, h7], fun i => ?_, h9⟩
    rcases eq_or_ne i.castSucc 0 with hi | hi
    · have h10 : (i.succ : ℕ) = 1 := by
        have := congrArg Fin.val hi
        simpa using this
      rw [hi, h7, h3 _ h10]
      linarith
    · linarith [h5 _ hi, h6 i.succ]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For every affine subspace of codimension two, a finite absolutely continuous measure has an
equipartition by a convex `n`-fan about this subspace, for every `n ≥ 2`. The subspace is
`{x | ⟪x - a, e₁⟫ = ⟪x - a, e₂⟫ = 0}`. -/
theorem exists_isConvexFan_measureReal_eq {μ : Measure E} [IsFiniteMeasure μ] (ν : Measure E)
    [ν.IsAddHaarMeasure] (hμ : μ ≪ ν) {n : ℕ} (hn : 2 ≤ n) (a : E) {e₁ e₂ : E}
    (he : Orthonormal ℝ ![e₁, e₂]) :
    ∃ C : Fin n → Set E, IsConvexFan C ∧
      (∀ i x, ⟪x - a, e₁⟫ = 0 → ⟪x - a, e₂⟫ = 0 → x ∈ C i) ∧
      ∀ i, μ.real (C i) = μ.real univ / n := by
  obtain ⟨θ, h1, h2, h3, h4⟩ : ∃ θ : Fin (n + 1) → ℝ, StrictMono θ ∧
      θ (Fin.last n) = θ 0 + 2 * π ∧ (∀ i : Fin n, θ i.succ - θ i.castSucc ≤ π) ∧
      ∀ i : Fin n, μ.real (sector a e₁ e₂ (θ i.castSucc) (θ i.succ)) = μ.real univ / n := by
    rcases (measureReal_nonneg (μ := μ) (s := univ)).eq_or_lt with h0 | h0
    · obtain ⟨θ, h1, h2, h3, -⟩ := exists_angles_of_quasiPeriodic (G := id) monotone_id
        continuous_id two_pi_pos (fun _ => rfl) hn
      refine ⟨θ, h1, h2, h3, fun i => ?_⟩
      rw [← h0, zero_div]
      exact le_antisymm (h0 ▸ measureReal_mono (subset_univ _)) measureReal_nonneg
    · obtain ⟨θ, h1, h2, h3, h4⟩ := exists_angles_of_quasiPeriodic
        (monotone_fanAngleFun μ a e₁ e₂) (continuous_fanAngleFun ν hμ he a) h0
        (fanAngleFun_add_two_pi μ a e₁ e₂) hn
      refine ⟨θ, h1, h2, h3, fun i => ?_⟩
      rw [measureReal_sector ν hμ he a (sub_pos.mpr (h1 i.castSucc_lt_succ)) (h3 i), h4]
  exact ⟨fun i => sector a e₁ e₂ (θ i.castSucc) (θ i.succ), ⟨a, e₁, e₂, θ, he, h1, h2, h3,
    fun _ => rfl⟩, fun i x hx hy => mem_sector_of_inner_eq_zero
      (h1 i.castSucc_lt_succ).le hx hy, h4⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- Fewer than `dim E` points of a space `E` with `dim E ≥ 2` lie on an affine
subspace of codimension two. -/
theorem exists_orthonormal_of_card_lt {ι : Type*} (s : Finset ι) (v : ι → E)
    (hs : s.card < finrank ℝ E) (hE : 2 ≤ finrank ℝ E) :
    ∃ a e₁ e₂ : E, Orthonormal ℝ ![e₁, e₂] ∧ ∀ j ∈ s, ⟪v j - a, e₁⟫ = 0 ∧ ⟪v j - a, e₂⟫ = 0 := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, finrank ℝ (Submodule.span ℝ ((s.image fun j => v j - a : Finset E) : Set E))
      + 2 ≤ finrank ℝ E := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
    · exact ⟨0, by
        rwa [Finset.image_empty, Finset.coe_empty, Submodule.span_empty, finrank_bot, zero_add]⟩
    · refine ⟨v j₀, ?_⟩
      have h1 : Submodule.span ℝ ((s.image fun j => v j - v j₀ : Finset E) : Set E) ≤
          Submodule.span ℝ (((s.erase j₀).image fun j => v j - v j₀ : Finset E) : Set E) := by
        rw [Submodule.span_le]
        intro y hy
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        rcases eq_or_ne j j₀ with rfl | hne
        · simp
        · exact Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, hj⟩)))
      have h2 := Submodule.finrank_mono h1
      have h3 := finrank_span_finset_le_card (R := ℝ) ((s.erase j₀).image fun j => v j - v j₀)
      have h4 := Finset.card_image_le (s := s.erase j₀) (f := fun j => v j - v j₀)
      rw [Finset.card_erase_of_mem hj₀] at h4
      rw [Set.finrank] at h3
      have h5 := Finset.card_pos.mpr ⟨j₀, hj₀⟩
      lia
  set W := Submodule.span ℝ ((s.image fun j => v j - a : Finset E) : Set E)
  have hW : 2 ≤ finrank ℝ Wᗮ := by
    have := W.finrank_add_finrank_orthogonal
    lia
  set b := stdOrthonormalBasis ℝ Wᗮ
  have hf : Function.Injective (Fin.castLE hW) := Fin.castLE_injective hW
  have hb := (b.orthonormal.comp _ hf).comp_linearIsometry Wᗮ.subtypeₗᵢ
  refine ⟨a, b (Fin.castLE hW 0), b (Fin.castLE hW 1), ?_, fun j hj => ?_⟩
  · convert hb using 1
    ext i
    fin_cases i <;> rfl
  · have hj' : v j - a ∈ W := Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem (fun j => v j - a) hj))
    exact ⟨W.inner_right_of_mem_orthogonal hj' (b _).2, W.inner_right_of_mem_orthogonal hj' (b _).2⟩

/-- A finite absolutely continuous measure has an equipartition by a convex `n`-fan such that all
parts contain `d - 1` prescribed points of the `d`-dimensional space, for `d ≥ 2` and `n ≥ 2`. -/
theorem exists_isConvexFan_of_card_lt {μ : Measure E} [IsFiniteMeasure μ] (ν : Measure E)
    [ν.IsAddHaarMeasure] (hμ : μ ≪ ν) {n : ℕ} (hn : 2 ≤ n) (hE : 2 ≤ finrank ℝ E) {ι : Type*}
    (s : Finset ι) (v : ι → E) (hs : s.card < finrank ℝ E) :
    ∃ C : Fin n → Set E, IsConvexFan C ∧ (∀ i, ∀ j ∈ s, v j ∈ C i) ∧
      ∀ i, μ.real (C i) = μ.real univ / n := by
  obtain ⟨a, e₁, e₂, he, hv⟩ := exists_orthonormal_of_card_lt s v hs hE
  obtain ⟨C, h1, h2, h3⟩ := exists_isConvexFan_measureReal_eq ν hμ hn a he
  exact ⟨C, h1, fun i j hj => h2 i _ (hv j hj).1 (hv j hj).2, h3⟩

end TopComb.ManyMeasures
