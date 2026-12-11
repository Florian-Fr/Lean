module

public import TopologicalFLM.PairOne
public import TopologicalFLM.VCBound

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Ball
open Module Metric Signed
variable {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [Fintype J] [Nonempty J] (u : J → X) {d N : ℕ}

/-- Numerical implications of the improved shattering bound. -/
theorem scalar_improvement {s m L : ℝ} (hs : 1 ≤ s) (hl : 1/2 ≤ L) (hb : m ≤ 1040*s*L^2) :
    m/(1040*L^2) ≤ s ∧ (1/2080 : ℝ)*max (Real.sqrt m/L) (m/L^3) ≤ s := by
  have hp : 0 < L := by linarith
  refine ⟨(div_le_iff₀ (by positivity)).mpr (by linarith),?_⟩
  have h1 : Real.sqrt m/L ≤ 2080*s := (div_le_iff₀ hp).mpr
    (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ s*L^2 by positivity)]⟩)
  have h2 : m/L^3 ≤ 2080*s := (div_le_iff₀ (by positivity)).mpr (by
    nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ s*L^2 by positivity)])
  linarith [max_le h1 h2]

theorem two_families (h : PolyBall u) (hn : ∀ j, ‖u j‖ = 1)
    (hd : finrank ℝ X = d+1) (hN : Fintype.card J ≤ N) :
    ∃ C D : Finset J,
      (d : ℝ)/(4*Real.log (2*(N : ℝ))^2) ≤ C.card ∧
      (∀ i ∈ C, ∀ j ∈ C, i ≠ j → PairOne (u i) (u j)) ∧
      LOne (fun i : ↥D => u i.val) ∧
      (d : ℝ)/(1040*Real.log (2*(N : ℝ))^2) ≤ D.card ∧
      (1/2080 : ℝ)*max (Real.sqrt d/Real.log (2*(N : ℝ))) (d/Real.log (2*(N : ℝ))^3) ≤ D.card := by
  let A := incidence u
  have h1 := Sign.pair_bound A
  have h2 := Sign.vc_bound A
  rw [facet_index u h hd,WithTop.coe_le_coe] at h1 h2
  obtain ⟨C,hC,hsize⟩ := Sign.dim_attained (P := Sign.PairShattered A) ⟨∅,by simp [Sign.PairShattered]⟩
  obtain ⟨D,he,hD⟩ := vc_realized u h
  have hl : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast (Fintype.card_pos (α := J))
  have hh : 1/2 ≤ Real.log (2*(Fintype.card J : ℝ)) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith))
  have hs : Real.log (2*(Fintype.card J : ℝ)) ≤ Real.log (2*(N : ℝ)) := by gcongr
  have hu := hh.trans hs
  have hp : 0 < Real.log (2*(N : ℝ)) := by linarith
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log (2*(Fintype.card J : ℝ))) hs 2
  have hC' : (d : ℝ) ≤ 4*C.card*Real.log (2*(N : ℝ))^2 := by
    rw [hsize]
    exact h1.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hD' : (d : ℝ) ≤ 1040*D.card*Real.log (2*(N : ℝ))^2 := by
    rw [he]
    exact h2.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  refine ⟨C,D,(div_le_iff₀ (by positivity)).mpr (by linarith),(pair_shattered_iff u h hn _).mp hC,hD,?_⟩
  by_cases hz : D.card = 0
  · simp [hz] at hD'
    simp [hD',hz]
  exact scalar_improvement (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz) hu hD'

omit [FiniteDimensional ℝ X] [Fintype J] [Nonempty J] in
theorem equidistant (hn : ∀ j, ‖u j‖ = 1) (hc : ∀ i j, i ≠ j → PairOne (u i) (u j)) :
    ∀ a b, a ≠ b → dist (signed u a) (signed u b) = 2 := by
  have sub (i j) (h : i ≠ j) : ‖u i - u j‖ = 2 := by
    have hh := hc i j h 1 (-1)
    norm_num [sub_eq_add_neg] at hh ⊢
    exact hh
  have add (i j) : ‖u i + u j‖ = 2 := by
    by_cases he : i = j
    · subst j; rw [← two_smul ℝ,norm_smul,hn]; norm_num
    · have hh := hc i j he 1 1; norm_num at hh; exact hh
  rintro (i|i) (j|j) h
  · exact (dist_eq_norm _ _).trans (sub _ _ (fun e => h (congrArg _ e)))
  · simpa [signed,dist_eq_norm] using add i j
  · rw [dist_comm]; simpa [signed,dist_eq_norm] using add j i
  · change dist (-u i) (-u j) = 2
    rw [dist_neg_neg,dist_eq_norm]; exact sub _ _ (fun e => h (congrArg _ e))
end Ball

end TopologicalFLM
