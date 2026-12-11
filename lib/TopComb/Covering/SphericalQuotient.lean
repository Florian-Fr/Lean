module

public import TopComb.Index.Connectivity
public import TopComb.Covering.Pullback

@[expose] public section

/-!
# Free actions on spheres

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/SphericalQuotient.lean` (general part).
-/

noncomputable section
open Finset
namespace TopComb.ConnectedCover

open Set Topology Examples
variable {E B V G : Type*} [TopologicalSpace B] [MetricSpace E] [Group G] [Fintype G]
variable {d : ℕ}

/-- The two forms of the vertex bound of [2609.10402] with an explicit sheet count. -/
def Bound (d q N : ℕ) : Prop :=
  (d : ℝ) ≤ 4*Real.log ((q : ℝ)*N)^2 ∧ Real.exp (Real.sqrt (d : ℝ)/2)/q ≤ (N : ℝ)

theorem bound {q N : ℕ} (hq : 0 < q) (hN : 0 < N) (h : (d : ℝ) ≤ 4*Real.log ((q : ℝ)*N)^2) :
    Bound d q N := by
  have hl : 0 ≤ Real.log ((q : ℝ)*N) := Real.log_nonneg (by exact_mod_cast Nat.mul_pos hq hN)
  have hh : Real.sqrt (d : ℝ) ≤ 2*Real.log ((q : ℝ)*N) :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [h]⟩
  refine ⟨h,(div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm,← Real.exp_log (show 0 < (q : ℝ)*N by positivity)]
  exact Real.exp_le_exp.mpr (by linarith)

theorem involution (h : 2 ∣ Fintype.card G) : ∃ t : G, t*t = 1 ∧ t ≠ 1 := by
  obtain ⟨t,ht⟩ := exists_prime_orderOf_dvd_card 2 h
  refine ⟨t,?_,fun h => by simp [h] at ht⟩
  simpa [ht,pow_two] using pow_orderOf_eq_one t

theorem uniform {N : ℕ} (hn : 2 ≤ N) (h : Bound d 2 N) :
    (d : ℝ) ≤ 16*Real.log (N : ℝ)^2 ∧ Real.exp (Real.sqrt ((d : ℝ)/16)) ≤ (N : ℝ) := by
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast hn
  have h₁ : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hh := h.1
  norm_num only [Nat.cast_ofNat] at hh
  rw [Real.log_mul (by norm_num) (by linarith)] at hh
  have h₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h₃ : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN
  have hd : (d : ℝ) ≤ 16*Real.log (N : ℝ)^2 := by nlinarith
  refine ⟨hd,?_⟩
  rw [←Real.exp_log (show (0 : ℝ) < N by linarith),Real.exp_le_exp]
  exact Real.sqrt_le_iff.mpr ⟨h₁,by linarith⟩

end TopComb.ConnectedCover
