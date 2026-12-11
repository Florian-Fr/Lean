module

public import TopologicalFLM.Patterns

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Sign
open Finset Signed
variable {I J : Type*} [Nonempty I] [Fintype J] [Nonempty J] (A : I → J → ℝ)

/-- Corollary 31, the explicit Sauer–Shelah bound for total matrices. -/
theorem total_bound (ht : ∀ i j, A i j = 1 ∨ A i j = -1) (hd : 0 < vc A) :
    index (neg A) ≤ ↑(4 * (vc A : ℝ) * Real.log (2*Real.exp 1 * (Fintype.card J : ℝ)/vc A) *
      Real.log (2*(Fintype.card J : ℝ)) : ℝ) := by
  classical
  let F := patterns A id
  have rep (a : I) : ∃ y : ↥F, A a = code y.val := by
    let y := Finset.univ.filter (fun j => A a j = 1)
    have he (j) : A a j = code y j := by
      rcases ht a j with h|h <;> norm_num [code,y,h]
    exact ⟨⟨y,(mem_patterns A).mpr ⟨a,he⟩⟩,funext he⟩
  have : Nonempty ↥F := ⟨(rep (Classical.arbitrary I)).choose⟩
  have h := exact_predictor_bound A (fun y : ↥F => code y.val)
    (by intros; unfold code; split_ifs <;> norm_num) (by
      intro a; obtain ⟨y,hy⟩ := rep a; exact ⟨y,by rw [hy]; simp⟩)
  have hn : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast (Fintype.card_pos (α := J))
  let b := Real.exp 1 * (Fintype.card J : ℝ)/vc A
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : (Fintype.card ↥F : ℝ) ≤ b^(vc A) := by
    rw [Fintype.card_coe]
    exact patterns_count A id hd le_rfl (dim_card _)
  have hp : (2 : ℝ) ≤ 2^(vc A) := by
    calc
      _ = (2 : ℝ)^1 := by simp
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hd
  have he : 2*(Fintype.card ↥F : ℝ) ≤ (2*b)^(vc A) := by rw [mul_pow]; gcongr
  have hh := Real.log_le_log (by positivity) he
  rw [Real.log_pow,show 2*b = 2*Real.exp 1 * (Fintype.card J : ℝ)/vc A by unfold b; ring] at hh
  refine h.trans (WithTop.coe_le_coe.mpr ?_)
  have hl := Real.log_nonneg (show 1 ≤ 2*(Fintype.card J : ℝ) by linarith)
  nlinarith only [mul_le_mul_of_nonneg_left hh hl]
end Sign

end TopologicalFLM
