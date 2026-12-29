module

public import TopComb.TopologicalPach.ManifoldOverlap
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Uniform constants for the multipartite source

The cofilling inequalities and the vanishing of the reduced cohomology below the
top dimension follow from the multipartite expansion theorem. The estimates here
are deliberately nonsharp and uniform in the size of a color class.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.TopologicalPach

open Expansion

variable {κ β : Type*} [DecidableEq κ] [DecidableEq β] [Fintype κ] [Fintype β] [Nonempty β]

omit [Nonempty β] in
theorem card_facesFin_multipartite (n : ℕ) :
    #(SetChain.facesFin (multipartite κ β) n) =
      (Fintype.card κ).choose n * (Fintype.card β) ^ n := by
  classical
  let l := (univ : Finset κ).toList
  have hlen : l.length = Fintype.card κ := by simp [l]
  have hnodup : l.Nodup := Finset.nodup_toList _
  have heq : SetChain.facesFin (multipartite κ β) n = facesOn β l n := by
    ext s
    rw [SetChain.mem_facesFin, mem_facesOn]
    constructor
    · rintro ⟨hs, hc⟩
      exact ⟨⟨hs, fun x _ => by simp [l]⟩, hc⟩
    · exact fun ⟨hs, hc⟩ => ⟨hs.1, hc⟩
  rw [heq, card_facesOn hnodup, hlen]

/-- A uniform, nonsharp cofilling constant and vanishing of reduced cohomology in
all degrees below the top degree, for complete multipartite complexes. -/
theorem multipartite_uniform_cofilling {n : ℕ} (hn : n < Fintype.card κ) :
    IsCofilling (normalizedNorm (multipartite κ β)) (multipartite κ β) n
      ((Fintype.card κ : ℝ) * 4 ^ Fintype.card κ) ∧
    CohomologyVanishes (multipartite κ β) n := by
  let r := Fintype.card κ
  let m := Fintype.card β
  let Q : ℝ := ∑ j ∈ Finset.range (n + 1), (2 * (m - 1) / m : ℝ) ^ j *
    (r - 1 - j).choose (n - j)
  have hr : 0 < r := by omega
  have hm : 1 ≤ m := Fintype.card_pos
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx0 : 0 ≤ (2 * (m - 1) / m : ℝ) := by
    exact div_nonneg (by linarith) (by positivity)
  have hx2 : (2 * (m - 1) / m : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hQpos : 0 < Q := by
    refine Finset.sum_pos' (fun j _ => by positivity) ⟨0, Finset.mem_range.2 (by omega), ?_⟩
    simp only [pow_zero, one_mul, Nat.sub_zero]
    exact_mod_cast Nat.choose_pos (show n ≤ r - 1 by omega)
  have hQle : Q ≤ (r : ℝ) * 4 ^ r := by
    calc
      Q ≤ ∑ _j ∈ Finset.range (n+1), (4 : ℝ)^r := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjr : j ≤ r := by have := Finset.mem_range.1 hj; omega
        have hpow : (2 * (m - 1) / m : ℝ) ^ j ≤ (2 : ℝ)^r :=
          (pow_le_pow_left₀ hx0 hx2 j).trans (pow_le_pow_right₀ (by norm_num) hjr)
        have hchoose : ((r - 1 - j).choose (n - j) : ℝ) ≤ (2 : ℝ)^r := by
          calc _ ≤ (2 : ℝ)^(r - 1 - j) := by
                 exact_mod_cast Nat.choose_le_two_pow (r - 1 - j) (n - j)
               _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
        calc
          _ ≤ (2 : ℝ)^r * (2 : ℝ)^r := mul_le_mul hpow hchoose (by positivity) (by positivity)
          _ = _ := by rw [← mul_pow]; norm_num
      _ = (n+1 : ℝ) * 4^r := by simp
      _ ≤ _ := by gcongr; exact_mod_cast (show n+1 ≤ r by omega)
  have hc : (1 : ℝ) ≤ r.choose n := by
    exact_mod_cast Nat.choose_pos (show n ≤ r by omega)
  have hE := isExpanding_multipartite (κ := κ) (β := β) hn
  change IsExpanding _ _ _ ((r.choose n : ℝ) / Q) at hE
  have hepos : 0 < (r.choose n : ℝ) / Q := by positivity
  have hcof := hE.isCofilling hepos
  refine ⟨hcof.mono ?_, hE.cohomologyVanishes (normalizedNorm_faithful _) hepos⟩
  rw [inv_div]
  exact (div_le_self hQpos.le hc).trans hQle

end TopComb.TopologicalPach
