module

public import TopologicalFLM.Sign
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Sample
open Finset Function
variable {T V : Type*} [Fintype T] [DecidableEq T] [Fintype V]
def mass (p : V → ℝ) (w : T → V) := ∏ i, p (w i)
theorem sum_mass {p : V → ℝ} (hp : ∑ x, p x = 1) : ∑ w : T → V, mass p w = 1 := by
  simp only [mass,← Fintype.prod_sum (fun (_ : T) (v : V) => p v),hp,prod_const_one]

def exchange (i : T) : (T → V) × V ≃ (T → V) × V where
  toFun z := (update z.1 i z.2,z.1 i)
  invFun z := (update z.1 i z.2,z.1 i)
  left_inv z := by simp
  right_inv z := by simp

omit [Fintype V] in
theorem mass_update (p : V → ℝ) (w : T → V) (i : T) (x : V) :
    mass p (update w i x) * p (w i) = mass p w * p x := by
  unfold mass
  have eq : (fun j => p (update w i x j)) = update (fun j => p (w j)) i (p x) := by
    funext j; by_cases h : j = i <;> simp [h]
  rw [eq,prod_update_of_mem (Finset.mem_univ i),sdiff_singleton_eq_erase,
    ← Finset.mul_prod_erase Finset.univ (fun j => p (w j)) (Finset.mem_univ i)]
  ring

/-- Resampling coordinate i preserves a product law. -/
theorem resample {p : V → ℝ} (hp : ∑ x, p x = 1) (i : T) (s : (T → V) → V → ℝ)
    (he : ∀ w x, s (update w i x) (w i) = s w (w i)) :
    ∑ w, mass p w * (∑ x, s w x * p x) = ∑ w, mass p w * s w (w i) := by
  let f (z : (T → V) × V) := mass p z.1 * p z.2 * s z.1 z.2
  have eq := Equiv.sum_comp (exchange i) f
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  change (∑ w : T → V, ∑ x : V, mass p (update w i x) * p (w i) * s (update w i x) (w i)) =
    (∑ w, ∑ x, mass p w * p x * s w x) at eq
  simp_rw [mass_update,he, mul_right_comm (mass p _) (p _) (s _ _)] at eq
  simp only [← Finset.mul_sum,hp,mul_one] at eq
  simpa only [mul_assoc,← Finset.mul_sum] using eq.symm

theorem good_predictor [Nonempty T] [Nonempty V] {p : V → ℝ} (hp : p ∈ simplex V)
    (s : (T → V) → T → V → ℝ) (a : ℝ)
    (he : ∀ w i x, s (update w i x) i (w i) = s w i (w i))
    (hb : ∀ w, (∀ i, p (w i) ≠ 0) → (Fintype.card T : ℝ)*a ≤ ∑ i, s w i (w i)) :
    ∃ w i, a ≤ ∑ x, s w i x * p x := by
  classical
  obtain ⟨⟨w,i⟩,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun z : (T → V) × T => ∑ x, s z.1 z.2 x * p x) Finset.univ_nonempty
  let b := ∑ x, s w i x * p x
  have hmass := sum_mass (T := T) hp.2
  have pos (v : T → V) : 0 ≤ mass p v := Finset.prod_nonneg fun j _ => hp.1 _
  have hle : (Fintype.card T : ℝ)*a ≤ ∑ v, mass p v * ∑ j, s v j (v j) := by
    rw [← one_mul ((Fintype.card T : ℝ)*a),← hmass,Finset.sum_mul]
    apply sum_le_sum
    intro v _
    by_cases hz : mass p v = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_left (hb v (fun j h => hz (prod_eq_zero (Finset.mem_univ j) h))) (pos v)
  have hhi (j : T) : (∑ v, mass p v * s v j (v j)) ≤ b := by
    rw [← resample hp.2 j (fun v x => s v j x) (fun v x => he v j x), ← one_mul b,← hmass,Finset.sum_mul]
    exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hm (v,j) (Finset.mem_univ _)) (pos v)
  simp_rw [Finset.mul_sum] at hle
  rw [Finset.sum_comm] at hle
  have h := hle.trans (sum_le_sum (fun j _ => hhi j))
  simp only [sum_const,card_univ,nsmul_eq_mul] at h
  exact ⟨w,i,le_of_mul_le_mul_left h (by exact_mod_cast (Fintype.card_pos (α := T)))⟩
end Sample

end TopologicalFLM
