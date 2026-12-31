import RandomThresholds.TopologyChartLost
import Mathlib.Data.Nat.Sqrt

/-! Integer optimization of the actual E/k+g*k seam budget. -/
namespace RandomThresholds

theorem optimalSlabWidth (e g : ℕ) :
    ∃ k : ℕ, 0<k ∧ ∀ s : ℕ,k*s≤e →
      s+(2*k+7)*g ≤ 3*Nat.sqrt ((g+1)*e)+10*(g+1) := by
  let u := g+1
  let t := Nat.sqrt (e/u)
  let k := t+1
  have hu : 0<u := by dsimp [u]; omega
  have hk : 0<k := by dsimp [k]; omega
  have ht : t*t ≤ e/u := Nat.sqrt_le _
  have ht' : t*t*u ≤ e := (Nat.le_div_iff_mul_le hu).mp ht
  have htu : (u*t)*(u*t) ≤ u*e := by
    calc
      _ = u*(t*t*u) := by ring
      _ ≤ _ := Nat.mul_le_mul_left u ht'
  have hS : u*t ≤ Nat.sqrt (u*e) := Nat.le_sqrt.mpr htu
  have he : e/u < k*k := Nat.lt_succ_sqrt _
  have he' : e < k*k*u := (Nat.div_lt_iff_lt_mul hu).mp he
  refine ⟨k,hk,?_⟩
  intro s hs
  have hs' : s ≤ u*k := by
    by_contra h
    have h' : k*(u*k)<k*s := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge h) hk
    have hEq : k*(u*k)=k*k*u := by ring
    rw [hEq] at h'
    omega
  have hu' : g≤u := by dsimp [u]; omega
  calc
    _ ≤ u*k+(2*k+7)*u := Nat.add_le_add hs' (Nat.mul_le_mul_left _ hu')
    _ = 3*(u*t)+10*u := by dsimp [k]; ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left 3 hS) _

end RandomThresholds
