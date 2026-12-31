import RandomThresholds.TopologyHalfBoundary

/-! Actual distance (in parent steps) from a BFS depth to the first
lower half-integer contour or the global root. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex

def lowerSteps (k : ℕ) (i : Fin k) (d : ℕ) : ℕ :=
  if d ≤ i.1 then d else (d-i.1-1)%k+1

theorem lowerSteps_zero (k : ℕ) (i : Fin k) : lowerSteps k i 0 = 0 := by simp [lowerSteps]

theorem lowerSteps_le (k : ℕ) (i : Fin k) (d : ℕ) : lowerSteps k i d ≤ k := by
  unfold lowerSteps
  split
  · omega
  · have H := Nat.mod_lt (d-i.1-1) (Nat.zero_lt_of_lt i.2)
    omega

theorem mod_eq_residue_iff (k : ℕ) (i : Fin k) (d : ℕ) (h : i.1 ≤ d) :
    d%k=i.1 ↔ (d-i.1)%k=0 := by
  have Hi : i.1%k=i.1 := Nat.mod_eq_of_lt i.2
  change _ ↔ _
  constructor
  · intro hd
    have H : (d-i.1)+i.1 ≡ 0+i.1 [MOD k] := by
      rw [Nat.sub_add_cancel h,zero_add]
      exact hd.trans Hi.symm
    exact Nat.ModEq.add_right_cancel' i.1 H
  · intro hd
    have H : (d-i.1)+i.1 ≡ 0+i.1 [MOD k] := Nat.ModEq.add_right i.1 hd
    rw [Nat.sub_add_cancel h,zero_add] at H
    change d%k=i.1%k at H
    exact H.trans Hi

theorem lowerSteps_succ (k : ℕ) (i : Fin k) (d : ℕ) :
    lowerSteps k i (d+1) =
      if d%k=i.1 then 1 else lowerSteps k i d+1 := by
  have hk : 0 < k := Nat.zero_lt_of_lt i.2
  by_cases h₁ : d < i.1
  · have h₂ : d+1 ≤ i.1 := by omega
    have hmod : d%k=d := Nat.mod_eq_of_lt (by omega)
    have hn : d%k ≠ i.1 := by omega
    simp [lowerSteps,h₂,show d ≤ i.1 by omega,hn]
  · by_cases h₂ : d=i.1
    · subst d
      simp [lowerSteps,Nat.mod_eq_of_lt i.2]
    · have h₃ : i.1 < d := by omega
      have he : d+1-i.1-1 = d-i.1 := by omega
      have he' : d-i.1 = (d-i.1-1)+1 := by omega
      simp only [lowerSteps,ite_eq_right (show ¬ d+1 ≤ i.1 by omega),
        ite_eq_right (show ¬ d ≤ i.1 by omega),he]
      by_cases hr : d%k=i.1
      · rw [ite_eq_left hr,(mod_eq_residue_iff k i d (by omega)).mp hr]
      · rw [ite_eq_right hr]
        have hne : (d-i.1)%k≠0 := fun h => hr ((mod_eq_residue_iff k i d (by omega)).mpr h)
        have H : (d-i.1)%k = (d-i.1-1)%k+1 := by
          have H₀ := congrArg (fun n : ℕ => n%k) he'
          have hf := Nat.add_mod (d-i.1-1) 1 k
          by_cases hk' : k=1
          · subst k
            exact (hne (Nat.mod_one _)).elim
          · have h1 : 1%k=1 := Nat.mod_eq_of_lt (by omega)
            rw [h1] at hf
            have hn : (d-i.1-1)%k+1 < k := by
              have H := Nat.mod_lt (d-i.1-1) hk
              by_contra h
              have heq : (d-i.1-1)%k+1=k := by omega
              rw [heq,Nat.mod_self] at hf
              exact hne (H₀.trans hf)
            rw [Nat.mod_eq_of_lt hn] at hf
            exact H₀.trans hf
        omega

end TriComplex
end RandomThresholds
