import RandomThresholds.TopologyAtlasDefects

/-! The exact rounded density surplus and integer role excess in the
near-surface probability regime. -/
namespace RandomThresholds

theorem rounded_margin_parameters
    (a q k u m d H : ℕ) (η : ℝ)
    (ha : 2≤a) (hη0 : 0≤η) (hη1 : η≤1) (hqk : q≤k)
    (hLower : ((a : ℝ)-η)*k≤u) (hTests : u+d≤m)
    (hm : m=⌈((a : ℝ)-η)*q⌉₊+H) :
    k≤q+H ∧ d≤H ∧ u+d≤a*q+H ∧ a*k≤u+(⌈η*q⌉₊+H) := by
  let b : ℝ := (a : ℝ)-η
  let B : ℕ := ⌈b*q⌉₊
  have hb : 1≤b := by
    dsimp [b]
    have ha' : (2:ℝ)≤a := by exact_mod_cast ha
    linarith
  have hq0 : 0≤b*q := mul_nonneg (by linarith) (by positivity)
  have hqk' : (q : ℝ)≤k := by exact_mod_cast hqk
  have hLower' : b*k≤u := hLower
  have hB : B≤u := by
    apply Nat.ceil_le.mpr
    exact (mul_le_mul_of_nonneg_left hqk' (by linarith)).trans hLower'
  have hm' : m=B+H := hm
  have hB' : (B : ℝ)<b*q+1 := Nat.ceil_lt_add_one hq0
  have hk : k≤q+H := by
    by_contra hh
    have hk' : q+H+1≤k := by omega
    have hk'' : (q : ℝ)+H+1≤k := by exact_mod_cast hk'
    have hK : b*((q : ℝ)+H+1)≤b*k := mul_le_mul_of_nonneg_left hk'' (by linarith)
    have hM : (u : ℝ)≤B+H := by exact_mod_cast (show u≤B+H by omega)
    have hbH : (H : ℝ)+1≤b*((H : ℝ)+1) := by
      nlinarith [show (0:ℝ)≤H by positivity]
    nlinarith
  have hBa : B≤a*q := by
    apply Nat.ceil_le.mpr
    push_cast
    dsimp [b]
    nlinarith [show (0:ℝ)≤q by positivity]
  have hk' : (k : ℝ)≤q+H := by exact_mod_cast hk
  have hEta : η*k≤(⌈η*q⌉₊ : ℕ)+H := by
    have h1 := mul_le_mul_of_nonneg_left hk' hη0
    have h2 : η*q≤(⌈η*q⌉₊ : ℕ) := Nat.le_ceil _
    have h3 : η*H≤(H : ℝ) := by nlinarith [show (0:ℝ)≤H by positivity]
    nlinarith
  have hLast : (a : ℝ)*k≤(u : ℝ)+(⌈η*q⌉₊ : ℕ)+H := by
    dsimp [b] at hLower'
    linarith
  have hlast : a*k≤u+(⌈η*q⌉₊+H) := by
    have hh : a*k≤u+⌈η*q⌉₊+H := by exact_mod_cast hLast
    simpa only [Nat.add_assoc] using hh
  exact ⟨hk,by omega,by omega,hlast⟩

end RandomThresholds
