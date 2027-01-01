module

public import TopComb.SphereIndependence.Cycles
public import TopComb.SphereIndependence.FlagUpper
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Independence numbers of simplicial spheres

Theorems 1.2 and 1.3 of arXiv:2608.05568. The examples use partial subdivisions
to attain the bounds for all sufficiently large vertex counts. The estimates for
the two maxima are separate, with the same asymptotic order for `d = 4, 5`.
-/

@[expose] public section

open Finset Filter Asymptotics

namespace TopComb.SphereIndependence

variable {d n : ℕ}

private theorem maximum_cases (flag : Bool) (d n : ℕ) :
    maximum flag d n = 0 ∨ maximum flag d n ∈ sizes flag d n := by
  rcases (sizes flag d n).eq_empty_or_nonempty with h | h
  · left
    simp [maximum, h]
  exact Or.inr (maximum_mem h)

theorem maximum_le (flag : Bool) (d n : ℕ) : maximum flag d n ≤ n := by
  rcases maximum_cases flag d n with h | ⟨K, hs, _, hn, I, hi, hc⟩
  · omega
  exact hc ▸ hn ▸ hi.card_le hs.1

/-- A finite form of Lemma 3.3 and Corollary 3.5 of arXiv:2608.05568. The
complement of an independent set has order at least `n^(1/⌊d/2⌋)` up to a
factor depending only on the dimension. -/
theorem maximum_upper (hd : 4 ≤ d) (flag : Bool) (n : ℕ) :
    (n : ℝ) ^ ((↑(d / 2) : ℝ)⁻¹) ≤
      (↑(2 * (d + 1) ^ (d - 1 - d / 2) + 1 : ℕ) : ℝ) * (n - (maximum flag d n : ℝ)) := by
  let c := 2 * (d + 1) ^ (d - 1 - d / 2)
  let m := d / 2
  let r := maximum flag d n
  have hm : m ≠ 0 := by dsimp [m]; omega
  have hr : r ≤ n := maximum_le flag d n
  have hb : r ≤ c * (n - r) ^ m := by
    rcases maximum_cases flag d n with h | ⟨K, hs, _, hn, I, hi, hc⟩
    · exact (show r = 0 from h).trans_le (Nat.zero_le _)
    have hs' : Triangulates K (d - 1 + 1) := by rwa [Nat.sub_add_cancel (by omega)]
    have h := hi.card_le_pow hs' (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ d), hn, hc,
      show d - 1 + 2 = d + 1 by omega] at h
  have hp : n ≤ ((c + 1) * (n - r)) ^ m := by
    rw [mul_pow]
    have h₁ := Nat.le_self_pow hm (n - r)
    have h₂ := Nat.mul_le_mul_right ((n - r) ^ m) (Nat.le_self_pow hm (c + 1))
    rw [add_mul, one_mul] at h₂
    omega
  apply le_of_pow_le_pow_left₀ hm
  · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (Nat.cast_le.2 hr))
  rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hm, ← Nat.cast_sub hr,
    ← Nat.cast_mul, ← Nat.cast_pow]
  exact_mod_cast hp

/-- The lower construction in Lemma 3.2 of arXiv:2608.05568. A join of cycles
has enough facets to subdivide exactly the number needed to reach `n` vertices. -/
theorem maximum_lower (hd : 4 ≤ d) (hn : 1 ≤ n) :
    (n : ℝ) - maximum false d n ≤
      (5 * (↑(d / 2) : ℝ) + 2) * (n : ℝ) ^ ((↑(d / 2) : ℝ)⁻¹) := by
  let m := d / 2
  let x := (n : ℝ) ^ ((m : ℝ)⁻¹)
  let t := ⌈x⌉₊ + 3
  let s := m * t + 2 * (d % 2)
  have hm : m ≠ 0 := by dsimp [m]; omega
  have hx : 1 ≤ x := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have ht : 4 ≤ t := by
    have h : 1 ≤ ⌈x⌉₊ := by exact_mod_cast hx.trans (Nat.le_ceil x)
    omega
  have hp : n ≤ t ^ m := by
    have h : x ≤ t := (Nat.le_ceil x).trans (Nat.cast_le.2 (Nat.le_add_right _ _))
    have h' := pow_le_pow_left₀ (by linarith : 0 ≤ x) h m
    dsimp only [x] at h'
    rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hm] at h'
    exact_mod_cast h'
  have hs : n - s ≤ maximum false d n := by
    rcases le_total s n with h | h
    · exact le_maximum ((supports_facets ht hd).realize (by omega) (by omega)
        (by simp) h (by dsimp [s, m] at *; omega))
    rw [Nat.sub_eq_zero_of_le h]
    exact Nat.zero_le _
  have hb : (n : ℝ) ≤ maximum false d n + (s : ℝ) := by
    exact_mod_cast (by omega : n ≤ maximum false d n + s)
  have h₁ : (t : ℝ) ≤ x + 4 := by
    dsimp [t]
    push_cast
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]
  have h₂ : (↑(d % 2) : ℝ) ≤ 1 := by exact_mod_cast (by omega : d % 2 ≤ 1)
  have h₃ : (s : ℝ) ≤ (m : ℝ) * (5 * x) + 2 * x := by
    dsimp [s]
    push_cast
    gcongr <;> linarith
  change (n : ℝ) - maximum false d n ≤ (5 * (m : ℝ) + 2) * x
  linarith

/-- **Independence in general simplicial spheres**, Theorems 1.2 and 3.4 of
arXiv:2608.05568. For fixed `d ≥ 4`, `n − β(d,n) = Θ(n^(1/⌊d/2⌋))`. -/
theorem general_theta (hd : 4 ≤ d) :
    (fun n : ℕ => (n : ℝ) - maximum false d n) =Θ[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((↑(d / 2) : ℝ)⁻¹)) := by
  have hp (n : ℕ) : (0 : ℝ) ≤ n - (maximum false d n : ℝ) :=
    sub_nonneg.2 (Nat.cast_le.2 (maximum_le _ _ _))
  constructor
  · refine isBigO_iff.2 ⟨5 * (↑(d / 2) : ℝ) + 2, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (hp n), Real.norm_of_nonneg (by positivity)]
    exact maximum_lower hd hn
  refine isBigO_iff.2 ⟨↑(2 * (d + 1) ^ (d - 1 - d / 2) + 1 : ℕ), ?_⟩
  filter_upwards with n
  rw [Real.norm_of_nonneg (hp n), Real.norm_of_nonneg (by positivity)]
  exact maximum_upper hd false n

/-- **Flag lower bound**, Theorems 1.3 and 4.3 of arXiv:2608.05568. Two cycles
of length `2t` and `d - 4` suspensions give `t^2` available edges. -/
theorem flag_lower (hd : 4 ≤ d) (n : ℕ) :
    (n : ℝ) - 4 * √(n : ℝ) - 2 * d ≤ maximum true d n := by
  rcases lt_or_ge n 4 with hn | hn
  · have : (n : ℝ) < 4 := by exact_mod_cast hn
    have : (4 : ℝ) ≤ d := by exact_mod_cast hd
    linarith [Nat.cast_nonneg (α := ℝ) (maximum true d n), Real.sqrt_nonneg (n : ℝ)]
  let t := max 4 ⌈√(n : ℝ)⌉₊
  let s := 4 * t + 2 * (d - 4)
  have ht : 4 ≤ t := le_max_left _ _
  have hx : (2 : ℝ) ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le (by
    norm_num
    exact_mod_cast hn)
  have hp : n ≤ t ^ 2 := by
    have h : √(n : ℝ) ≤ t := (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
    exact_mod_cast (Real.sq_sqrt (Nat.cast_nonneg n)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)
  have hs : n - s ≤ maximum true d n := by
    rcases le_total s n with h | h
    · exact le_maximum ((supports_cross_edges ht hd).realize (by omega) le_rfl
        (fun _ => rfl) h (by omega))
    rw [Nat.sub_eq_zero_of_le h]
    exact Nat.zero_le _
  have hb : (n : ℝ) ≤ maximum true d n + (s : ℝ) := by
    exact_mod_cast (by omega : n ≤ maximum true d n + s)
  have h₁ : (t : ℝ) ≤ √(n : ℝ) + 2 := by
    dsimp only [t]
    rw [Nat.cast_max]
    refine max_le (by norm_num; linarith) ?_
    linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (n : ℝ))]
  dsimp only [s] at hb
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hd] at hb
  norm_num at hb
  linarith

/-- **Flag upper bound**, Theorems 1.3 and 4.7 of arXiv:2608.05568. -/
theorem flag_upper (hd : d = 4 ∨ d = 5) (n : ℕ) :
    (maximum true d n : ℝ) ≤ n - √(12 * (n : ℝ)) + 7 := by
  have h := maximum_le true d n
  have hsq : 12 * n ≤ (n - maximum true d n + 7) ^ 2 := by
    rcases maximum_cases true d n with he | ⟨K, hs, hf, hn, I, hi, hc⟩
    · rw [he, Nat.sub_zero]
      nlinarith
    rcases hd with rfl | rfl
    · have ht := hi.flag_upper_four hs (hf rfl)
      rw [hn, hc] at ht
      omega
    have ht := hi.flag_upper_five hs (hf rfl)
    rw [hn, hc] at ht
    exact (Nat.le_add_right _ 12).trans (ht.trans (Nat.pow_le_pow_left (by omega) 2))
  have hb : √(12 * (n : ℝ)) ≤ ↑(n - maximum true d n + 7 : ℕ) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast hsq⟩
  rw [Nat.cast_add, Nat.cast_sub h] at hb
  norm_num only [Nat.cast_ofNat] at hb
  linarith

/-- **Independence in flag spheres**, the asymptotic conclusion of Theorem 1.3 of
arXiv:2608.05568. For each of `d = 4, 5`, `n − α(d,n) = Θ(√n)`. -/
theorem flag_theta (hd : d = 4 ∨ d = 5) :
    (fun n : ℕ => (n : ℝ) - maximum true d n) =Θ[atTop] (fun n : ℕ => √(n : ℝ)) := by
  have hp (n : ℕ) : (0 : ℝ) ≤ n - (maximum true d n : ℝ) :=
    sub_nonneg.2 (Nat.cast_le.2 (maximum_le _ _ _))
  constructor
  · refine isBigO_iff.2 ⟨4 + 2 * (d : ℝ), ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h₁ : (1 : ℝ) ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le (by simpa using hn)
    rw [Real.norm_of_nonneg (hp n), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [flag_lower (d := d) (by omega) n]
  refine isBigO_iff.2 ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 49] with n hn
  have h₁ : (7 : ℝ) ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hn)
  have h₂ : 2 * √(n : ℝ) ≤ √(12 * (n : ℝ)) := Real.le_sqrt_of_sq_le (by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [Real.norm_of_nonneg (hp n), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  linarith [flag_upper hd n]

end TopComb.SphereIndependence
