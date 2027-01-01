module

public import TopComb.MatrixLower.RecoveryCost
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity

/-!
# The cost transfer in Theorems 17 and 19 of arXiv:2612.05934v1

The matrix multiplication lower bound is needed only on the composed
algorithm from Theorem 17. Its worst-case cost includes one presentation
call and the explicitly counted input and recovery work. The theorem
uses monotonicity to pass from odd sizes to every sufficiently large size.
-/

@[expose] public section

noncomputable section

open Filter Asymptotics

namespace TopComb.MatrixLower

variable {K : Type*} [Field K] {ω b c : ℝ} {T : ℕ → ℝ}

/-- A single run of the presentation algorithm on the instance of Figure 6. -/
structure Call {n : ℕ} (E D : Mat K n) where
  /-- The certified minimal presentation. -/
  answer : Answer E D
  /-- Work charged to the solver call alone. -/
  work : ℕ

/-- Restriction of the presentation algorithm to the inputs in the reduction. -/
abbrev Solver (K : Type*) [Field K] :=
  ∀ (n : ℕ), 0 < n → (E D : Mat K n) → Call E D

/-- The composed multiplication algorithm, returning the product and total cost. -/
def multiply (S : Solver K) (n : ℕ) (hn : 0 < n) (E D : Mat K n) : Mat K n × ℕ :=
  let y := S n hn E D
  (y.answer.decode hn,y.work + overhead y.answer)

/-- A bound on every call made in the reduction, with the actual chain ranks. -/
def Bounds (S : Solver K) (T : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (E D : Mat K n), ((S n hn E D).work : ℝ) ≤ T (2*n+1)

/-- Theorem 17. One presentation call of rank `2n+1` suffices, for any
solver satisfying its claimed time bound. -/
theorem one_call {S : Solver K} (ht : Bounds S T)
    (n : ℕ) (hn : 0 < n) (E D : Mat K n) :
    (multiply S n hn E D).1 = E * D ∧
    ((multiply S n hn E D).2 : ℝ) ≤ T (2*n+1) + 40*(n:ℝ)^2 := by
  refine ⟨(S n hn E D).answer.decode_eq hn,?_⟩
  unfold multiply
  dsimp only
  rw [Nat.cast_add]
  exact add_le_add (ht n hn E D) (by exact_mod_cast overhead_le (S n hn E D).answer hn)

/-- Eventual lower growth with a positive constant independent of size. -/
def Lower (ω : ℝ) (T : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^ω ≤ T n

/-- The lower half of the paper's optimality assumption, restricted to
the concrete multiplication algorithm built from this solver. -/
def MultiplicationLower (ω : ℝ) (S : Solver K) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∃ (hn : 0 < n) (E D : Mat K n), c*(n:ℝ)^ω ≤ ((multiply S n hn E D).2 : ℝ)

theorem composition_lower {S : Solver K} (ht : Bounds S T) (hm : MultiplicationLower ω S) :
    Lower ω (fun n => T (2*n+1) + 40*(n:ℝ)^2) := by
  obtain ⟨a,ha,hh⟩ := hm
  refine ⟨a,ha,?_⟩
  filter_upwards [hh] with n hn
  obtain ⟨h,E,D,hc⟩ := hn
  exact hc.trans (one_call ht n h E D).2

theorem absorb_quadratic (h : 2 < ω) (hb : 0 ≤ b) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, b*(n:ℝ)^2 ≤ (c/2)*(n:ℝ)^ω := by
  have hw : 0 < ω-2 := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt ((2*b/c)^((ω-2)⁻¹))
  refine eventually_atTop.mpr ⟨N+1,fun n hn => ?_⟩
  have hne : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hs : (2*b/c)^((ω-2)⁻¹) ≤ (n:ℝ) :=
    hN.le.trans (by exact_mod_cast (show N ≤ n by omega))
  have hz := Real.rpow_le_rpow (by positivity) hs hw.le
  rw [Real.rpow_inv_rpow (by positivity) hw.ne'] at hz
  have h₁ : b ≤ c/2 * (n:ℝ)^(ω-2) := by linarith [(div_le_iff₀ hc).mp hz]
  have he : (n:ℝ)^(ω-2) * (n:ℝ)^2 = (n:ℝ)^ω := by
    rw [← Real.rpow_add_natCast hne, Nat.cast_ofNat,sub_add_cancel]
  rw [← he,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)

/-- An eventual multiplication lower bound at the sizes `2n+1`, with
quadratic overhead, transfers to all sufficiently large ranks. -/
theorem transfer (h : 2 < ω) (hb : 0 ≤ b) (ht : Monotone T)
    (hm : Lower ω (fun n => T (2*n+1) + b*(n:ℝ)^2)) : Lower ω T := by
  obtain ⟨c,hc,hh⟩ := hm
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hh.and (absorb_quadratic h hb hc))
  refine ⟨c/2/(4:ℝ)^ω,by positivity,eventually_atTop.mpr ⟨2*N+4,fun m hm => ?_⟩⟩
  let n := (m-1)/2
  obtain ⟨ha,hb'⟩ := hN n (by unfold n; omega)
  have h₁ : (c/2)*(n:ℝ)^ω ≤ T (2*n+1) := by dsimp only at ha; linarith
  have h₂ : (m:ℝ) ≤ 4*n := by exact_mod_cast (show m ≤ 4*n by unfold n; omega)
  have h₃ := Real.rpow_le_rpow (by positivity) h₂ (by linarith : 0 ≤ ω)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity)] at h₃
  calc
    _ ≤ c/2/(4:ℝ)^ω * ((4:ℝ)^ω * (n:ℝ)^ω) :=
      mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = c/2 * (n:ℝ)^ω := by rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    _ ≤ T (2*n+1) := h₁
    _ ≤ T m := ht (by unfold n; omega)

/-- Lower bound in Theorem 19. A minimal resolution also returns a minimal
presentation, so the same transfer applies when the call includes higher maps. -/
theorem theorem19_lower {S : Solver K} (h : 2 < ω) (hm : MultiplicationLower ω S)
    (ht : Bounds S T) (hmono : Monotone T) : Lower ω T :=
  transfer h (by norm_num : (0:ℝ) ≤ 40) hmono (composition_lower ht hm)

/-- The polynomial-time corollary of Theorem 17, including exponent two. -/
theorem one_call_power {S : Solver K} (ht : Bounds S T) (hw : 2 ≤ ω) (hb : 0 ≤ b)
    (h : ∀ᶠ m : ℕ in atTop, T m ≤ b*(m:ℝ)^ω) :
    ∀ᶠ n : ℕ in atTop, ∀ (hn : 0 < n) (E D : Mat K n),
      ((multiply S n hn E D).2 : ℝ) ≤ (b*(3:ℝ)^ω + 40)*(n:ℝ)^ω := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨N,fun n hn hpos E D => ?_⟩
  have h₁ : ((2*n+1 : ℕ) : ℝ) ≤ 3*n := by exact_mod_cast (show 2*n+1 ≤ 3*n by omega)
  have h₂ := Real.rpow_le_rpow (by positivity) h₁ (by linarith : 0 ≤ ω)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity)] at h₂
  have h₃ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpos : (1:ℝ) ≤ n) hw
  rw [Real.rpow_two] at h₃
  refine (one_call ht n hpos E D).2.trans ?_
  rw [add_mul,mul_assoc]
  exact add_le_add ((hN (2*n+1) (by omega)).trans (mul_le_mul_of_nonneg_left h₂ hb))
    (mul_le_mul_of_nonneg_left h₃ (by norm_num))

theorem Lower.isBigO (h : Lower ω T) : (fun n : ℕ => (n:ℝ)^ω) =O[atTop] T := by
  obtain ⟨a,ha,hh⟩ := h
  refine isBigO_iff.mpr ⟨a⁻¹,?_⟩
  filter_upwards [hh] with n hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),le_inv_mul_iff₀ ha]
  exact hn.trans (le_abs_self _)

/-- Combine the lower transfer with any established upper bound,
as in the last step of Theorem 19. -/
theorem theorem19_of_upper {S : Solver K} (h : 2 < ω) (hm : MultiplicationLower ω S)
    (ht : Bounds S T) (hmono : Monotone T)
    (hu : T =O[atTop] fun n : ℕ => (n:ℝ)^ω) : T =Θ[atTop] (fun n : ℕ => (n:ℝ)^ω) :=
  ⟨hu,(theorem19_lower h hm ht hmono).isBigO⟩

end TopComb.MatrixLower
