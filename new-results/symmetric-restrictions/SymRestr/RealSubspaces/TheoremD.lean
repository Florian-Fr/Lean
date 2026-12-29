module

public import SymRestr.ComplexSubspaces.TheoremE
public import SymRestr.RealSubspaces.Count
public import SymRestr.RealSubspaces.Lines
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Theorem D for the signed number of subspaces

Let `d₁, …, dₘ` be odd and `n = τ + 4`. The number `N_ℝ(d₁, …, dₘ)` is the absolute value of the
signed number of the `4`-dimensional subspaces of `ℝⁿ` on which real forms of these degrees vanish,
for all forms such that these subspaces are nondegenerate, in particular for generic forms.

* `SymRestr.realSubspaceCount d`: the number `N_ℝ(d₁, …, dₘ)`;
* `SymRestr.existsUnique_isSignedCount`, `SymRestr.realSubspaceCount_eq`: it is well defined and
  equal to the coefficient `SymRestr.realCountCoeff d`;
* `SymRestr.theorem_D`: **Theorem D**, the formula;
* `SymRestr.theorem_D_count_asymptotic`: **Theorem D**, the asymptotics;
* `SymRestr.realSubspaceCount_cubic_asymptotic`, `SymRestr.log_realSubspaceCount_one_form`: cubic
  forms and one form;
* `SymRestr.log_complexSubspaceCount_four_real`: `log N_ℂ(d; 4) ∼ 2 log N_ℝ(d)` for odd `d → ∞`;
* `SymRestr.log_complexSubspaceCount_two`: `log N_ℂ(d; 2) ∼ 2 log d‼` for odd `d → ∞`, where `d‼` is
  the signed number of lines.
-/

@[expose] public section

noncomputable section

open Filter Topology Real Module
open scoped Nat

namespace SymRestr

variable {m : ℕ} {d : Fin m → ℕ}

/-! ### The number -/

/-- `N` is the absolute value of the signed number of the `4`-dimensional subspaces of `ℝⁿ`,
`n = τ + 4`, on which `f₁, …, fₘ` vanish, for all tuples `f` of forms of degrees `d₁, …, dₘ` for
which these subspaces are nondegenerate. The isomorphism `Φ` of the coordinate spaces changes all
signs by the same factor. -/
def IsSignedCount (d : Fin m → ℕ) (N : ℕ) : Prop :=
  ∀ (Φ : (∀ i, Form (EuclideanSpace ℝ (Fin 4)) (d i)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin (tau d))))
    (f : ∀ i, Form (EuclideanSpace ℝ (Fin (tau d + 4))) (d i)),
    (∀ V ∈ realZeroSubspaces 4 f, IsNondegenerateOn (𝕜 := ℝ) (formMap f) V) →
      ∃ hfin : (realZeroSubspaces 4 f).Finite, |∑ V ∈ hfin.toFinset, subspaceSign Φ f V| = N

/-- **The number `N_ℝ(d₁, …, dₘ)`** for odd degrees: the absolute value of the signed number of the
`4`-dimensional subspaces on which generic real forms of the degrees `d₁, …, dₘ` on `ℝⁿ`,
`n = τ + 4`, vanish. -/
def realSubspaceCount (d : Fin m → ℕ) : ℕ := sInf {N | IsSignedCount d N}

/-- Every signed number is equal to the coefficient. -/
theorem IsSignedCount.eq_realCountCoeff (hd : ∀ i, Odd (d i)) {N : ℕ} (h : IsSignedCount d N) :
    (N : ℚ) = realCountCoeff d := by
  obtain ⟨Φ⟩ := nonempty_coordinates_subspaces hd
  obtain ⟨f, hf⟩ := (isOpen_dense_nondegenerate_subspaces hd rfl).2.nonempty
  obtain ⟨hfin, h1⟩ := h Φ f hf
  rw [← abs_signed_count_subspaces hd rfl Φ hf hfin, h1, Int.cast_natCast]

/-- **The signed number does not depend on the forms.** -/
theorem existsUnique_isSignedCount (hd : ∀ i, Odd (d i)) : ∃! N, IsSignedCount d N := by
  obtain ⟨Φ⟩ := nonempty_coordinates_subspaces hd
  obtain ⟨f, hf⟩ := (isOpen_dense_nondegenerate_subspaces hd rfl).2.nonempty
  have hfin := finite_zeroSubspaces hf
  have h1 := abs_signed_count_subspaces hd rfl Φ hf hfin
  refine ⟨(∑ V ∈ hfin.toFinset, subspaceSign Φ f V).natAbs, fun Φ' f' hf' => ?_, fun N hN => ?_⟩
  · have hfin' := finite_zeroSubspaces hf'
    refine ⟨hfin', ?_⟩
    have h2 := abs_signed_count_subspaces hd rfl Φ' hf' hfin'
    rw [Int.natCast_natAbs]
    exact_mod_cast h2.trans h1.symm
  · have h2 := hN.eq_realCountCoeff hd
    have h3 : ((N : ℤ) : ℚ) = ((|∑ V ∈ hfin.toFinset, subspaceSign Φ f V| : ℤ) : ℚ) := by
      rw [h1, ← h2, Int.cast_natCast]
    have h4 : (N : ℤ) = |∑ V ∈ hfin.toFinset, subspaceSign Φ f V| := by exact_mod_cast h3
    rw [← Int.natCast_natAbs] at h4
    exact_mod_cast h4

theorem isSignedCount_realSubspaceCount (hd : ∀ i, Odd (d i)) :
    IsSignedCount d (realSubspaceCount d) :=
  Nat.sInf_mem (s := {N | IsSignedCount d N}) (existsUnique_isSignedCount hd).exists

/-- `N_ℝ(d₁, …, dₘ)` is the coefficient `SymRestr.realCountCoeff d`. -/
theorem realSubspaceCount_eq (hd : ∀ i, Odd (d i)) :
    (realSubspaceCount d : ℚ) = realCountCoeff d :=
  (isSignedCount_realSubspaceCount hd).eq_realCountCoeff hd

theorem realSubspaceCount_eq_real (hd : ∀ i, Odd (d i)) :
    (realSubspaceCount d : ℝ) = (realCountCoeff d : ℝ) := by
  rw [← realSubspaceCount_eq hd, Rat.cast_natCast]

/-! ### Theorem D -/

/-- **Theorem D, the formula.** Let `d₁, …, dₘ` be odd, `g = ∏ g_{dᵢ}` and `b` the degree of `g`,
which is even. Then `N_ℝ(d₁, …, dₘ) = ∏ c_{dᵢ} ([t^{b/2}] g + [t^{b/2-1}] g)`. -/
theorem theorem_D (hd : ∀ i, Odd (d i)) {g : Polynomial ℕ} (hg : g = ∏ i, polyG (d i)) {b : ℕ}
    (hb : b = g.natDegree) :
    Even b ∧ realSubspaceCount d =
      (∏ i, factorC (d i)) * (g.coeff (b / 2) + if b = 0 then 0 else g.coeff (b / 2 - 1)) := by
  obtain ⟨h1, h2⟩ := theorem_D_formula hd hg hb
  refine ⟨h1, ?_⟩
  rw [← realSubspaceCount_eq hd] at h2
  split_ifs at h2 ⊢ <;> exact_mod_cast h2

/-- **Theorem D, the asymptotics.** `N_ℝ(d₁, …, dₘ) ∼ √(2/(πσ²)) ∏ c_{dᵢ} g_{dᵢ}(1)` as
`σ² = ∑ v_{dᵢ} → ∞`, uniformly in the number of forms and their degrees. -/
theorem theorem_D_count_asymptotic {ε : ℝ} (hε : 0 < ε) : ∃ σ₀ : ℝ, ∀ (m : ℕ) (d : Fin m → ℕ),
    (∀ i, Odd (d i)) → σ₀ ≤ √(∑ i, varV (d i)) →
      |(realSubspaceCount d : ℝ) / (√(2 / (π * ∑ i, varV (d i))) *
        ∏ i, (factorC (d i) * (polyG (d i)).eval 1 : ℝ)) - 1| ≤ ε := by
  obtain ⟨σ₀, h⟩ := theorem_D_asymptotic hε
  refine ⟨σ₀, fun m d hd h1 => ?_⟩
  rw [realSubspaceCount_eq_real hd]
  exact h m d hd h1

/-- **Cubic forms.** `N_ℝ(3, …, 3) ∼ 5/(2√(πm)) 225^m` as the number `m` of forms tends to
infinity. -/
theorem realSubspaceCount_cubic_asymptotic :
    Tendsto (fun m : ℕ => (realSubspaceCount (fun _ : Fin m => 3) : ℝ) /
      (5 / (2 * √(π * m)) * 225 ^ m)) atTop (𝓝 1) :=
  realCountCoeff_cubic_asymptotic.congr fun m => by
    rw [realSubspaceCount_eq_real fun _ => by decide]

/-- `N_ℝ(3)`, `N_ℝ(3, 3)` and `N_ℝ(3, 3, 3)` are `189`, `37017` and `7439445`. -/
theorem realSubspaceCount_cubic : realSubspaceCount (fun _ : Fin 1 => 3) = 189 ∧
    realSubspaceCount (fun _ : Fin 2 => 3) = 37017 ∧
      realSubspaceCount (fun _ : Fin 3 => 3) = 7439445 := by
  have h (m : ℕ) := realSubspaceCount_eq (d := fun _ : Fin m => 3) fun _ => by decide
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  rw [realCountCoeff_cubic_one] at h1
  rw [realCountCoeff_cubic_two] at h2
  rw [realCountCoeff_cubic_three] at h3
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

/-- **One form.** `log N_ℝ(d) ∼ d³ log d / 12` for odd `d → ∞`. -/
theorem log_realSubspaceCount_one_form :
    Tendsto (fun d : ℕ => log (realSubspaceCount (fun _ : Fin 1 => d) : ℝ) /
      (1 / 12 * (d : ℝ) ^ 3 * log d)) oddToInfty (𝓝 1) := by
  refine log_realCountCoeff_one_form.congr' ?_
  filter_upwards [eventually_odd] with d hd
  rw [realSubspaceCount_eq_real fun _ => hd]

/-- `log N_ℂ(d; 4) ∼ 2 log N_ℝ(d)` for odd `d → ∞`. -/
theorem log_complexSubspaceCount_four_real :
    Tendsto (fun d : ℕ => log (complexSubspaceCount 4 (fun _ : Fin 1 => d) : ℝ) /
      (2 * log (realSubspaceCount (fun _ : Fin 1 => d) : ℝ))) oddToInfty (𝓝 1) := by
  refine log_complexSubspaceCount_four.congr' ?_
  filter_upwards [eventually_odd] with d hd
  rw [realSubspaceCount_eq_real fun _ => hd]

/-! ### Lines -/

/-- `d! ≤ (d‼)²` and `d‼ ≤ d^{(d-1)/2}` for odd `d = 2r + 1`. -/
theorem doubleFactorial_bounds (r : ℕ) :
    (2 * r + 1)! ≤ (2 * r + 1)‼ ^ 2 ∧ (2 * r + 1)‼ ≤ (2 * r + 1) ^ r := by
  constructor
  · rw [Nat.factorial_eq_mul_doubleFactorial, pow_two]
    refine Nat.mul_le_mul_left _ ?_
    rw [Nat.doubleFactorial_eq_prod_even, Nat.doubleFactorial_eq_prod_odd]
    exact Finset.prod_le_prod fun i _ => Nat.le_succ _
  · rw [Nat.doubleFactorial_eq_prod_odd]
    refine (Finset.prod_le_pow_card _ _ (2 * r + 1) fun i hi => ?_).trans (by simp)
    have := Finset.mem_range.1 hi
    omega

/-- `2 log d‼ ∼ d log d` for odd `d → ∞`. -/
theorem log_doubleFactorial :
    Tendsto (fun d : ℕ => 2 * log (d‼ : ℝ) / (d * log d)) oddToInfty (𝓝 1) := by
  have h1 : Tendsto (fun d : ℕ => 1 - (log (d : ℝ))⁻¹) oddToInfty (𝓝 1) := by
    simpa using (tendsto_log_atTop.comp tendsto_cast_oddToInfty).inv_tendsto_atTop.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [tendsto_cast_oddToInfty.eventually_gt_atTop 1, eventually_odd] with d hd ho
    have hl : 0 < log (d : ℝ) := log_pos hd
    have hd0 : (0 : ℝ) < d := by linarith
    obtain ⟨r, rfl⟩ := ho
    obtain ⟨h2, h3⟩ := doubleFactorial_bounds r
    have hf : (0 : ℝ) < ((2 * r + 1)‼ : ℕ) := by exact_mod_cast Nat.doubleFactorial_pos _
  · rw [le_div_iff₀ (by positivity)]
    have h4 : log (((2 * r + 1)! : ℕ) : ℝ) ≤ 2 * log (((2 * r + 1)‼ : ℕ) : ℝ) := by
      have h5 : (((2 * r + 1)! : ℕ) : ℝ) ≤ (((2 * r + 1)‼ : ℕ) : ℝ) ^ 2 := by exact_mod_cast h2
      have h6 := log_le_log (by exact_mod_cast Nat.factorial_pos _) h5
      rwa [log_pow, Nat.cast_ofNat] at h6
    have h5 := Stirling.le_log_factorial_stirling (n := 2 * r + 1) (by omega)
    have h6 : 0 ≤ log (2 * π) := log_nonneg (by nlinarith [pi_gt_three])
    have h7 : (1 - (log ((2 * r + 1 : ℕ) : ℝ))⁻¹) *
        (((2 * r + 1 : ℕ) : ℝ) * log ((2 * r + 1 : ℕ) : ℝ)) =
          ((2 * r + 1 : ℕ) : ℝ) * log ((2 * r + 1 : ℕ) : ℝ) - ((2 * r + 1 : ℕ) : ℝ) := by
      field_simp
    rw [h7]
    linarith
  · rw [div_le_one (by positivity)]
    have h4 : log (((2 * r + 1)‼ : ℕ) : ℝ) ≤ r * log ((2 * r + 1 : ℕ) : ℝ) := by
      rw [← log_pow]
      exact log_le_log hf (by exact_mod_cast h3)
    have h5 : ((2 * r + 1 : ℕ) : ℝ) = 2 * r + 1 := by push_cast; ring
    nlinarith

/-- **Lines.** `log N_ℂ(d; 2) ∼ 2 log d‼` for odd `d → ∞`, where `d‼` is the signed number of the
lines on a generic real hypersurface (`SymRestr.signed_count_lines_hypersurface`) and `N_ℂ(d; 2)`
the number of the lines on a generic complex hypersurface of the same degree. -/
theorem log_complexSubspaceCount_two :
    Tendsto (fun d : ℕ => log (complexSubspaceCount 2 (fun _ : Fin 1 => d) : ℝ) /
      (2 * log (d‼ : ℝ))) oddToInfty (𝓝 1) := by
  have h1 := (log_complexSubspaceCount_one_form (k := 2) le_rfl).mono_left
    (oddToInfty_le fun d hd => by
      rw [monomialCount_two]
      exact (hd.add_one).two_dvd)
  have h2 := h1.div log_doubleFactorial one_ne_zero
  rw [div_one] at h2
  refine h2.congr' ?_
  filter_upwards [tendsto_cast_oddToInfty.eventually_gt_atTop 1] with d hd
  have h3 : 0 < log (d : ℝ) := log_pos hd
  have h4 : (0 : ℝ) < d := by linarith
  have h5 : ((2 - 1)! : ℝ) = 1 := by norm_num
  simp only [Pi.div_apply, Nat.add_one_sub_one, pow_one, h5, div_one]
  field_simp

end SymRestr
