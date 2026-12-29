module

public import SymRestr.ComplexSubspaces.Count
public import SymRestr.TheoremEExamples
public import SymRestr.TheoremEValue

/-!
# Theorem E for the number of the complex subspaces

Let `N_ℂ(d; k)` be the number `SymRestr.complexSubspaceCount k d` of the `k`-dimensional
subspaces of `ℂⁿ`, `n = k + M/k`, `M = ∑_i M_{d_i}`, `M_d = C(d + k - 1, k - 1)`, on which generic
forms of degrees `d₁, …, d_m` vanish. By `SymRestr.complexSubspaceCount_eq` it is the
coefficient treated in `SymRestr/TheoremE.lean`, `SymRestr/TheoremEAsymptotics.lean` and
`SymRestr/TheoremEExamples.lean`.

* `SymRestr.theorem_E`:
  `N_ℂ(d; k) ~ √k ∏_{j=1}^{k-1} j! / (2π)^{(k-1)/2} · a^{-(k²-1)/2} ∏ d_i^{M_{d_i}}` as `a → ∞`,
  uniformly in the number of forms and their degrees;
* `SymRestr.theorem_E_generic`: the same for the number of the subspaces for each tuple in an open
  dense set of tuples of forms;
* `SymRestr.complexSubspaceCount_eq_integral`: the integral formula of Lemma 5.1;
* `SymRestr.log_complexSubspaceCount_one_form`, `SymRestr.complexSubspaceCount_lines`,
  `SymRestr.log_complexSubspaceCount_four`: the consequences for one form;
* `SymRestr.complexSubspaceCount_four_three`: a generic cubic form in `9` variables vanishes on
  `321489` subspaces of dimension `4`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Filter Topology Real

namespace SymRestr

theorem complexSubspaceCount_eq_real {k m : ℕ} {d : Fin m → ℕ} (hk : 1 ≤ k)
    (hM : k ∣ ∑ i, monomialCount k (d i)) :
    (complexSubspaceCount k d : ℝ) = (complexCountCoeff k d : ℝ) := by
  exact_mod_cast congrArg (fun x : ℚ ↦ (x : ℝ)) (complexSubspaceCount_eq hk hM)

/-- **Theorem E.** Let `k ≥ 1`. For every `ε > 0` there is `A` such that for all `m` and all
`d₁, …, d_m ≥ 1` with `k ∣ ∑ M_{d_i}` and `a = ∑ a_{d_i} ≥ A` the quotient of the number
`N_ℂ(d; k)` of the `k`-dimensional subspaces of `ℂⁿ`, `n = k + (∑ M_{d_i})/k`, on which generic
forms of degrees `d₁, …, d_m` vanish, and
`√k ∏_{j=1}^{k-1} j! / (2π)^{(k-1)/2} · a^{-(k²-1)/2} ∏ d_i^{M_{d_i}}` differs from `1` by at most
`ε`. -/
theorem theorem_E {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ,
    ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 1 ≤ d i) → k ∣ ∑ i, monomialCount k (d i) →
      A ≤ ∑ i, varA k (d i) →
        |(complexSubspaceCount k d : ℝ) /
          (√k * (∏ j ∈ Icc 1 (k - 1), (j.factorial : ℝ)) / (2 * π) ^ (((k : ℝ) - 1) / 2) *
            (∑ i, varA k (d i)) ^ (-(((k : ℝ) ^ 2 - 1) / 2)) *
              ∏ i, (d i : ℝ) ^ monomialCount k (d i)) - 1| ≤ ε := by
  obtain ⟨A, hA⟩ := theorem_E_asymptotic hk hε
  refine ⟨A, fun m d hd hM ha ↦ ?_⟩
  rw [complexSubspaceCount_eq_real hk hM]
  exact hA m d hd hM ha

/-- **Theorem E for an open dense set of forms.** For every `ε > 0` there is `A` such that for all
degrees `d₁, …, d_m ≥ 1` with `k ∣ ∑ M_{d_i}` and `a = ∑ a_{d_i} ≥ A` there is an open dense set of
tuples of forms of these degrees on `ℂⁿ`, `n = k + (∑ M_{d_i})/k`, which vanish on finitely many
`k`-dimensional subspaces, and the quotient of their number and
`√k ∏_{j=1}^{k-1} j! / (2π)^{(k-1)/2} · a^{-(k²-1)/2} ∏ d_i^{M_{d_i}}` differs from `1` by at most
`ε`. -/
theorem theorem_E_generic {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ,
    ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 1 ≤ d i) → k ∣ ∑ i, monomialCount k (d i) →
      A ≤ ∑ i, varA k (d i) →
        ∃ U : Set (∀ i, CForm (k + (∑ i, monomialCount k (d i)) / k) (d i)), IsOpen U ∧ Dense U ∧
          ∀ f ∈ U, (zeroSubspaces f k).Finite ∧
            |((zeroSubspaces f k).ncard : ℝ) /
              (√k * (∏ j ∈ Icc 1 (k - 1), (j.factorial : ℝ)) / (2 * π) ^ (((k : ℝ) - 1) / 2) *
                (∑ i, varA k (d i)) ^ (-(((k : ℝ) ^ 2 - 1) / 2)) *
                  ∏ i, (d i : ℝ) ^ monomialCount k (d i)) - 1| ≤ ε := by
  obtain ⟨A, hA⟩ := theorem_E hk hε
  refine ⟨A, fun m d hd hM ha ↦ ?_⟩
  obtain ⟨U, hU, hUd, h⟩ := isGenericCount_complexSubspaceCount (d := d) hk hM
  refine ⟨U, hU, hUd, fun f hf ↦ ⟨(h f hf).1, ?_⟩⟩
  rw [(h f hf).2]
  exact hA m d hd hM ha

/-- **Lemma 5.1 for the number of the subspaces.** For `n = k + M/k`,
`N_ℂ(d; k) = 1/(k! (2π)ᵏ) ∫ ∏ F_{d_i}(z) (z₁ ⋯ z_k)^{-(n-k)} |Δ(z)|² dθ` over `[-π, π]ᵏ`, where
`z_j = e^{iθ_j}`. -/
theorem complexSubspaceCount_eq_integral {k m : ℕ} {d : Fin m → ℕ} (hk : 1 ≤ k)
    (hM : k ∣ ∑ i, monomialCount k (d i)) :
    (complexSubspaceCount k d : ℂ) =
      1 / (k.factorial * (2 * π) ^ k) * ∫ θ in torusBox k,
        MvPolynomial.aeval (torusPoint θ) (∏ i, weightProd k (d i)) *
          ((∏ j, torusPoint θ j) ^ ((∑ i, monomialCount k (d i)) / k))⁻¹ *
            ((‖vandProd (torusPoint θ)‖ ^ 2 : ℝ) : ℂ) := by
  have h := lemma_5_1 hk (Nat.le_add_right k ((∑ i, monomialCount k (d i)) / k))
    (MvPolynomial.map (algebraMap ℚ ℂ) (∏ i, weightProd k (d i)))
  simp only [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, Nat.add_sub_cancel_left] at h
  rw [← h]
  have h1 : offDiagProd k ℂ = MvPolynomial.map (algebraMap ℚ ℂ) (offDiagProd k ℚ) := by
    simp [offDiagProd, map_prod]
  rw [h1, ← map_mul, MvPolynomial.coeff_map]
  have h2 := congrArg (algebraMap ℚ ℂ) (complexSubspaceCount_eq (d := d) hk hM)
  rw [complexCountCoeff, map_mul, map_inv₀, map_natCast, map_natCast] at h2
  exact h2

/-- **One form, `d → ∞`.** Let `k ≥ 2`. Then `log N_ℂ(d; k) ~ d^{k-1}/(k-1)! · log d` as `d → ∞`,
for the degrees `d` such that `k` divides `M_d`. -/
theorem log_complexSubspaceCount_one_form {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun d : ℕ ↦ log (complexSubspaceCount k (fun _ : Fin 1 ↦ d) : ℝ) /
      ((d : ℝ) ^ (k - 1) / (k - 1).factorial * log d)) (dvdToInfty k) (𝓝 1) := by
  refine (log_complexCountCoeff_one_form hk).congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with d hd
  rw [complexSubspaceCount_eq_real (by omega) (by simpa using hd)]

/-- **Lines.** `N_ℂ(d; 2) ~ √(27/π) d^{d-1/2}` for one form of odd degree `d → ∞`. -/
theorem complexSubspaceCount_lines :
    Tendsto (fun d : ℕ ↦ (complexSubspaceCount 2 (fun _ : Fin 1 ↦ d) : ℝ) /
      (√(27 / π) * (d : ℝ) ^ ((d : ℝ) - 1 / 2))) oddToInfty (𝓝 1) := by
  refine complexCountCoeff_lines.congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with d hd
  rw [complexSubspaceCount_eq_real one_le_two]
  simpa [monomialCount_two] using (Odd.add_one hd).two_dvd

/-- `log N_ℂ(d; 4) ~ 2 log N` for odd `d → ∞`, where `N` is the number `SymRestr.realCountCoeff` of
Theorem D. -/
theorem log_complexSubspaceCount_four :
    Tendsto (fun d : ℕ ↦ log (complexSubspaceCount 4 (fun _ : Fin 1 ↦ d) : ℝ) /
      (2 * log (realCountCoeff (fun _ : Fin 1 ↦ d) : ℝ))) oddToInfty (𝓝 1) := by
  refine log_complexCountCoeff_four.congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with d hd
  rw [complexSubspaceCount_eq_real (by norm_num) (by simpa using four_dvd_monomialCount hd)]

/-- **Cubic forms in `9` variables.** `N_ℂ(3; 4) = 321489`: a generic complex cubic form on `ℂ⁹`
vanishes on `321489` subspaces of dimension `4`. -/
theorem complexSubspaceCount_four_three : complexSubspaceCount 4 (fun _ : Fin 1 ↦ 3) = 321489 := by
  have h := complexSubspaceCount_eq (k := 4) (d := fun _ : Fin 1 ↦ 3) (by norm_num) (by decide)
  rw [complexCountCoeff_four_three.1] at h
  exact_mod_cast h

end SymRestr
