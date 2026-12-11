module

public import AdmissiblePrescribable.Statement
public import AdmissiblePrescribable.Combinatorics.Poset
public import TopComb.Basic.Average
public import TopComb.Spaces.Join

@[expose] public section

/-!
# The model `𝓗` of `hocolim(G)`: the actions, the order complex `Y`, the weights (Blueprint §3)

Basic facts about the objects of Theorem 1.3 in `Statement.lean`:

* the actions `qAct` on `ℝ^Q` and `hAct` on the ambient space of `Hocolim`: `qAct_mul`, `sum_qAct`,
  `continuous_qAct`, `continuous_hAct`, `isAct_hAct`;
* the order complex `Y` (Blueprint §3.2): closed, compact, invariant (`isCompact_Y`, `qAct_mem_Y`);
* the model `𝓗 = X_{N,k₁} * Y` (Blueprint §3.4): `omega1_of_mem_X`, `omega2_of_mem_Y`,
  `Hocolim.coords`, `hAct_mem_Hocolim`, `Hocolim_nonempty`.

The same facts for the general objects (`tupAct`, `X`, `J`, `Cone`, `Join`) are in the library:
`TopComb/Basic/Action.lean`, `TopComb/Spaces/Basic.lean`, `TopComb/Spaces/Join.lean`.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable
open TopComb

section Actions

variable {r : ℕ}

/-! ### The actions on `ℝ^Q` and on the ambient space of `Hocolim` -/

@[simp] theorem qAct_apply (π : Equiv.Perm (Fin r)) (y : (Fin r → Fin (r + 1)) → ℝ)
    (φ : Fin r → Fin (r + 1)) : qAct π y φ = y (tupAct π.symm φ) := rfl

@[simp] theorem qAct_one (y : (Fin r → Fin (r + 1)) → ℝ) : qAct 1 y = y := rfl

theorem qAct_mul (π σ : Equiv.Perm (Fin r)) (y : (Fin r → Fin (r + 1)) → ℝ) :
    qAct (π * σ) y = qAct π (qAct σ y) := by
  funext φ
  simp only [qAct_apply]
  congr 1

@[simp] theorem qAct_add (π : Equiv.Perm (Fin r)) (y y' : (Fin r → Fin (r + 1)) → ℝ) :
    qAct π (y + y') = qAct π y + qAct π y' := rfl

@[simp] theorem qAct_smul (π : Equiv.Perm (Fin r)) (c : ℝ) (y : (Fin r → Fin (r + 1)) → ℝ) :
    qAct π (c • y) = c • qAct π y := rfl

@[simp] theorem qAct_zero (π : Equiv.Perm (Fin r)) :
    qAct π (0 : (Fin r → Fin (r + 1)) → ℝ) = 0 := rfl

@[simp] theorem sum_qAct (π : Equiv.Perm (Fin r)) (y : (Fin r → Fin (r + 1)) → ℝ) :
    ∑ φ, qAct π y φ = ∑ φ, y φ :=
  Equiv.sum_comp (tupActEquiv π.symm) y

theorem continuous_qAct (π : Equiv.Perm (Fin r)) :
    Continuous (qAct π : ((Fin r → Fin (r + 1)) → ℝ) → _) :=
  continuous_pi fun φ => continuous_apply (tupAct π.symm φ)

theorem continuous_hAct {N : ℕ} (π : Equiv.Perm (Fin r)) :
    Continuous (hAct π : (Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ) → _) :=
  ((continuous_tupAct π).comp continuous_fst).prodMk ((continuous_qAct π).comp continuous_snd)

theorem isAct_hAct {N : ℕ} : IsAct (hAct (r := r) (N := N)) :=
  ⟨fun _ => rfl, fun γ σ x => by simp [hAct, tupAct_mul, qAct_mul]⟩

end Actions

section OrderComplex

variable {r : ℕ}

/-! ### The order complex `Y` -/

theorem mem_Y {dd : Fin r → ℕ} {y : (Fin r → Fin (r + 1)) → ℝ} :
    y ∈ Y dd ↔ (∀ φ, 0 ≤ y φ) ∧ (∀ φ, y φ ≠ 0 → φ ∈ Qlt dd) ∧ ∑ φ, y φ = 1 ∧
      ∀ φ ψ, y φ ≠ 0 → y ψ ≠ 0 → Pre φ ψ ∨ Pre ψ φ := Iff.rfl

theorem Y_le_one {dd : Fin r → ℕ} {y : (Fin r → Fin (r + 1)) → ℝ} (hy : y ∈ Y dd)
    (φ : Fin r → Fin (r + 1)) : y φ ≤ 1 := by
  rw [← hy.2.2.1]
  exact Finset.single_le_sum (fun ψ _ => hy.1 ψ) (mem_univ φ)

theorem isClosed_Y (dd : Fin r → ℕ) : IsClosed (Y dd) := by
  have h1 : IsClosed {y : (Fin r → Fin (r + 1)) → ℝ | ∀ φ, 0 ≤ y φ} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun φ => isClosed_le continuous_const (continuous_apply φ)
  have h2 : IsClosed {y : (Fin r → Fin (r + 1)) → ℝ | ∀ φ, φ ∉ Qlt dd → y φ = 0} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun φ => ?_
    by_cases h : φ ∈ Qlt dd
    · simp [h]
    · simpa [h] using isClosed_eq (continuous_apply φ) continuous_const
  have h3 : IsClosed {y : (Fin r → Fin (r + 1)) → ℝ | ∑ φ, y φ = 1} :=
    isClosed_eq (continuous_finsetSum _ fun φ _ => continuous_apply φ) continuous_const
  have h4 : IsClosed {y : (Fin r → Fin (r + 1)) → ℝ |
      ∀ φ ψ, ¬ (Pre φ ψ ∨ Pre ψ φ) → y φ * y ψ = 0} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun φ => isClosed_iInter fun ψ => ?_
    by_cases h : Pre φ ψ ∨ Pre ψ φ
    · simp [h]
    · exact isClosed_iInter fun _ => isClosed_eq
        (by fun_prop : Continuous fun y : (Fin r → Fin (r + 1)) → ℝ => y φ * y ψ)
        continuous_const
  have : Y dd = {y | ∀ φ, 0 ≤ y φ} ∩ {y | ∀ φ, φ ∉ Qlt dd → y φ = 0} ∩
      {y | ∑ φ, y φ = 1} ∩ {y | ∀ φ ψ, ¬ (Pre φ ψ ∨ Pre ψ φ) → y φ * y ψ = 0} := by
    ext y
    simp only [mem_Y, Set.mem_inter_iff, Set.mem_ofPred_eq, mul_eq_zero]
    constructor
    · rintro ⟨h0, hQ, hs, hc⟩
      refine ⟨⟨⟨h0, fun φ hφ => ?_⟩, hs⟩, fun φ ψ hφψ => ?_⟩
      · by_contra h
        exact hφ (hQ φ h)
      · by_contra h
        push Not at h
        exact hφψ (hc φ ψ h.1 h.2)
    · rintro ⟨⟨⟨h0, hQ⟩, hs⟩, hc⟩
      refine ⟨h0, fun φ hφ => ?_, hs, fun φ ψ hφ hψ => ?_⟩
      · by_contra h
        exact hφ (hQ φ h)
      · by_contra h
        rcases hc φ ψ h with h' | h'
        · exact hφ h'
        · exact hψ h'
  rw [this]
  exact ((h1.inter h2).inter h3).inter h4

theorem isCompact_Y (dd : Fin r → ℕ) : IsCompact (Y dd) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset (isClosed_Y dd)
    fun _y hy φ _ => ⟨hy.1 φ, Y_le_one hy φ⟩

theorem qAct_mem_Y {dd : Fin r → ℕ} (σ : Equiv.Perm (Fin r)) {y : (Fin r → Fin (r + 1)) → ℝ}
    (hy : y ∈ Y dd) : qAct σ y ∈ Y dd := by
  refine ⟨fun φ => hy.1 _, fun φ hφ => ?_, by rw [sum_qAct]; exact hy.2.2.1,
    fun φ ψ hφ hψ => ?_⟩
  · simpa using tupAct_mem_Qlt σ (hy.2.1 _ hφ)
  · rcases hy.2.2.2 _ _ hφ hψ with h | h
    · left
      simpa using (pre_tupAct_iff σ).mpr h
    · right
      simpa using (pre_tupAct_iff σ).mpr h

end OrderComplex

/-! ### The model `𝓗` -/

variable {r N : ℕ}

theorem omega1_smul (c : ℝ) (A : Fin r → Fin (N + 1) → ℝ) : omega1 (c • A) = c * omega1 A := by
  simp only [omega1, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

theorem omega2_smul (c : ℝ) (B : (Fin r → Fin (r + 1)) → ℝ) : omega2 (c • B) = c * omega2 B := by
  simp only [omega2, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]

@[simp] theorem omega1_tupAct (π : Equiv.Perm (Fin r)) (A : Fin r → Fin (N + 1) → ℝ) :
    omega1 (tupAct π A) = omega1 A := by
  unfold omega1
  congr 1
  exact Equiv.sum_comp π.symm (fun i => ∑ v, A i v)

@[simp] theorem omega2_qAct (π : Equiv.Perm (Fin r)) (B : (Fin r → Fin (r + 1)) → ℝ) :
    omega2 (qAct π B) = omega2 B :=
  sum_qAct π B

theorem continuous_omega1 : Continuous (omega1 : (Fin r → Fin (N + 1) → ℝ) → ℝ) := by
  unfold omega1
  fun_prop

theorem continuous_omega2 : Continuous (omega2 : ((Fin r → Fin (r + 1)) → ℝ) → ℝ) := by
  unfold omega2
  fun_prop

theorem omega1_of_mem_X {k : ℕ} (hr : 1 ≤ r) {x : Fin r → Fin (N + 1) → ℝ} (hx : x ∈ X r N k) :
    omega1 x = 1 := by
  unfold omega1
  rw [Finset.sum_congr rfl fun i _ => (hx.1 i).1.2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact div_self (by positivity)

theorem omega2_of_mem_Y {dd : Fin r → ℕ} {y : (Fin r → Fin (r + 1)) → ℝ} (hy : y ∈ Y dd) :
    omega2 y = 1 :=
  hy.2.2.1

theorem mem_Hocolim {dd : Fin r → ℕ}
    {p : (Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ)} :
    p ∈ Hocolim r N dd ↔ p ∈ Join omega1 omega2 (X r N (k1 dd)) (Y dd) := Iff.rfl

/-- **Lemma 3.4** for `𝓗`. -/
theorem Hocolim.coords (hr : 1 ≤ r) {dd : Fin r → ℕ}
    {p : (Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ)} (hp : p ∈ Hocolim r N dd) :
    0 ≤ omega2 p.2 ∧ omega2 p.2 ≤ 1 ∧
      (omega2 p.2 < 1 → ∃ x ∈ X r N (k1 dd), p.1 = (1 - omega2 p.2) • x) ∧
      (omega2 p.2 = 1 → p.1 = 0) ∧ (0 < omega2 p.2 → ∃ y ∈ Y dd, p.2 = omega2 p.2 • y) ∧
      (omega2 p.2 = 0 → p.2 = 0) :=
  Join.coords omega1_smul omega2_smul (fun _ hx => omega1_of_mem_X hr hx)
    (fun _ hy => omega2_of_mem_Y hy) hp

theorem hAct_mem_Hocolim {dd : Fin r → ℕ} (π : Equiv.Perm (Fin r))
    {p : (Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ)} (hp : p ∈ Hocolim r N dd) :
    hAct π p ∈ Hocolim r N dd :=
  Join.invariant (fun _ _ => rfl) rfl (fun _ _ => rfl) rfl (fun _ hx => tupAct_mem_X π hx)
    (fun _ hy => qAct_mem_Y π hy) (omega1_tupAct π) (omega2_qAct π) hp

/-- `𝓗` is nonempty as soon as `X_{N,k₁}` is, e.g. for `1 ≤ r ≤ N + 1`. -/
theorem Hocolim_nonempty (hr : 1 ≤ r) (hrN : r ≤ N + 1) (dd : Fin r → ℕ) :
    (Hocolim r N dd).Nonempty := by
  obtain ⟨x, hx⟩ := X_nonempty (k := k1 dd) hrN
  exact ⟨(x, 0), Join.left_mem omega2_smul (fun _ hx => omega1_of_mem_X hr hx) hx⟩

end AdmissiblePrescribable

end
