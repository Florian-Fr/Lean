module

public import AdmissiblePrescribable.Spaces.Basic

@[expose] public section

/-!
# Joins (Blueprint §3.3) and the model `𝓗` (§3.4)

* `Cone.decomp`, `Join.coords`: join coordinates (Blueprint Lemma 3.4);
* `Join.mk_mem`, `Join.left_mem`, `Join.right_mem`: points of the join;
* `Join.invariant`: invariance under compatible actions;
* `hAct_mem_Hocolim`, `Hocolim_nonempty`.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

section General

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]

theorem mem_Cone {X : Set E₁} {a : E₁} :
    a ∈ Cone X ↔ a = 0 ∨ ∃ c : ℝ, 0 < c ∧ ∃ x ∈ X, a = c • x := Iff.rfl

theorem zero_mem_Cone (X : Set E₁) : (0 : E₁) ∈ Cone X := Or.inl rfl

theorem smul_mem_Cone {X : Set E₁} {x : E₁} (hx : x ∈ X) {c : ℝ} (hc : 0 ≤ c) :
    c • x ∈ Cone X := by
  rcases hc.eq_or_lt with rfl | hc
  · simpa using zero_mem_Cone X
  · exact Or.inr ⟨c, hc, x, hx, rfl⟩

theorem weight_zero {ω : E₁ → ℝ} (hω : ∀ (c : ℝ) x, ω (c • x) = c * ω x) : ω 0 = 0 := by
  simpa using hω 0 0

/-- Cone coordinates: a point of `Cone X` has weight `ω a ≥ 0`; weight `0` means `a = 0`, and
positive weight means `a = ω a • x` with `x ∈ X`. -/
theorem Cone.decomp {X : Set E₁} {ω : E₁ → ℝ} (hω : ∀ (c : ℝ) x, ω (c • x) = c * ω x)
    (hX : ∀ x ∈ X, ω x = 1) {a : E₁} (ha : a ∈ Cone X) :
    0 ≤ ω a ∧ (ω a = 0 → a = 0) ∧ (0 < ω a → ∃ x ∈ X, a = ω a • x) := by
  rcases ha with h | ⟨c, hc, x, hx, rfl⟩
  · rw [Set.mem_singleton_iff] at h
    subst h
    rw [weight_zero hω]
    exact ⟨le_rfl, fun _ => rfl, fun h => absurd h (lt_irrefl 0)⟩
  · rw [hω, hX x hx, mul_one]
    exact ⟨hc.le, fun h => absurd h hc.ne', fun _ => ⟨x, hx, rfl⟩⟩

/-- **Lemma 3.4 (join coordinates).** For `(A, B) ∈ X * Y` put `t = ω₂ B`. Then `t ∈ [0, 1]`,
`A = (1 - t) x` with `x ∈ X` if `t < 1`, `A = 0` if `t = 1`, `B = t y` with `y ∈ Y` if `t > 0`,
and `B = 0` if `t = 0`. -/
theorem Join.coords {ω₁ : E₁ → ℝ} {ω₂ : E₂ → ℝ} (hω₁ : ∀ (c : ℝ) x, ω₁ (c • x) = c * ω₁ x)
    (hω₂ : ∀ (c : ℝ) y, ω₂ (c • y) = c * ω₂ y) {X : Set E₁} {Y : Set E₂}
    (hX : ∀ x ∈ X, ω₁ x = 1) (hY : ∀ y ∈ Y, ω₂ y = 1) {p : E₁ × E₂}
    (hp : p ∈ Join ω₁ ω₂ X Y) :
    0 ≤ ω₂ p.2 ∧ ω₂ p.2 ≤ 1 ∧ (ω₂ p.2 < 1 → ∃ x ∈ X, p.1 = (1 - ω₂ p.2) • x) ∧
      (ω₂ p.2 = 1 → p.1 = 0) ∧ (0 < ω₂ p.2 → ∃ y ∈ Y, p.2 = ω₂ p.2 • y) ∧
      (ω₂ p.2 = 0 → p.2 = 0) := by
  obtain ⟨h1, h2, hsum⟩ := hp
  obtain ⟨a0, a1, a2⟩ := Cone.decomp hω₁ hX h1
  obtain ⟨b0, b1, b2⟩ := Cone.decomp hω₂ hY h2
  have hA : ω₁ p.1 = 1 - ω₂ p.2 := by linarith
  refine ⟨b0, by linarith, fun ht => ?_, fun ht => a1 (by linarith), b2, b1⟩
  obtain ⟨x, hx, hx'⟩ := a2 (by linarith)
  exact ⟨x, hx, by rw [hx', hA]⟩

theorem Join.mk_mem {ω₁ : E₁ → ℝ} {ω₂ : E₂ → ℝ} (hω₁ : ∀ (c : ℝ) x, ω₁ (c • x) = c * ω₁ x)
    (hω₂ : ∀ (c : ℝ) y, ω₂ (c • y) = c * ω₂ y) {X : Set E₁} {Y : Set E₂}
    (hX : ∀ x ∈ X, ω₁ x = 1) (hY : ∀ y ∈ Y, ω₂ y = 1) {x : E₁} {y : E₂} (hx : x ∈ X)
    (hy : y ∈ Y) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) • x, t • y) ∈ Join ω₁ ω₂ X Y := by
  refine ⟨smul_mem_Cone hx (by linarith), smul_mem_Cone hy ht0, ?_⟩
  simp only [hω₁, hω₂, hX x hx, hY y hy]
  ring

theorem Join.left_mem {ω₁ : E₁ → ℝ} {ω₂ : E₂ → ℝ}
    (hω₂ : ∀ (c : ℝ) y, ω₂ (c • y) = c * ω₂ y) {X : Set E₁} {Y : Set E₂}
    (hX : ∀ x ∈ X, ω₁ x = 1) {x : E₁} (hx : x ∈ X) : (x, (0 : E₂)) ∈ Join ω₁ ω₂ X Y := by
  refine ⟨by simpa using smul_mem_Cone hx zero_le_one, zero_mem_Cone Y, ?_⟩
  simp [hX x hx, weight_zero hω₂]

theorem Join.right_mem {ω₁ : E₁ → ℝ} {ω₂ : E₂ → ℝ}
    (hω₁ : ∀ (c : ℝ) x, ω₁ (c • x) = c * ω₁ x) {X : Set E₁} {Y : Set E₂}
    (hY : ∀ y ∈ Y, ω₂ y = 1) {y : E₂} (hy : y ∈ Y) : ((0 : E₁), y) ∈ Join ω₁ ω₂ X Y := by
  refine ⟨zero_mem_Cone X, by simpa using smul_mem_Cone hy zero_le_one, ?_⟩
  simp [hY y hy, weight_zero hω₁]

theorem Cone.invariant {X : Set E₁} {act : E₁ → E₁}
    (hlin : ∀ (c : ℝ) x, act (c • x) = c • act x) (h0 : act 0 = 0)
    (hX : Set.MapsTo act X X) {a : E₁} (ha : a ∈ Cone X) : act a ∈ Cone X := by
  rcases ha with h | ⟨c, hc, x, hx, rfl⟩
  · rw [Set.mem_singleton_iff] at h
    rw [h, h0]
    exact zero_mem_Cone X
  · rw [hlin]
    exact Or.inr ⟨c, hc, act x, hX hx, rfl⟩

theorem Join.invariant {ω₁ : E₁ → ℝ} {ω₂ : E₂ → ℝ} {X : Set E₁} {Y : Set E₂}
    {act₁ : E₁ → E₁} {act₂ : E₂ → E₂}
    (hlin₁ : ∀ (c : ℝ) x, act₁ (c • x) = c • act₁ x) (h0₁ : act₁ 0 = 0)
    (hlin₂ : ∀ (c : ℝ) y, act₂ (c • y) = c • act₂ y) (h0₂ : act₂ 0 = 0)
    (hX : Set.MapsTo act₁ X X) (hY : Set.MapsTo act₂ Y Y)
    (hω₁ : ∀ x, ω₁ (act₁ x) = ω₁ x) (hω₂ : ∀ y, ω₂ (act₂ y) = ω₂ y) {p : E₁ × E₂}
    (hp : p ∈ Join ω₁ ω₂ X Y) : (act₁ p.1, act₂ p.2) ∈ Join ω₁ ω₂ X Y :=
  ⟨Cone.invariant hlin₁ h0₁ hX hp.1, Cone.invariant hlin₂ h0₂ hY hp.2.1, by
    rw [hω₁, hω₂]; exact hp.2.2⟩

end General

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
