module

public import TopComb.Spaces.Basic

@[expose] public section

/-!
# Joins (Blueprint (`papers/2612.02152/docs/blueprint.md`) §3.3)

* `Cone.decomp`, `Join.coords`: join coordinates (Blueprint Lemma 3.4);
* `Join.mk_mem`, `Join.left_mem`, `Join.right_mem`: points of the join;
* `Join.invariant`: invariance under compatible actions.

The model `𝓗` of `hocolim(G)` (§3.4: `hAct_mem_Hocolim`, `Hocolim_nonempty`) is in
`AdmissiblePrescribable/Spaces/Model.lean` of 2612.02152.
-/

noncomputable section

open Finset

namespace TopComb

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

end TopComb

end
