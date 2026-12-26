module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import TopComb.MetricVolume.CubeFaces

/-!
# Quadrilaterals in simply connected spaces

Let four paths form a closed quadrilateral in a simply connected space `X`, and let two continuous
functions `f₁, f₂` on `X` map its sides to the four sides of the rectangle `[0, r₁] × [0, r₂]`, in
the sense of inequalities.

* `exists_eq_of_quadrilateral`: every point of the open rectangle is a value of `(f₁, f₂)`.
* `exists_ne_of_quadrilateral`: if the complement of every point of `X` is simply connected, for
  example if `X` is a sphere of dimension two, then every point of the open rectangle has at least
  two preimages.

The quadrilateral need not be a simple closed curve, and no surface is cut along it. The proof
contracts the quadrilateral in `X` and applies the theorem of Poincaré and Miranda.
-/

@[expose] public section

open Set
open scoped unitInterval

namespace TopComb.SystolicGeometry

variable {X : Type*} [TopologicalSpace X] {a b c d : X}

/-- **Quadrilaterals in a simply connected space.** Let `α, β, γ, δ` be the consecutive sides of a
closed quadrilateral in a simply connected space, and let `f₂ ≤ 0` on `α`, `r₁ ≤ f₁` on `β`,
`r₂ ≤ f₂` on `γ` and `f₁ ≤ 0` on `δ`. Then `(f₁, f₂)` takes every value `(y₁, y₂)` with
`0 < y₁ < r₁` and `0 < y₂ < r₂`. -/
theorem exists_eq_of_quadrilateral [SimplyConnectedSpace X] (α : Path a b) (β : Path b c)
    (γ : Path c d) (δ : Path d a) {f₁ f₂ : X → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    {r₁ r₂ : ℝ} (hα : ∀ t, f₂ (α t) ≤ 0) (hβ : ∀ t, r₁ ≤ f₁ (β t)) (hγ : ∀ t, r₂ ≤ f₂ (γ t))
    (hδ : ∀ t, f₁ (δ t) ≤ 0) {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₁' : y₁ < r₁) (hy₂ : 0 < y₂)
    (hy₂' : y₂ < r₂) : ∃ x, f₁ x = y₁ ∧ f₂ x = y₂ := by
  obtain ⟨F⟩ : (α.trans β).Homotopic (δ.symm.trans γ.symm) :=
    SimplyConnectedSpace.paths_homotopic _ _
  obtain ⟨ε, hε, h1, h2, h3, h4⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ y₁ ∧ ε ≤ r₁ - y₁ ∧ ε ≤ y₂ ∧ ε ≤ r₂ - y₂ :=
    ⟨min (min y₁ (r₁ - y₁)) (min y₂ (r₂ - y₂)),
      lt_min (lt_min hy₁ (sub_pos.2 hy₁')) (lt_min hy₂ (sub_pos.2 hy₂')),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  let k : ℝ → ℝ := fun t ↦ max (-ε) (min ε t)
  have hk : Continuous k := by fun_prop
  have hkl : ∀ t, -ε ≤ k t := fun t ↦ le_max_left _ _
  have hku : ∀ t, k t ≤ ε := fun t ↦ max_le (by linarith) (min_le_left _ _)
  have hk1 : ∀ t, t ≤ -ε → k t = -ε := fun t ht ↦
    max_eq_left ((min_le_right _ _).trans ht)
  have hk2 : ∀ t, ε ≤ t → k t = ε := fun t ht ↦ by
    simp only [k, min_eq_left ht]
    exact max_eq_right (by linarith)
  have hk0 : ∀ t, k t = 0 → t = 0 := fun t ht ↦ by
    rcases le_total t (-ε) with h | h
    · rw [hk1 t h] at ht; linarith
    rcases le_total ε t with h' | h'
    · rw [hk2 t h'] at ht; linarith
    · simpa only [k, min_eq_right h', max_eq_right h] using ht
  let g₁ : X → ℝ := fun x ↦ k (f₁ x - y₁)
  let g₂ : X → ℝ := fun x ↦ k (f₂ x - y₂)
  have gα (t) : g₂ (α t) = -ε := hk1 _ (by linarith [hα t])
  have gβ (t) : g₁ (β t) = ε := hk2 _ (by linarith [hβ t])
  have gγ (t) : g₂ (γ t) = ε := hk2 _ (by linarith [hγ t])
  have gδ (t) : g₁ (δ t) = -ε := hk1 _ (by linarith [hδ t])
  let G : (Fin 2 → I) → Fin 2 → ℝ := fun x ↦
    ![g₂ (F (x 0, x 1)) - g₁ (F (x 0, x 1)), g₁ (F (x 0, x 1)) + g₂ (F (x 0, x 1))]
  have hG : Continuous G := by
    have hF : Continuous fun x : Fin 2 → I ↦ F (x 0, x 1) := by fun_prop
    have hg₁ : Continuous fun x : Fin 2 → I ↦ g₁ (F (x 0, x 1)) :=
      (hk.comp (h₁.sub continuous_const)).comp hF
    have hg₂ : Continuous fun x : Fin 2 → I ↦ g₂ (F (x 0, x 1)) :=
      (hk.comp (h₂.sub continuous_const)).comp hF
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact hg₂.sub hg₁
    · exact hg₁.add hg₂
  have ha1 : g₁ a = -ε := by simpa using gδ 1
  have ha2 : g₂ a = -ε := by simpa using gα 0
  have hc1 : g₁ c = ε := by simpa using gβ 1
  have hc2 : g₂ c = ε := by simpa using gγ 0
  obtain ⟨x, hx⟩ := TopComb.MetricVolume.exists_eq_of_le_on_faces hG (y := 0) (by
    intro i x hx
    fin_cases i
    · have hx : x 0 = 0 := hx
      change g₂ (F (x 0, x 1)) - g₁ (F (x 0, x 1)) ≤ 0
      have h0 : F (0, x 1) = (α.trans β) (x 1) := F.map_zero_left (x 1)
      rw [hx, h0]
      have : (α.trans β) (x 1) ∈ range α ∪ range β := by
        rw [← Path.trans_range]; exact mem_range_self _
      rcases this with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [← ht, gα]; linarith [hkl (f₁ (α t) - y₁)]
      · rw [← ht, gβ]; linarith [hku (f₂ (β t) - y₂)]
    · have hx : x 1 = 0 := hx
      change g₁ (F (x 0, x 1)) + g₂ (F (x 0, x 1)) ≤ 0
      rw [hx, F.source, ha1, ha2]
      linarith) (by
    intro i x hx
    fin_cases i
    · have hx : x 0 = 1 := hx
      change 0 ≤ g₂ (F (x 0, x 1)) - g₁ (F (x 0, x 1))
      have h0 : F (1, x 1) = (δ.symm.trans γ.symm) (x 1) := F.map_one_left (x 1)
      rw [hx, h0]
      have : (δ.symm.trans γ.symm) (x 1) ∈ range δ ∪ range γ := by
        rw [← Path.symm_range δ, ← Path.symm_range γ, ← Path.trans_range]; exact mem_range_self _
      rcases this with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [← ht, gδ]; linarith [hkl (f₂ (δ t) - y₂)]
      · rw [← ht, gγ]; linarith [hku (f₁ (γ t) - y₁)]
    · have hx : x 1 = 1 := hx
      change 0 ≤ g₁ (F (x 0, x 1)) + g₂ (F (x 0, x 1))
      rw [hx, F.target, hc1, hc2]
      linarith)
  have e0 : g₂ (F (x 0, x 1)) - g₁ (F (x 0, x 1)) = 0 := congrFun hx 0
  have e1 : g₁ (F (x 0, x 1)) + g₂ (F (x 0, x 1)) = 0 := congrFun hx 1
  exact ⟨F (x 0, x 1), sub_eq_zero.1 (hk0 _ (by change g₁ _ = 0; linarith)),
    sub_eq_zero.1 (hk0 _ (by change g₂ _ = 0; linarith))⟩

/-- **Quadrilaterals in a sphere.** In the situation of `exists_eq_of_quadrilateral` let the
complement of every point of `X` be simply connected. Then every value `(y₁, y₂)` with
`0 < y₁ < r₁` and `0 < y₂ < r₂` is taken at two different points at least. -/
theorem exists_ne_of_quadrilateral [SimplyConnectedSpace X]
    (hX : ∀ x : X, SimplyConnectedSpace ({x}ᶜ : Set X)) (α : Path a b) (β : Path b c)
    (γ : Path c d) (δ : Path d a) {f₁ f₂ : X → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    {r₁ r₂ : ℝ} (hα : ∀ t, f₂ (α t) ≤ 0) (hβ : ∀ t, r₁ ≤ f₁ (β t)) (hγ : ∀ t, r₂ ≤ f₂ (γ t))
    (hδ : ∀ t, f₁ (δ t) ≤ 0) {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₁' : y₁ < r₁) (hy₂ : 0 < y₂)
    (hy₂' : y₂ < r₂) : ∃ x x', x ≠ x' ∧ (f₁ x = y₁ ∧ f₂ x = y₂) ∧ f₁ x' = y₁ ∧ f₂ x' = y₂ := by
  obtain ⟨x, hx₁, hx₂⟩ :=
    exists_eq_of_quadrilateral α β γ δ h₁ h₂ hα hβ hγ hδ hy₁ hy₁' hy₂ hy₂'
  have := hX x
  let lift {p q : X} (ρ : Path p q) (h : ∀ t, ρ t ≠ x) :
      Path (⟨p, by simpa using h 0⟩ : ({x}ᶜ : Set X)) ⟨q, by simpa using h 1⟩ :=
    { toFun := fun t ↦ ⟨ρ t, h t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext ρ.source
      target' := Subtype.ext ρ.target }
  obtain ⟨⟨x', hx'⟩, h₁', h₂'⟩ := exists_eq_of_quadrilateral
    (lift α fun t h ↦ by have := hα t; rw [h] at this; linarith)
    (lift β fun t h ↦ by have := hβ t; rw [h] at this; linarith)
    (lift γ fun t h ↦ by have := hγ t; rw [h] at this; linarith)
    (lift δ fun t h ↦ by have := hδ t; rw [h] at this; linarith)
    (h₁.comp continuous_subtype_val) (h₂.comp continuous_subtype_val) hα hβ hγ hδ
    hy₁ hy₁' hy₂ hy₂'
  exact ⟨x, x', fun h ↦ hx' h.symm, ⟨hx₁, hx₂⟩, h₁', h₂'⟩

end TopComb.SystolicGeometry
