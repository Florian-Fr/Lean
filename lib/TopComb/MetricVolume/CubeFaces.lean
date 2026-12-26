module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import TopComb.BorsukUlamBrouwer

/-!
# Maps of the cube that respect opposite faces

A continuous map `f` from the cube `[0, 1]ⁿ` to `ℝⁿ` whose `i`-th coordinate is at most `yᵢ` on the
face `xᵢ = 0` and at least `yᵢ` on the face `xᵢ = 1` takes the value `y`
(`exists_eq_of_le_on_faces`, the **theorem of Poincaré and Miranda**). Hence a map that sends the
faces `xᵢ = 0` and `xᵢ = 1` to opposite sides of a box covers the box (`Icc_subset_range_of_faces`).

The proof is an application of Brouwer's fixed point theorem for the cube to the map
`x ↦ x - (f x - y)`, cut off coordinate by coordinate. The statement replaces the degree modulo two
in the proof of the Besikovitch inequality.
-/

@[expose] public section

open Set
open scoped unitInterval

namespace TopComb.MetricVolume

variable {n : ℕ} {f : (Fin n → I) → Fin n → ℝ}

/-- The **theorem of Poincaré and Miranda**: a continuous map `f` from the cube to `ℝⁿ` with
`f x i ≤ y i` if `x i = 0` and `y i ≤ f x i` if `x i = 1` takes the value `y`. -/
theorem exists_eq_of_le_on_faces (hf : Continuous f) {y : Fin n → ℝ}
    (h₀ : ∀ i x, x i = 0 → f x i ≤ y i) (h₁ : ∀ i x, x i = 1 → y i ≤ f x i) :
    ∃ x, f x = y := by
  let φ : Icc (-1 : Fin n → ℝ) 1 → Fin n → I := fun t i ↦
    ⟨(t.1 i + 1) / 2, by
      have h1 := t.2.1 i
      have h2 := t.2.2 i
      simp only [Pi.neg_apply, Pi.one_apply] at h1 h2
      constructor <;> linarith⟩
  have hc : ∀ i, Continuous fun t : Icc (-1 : Fin n → ℝ) 1 ↦ t.1 i := fun i ↦
    (continuous_apply i).comp continuous_subtype_val
  have hφ : Continuous φ :=
    continuous_pi fun i ↦ (((hc i).add continuous_const).div_const 2).subtype_mk _
  let g : Icc (-1 : Fin n → ℝ) 1 → Icc (-1 : Fin n → ℝ) 1 := fun t ↦
    ⟨fun i ↦ max (-1) (min 1 (t.1 i - (f (φ t) i - y i))),
      fun i ↦ le_max_left _ _, fun i ↦ max_le (by simp) (min_le_left _ _)⟩
  have hg : Continuous g := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    have h : Continuous fun t ↦ f (φ t) i := (continuous_apply i).comp (hf.comp hφ)
    exact continuous_const.max (continuous_const.min ((hc i).sub (h.sub continuous_const)))
  obtain ⟨t, ht⟩ := BorsukUlam.exists_fixedPoint_cube hg
  refine ⟨φ t, funext fun i ↦ ?_⟩
  have hti : max (-1) (min 1 (t.1 i - (f (φ t) i - y i))) = t.1 i := 
    congrFun (congrArg Subtype.val ht) i
  have h1 : -1 ≤ t.1 i := t.2.1 i
  have h2 : t.1 i ≤ 1 := t.2.2 i
  rcases lt_trichotomy (f (φ t) i) (y i) with h | h | h
  · have h3 : t.1 i = 1 := by
      by_contra hne
      have h4 : t.1 i < 1 := lt_of_le_of_ne h2 hne
      have h5 : t.1 i < min 1 (t.1 i - (f (φ t) i - y i)) := lt_min h4 (by linarith)
      exact absurd hti (h5.trans_le (le_max_right _ _)).ne'
    exact absurd (h₁ i (φ t) (Subtype.ext (by simp [φ, h3]))) h.not_ge
  · exact h
  · have h3 : t.1 i = -1 := by
      by_contra hne
      have h4 : -1 < t.1 i := lt_of_le_of_ne h1 (Ne.symm hne)
      have h5 : max (-1) (min 1 (t.1 i - (f (φ t) i - y i))) < t.1 i :=
        max_lt h4 ((min_le_right _ _).trans_lt (by linarith))
      exact absurd hti h5.ne
    exact absurd (h₀ i (φ t) (Subtype.ext (by simp [φ, h3]))) h.not_ge

/-- A continuous map from the cube to `ℝⁿ` with `f x i ≤ a i` if `x i = 0` and `b i ≤ f x i` if
`x i = 1` covers the box with the corners `a` and `b`. -/
theorem Icc_subset_range_of_faces (hf : Continuous f) {a b : Fin n → ℝ}
    (h₀ : ∀ i x, x i = 0 → f x i ≤ a i) (h₁ : ∀ i x, x i = 1 → b i ≤ f x i) :
    Icc a b ⊆ range f := fun _ hy ↦
  exists_eq_of_le_on_faces hf (fun i x hx ↦ (h₀ i x hx).trans (hy.1 i))
    fun i x hx ↦ (hy.2 i).trans (h₁ i x hx)

end TopComb.MetricVolume
