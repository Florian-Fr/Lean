module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.UrysohnsLemma
public import TopComb.ClassifyingSpaces.Circle.PowerLine

/-!
# Equivariant functions to the representations of the circle

Let the circle act continuously on a compact Hausdorff space `Y`. For a continuous function
`h : Y → ℂ` and an integer `n` the Fourier coefficient `y ↦ ∫ λ⁻ⁿ h(λ y) dλ` is a continuous
function `f` with `f(λ y) = λⁿ f(y)`. If `x` is not a fixed point, then some of these functions with
`n ≠ 0` does not vanish at `x`.

* `TopComb.StageLocalization.weightFunction`: the functions `y ↦ ∫ λ⁻ⁿ h(λ y) dλ`;
* `TopComb.StageLocalization.exists_equivariant_ne_zero`: for `x ∉ Y^{S¹}` there are an `m ≥ 1` and
  an equivariant map `f : Y → V_m` with `f(x) ≠ 0`, where `V_m` is `ℂ` with the action
  `λ · z = λᵐ z`;
* `TopComb.StageLocalization.exists_finite_weight_cover`: finitely many of the open sets
  `{f ≠ 0}` cover the complement of a neighbourhood of the fixed point set.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction MeasureTheory AddCircle ComplexConjugate

namespace TopComb.StageLocalization

/-- The circumference `1` is positive. -/
local instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

variable {Y : Type} [TopologicalSpace Y] [MulAction Circle Y] [ContinuousSMul Circle Y]

/-- The function `t ↦ h(e^{2πit} y)` on `ℝ/ℤ`. -/
def orbitFunction (h : C(Y, ℂ)) (y : Y) : C(AddCircle (1 : ℝ), ℂ) :=
  ⟨fun t ↦ h (toCircle t • y), h.continuous.comp (continuous_toCircle.smul continuous_const)⟩

/-- The functions `t ↦ h(e^{2πit} y)` depend continuously on `y`. -/
theorem continuous_orbitFunction (h : C(Y, ℂ)) : Continuous (orbitFunction h) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (h.continuous.comp ((continuous_toCircle.comp continuous_snd).smul continuous_fst))

/-- **The weight function** `y ↦ ∫ λ⁻ⁿ h(λ y) dλ`. -/
def weightFunction (h : C(Y, ℂ)) (n : ℤ) (y : Y) : ℂ :=
  fourierCoeff (orbitFunction h y) n

/-- The weight functions are continuous. -/
theorem continuous_weightFunction (h : C(Y, ℂ)) (n : ℤ) : Continuous (weightFunction h n) := by
  have e : weightFunction h n = fun y ↦ inner ℂ (fourierLp (T := (1 : ℝ)) 2 n)
      (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ (orbitFunction h y)) := by
    funext y
    rw [weightFunction, ← fourierCoeff_toLp, ← fourierBasis_repr, HilbertBasis.repr_apply_apply,
      coe_fourierBasis]
  rw [e]
  exact continuous_const.inner ((ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ).continuous.comp
    (continuous_orbitFunction h))

/-- Every point of the circle is `e^{2πis}` for some `s ∈ ℝ/ℤ`. -/
theorem exists_toCircle_eq (g : Circle) : ∃ s : AddCircle (1 : ℝ), toCircle s = g := by
  obtain ⟨s, hs⟩ := (homeomorphCircle (one_ne_zero (α := ℝ))).surjective g
  exact ⟨s, (homeomorphCircle_apply one_ne_zero s).symm.trans hs⟩

/-- The weight function has the weight `n`: `f(λ y) = λⁿ f(y)`. -/
theorem weightFunction_smul (h : C(Y, ℂ)) (n : ℤ) (g : Circle) (y : Y) :
    weightFunction h n (g • y) = ((g ^ n : Circle) : ℂ) * weightFunction h n y := by
  obtain ⟨s, rfl⟩ := exists_toCircle_eq g
  have e (t : AddCircle (1 : ℝ)) : fourier (-n) t • orbitFunction h (toCircle s • y) t =
      ((toCircle s ^ n : Circle) : ℂ) * (fourier (-n) (t + s) • orbitFunction h y (t + s)) := by
    have h₁ : orbitFunction h (toCircle s • y) t = orbitFunction h y (t + s) := by
      change h (toCircle t • toCircle s • y) = h (toCircle (t + s) • y)
      rw [toCircle_add, mul_smul]
    have h₂ : (fourier (-n) (t + s) : ℂ) = fourier (-n) t * ((toCircle s ^ n : Circle) : ℂ)⁻¹ := by
      rw [fourier_apply, fourier_apply, smul_add, toCircle_add, Circle.coe_mul, toCircle_zsmul,
        toCircle_zsmul, zpow_neg, zpow_neg, ← Circle.coe_inv]
    have h₃ : ((toCircle s ^ n : Circle) : ℂ) ≠ 0 := Circle.coe_ne_zero _
    rw [h₁, h₂, smul_eq_mul, smul_eq_mul]
    field_simp
  rw [weightFunction, fourierCoeff]
  simp_rw [e]
  rw [integral_const_mul]
  congr 1
  exact integral_add_right_eq_self
    (fun t : AddCircle (1 : ℝ) ↦ fourier (-n) t • orbitFunction h y t) s

/-- A continuous function on the circle whose Fourier coefficients of index `n ≠ 0` vanish is
constant. -/
theorem eq_const_of_fourierCoeff_eq_zero (φ : C(AddCircle (1 : ℝ), ℂ))
    (h : ∀ n : ℤ, n ≠ 0 → fourierCoeff φ n = 0) (t : AddCircle (1 : ℝ)) :
    φ t = fourierCoeff φ 0 := by
  have hs := hasSum_fourier_series_L2 (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ φ)
  have h1 := hasSum_single (f := fun i : ℤ ↦ fourierCoeff
      (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ φ) i • fourierLp (T := (1 : ℝ)) 2 i) 0
    fun n hn ↦ by rw [fourierCoeff_toLp, h n hn, zero_smul]
  have h2 := hs.unique h1
  rw [fourierCoeff_toLp, ← map_smul] at h2
  have h3 := ContinuousMap.toLp_injective (𝕜 := ℂ) (E := ℂ) (p := 2) haarAddCircle h2
  rw [h3, ContinuousMap.smul_apply, fourier_zero, smul_eq_mul, mul_one, ← h3]

/-- **Equivariant functions detect the points that are not fixed.** Let the circle act continuously
on the compact Hausdorff space `Y` and let `x` be a point that is not fixed. There are `m ≥ 1` and
an equivariant map `f : Y → V_m` with `f(x) ≠ 0`. -/
theorem exists_equivariant_ne_zero [CompactSpace Y] [T2Space Y] {x : Y}
    (hx : x ∉ fixedPoints Circle Y) :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ f : C(Y, CirclePowerRep m),
      (∀ (g : Circle) y, f (g • y) = g • f y) ∧ f x ≠ 0 := by
  obtain ⟨g, hg⟩ : ∃ g : Circle, g • x ≠ x := by
    by_contra! H
    exact hx H
  obtain ⟨φ, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed (isClosed_singleton (x := x))
    (isClosed_singleton (x := g • x)) (disjoint_singleton.2 hg.symm)
  let h : C(Y, ℂ) := ⟨fun y ↦ (φ y : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
  obtain ⟨n, hn, hne⟩ : ∃ n : ℤ, n ≠ 0 ∧ weightFunction h n x ≠ 0 := by
    by_contra! H
    have hc := eq_const_of_fourierCoeff_eq_zero (orbitFunction h x) H
    obtain ⟨s, rfl⟩ := exists_toCircle_eq g
    have e := (hc s).trans (hc 0).symm
    change ((φ (toCircle s • x) : ℝ) : ℂ) = ((φ (toCircle 0 • x) : ℝ) : ℂ) at e
    rw [toCircle_zero, one_smul, h0 rfl, h1 rfl] at e
    exact zero_ne_one (α := ℝ) (Complex.ofReal_injective e.symm)
  refine ⟨n.natAbs, Int.natAbs_ne_zero.2 hn, ?_⟩
  obtain hpos | hneg := Int.natAbs_eq n
  · refine ⟨⟨weightFunction h n, continuous_weightFunction h n⟩, fun a y ↦ ?_, hne⟩
    refine (weightFunction_smul h n a y).trans ?_
    conv_lhs => rw [hpos, zpow_natCast]
    rw [← hpos]
    rfl
  · let k : C(Y, ℂ) := ⟨fun y ↦ conj (weightFunction h n y),
      Complex.continuous_conj.comp (continuous_weightFunction h n)⟩
    refine ⟨k, fun a y ↦ ?_, (map_ne_zero (starRingEnd ℂ)).2 hne⟩
    have e : conj ((a ^ n : Circle) : ℂ) = ((a ^ n.natAbs : Circle) : ℂ) := by
      rw [← Circle.coe_inv_eq_conj, ← zpow_neg, ← zpow_natCast]
      congr 2
      omega
    refine (congrArg conj (weightFunction_smul h n a y)).trans ?_
    rw [map_mul, e]
    rfl

/-- **Finitely many equivariant functions suffice away from the fixed points.** Let `T` be an open
subset of `Y` that contains the fixed points. There are finitely many equivariant maps
`f_i : Y → V_{m_i}`, `m_i ≥ 1`, such that every point outside `T` lies in one of the sets
`{f_i ≠ 0}`. -/
theorem exists_finite_weight_cover [CompactSpace Y] [T2Space Y] {T : Set Y} (hT : IsOpen T)
    (hfix : fixedPoints Circle Y ⊆ T) :
    ∃ (M : ℕ) (m : Fin M → ℕ) (f : ∀ i, C(Y, CirclePowerRep (m i))), (∀ i, m i ≠ 0) ∧
      (∀ i (g : Circle) y, f i (g • y) = g • f i y) ∧ ∀ y ∉ T, ∃ i, f i y ≠ 0 := by
  have key (x : (Tᶜ : Set Y)) := exists_equivariant_ne_zero fun h ↦ x.2 (hfix h)
  choose m hm f hf hx using key
  obtain ⟨s, hs⟩ := hT.isClosed_compl.isCompact.elim_finite_subcover
    (fun x : (Tᶜ : Set Y) ↦ {y | f x y ≠ 0})
    (fun x ↦ isOpen_ne.preimage (f x).continuous) fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, hx _⟩
  refine ⟨s.card, fun i ↦ m (s.equivFin.symm i), fun i ↦ f (s.equivFin.symm i), fun i ↦ hm _,
    fun i ↦ hf _, fun y hy ↦ ?_⟩
  obtain ⟨x, hxs, hxy⟩ := mem_iUnion₂.1 (hs hy)
  refine ⟨s.equivFin ⟨x, hxs⟩, ?_⟩
  change f (s.equivFin.symm (s.equivFin ⟨x, hxs⟩)).1 y ≠ 0
  rw [s.equivFin.symm_apply_apply]
  exact hxy

end TopComb.StageLocalization
