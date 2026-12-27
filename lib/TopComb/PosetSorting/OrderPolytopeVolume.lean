module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TopComb.PosetSorting.Heights
public import TopComb.PosetSorting.OrderPolytopes
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic
import TopComb.Subdivisions.SimplexIntegral

/-!
# Volume and centre of gravity of an order polytope

Let `r` be a partial ordering of a set `X` with `n` elements.

* `TopComb.PosetSorting.volume_orderPolytope_of_isLinearOrder`: the order polytope of a linear
  ordering has the volume `1 / n!`.
* `TopComb.PosetSorting.aedisjoint_orderPolytope`, `disjoint_interior_orderPolytope`: the order
  polytopes of different linear orderings meet in a set of measure `0`, and their interiors are
  disjoint.
* `TopComb.PosetSorting.volume_orderPolytope`: the volume of the order polytope is `e(r) / n!`,
  where `e(r)` is the number of linear extensions.
* `TopComb.PosetSorting.average_orderPolytope`: the centre of gravity has the coordinates
  `h(a) / (n + 1)`, where `h(a)` is the height of `a` in `r`.

The order polytope is the union of the `e(r)` simplices of the linear extensions. A permutation of
the coordinates maps these simplices to each other, and the `n!` simplices of all linear orderings
fill the cube.

## References

* N. Linial, *The information-theoretic bound is good for merging*, SIAM J. Comput. 13 (1984),
  795–801.
* J. Matoušek, *Lectures on Discrete Geometry*, Section 12.3.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal Nat

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X] {r s : X → X → Prop} {a b : X}

theorem measurableSet_orderPolytope (r : X → X → Prop) : MeasurableSet (orderPolytope r) :=
  (isClosed_orderPolytope r).measurableSet

theorem volume_orderPolytope_ne_top (r : X → X → Prop) : volume (orderPolytope r) ≠ ∞ :=
  (isCompact_orderPolytope r).measure_lt_top.ne

theorem volume_setOf_eq (hab : a ≠ b) : volume {x : X → ℝ | x a = x b} = 0 := by
  classical
  let L : (X → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj a : (X → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj b : (X → ℝ) →ₗ[ℝ] ℝ)
  have h : {x : X → ℝ | x a = x b} = LinearMap.ker L := by
    ext x
    simp [L, sub_eq_zero]
  rw [h]
  refine Measure.addHaar_submodule _ _ fun h1 => ?_
  have h2 : (Pi.single a 1 : X → ℝ) ∈ LinearMap.ker L := h1 ▸ Submodule.mem_top
  simp [L, hab] at h2

/-- The order polytopes of different linear orderings meet in a set of measure `0`. -/
theorem aedisjoint_orderPolytope [IsLinearOrder X r] [IsLinearOrder X s] (h : r ≠ s) :
    AEDisjoint volume (orderPolytope r) (orderPolytope s) := by
  obtain ⟨a, b, hab, h1⟩ := exists_inter_subset h
  exact measure_mono_null h1 (volume_setOf_eq hab)

/-- The order polytopes of different linear orderings have disjoint interiors. -/
theorem disjoint_interior_orderPolytope [IsLinearOrder X r] [IsLinearOrder X s] (h : r ≠ s) :
    Disjoint (interior (orderPolytope r)) (interior (orderPolytope s)) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter]
  exact Measure.interior_eq_empty_of_null (μ := volume) (aedisjoint_orderPolytope h)

theorem pairwise_aedisjoint_orderPolytope (r : X → X → Prop) :
    (linearExtensions r : Set (X → X → Prop)).Pairwise
      (Function.onFun (AEDisjoint volume) orderPolytope) := by
  intro s hs t ht hst
  have := (mem_linearExtensions.1 hs).1
  have := (mem_linearExtensions.1 ht).1
  exact aedisjoint_orderPolytope hst

private theorem volume_ofEquiv {n : ℕ} (e : X ≃ Fin n) :
    volume (orderPolytope (ofEquiv e)) =
      volume (orderPolytope ((· ≤ ·) : Fin n → Fin n → Prop)) := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) e
  rw [← h.measure_preimage (measurableSet_orderPolytope _).nullMeasurableSet]
  congr 1
  ext x
  have h1 (a : X) : MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e x (e a) = x a := by
    rw [MeasurableEquiv.coe_piCongrLeft]
    exact Equiv.piCongrLeft_apply_apply (fun _ : Fin n => ℝ) e x a
  constructor
  · refine fun hx => ⟨e.forall_congr_right.1 fun a => ?_, ?_⟩
    · rw [h1]
      exact hx.1 a
    · refine e.forall_congr_right.1 fun a => e.forall_congr_right.1 fun b hab => ?_
      rw [h1, h1]
      exact hx.2 a b hab
  · refine fun hx => ⟨fun a => ?_, fun a b hab => ?_⟩
    · rw [← h1]
      exact hx.1 (e a)
    · rw [← h1, ← h1 b]
      exact hx.2 _ _ hab

private theorem volume_eq_card_mul (r : X → X → Prop) [IsPartialOrder X r] :
    volume (orderPolytope r) = #(linearExtensions r) *
      volume (orderPolytope ((· ≤ ·) : Fin (Fintype.card X) → Fin (Fintype.card X) → Prop)) := by
  rw [orderPolytope_eq_biUnion, measure_biUnion_finset₀ (pairwise_aedisjoint_orderPolytope r)
    fun s _ => (measurableSet_orderPolytope s).nullMeasurableSet, ← nsmul_eq_mul]
  refine sum_eq_card_nsmul fun s hs => ?_
  have := (mem_linearExtensions.1 hs).1
  obtain ⟨e, rfl⟩ := exists_eq_ofEquiv rfl s
  exact volume_ofEquiv e

/-- **The volume of an order polytope** of a set of `n` elements is `e(r) / n!`, where `e(r)` is the
number of linear extensions of `r`. -/
theorem volume_orderPolytope (r : X → X → Prop) [IsPartialOrder X r] :
    volume.real (orderPolytope r) = #(linearExtensions r) / (Fintype.card X)! := by
  have h1 : volume (orderPolytope (Eq : X → X → Prop)) = 1 := by
    rw [orderPolytope_eq, volume_pi_pi]
    simp
  have : IsPartialOrder X Eq := { trans := fun _ _ _ => Eq.trans, antisymm := fun _ _ h _ => h }
  rw [volume_eq_card_mul, card_linearExtensions_eq] at h1
  have h2 := congrArg ENNReal.toReal h1
  rw [measureReal_def, volume_eq_card_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at h2
  rw [eq_div_of_mul_eq (by positivity) ((mul_comm _ _).trans h2), mul_one_div]

/-- The order polytope of a linear ordering of `n` elements has the volume `1 / n!`. -/
theorem volume_orderPolytope_of_isLinearOrder [IsLinearOrder X r] :
    volume.real (orderPolytope r) = 1 / (Fintype.card X)! := by
  rw [volume_orderPolytope, linearExtensions_eq_singleton, card_singleton, Nat.cast_one]

theorem volume_orderPolytope_pos (r : X → X → Prop) [IsPartialOrder X r] :
    0 < volume.real (orderPolytope r) := by
  have := card_linearExtensions_pos r
  rw [volume_orderPolytope]
  positivity

/-! ### The centre of gravity -/

/-- The integral of a coordinate over the order polytope of a linear ordering. -/
theorem integral_orderPolytope_of_isLinearOrder [IsLinearOrder X r] (a : X) :
    ∫ x in orderPolytope r, x a =
      volume.real (orderPolytope r) * (position r a / (Fintype.card X + 1)) := by
  classical
  obtain ⟨e, rfl⟩ := exists_eq_ofEquiv rfl r
  have hind : AffineIndependent ℝ (chainVertex e) := affineIndependent_chainVertex e
  let B : AffineBasis (Fin (Fintype.card X + 1)) ℝ (X → ℝ) :=
    ⟨chainVertex e, hind,
      hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩
  have h := Subdivisions.integral_affineMap_simplex B volume
    (LinearMap.proj a : (X → ℝ) →ₗ[ℝ] ℝ).toAffineMap
  have hB : convexHull ℝ (Set.range B) = orderPolytope (ofEquiv e) := convexHull_range_chainVertex e
  have h1 : ∑ j, (LinearMap.proj a : (X → ℝ) →ₗ[ℝ] ℝ).toAffineMap (B j) =
      position (ofEquiv e) a := by
    change ∑ j, chainVertex e j a = _
    simp only [chainVertex, sum_boole, position_ofEquiv, Nat.cast_inj]
    rw [filter_ge_eq_Iic, Fin.card_Iic]
    simp
  rw [hB, h1, Fintype.card_fin] at h
  push_cast at h
  rw [mul_div_assoc', eq_div_iff (by positivity), ← h, mul_comm]
  rfl

theorem integrableOn_orderPolytope (r : X → X → Prop) (a : X) :
    IntegrableOn (fun x : X → ℝ => x a) (orderPolytope r) :=
  (continuous_apply a).continuousOn.integrableOn_compact (isCompact_orderPolytope r)

/-- The integral of a coordinate over an order polytope. -/
theorem integral_orderPolytope (r : X → X → Prop) [IsPartialOrder X r] (a : X) :
    ∫ x in orderPolytope r, x a =
      volume.real (orderPolytope r) * (height r a / (Fintype.card X + 1)) := by
  have h (s : linearExtensions r) : IsLinearOrder X s.1 := (mem_linearExtensions.1 s.2).1
  have h1 : orderPolytope r = ⋃ s : linearExtensions r, orderPolytope s.1 := by
    rw [orderPolytope_eq_biUnion]
    ext x
    simp
  have h2 : ∫ x in orderPolytope r, x a =
      ∑ s ∈ linearExtensions r, ∫ x in orderPolytope s, x a := by
    rw [h1, integral_iUnion_ae (fun s => (measurableSet_orderPolytope s.1).nullMeasurableSet)
      (fun s t hst => aedisjoint_orderPolytope fun h3 => hst (Subtype.ext h3))
      (h1 ▸ integrableOn_orderPolytope r a), tsum_fintype]
    exact sum_coe_sort (linearExtensions r) fun s => ∫ x in orderPolytope s, x a
  have h3 (s) (hs : s ∈ linearExtensions r) : ∫ x in orderPolytope s, x a =
      1 / (Fintype.card X)! / (Fintype.card X + 1) * position s a := by
    have := (mem_linearExtensions.1 hs).1
    rw [integral_orderPolytope_of_isLinearOrder, volume_orderPolytope_of_isLinearOrder]
    ring
  rw [h2, sum_congr rfl h3, ← mul_sum, sum_position, volume_orderPolytope]
  ring

/-- **The centre of gravity of an order polytope** of a set of `n` elements has the coordinates
`h(a) / (n + 1)`, where `h(a)` is the height of `a`. -/
theorem average_orderPolytope (r : X → X → Prop) [IsPartialOrder X r] :
    ⨍ x in orderPolytope r, x = fun a => height r a / (Fintype.card X + 1) := by
  ext a
  rw [setAverage_eq, Pi.smul_apply, smul_eq_mul,
    eval_integral fun a => integrableOn_orderPolytope r a,
    integral_orderPolytope, inv_mul_cancel_left₀ (volume_orderPolytope_pos r).ne']

end TopComb.PosetSorting
