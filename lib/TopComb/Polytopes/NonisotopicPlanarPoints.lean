module

public import TopComb.OrientedMatroid.FourteenPointRealizations
public import TopComb.Polytopes.GaleDiagrams
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue

/-!
# Fourteen points in the plane without isotopy

The fourteen vectors `fourteenVectors s` in `ℝ ^ 3` are positive multiples of vectors `(1, p)` for
points `p` of the plane, up to a linear isomorphism. So they give configurations `fourteenPoints s`
of fourteen points in the plane. For the parameters `s` with `0 < |s| < 3 - 2 * √2` these have the
same oriented matroid, that is, the same signs of the areas of all triangles. Configurations with
parameters of different signs cannot be joined by a continuous family of configurations with this
oriented matroid.

## Main definitions

* `fourteenPoints s`: the points in the plane.

## Main results

* `pointMatroid_fourteenPoints_eq`: **the oriented matroid does not depend on `s`**.
* `not_joined_fourteenPoints`: **there is no isotopy between different signs of `s`**, also after
  affine maps.
* `fourteenPoints_neg`: the change of the sign of `s` is a reflection with a permutation of the
  labels.

## References

* J. Richter-Gebert, *Two interesting oriented matroids*, Documenta Mathematica 1 (1996), 137–148.
* G. M. Ziegler, *Lectures on Polytopes*, Example 6.24.
-/

@[expose] public section

open Set Module TopComb.VectorConfiguration TopComb.OrientedMatroid

namespace TopComb.Polytopes

/-- The linear form that is positive on the fourteen vectors. -/
noncomputable def fourteenHeight (s : ℝ) (i : Fin 14) : ℝ :=
  fourteenVectors s i 2 + (fourteenVectors s i 0 + fourteenVectors s i 1) / 10

/-- **Fourteen points in the plane** with a parameter: the first two coordinates of the vectors
`fourteenVectors s`, divided by the values of the linear form `(x, y, z) ↦ z + (x + y) / 10`. The
points `0 = (10, 0)` and `1 = (0, 10)` are the images of the points at infinity. -/
noncomputable def fourteenPoints (s : ℝ) (i : Fin 14) : ℝ × ℝ :=
  (fourteenVectors s i 0 / fourteenHeight s i, fourteenVectors s i 1 / fourteenHeight s i)

theorem fourteenHeight_pos {s : ℝ} (hs : |s| < 3 - 2 * √2) (i : Fin 14) :
    0 < fourteenHeight s i := by
  obtain ⟨-, -, h⟩ := quadratics_pos hs
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have h3 : s ^ 2 < 1 := by nlinarith
  fin_cases i <;> simp [fourteenHeight, fourteenVectors] <;> linarith

/-- The linear isomorphism between the vectors `(1, p)` and `ℝ ^ 3`. -/
private noncomputable def lift : ℝ × (ℝ × ℝ) →ₗ[ℝ] Fin 3 → ℝ where
  toFun p := ![p.2.1, p.2.2, p.1 - (p.2.1 + p.2.2) / 10]
  map_add' p q := by
    ext j
    fin_cases j <;> simp
    ring
  map_smul' c p := by
    ext j
    fin_cases j <;> simp
    ring

private theorem lift_injective : Function.Injective lift := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  have h0 : b = b' := congrFun h 0
  have h1 : c = c' := congrFun h 1
  have h2 : a - (b + c) / 10 = a' - (b' + c') / 10 := congrFun h 2
  subst h0 h1
  rw [sub_left_inj.1 h2]

private theorem ofVectors_lift (q : Fin 14 → ℝ × ℝ) :
    ofVectors ℝ (fun i => lift (1, q i)) = pointMatroid q :=
  ofVectors_congr (values_comp (fun i => ((1 : ℝ), q i)) lift_injective)

private theorem lift_fourteenPoints {s : ℝ} (hs : |s| < 3 - 2 * √2) (i : Fin 14) :
    lift (1, fourteenPoints s i) = (fourteenHeight s i)⁻¹ • fourteenVectors s i := by
  have h := (fourteenHeight_pos hs i).ne'
  ext j
  fin_cases j
  · exact div_eq_inv_mul _ _
  · exact div_eq_inv_mul _ _
  · change 1 - (fourteenVectors s i 0 / fourteenHeight s i +
      fourteenVectors s i 1 / fourteenHeight s i) / 10 =
        (fourteenHeight s i)⁻¹ * fourteenVectors s i 2
    have h1 : fourteenVectors s i 2 =
        fourteenHeight s i - (fourteenVectors s i 0 + fourteenVectors s i 1) / 10 := by
      rw [fourteenHeight]
      ring
    rw [h1]
    field_simp

private theorem pointMatroid_eq_ofVectors {s : ℝ} (hs : |s| < 3 - 2 * √2) :
    pointMatroid (fourteenPoints s) = ofVectors ℝ (fourteenVectors s) := by
  rw [← ofVectors_lift, funext (lift_fourteenPoints hs)]
  exact ofVectors_smul _ fun i => inv_pos.2 (fourteenHeight_pos hs i)

/-- **The oriented matroid of the fourteen points** does not depend on the parameter. -/
theorem pointMatroid_fourteenPoints_eq {s t : ℝ} (hs0 : s ≠ 0) (hs : |s| < 3 - 2 * √2)
    (ht0 : t ≠ 0) (ht : |t| < 3 - 2 * √2) :
    pointMatroid (fourteenPoints s) = pointMatroid (fourteenPoints t) := by
  rw [pointMatroid_eq_ofVectors hs, pointMatroid_eq_ofVectors ht,
    ofVectors_fourteenVectors_eq hs0 hs ht0 ht]

/-- **The reflection**: the configuration with the parameter `-s` is the mirror image of the
configuration with the parameter `s`, with other labels. -/
theorem fourteenPoints_neg (s : ℝ) (i : Fin 14) :
    fourteenPoints (-s) i = (fourteenPoints s (fourteenSwap i)).swap := by
  have h0 : fourteenVectors (-s) i 0 = fourteenVectors s (fourteenSwap i) 1 := by
    rw [fourteenVectors_neg]
    rfl
  have h1 : fourteenVectors (-s) i 1 = fourteenVectors s (fourteenSwap i) 0 := by
    rw [fourteenVectors_neg]
    rfl
  have h2 : fourteenVectors (-s) i 2 = fourteenVectors s (fourteenSwap i) 2 := by
    rw [fourteenVectors_neg]
    rfl
  have h : fourteenHeight (-s) i = fourteenHeight s (fourteenSwap i) := by
    rw [fourteenHeight, fourteenHeight, h0, h1, h2, add_comm (fourteenVectors s _ 1)]
  rw [fourteenPoints, fourteenPoints, h, h0, h1]
  rfl

/-- Injective affine maps do not change the side. -/
private theorem sign_side {s : ℝ} (hs : |s| < 3 - 2 * √2) (α : (ℝ × ℝ) ≃ᵃ[ℝ] ℝ × ℝ) :
    SignType.sign (parameterSide fun i => lift (1, α (fourteenPoints s i))) = SignType.sign s := by
  have hpos := fun i => inv_pos.2 (fourteenHeight_pos hs i)
  have hlin : ∀ y, α y = α.linear y + α 0 := fun y => by
    have := α.map_vadd 0 y
    simpa using this
  -- the two configurations have the same dependences
  have h1 : values ℝ (fun i => lift (1, fourteenPoints s i)) =
      values ℝ fun i => lift (1, α (fourteenPoints s i)) := by
    have h2 := values_comp (fun i => ((1 : ℝ), fourteenPoints s i)) lift_injective
    have h3 := values_comp (fun i => ((1 : ℝ), α (fourteenPoints s i))) lift_injective
    refine h2.trans (Eq.trans (values_eq_iff_dependences_eq.2 ?_) h3.symm)
    ext c
    rw [mem_dependences_one_prod, mem_dependences_one_prod (x := fun i => α (fourteenPoints s i))]
    refine and_congr_right fun hc => ?_
    have h4 : ∑ i, c i • α (fourteenPoints s i) = α.linear (∑ i, c i • fourteenPoints s i) := by
      simp only [hlin (fourteenPoints s _), smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hc,
        zero_smul, add_zero, map_sum, map_smul]
    rw [h4, LinearEquiv.map_eq_zero_iff]
  have hs1 : Submodule.span ℝ (range fun i => lift (1, fourteenPoints s i)) = ⊤ := by
    rw [funext (lift_fourteenPoints hs), span_smul_eq _ hpos, span_fourteenVectors]
  have hs2 : Submodule.span ℝ (range fun i => lift (1, α (fourteenPoints s i))) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← finrank_values (K := ℝ), ← h1, finrank_values, hs1, finrank_top]
  obtain ⟨L, hL, -⟩ := existsUnique_linearEquiv hs1 hs2 h1
  rw [sign_parameterSide_of_eq (v := fourteenVectors s) L hpos fun i => by
      rw [← hL, lift_fourteenPoints hs, map_smul],
    parameterSide_fourteenVectors, sign_mul, sign_pos (by norm_num), one_mul]

/-- **Fourteen points without isotopy**: let `0 < s` and `s' < 0` be parameters of absolute value
less than `3 - 2 * √2`. The configurations `fourteenPoints s` and `fourteenPoints s'` have the same
oriented matroid, but there is no continuous family of configurations with this oriented matroid
that joins an affine image of the first one to an affine image of the second one. -/
theorem not_joined_fourteenPoints {s s' : ℝ} (h0 : 0 < s) (hs : |s| < 3 - 2 * √2) (h0' : s' < 0)
    (hs' : |s'| < 3 - 2 * √2) :
    pointMatroid (fourteenPoints s) = pointMatroid (fourteenPoints s') ∧
      ∀ α β : (ℝ × ℝ) ≃ᵃ[ℝ] ℝ × ℝ,
        ¬JoinedIn {y : Fin 14 → ℝ × ℝ | pointMatroid y = pointMatroid (fourteenPoints s)}
          (α ∘ fourteenPoints s) (β ∘ fourteenPoints s') := by
  refine ⟨pointMatroid_fourteenPoints_eq h0.ne' hs h0'.ne hs', ?_⟩
  rintro α β ⟨γ, hγ⟩
  have h1 := parameterSide_pos_iff h0.ne' hs (g := fun t i => lift (1, γ t i)) (fun i => ?_)
    (fun t => ?_) 0 1
  · have h2 := sign_side hs α
    have h3 := sign_side hs' β
    rw [sign_pos h0, sign_eq_one_iff] at h2
    rw [sign_neg h0', sign_eq_neg_one_iff] at h3
    simp only [γ.source, γ.target] at h1
    exact (h1.1 h2).not_gt h3
  · exact (LinearMap.continuous_of_finiteDimensional lift).comp
      (continuous_const.prodMk ((continuous_apply i).comp γ.continuous))
  · rw [ofVectors_lift, ← pointMatroid_eq_ofVectors hs]
    exact hγ t

end TopComb.Polytopes
