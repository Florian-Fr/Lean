module

public import GeodesicComplexity.OctaFold
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

/-! # Coordinates for the six unfolded distances

For the configuration of Section 3.3.2 of arXiv:2508.19362 the three even orders and the
three odd orders have the same sum of squared costs. Modulo constants, this leaves four
parameters. At the face centres the four independent cost differences have invertible
derivative. The inverse function theorem thus realizes every nearby balanced list of costs,
up to a common additive constant.
-/

noncomputable section

namespace GeodesicComplexity.Octahedron

def orderList : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1,
    Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 2]

/-- Crossing orders in the order 012, 120, 201, 021, 102, 210. -/
def orders : Fin 6 ≃ Equiv.Perm (Fin 3) :=
  Equiv.ofBijective orderList (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]; rfl⟩
    have aux : ∀ i j, orderList i 0 = orderList j 0 → orderList i 1 = orderList j 1 →
        i = j := by decide
    intro i j e
    exact aux i j (congrArg (fun p : Equiv.Perm (Fin 3) => p 0) e)
      (congrArg (fun p : Equiv.Perm (Fin 3) => p 1) e))

private abbrev Params := Fin 4 → ℝ

private def base : ℝ := Real.sqrt 6 / 3

private lemma base_pos : 0 < base := by unfold base; positivity

private def point (x y : ℝ) : Vec :=
  WithLp.toLp 2 ![base + x, base + y, base - x - y]

private lemma sum_point (x y : ℝ) : ∑ i, point x y i = Real.sqrt 6 := by
  simp [point, Fin.sum_univ_three, base]
  ring

private lemma point_zero : point 0 0 = centre := by
  ext i
  fin_cases i <;> simp [point, base, centre]

private lemma point_continuous : Continuous (fun z : ℝ × ℝ => point z.1 z.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

private def coord (i : Fin 4) : Params →L[ℝ] ℝ := ContinuousLinearMap.proj i

-- After this change of variables the linearized four costs are 54 times the common
-- coordinate of the face centre times the four variables.
private def dx : Params →L[ℝ] ℝ :=
  (2 : ℝ) • coord 0 - (2 : ℝ) • coord 1 + coord 2 - (4 : ℝ) • coord 3

private def dy : Params →L[ℝ] ℝ :=
  -coord 0 - (2 : ℝ) • coord 1 + (4 : ℝ) • coord 2 + (5 : ℝ) • coord 3

private def dz : Params →L[ℝ] ℝ :=
  (4 : ℝ) • coord 0 - coord 1 - coord 2 - (5 : ℝ) • coord 3

private def dw : Params →L[ℝ] ℝ :=
  -(2 : ℝ) • coord 0 - coord 1 + (5 : ℝ) • coord 2 + (4 : ℝ) • coord 3

private def pair (u : Params) : Vec × Vec :=
  (point (dx u) (dy u), point (dz u) (dw u))

private lemma pair_zero : pair 0 = (centre, centre) := by simp [pair, point_zero]

private lemma pair_continuous : Continuous pair :=
  (point_continuous.comp (dx.continuous.prodMk dy.continuous)).prodMk
    (point_continuous.comp (dz.continuous.prodMk dw.continuous))

private def quadA (u : Params) := dw u * dx u + dx u * dz u + dy u * dz u

private def quadB (u : Params) := dx u * dz u - dw u * dy u

private def normalized (u : Params) : Params :=
  u + (9 * base)⁻¹ • ![quadA u, quadB u, quadA u, quadB u]

private lemma normalized_zero : normalized 0 = 0 := by
  ext i
  fin_cases i <;> simp [normalized, quadA, quadB]

private lemma quadratic_deriv (a b : Params →L[ℝ] ℝ) :
    HasStrictFDerivAt (fun u => a u * b u) (0 : Params →L[ℝ] ℝ) 0 := by
  simpa only [map_zero, zero_smul, add_zero, Pi.mul_def] using
    (a.hasStrictFDerivAt (x := 0)).mul (b.hasStrictFDerivAt (x := 0))

private lemma normalized_deriv :
    HasStrictFDerivAt normalized
      ((ContinuousLinearEquiv.refl ℝ Params) : Params →L[ℝ] Params) 0 := by
  have hA : HasStrictFDerivAt quadA (0 : Params →L[ℝ] ℝ) 0 := by
    unfold quadA
    simpa only [add_zero, Pi.add_def] using!
      (((quadratic_deriv dw dx).add (quadratic_deriv dx dz)).add (quadratic_deriv dy dz))
  have hB : HasStrictFDerivAt quadB (0 : Params →L[ℝ] ℝ) 0 := by
    unfold quadB
    simpa only [sub_zero, Pi.sub_def] using! ((quadratic_deriv dx dz).sub (quadratic_deriv dw dy))
  apply hasStrictFDerivAt_pi''
  intro i
  change HasStrictFDerivAt
    (fun u => u i + (9 * base)⁻¹ * ![quadA u, quadB u, quadA u, quadB u] i) (coord i) 0
  have ha := ((coord i).hasStrictFDerivAt (x := 0)).add (hA.const_mul (9 * base)⁻¹)
  have hb := ((coord i).hasStrictFDerivAt (x := 0)).add (hB.const_mul (9 * base)⁻¹)
  simp only [smul_zero, add_zero] at ha hb
  fin_cases i <;> first | exact ha | exact hb

private def rawCost (x y z w : ℝ) (i : Fin 6) : ℝ :=
  dist (point x y) (imagePoint (orders i) (point z w)) ^ 2

set_option maxHeartbeats 600000 in
private lemma cost_eq (x y z w : ℝ) :
    rawCost x y z w 1 - rawCost x y z w 0 =
      6 * (base * (w - 4*x + y + 5*z) + (w*x + x*z + y*z)) ∧
    rawCost x y z w 2 - rawCost x y z w 0 =
      6 * (base * (5*w - 5*x - 4*y + 4*z) + (x*z - w*y)) ∧
    rawCost x y z w 3 - rawCost x y z w 0 =
      6 * (base * (4*w - x - 2*y + 2*z) + (w*x + x*z + y*z)) ∧
    rawCost x y z w 4 - rawCost x y z w 0 =
      6 * (base * (-w - 2*x + 2*y + z) + (x*z - w*y)) ∧
    rawCost x y z w 5 - rawCost x y z w 0 = 6 * base * (3*w - 6*x - 3*y + 6*z) := by
  norm_num [rawCost, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply,
    Fin.sum_univ_three, imagePoint, bounce_apply, point, orders, orderList, Equiv.swap_apply_def]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

private def target (t : Fin 6 → ℝ) (i : Fin 4) :=
  (t ⟨i.val + 1, by omega⟩ - t 0) / (54 * base)

private lemma target_continuous : Continuous target := by
  unfold target
  fun_prop

private lemma linear_parts (u : Params) :
    dw u - 4 * dx u + dy u + 5 * dz u = 9 * u 0 ∧
    5 * dw u - 5 * dx u - 4 * dy u + 4 * dz u = 9 * u 1 ∧
    4 * dw u - dx u - 2 * dy u + 2 * dz u = 9 * u 2 ∧
    -dw u - 2 * dx u + 2 * dy u + dz u = 9 * u 3 := by
  simp [dx, dy, dz, dw, coord]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma normalized_eq {u : Params} {t : Fin 6 → ℝ} (h : normalized u = target t)
    (i : Fin 4) :
    6 * (base * (9 * u i) + ![quadA u, quadB u, quadA u, quadB u] i) =
      t ⟨i.val + 1, by omega⟩ - t 0 := by
  have he := congrFun h i
  simp only [normalized, target, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he
  have hp := base_pos
  field_simp at he
  linear_combination he / 9

private lemma cost_normalized {u : Params} {t : Fin 6 → ℝ}
    (h : normalized u = target t) (ht : t 0 + t 1 + t 2 = t 3 + t 4 + t 5) (i : Fin 6) :
    rawCost (dx u) (dy u) (dz u) (dw u) i -
      rawCost (dx u) (dy u) (dz u) (dw u) 0 = t i - t 0 := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := cost_eq (dx u) (dy u) (dz u) (dw u)
  obtain ⟨l₁, l₂, l₃, l₄⟩ := linear_parts u
  have e : rawCost (dx u) (dy u) (dz u) (dw u) 5 - rawCost (dx u) (dy u) (dz u) (dw u) 0 =
      (rawCost (dx u) (dy u) (dz u) (dw u) 1 - rawCost (dx u) (dy u) (dz u) (dw u) 0) +
      (rawCost (dx u) (dy u) (dz u) (dw u) 2 - rawCost (dx u) (dy u) (dz u) (dw u) 0) -
      (rawCost (dx u) (dy u) (dz u) (dw u) 3 - rawCost (dx u) (dy u) (dz u) (dw u) 0) -
      (rawCost (dx u) (dy u) (dz u) (dw u) 4 - rawCost (dx u) (dy u) (dz u) (dw u) 0) := by
    rw [e₅, e₁, e₂, e₃, e₄]
    ring
  rw [l₁] at e₁
  rw [l₂] at e₂
  rw [l₃] at e₃
  rw [l₄] at e₄
  have h₁ := e₁.trans (normalized_eq h 0)
  have h₂ := e₂.trans (normalized_eq h 1)
  have h₃ := e₃.trans (normalized_eq h 2)
  have h₄ := e₄.trans (normalized_eq h 3)
  fin_cases i
  · simp
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · change rawCost (dx u) (dy u) (dz u) (dw u) 5 - rawCost (dx u) (dy u) (dz u) (dw u) 0 = t 5 - t 0
    rw [e, h₁, h₂, h₃, h₄]
    change t 1 - t 0 + (t 2 - t 0) - (t 3 - t 0) - (t 4 - t 0) = t 5 - t 0
    linarith

/-- In a neighborhood of the sixfold tie in Section 3.3.2 of arXiv:2508.19362, all balanced
lists of squared costs, modulo constants, are realized by a continuous choice of endpoints
in the two face planes (with the signs of the second endpoint reversed). -/
theorem exists_cost_chart :
    ∃ (U : Set (Fin 6 → ℝ)) (ends : (Fin 6 → ℝ) → Vec × Vec),
      IsOpen U ∧ 0 ∈ U ∧ ContinuousOn ends U ∧ ends 0 = (centre, centre) ∧
      ∀ t ∈ U, (∑ j, (ends t).1 j) = Real.sqrt 6 ∧ (∑ j, (ends t).2 j) = Real.sqrt 6 ∧
      (t 0 + t 1 + t 2 = t 3 + t 4 + t 5 → ∀ i j : Fin 6,
        dist (ends t).1 (imagePoint (orders i) (ends t).2) ^ 2 -
          dist (ends t).1 (imagePoint (orders j) (ends t).2) ^ 2 = t i - t j) := by
  let e := normalized_deriv.toOpenPartialHomeomorph normalized
  have h0 : (0 : Params) ∈ e.source := normalized_deriv.mem_toOpenPartialHomeomorph_source
  have he : e 0 = 0 := normalized_zero
  have ht : target 0 = 0 := by ext i; simp [target]
  let U := target ⁻¹' e.target
  have hc : ContinuousOn (e.symm ∘ target) U :=
    e.continuousOn_symm.comp target_continuous.continuousOn (fun _ h => h)
  refine ⟨U, pair ∘ (e.symm ∘ target), e.open_target.preimage target_continuous, ?_,
    pair_continuous.comp_continuousOn hc, ?_, ?_⟩
  · change target 0 ∈ e.target
    rw [ht, ← he]
    exact e.map_source h0
  · change pair (e.symm (target 0)) = (centre, centre)
    rw [ht, ← he, e.left_inv h0, pair_zero]
  intro t h
  let u := e.symm (target t)
  have hu : normalized u = target t := e.right_inv h
  refine ⟨sum_point _ _, sum_point _ _, fun hbal i j => ?_⟩
  change rawCost (dx u) (dy u) (dz u) (dw u) i -
    rawCost (dx u) (dy u) (dz u) (dw u) j = t i - t j
  linear_combination cost_normalized hu hbal i - cost_normalized hu hbal j

end GeodesicComplexity.Octahedron
