module

public import TopComb.MassPartition.TestMap
public import TopComb.Convex.MomentCurve
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Hyperplanes along the moment curve

The moment curve `γ(t) = (t, t², …, t^d)` in `ℝ^d` meets an affine hyperplane `⟪u, y⟫ = a` with
`u ≠ 0` in at most `d` points: the value `⟪u, γ(t)⟫ − a` is the polynomial
`curvePoly u a = ∑ uᵢ X^{i+1} − a` of degree at most `d` (`eval_curvePoly`,
`natDegree_curvePoly_le`). For the hyperplanes of `TestMap.lean`, points `p = (u, a)` of
`ℝ^{d+1} ∖ 0` (including the two hyperplanes at infinity, whose polynomial is a nonzero
constant), the value `hypValue p (γ t)` is the polynomial `hypPoly p` (`hypValue_momentCurve`).

* `curveRoots x`: the parameters of the points of the curve on one of the hyperplanes `xᵢ`; at
  most `k d` of them for `k` hyperplanes (`card_curveRoots_le`);
* `exists_root_between`: between two points of the curve in different orthants lies a root.

These are the facts behind the lower bound of D. Avis and E. A. Ramos (Theorem 3.1 of
arXiv:1502.02975) and behind the reference maps of arXiv:1509.02959, Section 4.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped RealInnerProductSpace

namespace TopComb.MassPartition

open TopComb.Products

/-- The moment curve `t ↦ (t, t², …, t^d)` in `ℝ^d`: the point `MomentCurve.point d t` as a
vector of `EuclideanSpace ℝ (Fin d)`. -/
def momentCurve (d : ℕ) (t : ℝ) : E d :=
  WithLp.toLp 2 (MomentCurve.point d t)

/-- The polynomial `t ↦ ⟪u, γ(t)⟫ − a` along the moment curve `γ`. -/
def curvePoly {d : ℕ} (u : E d) (a : ℝ) : ℝ[X] :=
  ∑ i : Fin d, C (u i) * X ^ (i.val + 1) - C a

theorem eval_curvePoly {d : ℕ} (u : E d) (a t : ℝ) :
    (curvePoly u a).eval t = ⟪u, momentCurve d t⟫ - a := by
  rw [curvePoly, eval_sub, eval_finsetSum, eval_C, momentCurve, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  simp [MomentCurve.point]
  ring

theorem coeff_curvePoly_zero {d : ℕ} (u : E d) (a : ℝ) : (curvePoly u a).coeff 0 = -a := by
  simp [curvePoly, coeff_X_pow]

theorem coeff_curvePoly_succ {d : ℕ} (u : E d) (a : ℝ) (i : Fin d) :
    (curvePoly u a).coeff (i.val + 1) = u i := by
  simp only [curvePoly, coeff_sub, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_C,
    Nat.add_one_ne_zero, ite_false, sub_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
    simp [this]
  · simp

theorem curvePoly_ne_zero {d : ℕ} {u : E d} {a : ℝ} (h : u ≠ 0 ∨ a ≠ 0) :
    curvePoly u a ≠ 0 := by
  intro h0
  rcases h with hu | ha
  · obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (by ext i; simp [h i])
    have := coeff_curvePoly_succ u a i
    rw [h0, coeff_zero] at this
    exact hi this.symm
  · have := coeff_curvePoly_zero u a
    rw [h0, coeff_zero] at this
    exact ha (by linarith)

theorem natDegree_curvePoly_le {d : ℕ} (u : E d) (a : ℝ) : (curvePoly u a).natDegree ≤ d := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans i.isLt

theorem momentCurve_injective {d : ℕ} (hd : 1 ≤ d) : Function.Injective (momentCurve d) := by
  intro x y h
  have := congrArg (fun z : E d => z ⟨0, hd⟩) h
  simpa [momentCurve, MomentCurve.point] using this

/-- The polynomial of the oriented hyperplane `p = (u, a)` of `TestMap.lean` along the moment
curve. -/
def hypPoly {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 1))) : ℝ[X] :=
  curvePoly (hypNormal p) (p (Fin.last d))

theorem hypValue_momentCurve {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    hypValue p (momentCurve d t) = (hypPoly p).eval t := by
  rw [hypPoly, eval_curvePoly, hypValue]

theorem hypPoly_ne_zero {d : ℕ} {p : EuclideanSpace ℝ (Fin (d + 1))} (hp : p ≠ 0) :
    hypPoly p ≠ 0 :=
  curvePoly_ne_zero (hypNormal_ne_zero_or hp)

theorem natDegree_hypPoly_le {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 1))) :
    (hypPoly p).natDegree ≤ d :=
  natDegree_curvePoly_le _ _

/-! ### Roots along the moment curve -/

variable {d k : ℕ}

/-- The parameters of the points of the moment curve on one of the hyperplanes `xᵢ`. -/
def curveRoots (x : Fin k → EuclideanSpace ℝ (Fin (d + 1))) : Finset ℝ :=
  (∏ i, hypPoly (x i)).roots.toFinset

theorem card_curveRoots_le (x : Fin k → EuclideanSpace ℝ (Fin (d + 1))) :
    (curveRoots x).card ≤ k * d := by
  calc (curveRoots x).card ≤ (∏ i, hypPoly (x i)).roots.card := Multiset.toFinset_card_le _
    _ ≤ (∏ i, hypPoly (x i)).natDegree := card_roots' _
    _ ≤ ∑ i, (hypPoly (x i)).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _i : Fin k, d := Finset.sum_le_sum fun i _ => natDegree_hypPoly_le _
    _ = k * d := by simp

theorem mem_curveRoots {x : Fin k → EuclideanSpace ℝ (Fin (d + 1))} (hx : ∀ i, x i ≠ 0)
    {t : ℝ} (i : Fin k) (ht : hypValue (x i) (momentCurve d t) = 0) : t ∈ curveRoots x := by
  have hne : ∏ i, hypPoly (x i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hypPoly_ne_zero (hx i)
  rw [curveRoots, Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [← hypValue_momentCurve, ht])

/-- Between two points of the moment curve in different open orthants lies a root. -/
theorem exists_root_between {x : Fin k → EuclideanSpace ℝ (Fin (d + 1))} (hx : ∀ i, x i ≠ 0)
    {s t : ℝ} (hst : s < t) {β γ : Fin k → ZMod 2} (hs : momentCurve d s ∈ orthant x β)
    (ht : momentCurve d t ∈ orthant x γ) (hβγ : β ≠ γ) :
    ∃ z ∈ curveRoots x, s < z ∧ z < t := by
  obtain ⟨i, hi⟩ : ∃ i, β i ≠ γ i := by
    by_contra h
    push Not at h
    exact hβγ (funext h)
  set P := hypPoly (x i)
  have hcont : ContinuousOn (fun w => P.eval w) (Set.Icc s t) := P.continuous.continuousOn
  have hps := hs i
  have hpt := ht i
  rw [hypValue_momentCurve] at hps hpt
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have key : ∃ z ∈ Set.Ioo s t, P.eval z = 0 := by
    rcases h01 (β i) with hb | hb <;> rcases h01 (γ i) with hc | hc
    · exact absurd (hb.trans hc.symm) hi
    · rw [hb, walshSign_zero] at hps
      rw [hc, walshSign_one] at hpt
      exact intermediate_value_Ioo' hst.le hcont ⟨by linarith, by linarith⟩
    · rw [hb, walshSign_one] at hps
      rw [hc, walshSign_zero] at hpt
      exact intermediate_value_Ioo hst.le hcont ⟨by linarith, by linarith⟩
    · exact absurd (hb.trans hc.symm) hi
  obtain ⟨z, hz, hz0⟩ := key
  exact ⟨z, mem_curveRoots hx i (by rw [hypValue_momentCurve]; exact hz0), hz.1, hz.2⟩

end TopComb.MassPartition
