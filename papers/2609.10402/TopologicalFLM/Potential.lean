module

public import TopologicalFLM.Directional
public import TopologicalFLM.Trace
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Hessian of the negated FLM potential

We work in arbitrary affine coordinates on the simplex. The sign convention
is G = -F + R, so that TauCeti's Morse index counts the directions of
interest. R allows a perturbation with nonnegative Hessian.
-/

noncomputable section
open TauCeti Finset Module
namespace TopologicalFLM

variable {I J : Type*} [Fintype I] [Fintype J]

def row (B : I → J → ℝ) (p : J → ℝ) (i : I) : ℝ := ∑ j, B i j * p j

def weight (b : ℝ) (u : I → ℝ) (i : I) : ℝ := Real.exp (b⁻¹ * u i)
def partitionSum (b : ℝ) (u : I → ℝ) : ℝ := ∑ i, weight b u i
def prob (b : ℝ) (u : I → ℝ) (i : I) : ℝ := weight b u i / partitionSum b u

theorem partitionSum_pos [Nonempty I] (b : ℝ) (u : I → ℝ) : 0 < partitionSum b u :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem prob_nonneg [Nonempty I] (b : ℝ) (u : I → ℝ) (i : I) : 0 ≤ prob b u i :=
  (div_pos (Real.exp_pos _) (partitionSum_pos b u)).le

theorem prob_sum [Nonempty I] (b : ℝ) (u : I → ℝ) : ∑ i, prob b u i = 1 := by
  simp only [prob, ← sum_div]
  exact div_self (partitionSum_pos b u).ne'

/-- The negative potential of (9), defined on ambient coordinates. The smooth
statements require strictly positive coordinates. -/
def negPotential (B : I → J → ℝ) (a b η : ℝ) (p : J → ℝ) : ℝ :=
  (-b) * Real.log (partitionSum b (row B p)) +
    a * (∑ j, p j * Real.log (p j)) + (-η) * ∑ j, Real.log (p j)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x v : E}

private theorem weight_moment (u z : I → ℝ) (b c : ℝ) :
    (∑ i, weight b u i * (c * z i)) / partitionSum b u =
      c * ∑ i, prob b u i * z i := by
  rw [sum_div, mul_sum]
  apply sum_congr rfl
  intro i _
  unfold prob
  ring

/-- The soft maximum has the softmax mean as first derivative, and
variance divided by the temperature as second derivative. -/
theorem jet_softmax [Nonempty I] {u : E → I → ℝ} {z : I → ℝ} {b : ℝ}
    (hb : b ≠ 0) (hu : ∀ i, Jet x v (fun y => u y i) (z i) 0) :
    Jet x v (fun y => (-b) * Real.log (partitionSum b (u y)))
      (-(∑ i, prob b (u x) i * z i))
      (-((∑ i, prob b (u x) i * (z i)^2) - (∑ i, prob b (u x) i * z i)^2) / b) := by
  have h (i : I) : Jet x v (fun y => weight b (u y) i)
      (weight b (u x) i * (b⁻¹ * z i)) (weight b (u x) i * ((b⁻¹)^2 * z i^2)) := by
    simpa only [weight, mul_zero, add_zero, mul_pow] using ((hu i).scale b⁻¹).exp
  have hsum : Jet x v (fun y => partitionSum b (u y))
      (∑ i, weight b (u x) i * (b⁻¹ * z i)) (∑ i, weight b (u x) i * ((b⁻¹)^2 * z i^2)) :=
    Jet.sum h univ
  have hlog := (hsum.log (partitionSum_pos b (u x)).ne').scale (-b)
  rw [weight_moment (u x) z, weight_moment (u x) (fun i => z i^2)] at hlog
  convert hlog using 1 <;> field_simp

theorem hessian_negPotential [Nonempty I] (B : I → J → ℝ) (a b η : ℝ) (hb : b ≠ 0)
    {p : E → J → ℝ} {z : J → ℝ} (hn : ∀ j, p x j ≠ 0)
    (h : ∀ j, Jet x v (fun y => p y j) (z j) 0)
    (R : E → ℝ) (hR : ContDiffAt ℝ 2 R x) :
    let q := prob b (row B (p x))
    hessianQuadraticForm (fun y => negPotential B a b η (p y) + R y) x v =
      -((∑ i, q i * (row B z i)^2) - (∑ i, q i * row B z i)^2) / b +
      a * (∑ j, z j ^ 2 / p x j) + η * (∑ j, (z j / p x j)^2) + hessianQuadraticForm R x v := by
  have hrow (i : I) : Jet x v (fun y => row B (p y) i) (row B z i) 0 := by
    simpa only [row, mul_zero, sum_const_zero] using (Jet.sum (fun j => (h j).scale (B i j)) univ)
  have h1 := jet_softmax hb (u := fun y => row B (p y)) hrow
  have h2 := (Jet.sum (fun j => (h j).mul_log (hn j)) univ).scale a
  have h3 := (Jet.sum (fun j => (h j).log (hn j)) univ).scale (-η)
  have h4 : Jet x v R _ _ := ⟨hR, rfl, rfl⟩
  simpa only [hessianQuadraticForm_apply, negPotential, zero_div, zero_sub, sum_neg_distrib,
    neg_mul_neg] using (((h1.add h2).add h3).add h4).second

/-- Equation (10) in subspace form, including the null directions. The affine
coordinates have injective linear part. The perturbation R may be zero. -/
theorem dimension_negPotential [Nonempty I] (B : I → J → ℝ) (hB : ∀ i j, |B i j| ≤ 1)
    (a b η : ℝ) (hb : 0 < b) (hη : 0 ≤ η)
    (c : J → ℝ) (L : E →L[ℝ] (J → ℝ)) (hL : Function.Injective L) (x : E)
    (hp : ∀ j, 0 < (c + L x) j) (hs : ∑ j, (c + L x) j = 1)
    (R : E → ℝ) (hR : ContDiffAt ℝ 2 R x) (hR' : ∀ v, 0 ≤ hessianQuadraticForm R x v)
    (U : Submodule ℝ E)
    (hU : ∀ v : U, hessianQuadraticForm (fun y => negPotential B a b η (c + L y) + R y) x v ≤ 0) :
    a * b * (finrank ℝ U : ℝ) ≤ 1 := by
  let p := fun y => c + L y
  let q := prob b (row B (p x))
  apply weighted_dimension (L.toLinearMap.comp U.subtype) (hL.comp Subtype.val_injective)
    (p x) hp hs q (prob_nonneg _ _) (prob_sum _ _) B hB
  intro v
  let z := L (v : E)
  have hj (j : J) : Jet x (v : E) (fun y => p y j) (z j) 0 :=
    Jet.affine (c j) ((ContinuousLinearMap.proj j).comp L)
  have h := hU v
  change hessianQuadraticForm (fun y => negPotential B a b η (p y) + R y) x v ≤ 0 at h
  rw [hessian_negPotential B a b η hb.ne' (p := p) (fun j => (hp j).ne') hj R hR] at h
  have hbar : 0 ≤ η * (∑ j, (z j / p x j)^2) := mul_nonneg hη (sum_nonneg fun _ _ => sq_nonneg _)
  let A := ∑ j, z j ^ 2 / p x j
  let M := ∑ i, q i * row B z i
  let T := ∑ i, q i * (row B z i)^2
  change -(T - M^2) / b + a*A + _ + _ ≤ 0 at h
  have hle : a*A ≤ (T - M^2) / b := by
    rw [neg_div] at h
    linarith only [h, hbar, hR' v]
  change a*b*A ≤ T
  rw [mul_right_comm]
  exact ((le_div_iff₀ hb).mp hle).trans (sub_le_self _ (sq_nonneg _))

/-- The actual TauCeti Morse index of the negated FLM potential is bounded
at every interior point. Criticality and nondegeneracy are unnecessary here. -/
theorem morseIndex_negPotential [FiniteDimensional ℝ E] [Nonempty I] (B : I → J → ℝ) (hB : ∀ i j, |B i j| ≤ 1)
    (a b η : ℝ) (hb : 0 < b) (hη : 0 ≤ η)
    (c : J → ℝ) (L : E →L[ℝ] (J → ℝ)) (hL : Function.Injective L) (x : E)
    (hp : ∀ j, 0 < (c + L x) j) (hs : ∑ j, (c + L x) j = 1)
    (R : E → ℝ) (hR : ContDiffAt ℝ 2 R x) (hR' : ∀ v, 0 ≤ hessianQuadraticForm R x v) :
    a * b * (morseIndex (fun y => negPotential B a b η (c + L y) + R y) x : ℝ) ≤ 1 := by
  let G := fun y => negPotential B a b η (c + L y) + R y
  obtain ⟨U, hdim, hneg⟩ := exists_finrank_eq_sigNeg_and_negDef (hessianQuadraticForm G x)
  rw [morseIndex_def]
  change a * b * (sigNeg (hessianQuadraticForm G x) : ℝ) ≤ 1
  rw [← hdim]
  apply dimension_negPotential B hB a b η hb hη c L hL x hp hs R hR hR'
  intro v
  by_cases hv : v = 0
  · simp [hv]
  · exact neg_nonneg.mp (hneg v hv).le

end TopologicalFLM
