module

public import TopologicalFLM.Information

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Information
open TopComb

open TauCeti Module
variable {I J : Type*} [Fintype I] [Fintype J] (μ : I → ℝ) (ν : J → ℝ)
def potential (B : I → J → ℝ) (a b η : ℝ) (p : J → ℝ) :=
  (-b) * Real.log (partitionSum b (shift b μ (row B p))) + a * kl p ν + (-η)*∑ j, Real.log (p j)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x v : E}
theorem hessian_potential [Nonempty I] (B : I → J → ℝ) (a b η : ℝ) (hb : b ≠ 0)
    {p : E → J → ℝ} {z : J → ℝ} (hn : ∀ j, p x j ≠ 0)
    (h : ∀ j, Jet x v (fun y => p y j) (z j) 0)
    (R : E → ℝ) (hR : ContDiffAt ℝ 2 R x) :
    let q := prob b (shift b μ (row B (p x)))
    hessianQuadraticForm (fun y => potential μ ν B a b η (p y) + R y) x v =
      -((∑ i, q i * (row B z i)^2) - (∑ i, q i * row B z i)^2) / b +
      a * (∑ j, z j ^ 2 / p x j) + η * (∑ j, (z j / p x j)^2) + hessianQuadraticForm R x v := by
  have hrow (i : I) : Jet x v (fun y => row B (p y) i) (row B z i) 0 := by
    simpa only [row, mul_zero, sum_const_zero] using (Jet.sum (fun j => (h j).scale (B i j)) univ)
  have hsh (i : I) : Jet x v (fun y => shift b μ (row B (p y)) i) (row B z i) 0 := by
    simpa [shift] using ((Jet.const (b*Real.log (μ i))).add (hrow i))
  have h1 := jet_softmax hb (u := fun y => shift b μ (row B (p y))) hsh
  have h2 := (Jet.sum (fun j => ((h j).mul_log (hn j)).add ((h j).scale (-Real.log (ν j)))) univ).scale a
  have h3 := (Jet.sum (fun j => (h j).log (hn j)) univ).scale (-η)
  have h4 : Jet x v R _ _ := ⟨hR, rfl, rfl⟩
  simpa only [hessianQuadraticForm_apply, potential, kl, mul_zero, add_zero, zero_div, zero_sub, sum_neg_distrib,
    neg_mul_neg] using (((h1.add h2).add h3).add h4).second

/-- Equation (10) in subspace form, including the null directions. The affine
coordinates have injective linear part. The perturbation R may be zero. -/
theorem dimension_potential [Nonempty I] (B : I → J → ℝ) (hB : ∀ i j, |B i j| ≤ 1)
    (a b η : ℝ) (hb : 0 < b) (hη : 0 ≤ η)
    (c : J → ℝ) (L : E →L[ℝ] (J → ℝ)) (hL : Function.Injective L) (x : E)
    (hp : ∀ j, 0 < (c + L x) j) (hs : ∑ j, (c + L x) j = 1)
    (R : E → ℝ) (hR : ContDiffAt ℝ 2 R x) (hR' : ∀ v, 0 ≤ hessianQuadraticForm R x v)
    (U : Submodule ℝ E)
    (hU : ∀ v : U, hessianQuadraticForm (fun y => potential μ ν B a b η (c + L y) + R y) x v ≤ 0) :
    a * b * (finrank ℝ U : ℝ) ≤ 1 := by
  let p := fun y => c + L y
  let q := prob b (shift b μ (row B (p x)))
  apply weighted_dimension (L.toLinearMap.comp U.subtype) (hL.comp Subtype.val_injective)
    (p x) hp hs q (prob_nonneg _ _) (prob_sum _ _) B hB
  intro v
  let z := L (v : E)
  have hj (j : J) : Jet x (v : E) (fun y => p y j) (z j) 0 :=
    Jet.affine (c j) ((ContinuousLinearMap.proj j).comp L)
  have h := hU v
  change hessianQuadraticForm (fun y => potential μ ν B a b η (p y) + R y) x v ≤ 0 at h
  rw [hessian_potential μ ν B a b η hb.ne' (p := p) (fun j => (hp j).ne') hj R hR] at h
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
theorem morseIndex_potential [FiniteDimensional ℝ E] [Nonempty I] (B : I → J → ℝ) (hB : ∀ i j, |B i j| ≤ 1)
    (a b η : ℝ) (hb : 0 < b) (hη : 0 ≤ η)
    (c : J → ℝ) (L : E →L[ℝ] (J → ℝ)) (hL : Function.Injective L) (x : E)
    (hp : ∀ j, 0 < (c + L x) j) (hs : ∑ j, (c + L x) j = 1)
    (R : E → ℝ) (hR : ContDiffAt ℝ 2 R x) (hR' : ∀ v, 0 ≤ hessianQuadraticForm R x v) :
    a * b * (morseIndex (fun y => potential μ ν B a b η (c + L y) + R y) x : ℝ) ≤ 1 := by
  let G := fun y => potential μ ν B a b η (c + L y) + R y
  obtain ⟨U, hdim, hneg⟩ := exists_finrank_eq_sigNeg_and_negDef (hessianQuadraticForm G x)
  rw [morseIndex_def]
  change a * b * (sigNeg (hessianQuadraticForm G x) : ℝ) ≤ 1
  rw [← hdim]
  apply dimension_potential μ ν B hB a b η hb hη c L hL x hp hs R hR hR'
  intro v
  by_cases hv : v = 0
  · simp [hv]
  · exact neg_nonneg.mp (hneg v hv).le


end TopologicalFLM.Information
