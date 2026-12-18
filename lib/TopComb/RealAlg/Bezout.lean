module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.MvPolynomial.Equiv

@[expose] public section

/-!
# A Bézout bound for triangular polynomial systems over `ℝ`

Let `Z ⊆ ℝ^τ` be a finite set of common zeros of polynomials of the form
`c_v X_v ^ D_v + R_v`, one for each variable `v`, where `c_v ≠ 0` and every monomial of `R_v` has
weighted degree `< w_v D_v` for some weights `w : τ → ℕ`. Then `|Z| ≤ ∏ D_v`
(`card_le_prod_of_lead`).

The proof is linear algebra. Evaluation on a finite set is onto the functions on it
(`range_evalOn`, interpolation). Modulo the relations, every monomial agrees on `Z` with a
combination of the `∏ D_v` reduced monomials `X^α`, `α_v < D_v` (`evalOn_mem_reduced`, by
induction on the weighted degree), so the functions on `Z` have dimension at most `∏ D_v`.
-/

noncomputable section

open MvPolynomial Finsupp Module

namespace TopComb.RealAlg

variable {τ : Type*}

/-- Evaluation of polynomials at the points of a finite set. -/
def evalOn (Z : Finset (τ → ℝ)) : MvPolynomial τ ℝ →ₗ[ℝ] (Z → ℝ) where
  toFun p z := eval (z : τ → ℝ) p
  map_add' p q := by ext z; simp
  map_smul' c p := by ext z; simp

@[simp] theorem evalOn_apply (Z : Finset (τ → ℝ)) (p : MvPolynomial τ ℝ) (z : Z) :
    evalOn Z p z = eval (z : τ → ℝ) p := rfl

/-- A coordinate in which two distinct points differ. -/
def diffCoord {x y : τ → ℝ} (h : x ≠ y) : τ := (Function.ne_iff.mp h).choose

theorem diffCoord_spec {x y : τ → ℝ} (h : x ≠ y) : x (diffCoord h) ≠ y (diffCoord h) :=
  (Function.ne_iff.mp h).choose_spec

open Classical in
/-- A polynomial equal to `1` at `z` and to `0` at the other points of `Z`. -/
def bump (Z : Finset (τ → ℝ)) (z : τ → ℝ) : MvPolynomial τ ℝ :=
  ∏ y ∈ Z.erase z, if h : z = y then 1 else
    C (z (diffCoord h) - y (diffCoord h))⁻¹ * (X (diffCoord h) - C (y (diffCoord h)))

open Classical in
theorem eval_bump_self (Z : Finset (τ → ℝ)) (z : τ → ℝ) : eval z (bump Z z) = 1 := by
  unfold bump
  rw [map_prod]
  refine Finset.prod_eq_one fun y hy => ?_
  have hzy : z ≠ y := (Finset.ne_of_mem_erase hy).symm
  have := sub_ne_zero.mpr (diffCoord_spec hzy)
  simp [hzy, this]

open Classical in
theorem eval_bump_of_ne (Z : Finset (τ → ℝ)) {z y : τ → ℝ} (hy : y ∈ Z) (hzy : z ≠ y) :
    eval y (bump Z z) = 0 := by
  unfold bump
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hzy.symm, hy⟩) ?_
  simp [hzy]

/-- Interpolation: evaluation on a finite set is onto. -/
theorem range_evalOn (Z : Finset (τ → ℝ)) : LinearMap.range (evalOn Z) = ⊤ := by
  classical
  refine eq_top_iff.mpr fun g _ => ?_
  refine ⟨∑ z : Z, g z • bump Z (z : τ → ℝ), ?_⟩
  ext y
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single y]
  · simp [eval_bump_self]
  · intro z _ hzy
    simp [eval_bump_of_ne Z y.2 (fun h => hzy (Subtype.ext h))]
  · simp

variable [Fintype τ] [DecidableEq τ]

/-- The reduced monomials `X^α` with `α_v < D_v` for every `v`. -/
def reduced (D : τ → ℕ) : Finset (MvPolynomial τ ℝ) :=
  (Fintype.piFinset fun v => Finset.range (D v)).image
    fun f => monomial (Finsupp.equivFunOnFinite.symm f) 1

theorem card_reduced_le (D : τ → ℕ) : (reduced D).card ≤ ∏ v, D v := by
  refine Finset.card_image_le.trans ?_
  simp

theorem monomial_mem_reduced {D : τ → ℕ} {α : τ →₀ ℕ} (h : ∀ v, α v < D v) :
    monomial α (1 : ℝ) ∈ reduced D := by
  refine Finset.mem_image.mpr ⟨α, ?_, by simp⟩
  simpa [Fintype.mem_piFinset] using h

/-- Modulo the triangular relations, every polynomial agrees on `Z` with a combination of
reduced monomials. -/
theorem evalOn_mem_reduced (w D : τ → ℕ) (c : τ → ℝ) (hc : ∀ v, c v ≠ 0)
    (R : τ → MvPolynomial τ ℝ) (hR : ∀ v, ∀ μ ∈ (R v).support, weight w μ < w v * D v)
    (Z : Finset (τ → ℝ)) (hZ : ∀ z ∈ Z, ∀ v, c v * z v ^ D v + eval z (R v) = 0)
    (p : MvPolynomial τ ℝ) :
    evalOn Z p ∈ (Submodule.span ℝ (reduced D : Set (MvPolynomial τ ℝ))).map (evalOn Z) := by
  set M := (Submodule.span ℝ (reduced D : Set (MvPolynomial τ ℝ))).map (evalOn Z)
  -- monomials, by strong induction on the weighted degree
  have key : ∀ n, ∀ α : τ →₀ ℕ, weight w α < n → evalOn Z (monomial α (1 : ℝ)) ∈ M := by
    intro n
    induction n with
    | zero => intro α h; exact absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro α hα
      by_cases hred : ∀ v, α v < D v
      · exact Submodule.mem_map_of_mem (Submodule.subset_span (monomial_mem_reduced hred))
      push Not at hred
      obtain ⟨v, hv⟩ := hred
      set β := α - Finsupp.single v (D v)
      have hαβ : α = β + Finsupp.single v (D v) := by
        ext u
        by_cases hu : u = v
        · subst hu; simp [β, hv]
        · simp [β, Ne.symm hu]
      have hwα : weight w α = weight w β + D v * w v := by
        rw [hαβ, map_add, Finsupp.weight_single, smul_eq_mul]
      -- on `Z`, `X^α = -(c v)⁻¹ X^β R_v`
      have heq : evalOn Z (monomial α (1 : ℝ)) =
          evalOn Z (-(c v)⁻¹ • (monomial β (1 : ℝ) * R v)) := by
        have hmon : monomial α (1 : ℝ) = monomial β 1 * X v ^ D v := by
          rw [hαβ, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
        ext z
        have hz := hZ z z.2 v
        have hc' := hc v
        simp only [evalOn_apply, hmon, map_mul, map_pow, eval_X, smul_eval]
        have : eval (z : τ → ℝ) (R v) = -(c v * (z : τ → ℝ) v ^ D v) := by linarith
        rw [this]
        field_simp
      rw [heq, map_smul]
      refine M.smul_mem _ ?_
      rw [show monomial β (1 : ℝ) * R v =
          ∑ μ ∈ (R v).support, (R v).coeff μ • monomial (β + μ) (1 : ℝ) by
        conv_lhs => rw [(R v).as_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [monomial_mul_monomial, smul_monomial]
        simp [mul_comm]]
      rw [map_sum]
      refine M.sum_mem fun μ hμ => ?_
      rw [map_smul]
      refine M.smul_mem _ (ih _ ?_)
      have := hR v μ hμ
      rw [map_add]
      have : weight w β + weight w μ < weight w α := by rw [hwα]; nlinarith
      omega
  have hp := p.as_sum
  rw [hp, map_sum]
  refine M.sum_mem fun α _ => ?_
  rw [show monomial α (p.coeff α) = p.coeff α • monomial α (1 : ℝ) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
  exact M.smul_mem _ (key _ α (Nat.lt_succ_self _))

/-- **A Bézout bound for triangular systems.** If `Z ⊆ ℝ^τ` is a finite set of common zeros of
`c_v X_v ^ D_v + R_v`, `v : τ`, with `c_v ≠ 0` and every monomial of `R_v` of weighted degree
`< w_v D_v`, then `|Z| ≤ ∏ D_v`. -/
theorem card_le_prod_of_lead (w D : τ → ℕ) (c : τ → ℝ) (hc : ∀ v, c v ≠ 0)
    (R : τ → MvPolynomial τ ℝ) (hR : ∀ v, ∀ μ ∈ (R v).support, weight w μ < w v * D v)
    (Z : Finset (τ → ℝ)) (hZ : ∀ z ∈ Z, ∀ v, c v * z v ^ D v + eval z (R v) = 0) :
    Z.card ≤ ∏ v, D v := by
  set V := Submodule.span ℝ (reduced D : Set (MvPolynomial τ ℝ))
  have htop : (⊤ : Submodule ℝ (Z → ℝ)) ≤ V.map (evalOn Z) := by
    rw [← range_evalOn Z]
    rintro _ ⟨p, rfl⟩
    exact evalOn_mem_reduced w D c hc R hR Z hZ p
  have h1 : Z.card = finrank ℝ (⊤ : Submodule ℝ (Z → ℝ)) := by
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have h2 := Submodule.finrank_mono htop
  have h3 := Submodule.finrank_map_le (evalOn Z) V
  have h4 : finrank ℝ V ≤ (reduced D).card := finrank_span_finset_le_card _
  have h5 := card_reduced_le D
  omega

end TopComb.RealAlg
