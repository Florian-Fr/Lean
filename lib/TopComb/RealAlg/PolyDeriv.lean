module

public import TopComb.RealAlg.Nondegenerate
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

/-!
# Derivatives and weighted degrees of real polynomials

* `hasFDerivAt_eval`, `fderiv_eval_single`: the derivative of `x ↦ p(x)` at `y` sends the basis
  vector `e_l` to `(∂p/∂x_l)(y)`, the formal partial derivative `pderiv l p` evaluated at `y`;
* `WeightLT w N p`: every monomial of `p` has `w`-weighted degree `< N`, with closure lemmas for
  sums, constants, products with a variable and renaming;
* `degree_add_one_le_of_mem_support_pderiv`: monomials of `∂p/∂x_l` have degree
  `< totalDegree p`.
-/

noncomputable section

open MvPolynomial Finsupp

namespace TopComb.RealAlg

section Deriv

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] in
/-- The derivative of a polynomial function along a coordinate line is the formal partial
derivative. -/
theorem hasDerivAt_eval_line (p : MvPolynomial σ ℝ) (y : σ → ℝ) (l : σ) :
    HasDerivAt (fun t : ℝ => eval (y + t • Pi.single l 1) p) (eval y (pderiv l p)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℝ) a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    have hX : HasDerivAt (fun t : ℝ => y i + t * (Pi.single l (1 : ℝ) : σ → ℝ) i)
        ((Pi.single l (1 : ℝ) : σ → ℝ) i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
        ((Pi.single l (1 : ℝ) : σ → ℝ) i)).const_add (y i)
    have h := hp.mul hX
    simp only [zero_smul, add_zero, zero_mul] at h
    convert h using 1
    · ext t; simp
    · by_cases hil : i = l
      · subst hil; simp [Derivation.leibniz]; ring
      · simp [Derivation.leibniz, pderiv_X_of_ne hil, hil]; ring

/-- The derivative of `x ↦ p(x)` sends the basis vector `e_l` to `(∂p/∂x_l)(y)`. -/
theorem fderiv_eval_single (p : MvPolynomial σ ℝ) (y : σ → ℝ) (l : σ) :
    fderiv ℝ (fun x => eval x p) y (Pi.single l 1) = eval y (pderiv l p) := by
  set e : σ → ℝ := Pi.single l (1 : ℝ)
  have hd : DifferentiableAt ℝ (fun x : σ → ℝ => eval x p) y :=
    ((AnalyticOnNhd.eval_mvPolynomial p).contDiff (n := 1)).differentiable one_ne_zero y
  have hF : HasFDerivAt (fun x : σ → ℝ => eval x p) (fderiv ℝ (fun x => eval x p) y)
      ((fun t : ℝ => y + t • e) 0) := by
    simp only [zero_smul, add_zero]; exact hd.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => y + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
  have h1 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hF hline
  exact h1.unique (hasDerivAt_eval_line p y l)

end Deriv

section Weight

variable {τ : Type*}

/-- Every monomial of `p` has `w`-weighted degree `< N`. -/
def WeightLT (w : τ → ℕ) (N : ℕ) (p : MvPolynomial τ ℝ) : Prop :=
  ∀ μ ∈ p.support, weight w μ < N

theorem WeightLT.add {w : τ → ℕ} {N : ℕ} {p q : MvPolynomial τ ℝ} (hp : WeightLT w N p)
    (hq : WeightLT w N q) : WeightLT w N (p + q) := by
  classical
  intro μ hμ
  rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h | h
  exacts [hp μ h, hq μ h]

theorem WeightLT.neg {w : τ → ℕ} {N : ℕ} {p : MvPolynomial τ ℝ} (hp : WeightLT w N p) :
    WeightLT w N (-p) := by
  intro μ hμ
  apply hp
  rw [MvPolynomial.mem_support_iff] at hμ ⊢
  rwa [coeff_neg, neg_ne_zero] at hμ

theorem WeightLT.sub {w : τ → ℕ} {N : ℕ} {p q : MvPolynomial τ ℝ} (hp : WeightLT w N p)
    (hq : WeightLT w N q) : WeightLT w N (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

theorem WeightLT.sum {α : Type*} {w : τ → ℕ} {N : ℕ} {s : Finset α}
    {p : α → MvPolynomial τ ℝ} (hp : ∀ a ∈ s, WeightLT w N (p a)) :
    WeightLT w N (∑ a ∈ s, p a) := by
  classical
  intro μ hμ
  obtain ⟨a, ha, hμa⟩ := Finset.mem_biUnion.mp (support_sum hμ)
  exact hp a ha μ hμa

theorem weightLT_C {w : τ → ℕ} {N : ℕ} (hN : 0 < N) (c : ℝ) : WeightLT w N (C c) := by
  classical
  intro μ hμ
  rw [support_C] at hμ
  split_ifs at hμ
  · simp at hμ
  · rw [Finset.mem_singleton.mp hμ]; simpa using hN

theorem WeightLT.mono {w : τ → ℕ} {N N' : ℕ} {p : MvPolynomial τ ℝ} (hp : WeightLT w N p)
    (h : N ≤ N') : WeightLT w N' p := fun μ hμ => (hp μ hμ).trans_le h

theorem WeightLT.X_mul {w : τ → ℕ} {N : ℕ} {p : MvPolynomial τ ℝ} (hp : WeightLT w N p)
    (v : τ) : WeightLT w (w v + N) (X v * p) := by
  classical
  intro μ hμ
  rw [support_X_mul] at hμ
  obtain ⟨ν, hν, rfl⟩ := Finset.mem_map.mp hμ
  simp only [addLeftEmbedding_apply, map_add, weight_single, smul_eq_mul, one_mul]
  have := hp ν hν
  omega

theorem WeightLT.rename {τ' : Type*} {w : τ' → ℕ} {N : ℕ} {e : τ → τ'}
    (he : Function.Injective e) {p : MvPolynomial τ ℝ} (hp : WeightLT (w ∘ e) N p) :
    WeightLT w N (rename e p) := by
  classical
  intro μ hμ
  rw [support_rename_of_injective he] at hμ
  obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hμ
  have := hp ν hν
  rwa [weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul]),
    ← weight_apply]

/-- Monomials of a polynomial of total degree `≤ k` have degree `≤ k`. -/
theorem weightLT_one_of_totalDegree {p : MvPolynomial τ ℝ} {k : ℕ} (hp : p.totalDegree ≤ k) :
    WeightLT (fun _ => 1) (k + 1) p := by
  intro μ hμ
  have := le_totalDegree hμ
  have h : weight (fun _ => (1 : ℕ)) μ = μ.sum fun _ e => e := by
    simp [weight_apply, Finsupp.sum]
  omega

theorem degree_add_one_le_of_mem_support_pderiv [DecidableEq τ] {p : MvPolynomial τ ℝ} {l : τ}
    {ν : τ →₀ ℕ} (hν : ν ∈ (pderiv l p).support) : ν.degree + 1 ≤ p.totalDegree := by
  have hsum : pderiv l p = ∑ μ ∈ p.support, pderiv l (monomial μ (p.coeff μ)) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
  rw [hsum] at hν
  obtain ⟨μ, hμ, hνμ⟩ := Finset.mem_biUnion.mp (support_sum hν)
  rw [pderiv_monomial] at hνμ
  have hne : p.coeff μ * (μ l : ℝ) ≠ 0 := by
    intro h; rw [h, monomial_zero] at hνμ; simp at hνμ
  have hl : μ l ≠ 0 := by
    intro h; apply hne; simp [h]
  rw [support_monomial] at hνμ
  simp only [hne, ↓reduceIte, Finset.mem_singleton] at hνμ
  subst hνμ
  have hle : Finsupp.single l 1 ≤ μ := by
    intro u
    by_cases hu : u = l
    · subst hu; simp; omega
    · simp [Ne.symm hu]
  have hdeg : (μ - Finsupp.single l 1).degree + 1 = μ.degree := by
    conv_rhs => rw [← tsub_add_cancel_of_le hle]
    rw [map_add]
    simp
  rw [hdeg]
  exact (le_of_eq (by rfl)).trans (le_totalDegree hμ)

end Weight

end TopComb.RealAlg
