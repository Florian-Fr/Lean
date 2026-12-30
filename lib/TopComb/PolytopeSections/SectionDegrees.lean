module

public import TopComb.PolytopeSections.SectionIntegrals
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.MvPolynomial.Polynomial

/-!
# Integrals over hyperplane sections are piecewise rational functions

Let `P` be a polytope of dimension `d` in `EuclideanSpace ℝ (Fin d)` and `f` a polynomial of total
degree `D`. For a vector `s` of signs of the vertices of `P` let `Q` be the product of the linear
forms `⟪u, a⟫ - ⟪u, b⟫`, over the edges of `P` with the end `a` of sign `1` and the end `b` of sign
`-1`, to the power `D + d - 1`. The integral of `f` over the section of `P` by a hyperplane
`{x | ⟪u, x⟫ = β}`, `‖u‖ = 1`, with the vertex signs `s` is a fraction with the denominator `Q(u)`.
The signs may be zero, so the hyperplanes may contain vertices of `P`.

## Main definitions

* `crossingEdges P s`: the edges of `P` with ends of different signs, as pairs `(a, b)`.
* `sectionDenominator P s N`: the product of the forms `⟪u, a⟫ - ⟪u, b⟫` over these edges, to the
  power `N`.

## Main results

* `exists_sectionIntegral_eq_div`: for the hyperplanes with the signs `s` the integral is
  `p(u, β) / Q(u)`, and the degree of `p` is at most `deg Q + 1`.
* `exists_sectionIntegral_zero_eq_div`: hyperplanes through the origin.
* `exists_sectionIntegral_eq_polynomial_eval`: for a fixed direction `u` the integral is a
  polynomial in `β` of degree at most `D + d - 1`.
* `exists_sectionIntegral_vadd_eq_div`: for the translates `t + P` and the hyperplanes through the
  origin the integral is `p(t, u) / Q(u)`, and the degree of `p` is at most `deg Q + D + d`.
* `eval_sectionDenominator_pos`, `totalDegree_sectionDenominator`,
  `totalDegree_sectionDenominator_le`: `Q` is positive for all `(u, β)` with the signs `s`; its
  degree is `D + d - 1` times the number of the crossing edges, and at most
  `(f₁(P) - (d - 1)) (D + d - 1)`.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239, Theorems 2.5, 2.12, 3.4, 3.10, Propositions 3.5, 3.11.
-/

public section

open Set Convex MeasureTheory Measure Module TopComb.Polytopes MvPolynomial
open scoped RealInnerProductSpace Pointwise

namespace TopComb.PolytopeSections

/-! ### The denominator -/

section Denominator

variable {d : ℕ}

/-- The linear form `u ↦ ⟪u, a⟫ - ⟪u, b⟫` as a polynomial in the coordinates of `u`. -/
@[expose]
noncomputable def differenceForm (a b : EuclideanSpace ℝ (Fin d)) : MvPolynomial (Fin d) ℝ :=
  ∑ j, C (a j - b j) * MvPolynomial.X j

theorem eval_differenceForm (a b u : EuclideanSpace ℝ (Fin d)) :
    eval u.ofLp (differenceForm a b) = ⟪u, a⟫ - ⟪u, b⟫ := by
  simp [differenceForm, PiLp.inner_apply, sub_mul]

theorem isHomogeneous_differenceForm (a b : EuclideanSpace ℝ (Fin d)) :
    (differenceForm a b).IsHomogeneous 1 := by
  refine IsHomogeneous.sum _ _ _ fun j _ => ?_
  simpa using (isHomogeneous_C (Fin d) (a j - b j)).mul (isHomogeneous_X ℝ j)

theorem differenceForm_ne_zero {a b : EuclideanSpace ℝ (Fin d)} (h : a ≠ b) :
    differenceForm a b ≠ 0 := by
  intro h0
  have h1 := eval_differenceForm a b (a - b)
  rw [h0, map_zero, ← inner_sub_right] at h1
  exact sub_ne_zero.2 h (inner_self_eq_zero.1 h1.symm)

variable {P : Set (EuclideanSpace ℝ (Fin d))} {s : P.extremePoints ℝ → SignType}

/-- The edges of `P` that cross a hyperplane with the vertex signs `s`, as pairs `(a, b)` with `a`
above and `b` below the hyperplane. -/
@[expose]
def crossingEdges (P : Set (EuclideanSpace ℝ (Fin d))) (s : P.extremePoints ℝ → SignType) :
    Set (P.extremePoints ℝ × P.extremePoints ℝ) :=
  {q | (graph P).Adj q.1 q.2 ∧ s q.1 = 1 ∧ s q.2 = -1}

/-- **The common denominator**: the product of the powers `(⟪u, a⟫ - ⟪u, b⟫)^N` over the edges
`(a, b)` of `P` with the signs `1` and `-1`, as a polynomial in the coordinates of `u`. -/
@[expose]
noncomputable def sectionDenominator (P : Set (EuclideanSpace ℝ (Fin d)))
    (s : P.extremePoints ℝ → SignType) (N : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∏ᶠ q ∈ crossingEdges P s, differenceForm (q.1 : EuclideanSpace ℝ (Fin d)) q.2 ^ N

theorem finite_crossingEdges (hP : IsPolytope P) (s : P.extremePoints ℝ → SignType) :
    (crossingEdges P s).Finite := by
  have hfin : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  exact toFinite _

theorem sectionDenominator_eq_prod [Fintype (crossingEdges P s)] (N : ℕ) :
    sectionDenominator P s N =
      ∏ q : crossingEdges P s, differenceForm (q.1.1 : EuclideanSpace ℝ (Fin d)) q.1.2 ^ N := by
  rw [sectionDenominator, ← finprod_set_coe_eq_finprod_mem, finprod_eq_prod_of_fintype]

theorem inner_lt_inner_of_mem_crossingEdges {u : EuclideanSpace ℝ (Fin d)} {β : ℝ}
    (h : vertexSigns P (innerₗ _ u) β = s) {q : P.extremePoints ℝ × P.extremePoints ℝ}
    (hq : q ∈ crossingEdges P s) :
    ⟪u, (q.2 : EuclideanSpace ℝ (Fin d))⟫ < ⟪u, (q.1 : EuclideanSpace ℝ (Fin d))⟫ := by
  obtain ⟨-, h1, h2⟩ := hq
  rw [← h] at h1 h2
  exact (vertexSigns_eq_neg_one_iff.1 h2).trans (vertexSigns_eq_one_iff.1 h1)

/-- **The denominator is positive** for all hyperplanes with the vertex signs `s`. -/
theorem eval_sectionDenominator_pos (hP : IsPolytope P) {u : EuclideanSpace ℝ (Fin d)} {β : ℝ}
    (h : vertexSigns P (innerₗ _ u) β = s) (N : ℕ) :
    0 < eval u.ofLp (sectionDenominator P s N) := by
  have := (finite_crossingEdges hP s).fintype
  rw [sectionDenominator_eq_prod, map_prod]
  refine Finset.prod_pos fun q _ => ?_
  rw [map_pow, eval_differenceForm]
  exact pow_pos (sub_pos.2 (inner_lt_inner_of_mem_crossingEdges h q.2)) _

/-- **The degree of the denominator** is `N` times the number of the crossing edges. -/
theorem totalDegree_sectionDenominator (hP : IsPolytope P) (s : P.extremePoints ℝ → SignType)
    (N : ℕ) : (sectionDenominator P s N).totalDegree = (crossingEdges P s).ncard * N := by
  have := (finite_crossingEdges hP s).fintype
  have h1 : (sectionDenominator P s N).IsHomogeneous (∑ _q : crossingEdges P s, 1 * N) := by
    rw [sectionDenominator_eq_prod]
    exact IsHomogeneous.prod _ _ _ fun q _ => (isHomogeneous_differenceForm _ _).pow N
  rw [h1.totalDegree]
  · rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      one_mul, smul_eq_mul]
  · rw [sectionDenominator_eq_prod]
    exact Finset.prod_ne_zero_iff.2 fun q _ =>
      pow_ne_zero _ (differenceForm_ne_zero fun h => q.2.1.ne (Subtype.ext h))

/-- At most `f₁(P) - (d - 1)` edges of a polytope of dimension `d` cross a hyperplane. -/
theorem ncard_crossingEdges_le (hP : IsPolytope P) (hd : affineDim P = d)
    {u : EuclideanSpace ℝ (Fin d)} {β : ℝ} (h : vertexSigns P (innerₗ _ u) β = s) :
    (crossingEdges P s).ncard ≤ (graph P).edgeSet.ncard - (d - 1) := by
  rcases (crossingEdges P s).eq_empty_or_nonempty with h0 | ⟨q, hq⟩
  · simp [h0]
  · subst h
    have h1 := ncard_crossing_add_le hP ⟨_, hq.2.1⟩ ⟨_, hq.2.2⟩
    rw [hd] at h1
    rw [crossingEdges]
    omega

/-- **The bound for the degree of the denominator** in Propositions 3.5 and 3.11 of
arXiv:2304.14239, with `N = deg f + d - 1`. Here `(graph P).edgeSet.ncard` is the number `f₁(P)` of
the edges of `P`. -/
theorem totalDegree_sectionDenominator_le (hP : IsPolytope P) (hd : affineDim P = d)
    {u : EuclideanSpace ℝ (Fin d)} {β : ℝ} (h : vertexSigns P (innerₗ _ u) β = s) (N : ℕ) :
    (sectionDenominator P s N).totalDegree ≤ ((graph P).edgeSet.ncard - (d - 1)) * N := by
  rw [totalDegree_sectionDenominator hP]
  exact Nat.mul_le_mul_right N (ncard_crossingEdges_le hP hd h)

end Denominator

/-! ### The vertices of the sections as fractions -/

section Vertices

open Classical in
/-- The exponents of the forms `⟪u, a⟫ - ⟪u, b⟫` in the denominator of the point of a label `q`:
one for `(a, b) = q` and zero otherwise. -/
private noncomputable def labelExponent {ι : Type*} {S : Set ι} (q : ι) (k : S) : ℕ :=
  if q = k then 1 else 0

private theorem labelExponent_of_ne {ι : Type*} {S : Set ι} {q : ι} {k : S} (h : q ≠ k) :
    labelExponent q k = 0 := ite_eq_right h

private theorem labelExponent_self {ι : Type*} {S : Set ι} (k : S) :
    labelExponent (k : ι) k = 1 := ite_eq_left rfl

private theorem labelExponent_sum_le {ι : Type*} {S : Set ι} {m : ℕ} {τ : Fin (m + 1) → ι}
    (hτ : Function.Injective τ) (D : ℕ) :
    (D + m) • (labelExponent (τ 0) : S → ℕ) + (D + 1) • ∑ i : Fin m, labelExponent (τ i.succ) ≤
      fun _ => D + m := by
  intro k
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have h1 (i j : Fin (m + 1)) (hi : τ i = k) (hj : j ≠ i) : (labelExponent (τ j) k : ℕ) = 0 :=
    labelExponent_of_ne fun h => hj (hτ (h.trans hi.symm))
  have h2 (j : Fin (m + 1)) : (labelExponent (τ j) k : ℕ) ≤ 1 := by
    unfold labelExponent
    split_ifs <;> simp
  by_cases h : ∃ i, τ i = k
  · obtain ⟨i, hi⟩ := h
    revert hi
    refine Fin.cases (fun hi => ?_) (fun i hi => ?_) i
    · rw [Finset.sum_eq_zero fun j _ => h1 0 j.succ hi j.succ_ne_zero]
      simpa using Nat.mul_le_mul_left (D + m) (h2 0)
    · rw [h1 i.succ 0 hi i.succ_ne_zero.symm, Finset.sum_eq_single i
        (fun j _ hj => h1 i.succ j.succ hi fun h => hj (Fin.succ_injective m h)) (by simp)]
      have h3 := Nat.mul_le_mul_left (D + 1) (h2 i.succ)
      have h4 : 0 < m := i.pos
      omega
  · push Not at h
    have h3 (j : Fin (m + 1)) : (labelExponent (τ j) k : ℕ) = 0 := labelExponent_of_ne (h j)
    simp [h3]

variable {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))} {s : P.extremePoints ℝ → SignType}
  {σ : Type*} {U : Set (σ → ℝ)} {u t : (σ → ℝ) → EuclideanSpace ℝ (Fin d)} {β : (σ → ℝ) → ℝ}

/-- The form `⟪u, a⟫ - ⟪u, b⟫` for a vector `u` of polynomials. -/
private noncomputable def paramForm (pu : Fin d → MvPolynomial σ ℝ)
    (a b : EuclideanSpace ℝ (Fin d)) : MvPolynomial σ ℝ :=
  ∑ j, C (a j - b j) * pu j

private theorem eval_sum_mul {pu : Fin d → MvPolynomial σ ℝ} {y : σ → ℝ}
    {v : EuclideanSpace ℝ (Fin d)} (h : ∀ j, v j = eval y (pu j))
    (a : EuclideanSpace ℝ (Fin d)) : eval y (∑ j, C (a j) * pu j) = ⟪v, a⟫ := by
  simp [PiLp.inner_apply, h]

private theorem eval_paramForm {pu : Fin d → MvPolynomial σ ℝ} {y : σ → ℝ}
    {v : EuclideanSpace ℝ (Fin d)} (h : ∀ j, v j = eval y (pu j))
    (a b : EuclideanSpace ℝ (Fin d)) : eval y (paramForm pu a b) = ⟪v, a⟫ - ⟪v, b⟫ := by
  rw [← inner_sub_right, ← eval_sum_mul h]
  rfl

private theorem totalDegree_C_mul_le (c : ℝ) (p : MvPolynomial σ ℝ) :
    (C c * p).totalDegree ≤ p.totalDegree :=
  (totalDegree_mul _ _).trans (by simp)

private theorem totalDegree_sum_C_mul_le {pu : Fin d → MvPolynomial σ ℝ} {n : ℕ}
    (h : ∀ j, (pu j).totalDegree ≤ n) (c : Fin d → ℝ) :
    (∑ j, C (c j) * pu j).totalDegree ≤ n :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_C_mul_le _ _).trans (h j)

private theorem isFractionOn_sectionPoint [Fintype (crossingEdges P s)]
    (hU : ∀ y ∈ U, vertexSigns P (innerₗ _ (u y)) (β y) = s) {pu pt : Fin d → MvPolynomial σ ℝ}
    {pβ : MvPolynomial σ ℝ} {e : ℕ} (hu : ∀ y ∈ U, ∀ j, u y j = eval y (pu j))
    (ht : ∀ y ∈ U, ∀ j, t y j = eval y (pt j)) (hβ : ∀ y ∈ U, β y = eval y pβ)
    (hpu : ∀ j, (pu j).totalDegree ≤ 1) (hpt : ∀ j, (pt j).totalDegree ≤ e)
    (hpβ : pβ.totalDegree ≤ 1 + e) {q : P.extremePoints ℝ × P.extremePoints ℝ}
    (hq : IsSectionLabel s q) (j : Fin d) :
    IsFractionOn U (fun k : crossingEdges P s => paramForm pu (k.1.1 : EuclideanSpace ℝ (Fin d))
      k.1.2) (labelExponent q) e fun y => (sectionPoint (innerₗ (EuclideanSpace ℝ (Fin d)) (u y))
        (β y) (q.1 : EuclideanSpace ℝ (Fin d)) q.2 + t y) j := by
  rcases hq with ⟨h1, -⟩ | hq
  · have h2 : (labelExponent q : crossingEdges P s → ℕ) = 0 :=
      funext fun k => labelExponent_of_ne fun h => k.2.1.ne (by rw [← h, h1])
    rw [h2]
    refine IsFractionOn.of_eval
      (p := C ((q.1 : EuclideanSpace ℝ (Fin d)) j) + pt j) ?_ fun y hy => ?_
    · exact (totalDegree_add _ _).trans (by simpa using hpt j)
    · simp [h1, ← ht y hy j]
  · have hq : q ∈ crossingEdges P s := hq
    set a : EuclideanSpace ℝ (Fin d) := (q.1 : EuclideanSpace ℝ (Fin d)) with ha
    set b : EuclideanSpace ℝ (Fin d) := (q.2 : EuclideanSpace ℝ (Fin d)) with hb
    have hne (k : crossingEdges P s) (hk : k ≠ ⟨q, hq⟩) : labelExponent q k = 0 :=
      labelExponent_of_ne fun h => hk (Subtype.ext h.symm)
    have hs : ∑ k, (labelExponent q : crossingEdges P s → ℕ) k = 1 := by
      rw [Finset.sum_eq_single ⟨q, hq⟩ (fun k _ hk => hne k hk) (by simp)]
      exact labelExponent_self (⟨q, hq⟩ : crossingEdges P s)
    refine ⟨(∑ i, C (a i) * pu i - pβ) * C (b j) + (pβ - ∑ i, C (b i) * pu i) * C (a j) +
      paramForm pu a b * pt j, ?_, fun y hy => ?_⟩
    · rw [hs]
      have h1 (c : EuclideanSpace ℝ (Fin d)) : (∑ i, C (c i) * pu i).totalDegree ≤ 1 + e :=
        (totalDegree_sum_C_mul_le hpu _).trans (Nat.le_add_right _ _)
      refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
      · rw [mul_comm]
        exact (totalDegree_C_mul_le _ _).trans ((totalDegree_sub _ _).trans (max_le (h1 a) hpβ))
      · rw [mul_comm]
        exact (totalDegree_C_mul_le _ _).trans ((totalDegree_sub _ _).trans (max_le hpβ (h1 b)))
      · exact (totalDegree_mul _ _).trans
          (Nat.add_le_add (totalDegree_sum_C_mul_le hpu _) (hpt j))
    · have h1 : ⟪u y, b⟫ < ⟪u y, a⟫ := inner_lt_inner_of_mem_crossingEdges (hU y hy) hq
      have h3 : labelExponent q (⟨q, hq⟩ : crossingEdges P s) = 1 :=
        labelExponent_self (⟨q, hq⟩ : crossingEdges P s)
      rw [Finset.prod_eq_single ⟨q, hq⟩ (fun k _ hk => by rw [hne k hk, pow_zero]) (by simp), h3,
        pow_one]
      beta_reduce
      rw [sectionPoint_eq (l := innerₗ (EuclideanSpace ℝ (Fin d)) (u y)) (a := a) (b := b) h1.ne']
      simp only [map_add, map_mul, map_sub, eval_sum_mul (hu y hy), eval_paramForm (hu y hy),
        ← hβ y hy, ← ht y hy j, eval_C, innerₗ_apply_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      have h2 : ⟪u y, a⟫ - ⟪u y, b⟫ ≠ 0 := (sub_pos.2 h1).ne'
      rw [← ha, ← hb]
      field_simp

end Vertices

/-! ### The integrals -/

section Integrals

variable {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}

/-- **The integral with parameters.** Let `u`, `t` and `β` be polynomial functions of a point `y` of
a set `U`; the degrees of the coordinates of `u` are at most `1`, those of `t` at most `e`, and the
degree of `β` is at most `1 + e`. If `‖u‖ = 1` and the hyperplanes `{x | ⟪u, x⟫ = β}` give the
vertices of the polytope `P` the same signs `s` for all `y ∈ U`, then the integral of
`x ↦ f (x + t)` over the section is `p(y) / Q(u)` with the denominator `Q` of
`sectionDenominator` and a polynomial `p` of degree at most `deg Q + 1 + (d - 1 + deg f) e`. -/
theorem exists_setIntegral_eq_div (hP : IsPolytope P) (hd : affineDim P = d)
    (s : P.extremePoints ℝ → SignType) (f : MvPolynomial (Fin d) ℝ) {σ : Type*} {U : Set (σ → ℝ)}
    {u t : (σ → ℝ) → EuclideanSpace ℝ (Fin d)} {β : (σ → ℝ) → ℝ}
    (hU : ∀ y ∈ U, vertexSigns P (innerₗ _ (u y)) (β y) = s) (hu1 : ∀ y ∈ U, ‖u y‖ = 1)
    {pu pt : Fin d → MvPolynomial σ ℝ} {pβ : MvPolynomial σ ℝ} {e : ℕ}
    (hu : ∀ y ∈ U, ∀ j, u y j = eval y (pu j)) (ht : ∀ y ∈ U, ∀ j, t y j = eval y (pt j))
    (hβ : ∀ y ∈ U, β y = eval y pβ) (hpu : ∀ j, (pu j).totalDegree ≤ 1)
    (hpt : ∀ j, (pt j).totalDegree ≤ e) (hpβ : pβ.totalDegree ≤ 1 + e) :
    ∃ p : MvPolynomial σ ℝ,
      p.totalDegree ≤ (sectionDenominator P s (f.totalDegree + d - 1)).totalDegree +
        (1 + (d - 1 + f.totalDegree) * e) ∧
      ∀ y ∈ U, ∫ x in P ∩ {x | ⟪u y, x⟫ = β y}, eval (x + t y).ofLp f ∂μHE[d - 1] =
        eval y p / eval (u y).ofLp (sectionDenominator P s (f.totalDegree + d - 1)) := by
  cases d with
  | zero =>
    refine ⟨0, by simp, fun y hy => ?_⟩
    have h := hu1 y hy
    rw [Subsingleton.elim (u y) 0, norm_zero] at h
    exact absurd h zero_ne_one
  | succ m =>
    have := (finite_crossingEdges hP s).fintype
    obtain ⟨p, hp, h⟩ := isFractionOn_setIntegral hP hd f
      (L := fun k : crossingEdges P s => paramForm pu (k.1.1 : EuclideanSpace ℝ (Fin (m + 1)))
        k.1.2) (fun k => totalDegree_sum_C_mul_le hpu _) hU hu1
      (fun j => IsFractionOn.of_eval (hpu j) fun y hy => hu y hy j)
      (fun q hq j => isFractionOn_sectionPoint hU hu ht hβ hpu hpt hpβ hq j)
      (fun τ hτ _ => labelExponent_sum_le hτ f.totalDegree)
    refine ⟨p, hp.trans (le_of_eq ?_), fun y hy => ?_⟩
    · rw [totalDegree_sectionDenominator hP, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, smul_eq_mul]
      rfl
    · rw [eq_div_iff (eval_sectionDenominator_pos hP (hU y hy) _).ne', ← h y hy,
        sectionDenominator_eq_prod, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [map_pow, eval_differenceForm, eval_paramForm (hu y hy)]
      rfl

/-- **The integral over the sections as a rational function** (compare Theorem 3.10 and Proposition
3.11 of arXiv:2304.14239). Let `P` be a polytope of dimension `d` in `ℝ^d`, `f` a polynomial of
total degree `D` and `s` a vector of signs of the vertices of `P`; the signs may be zero. There is a
polynomial `p` in `u` and `β` such that

`∫_{P ∩ {x | ⟪u, x⟫ = β}} f = p(u, β) / Q(u)`

for all unit vectors `u` and all `β` for which the hyperplane gives the vertices the signs `s`. Here
`Q` is the product of `(⟪u, a⟫ - ⟪u, b⟫)^(D + d - 1)` over the edges `(a, b)` of `P` that cross the
hyperplane; it does not depend on `β` and is positive, see `eval_sectionDenominator_pos`. The degree
of `p` is at most `deg Q + 1`. The variable of `β` is `none`, and the variables of `u` are
`some j`. -/
theorem exists_sectionIntegral_eq_div (hP : IsPolytope P) (hd : affineDim P = d)
    (s : P.extremePoints ℝ → SignType) (f : MvPolynomial (Fin d) ℝ) :
    ∃ p : MvPolynomial (Option (Fin d)) ℝ,
      p.totalDegree ≤ (sectionDenominator P s (f.totalDegree + d - 1)).totalDegree + 1 ∧
      ∀ (u : EuclideanSpace ℝ (Fin d)) (β : ℝ), ‖u‖ = 1 → vertexSigns P (innerₗ _ u) β = s →
        sectionIntegral P u β f = eval (fun o : Option (Fin d) => o.elim β u.ofLp) p /
          eval u.ofLp (sectionDenominator P s (f.totalDegree + d - 1)) := by
  let u (y : Option (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j => y (some j)
  obtain ⟨p, hp, h⟩ := exists_setIntegral_eq_div hP hd s f
    (U := {y | vertexSigns P (innerₗ _ (u y)) (y none) = s ∧ ‖u y‖ = 1}) (u := u) (t := 0)
    (β := fun y => y none) (fun y hy => hy.1) (fun y hy => hy.2)
    (pu := fun j => MvPolynomial.X (some j)) (pt := 0) (pβ := MvPolynomial.X none) (e := 0)
    (by simp [u]) (by simp) (by simp) (by simp) (by simp) (by simp)
  refine ⟨p, by simpa using hp, fun v β hv hs => ?_⟩
  have h1 := h (fun o => o.elim β v.ofLp) ⟨hs, hv⟩
  simp only [Pi.zero_apply, add_zero] at h1
  exact h1

/-- **Hyperplanes through the origin** (compare Theorem 2.5 of arXiv:2304.14239): the integral over
the section by the hyperplane orthogonal to the unit vector `u` is `p(u) / Q(u)` for all `u` with
the same signs `s` of the numbers `⟪u, v⟫`, `v` a vertex of `P`. The denominator `Q` is positive for
these `u`, see `eval_sectionDenominator_pos`, and the degree of `p` is at most `deg Q + 1`. -/
theorem exists_sectionIntegral_zero_eq_div (hP : IsPolytope P) (hd : affineDim P = d)
    (s : P.extremePoints ℝ → SignType) (f : MvPolynomial (Fin d) ℝ) :
    ∃ p : MvPolynomial (Fin d) ℝ,
      p.totalDegree ≤ (sectionDenominator P s (f.totalDegree + d - 1)).totalDegree + 1 ∧
      ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → vertexSigns P (innerₗ _ u) 0 = s →
        sectionIntegral P u 0 f = eval u.ofLp p /
          eval u.ofLp (sectionDenominator P s (f.totalDegree + d - 1)) := by
  let u (y : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 y
  obtain ⟨p, hp, h⟩ := exists_setIntegral_eq_div hP hd s f
    (U := {y | vertexSigns P (innerₗ _ (u y)) 0 = s ∧ ‖u y‖ = 1}) (u := u) (t := 0)
    (β := 0) (fun y hy => hy.1) (fun y hy => hy.2) (pu := MvPolynomial.X)
    (pt := 0) (pβ := 0) (e := 0) (by simp [u]) (by simp) (by simp) (by simp) (by simp)
    (by simp)
  refine ⟨p, by simpa using hp, fun v hv hs => ?_⟩
  have h1 := h v.ofLp ⟨hs, hv⟩
  simp only [Pi.zero_apply, add_zero] at h1
  exact h1

/-- The integral over the section of `t + P` by a hyperplane through the origin is an integral over
the section of `P` by a parallel hyperplane. -/
theorem sectionIntegral_vadd (P : Set (EuclideanSpace ℝ (Fin d)))
    (t u : EuclideanSpace ℝ (Fin d)) (f : MvPolynomial (Fin d) ℝ) :
    sectionIntegral (t +ᵥ P) u 0 f =
      ∫ x in P ∩ {x | ⟪u, x⟫ = -⟪u, t⟫}, eval (x + t).ofLp f ∂μHE[d - 1] := by
  rw [← setIntegral_image_add_right _ t fun x : EuclideanSpace ℝ (Fin d) => eval x.ofLp f,
    sectionIntegral]
  congr 2
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, h⟩
    have h : ⟪u, t + y⟫ = 0 := h
    rw [inner_add_right] at h
    exact ⟨y, ⟨hy, eq_neg_of_add_eq_zero_right h⟩, add_comm y t⟩
  · rintro ⟨y, ⟨hy, h⟩, rfl⟩
    have h : ⟪u, y⟫ = -⟪u, t⟫ := h
    refine ⟨⟨y, hy, add_comm t y⟩, ?_⟩
    change ⟪u, y + t⟫ = 0
    rw [inner_add_right, h, neg_add_cancel]

/-- **Translated polytopes** (compare Theorem 3.4 and Proposition 3.5 of arXiv:2304.14239). Let `P`
be a polytope of dimension `d` in `ℝ^d` and `f` a polynomial of total degree `D`. The integral of
`f` over the section of `t + P` by the hyperplane orthogonal to the unit vector `u` is
`p(t, u) / Q(u)` for all `(t, u)` with the same signs `s` of the numbers `⟪u, v + t⟫`, `v` a vertex
of `P`; these are the vertex signs of `P` for the hyperplane `{x | ⟪u, x⟫ = -⟪u, t⟫}`. The
denominator `Q` is the one of `exists_sectionIntegral_eq_div`; it does not depend on `t`. The degree
of `p` is at most `deg Q + (D + d)`, and `D + d ≤ d (D + 1)` for `d ≥ 1`. The variables of `t` are
`Sum.inl j`, those of `u` are `Sum.inr j`. -/
theorem exists_sectionIntegral_vadd_eq_div (hP : IsPolytope P) (hd : affineDim P = d)
    (s : P.extremePoints ℝ → SignType) (f : MvPolynomial (Fin d) ℝ) :
    ∃ p : MvPolynomial (Fin d ⊕ Fin d) ℝ,
      p.totalDegree ≤ (sectionDenominator P s (f.totalDegree + d - 1)).totalDegree +
        (f.totalDegree + d) ∧
      ∀ t u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → vertexSigns P (innerₗ _ u) (-⟪u, t⟫) = s →
        sectionIntegral (t +ᵥ P) u 0 f = eval (Sum.elim t.ofLp u.ofLp) p /
          eval u.ofLp (sectionDenominator P s (f.totalDegree + d - 1)) := by
  let t (y : Fin d ⊕ Fin d → ℝ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j => y (Sum.inl j)
  let u (y : Fin d ⊕ Fin d → ℝ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j => y (Sum.inr j)
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · refine ⟨0, by simp, fun t v hv => ?_⟩
    rw [Subsingleton.elim v 0, norm_zero] at hv
    exact absurd hv zero_ne_one
  obtain ⟨p, hp, h⟩ := exists_setIntegral_eq_div hP hd s f
    (U := {y | vertexSigns P (innerₗ _ (u y)) (-⟪u y, t y⟫) = s ∧ ‖u y‖ = 1}) (u := u) (t := t)
    (β := fun y => -⟪u y, t y⟫) (fun y hy => hy.1) (fun y hy => hy.2)
    (pu := fun j => MvPolynomial.X (Sum.inr j)) (pt := fun j => MvPolynomial.X (Sum.inl j))
    (pβ := -∑ j, MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j)) (e := 1)
    (by simp [u]) (by simp [t]) (by simp [u, t, PiLp.inner_apply]) (by simp) (by simp) (by
      rw [totalDegree_neg]
      exact totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by simp))
  refine ⟨p, hp.trans (by omega), fun t' v hv hs => ?_⟩
  rw [sectionIntegral_vadd]
  exact h (Sum.elim t'.ofLp v.ofLp) ⟨hs, hv⟩

private theorem eval_eq_eval_aeval_X (p : MvPolynomial Unit ℝ) (β : ℝ) :
    eval (fun _ => β) p = (aeval (fun _ => (Polynomial.X : Polynomial ℝ)) p).eval β := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- **Parallel hyperplanes** (compare Theorem 2.12 of arXiv:2304.14239): let `u` be a unit vector.
For all `β` for which the hyperplane `{x | ⟪u, x⟫ = β}` gives the vertices of `P` the signs `s`, the
integral of the polynomial `f` over the section is the value at `β` of one polynomial in one
variable, of degree at most `deg f + d - 1`. -/
theorem exists_sectionIntegral_eq_polynomial_eval (hP : IsPolytope P) (hd : affineDim P = d)
    (s : P.extremePoints ℝ → SignType) (f : MvPolynomial (Fin d) ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ f.totalDegree + d - 1 ∧
      ∀ β : ℝ, vertexSigns P (innerₗ _ u) β = s → sectionIntegral P u β f = p.eval β := by
  cases d with
  | zero =>
    rw [Subsingleton.elim u 0, norm_zero] at hu
    exact absurd hu zero_ne_one
  | succ m =>
    have hw (q) (hq : IsSectionLabel s q) (j : Fin (m + 1)) :
        IsFractionOn {y : Unit → ℝ | vertexSigns P (innerₗ _ u) (y ()) = s} Empty.elim 0 1 fun y =>
          (sectionPoint (innerₗ (EuclideanSpace ℝ (Fin (m + 1))) u) (y ())
            (q.1 : EuclideanSpace ℝ (Fin (m + 1))) q.2 + 0) j := by
      rcases hq with ⟨h1, -⟩ | hq
      · simp only [h1, sectionPoint_self, add_zero]
        exact (IsFractionOn.const _).mono (fun k => k.elim) le_rfl zero_le_one
      · have hq : q ∈ crossingEdges P s := hq
        set a : EuclideanSpace ℝ (Fin (m + 1)) := (q.1 : EuclideanSpace ℝ (Fin (m + 1))) with ha
        set b : EuclideanSpace ℝ (Fin (m + 1)) := (q.2 : EuclideanSpace ℝ (Fin (m + 1))) with hb
        refine IsFractionOn.of_eval (p := C (⟪u, a⟫ - ⟪u, b⟫)⁻¹ *
          (C (b j) * (C ⟪u, a⟫ - MvPolynomial.X ()) + C (a j) * (MvPolynomial.X () - C ⟪u, b⟫)))
            ?_ fun y hy => ?_
        · refine (totalDegree_C_mul_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_)) <;>
            exact (totalDegree_C_mul_le _ _).trans ((totalDegree_sub _ _).trans (by simp))
        · have h1 : ⟪u, b⟫ < ⟪u, a⟫ := inner_lt_inner_of_mem_crossingEdges hy hq
          rw [sectionPoint_eq (l := innerₗ (EuclideanSpace ℝ (Fin (m + 1))) u) (a := a) (b := b)
            h1.ne']
          simp
          ring
    obtain ⟨p, hp, h⟩ := isFractionOn_setIntegral hP hd f (K := Empty) (σ := Unit)
      (U := {y | vertexSigns P (innerₗ _ u) (y ()) = s}) (L := Empty.elim) (fun k => k.elim)
      (u := fun _ => u) (t := 0) (β := fun y => y ()) (fun y hy => hy) (fun _ _ => hu)
      (δ := 0) (e := 1) (e' := 0) (N := 0)
      (fun j => IsFractionOn.const _) hw (fun τ _ _ => by simp)
    refine ⟨aeval (fun _ => Polynomial.X) p, ?_, fun β hβ => ?_⟩
    · refine (aeval_natDegree_le p hp _ (n := 1) fun _ => Polynomial.natDegree_X_le).trans ?_
      simp
      omega
    · have h1 := h (fun _ => β) hβ
      simp only [Pi.zero_apply, add_zero, Finset.univ_eq_empty, Finset.prod_empty,
        mul_one] at h1
      refine Eq.trans h1 (eval_eq_eval_aeval_X p β)

end Integrals

end TopComb.PolytopeSections
