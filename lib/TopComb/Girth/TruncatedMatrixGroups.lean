module

public import TopComb.Girth.CosetGraphs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Groups of matrices over truncated polynomials

Let `F` be a finite field with `q` elements. The matrices `A(x) = [1, x; 0, 1]` and
`B(y) = [1, 0; y X, 1]` over `F[X]`, for `x, y ∈ F`, act on the quotient of `F[X] × F[X]` by
`X^α F[X] × X^β F[X]`, for `α ≤ β ≤ α + 1`.

* `unipotent`: the two homomorphisms `x ↦ A(x)` and `y ↦ B(y)` to the automorphisms of the quotient.
* `card_matrixGroup_le`: the group of the automorphisms that are given by the matrices
  `[a, b; c, d]` of determinant `1` with `X ∣ c` and `X ∣ d - 1` has at most `q ^ (α + 2 (β - 1))`
  elements.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace TopComb.Girth

variable (F : Type) [Field F] (α β : ℕ)

/-- The submodule `X^α F[X] × X^β F[X]` of `F[X] × F[X]`. -/
def truncation : Submodule F[X] (F[X] × F[X]) :=
  Submodule.prod (Ideal.span {(X : F[X]) ^ α}) (Ideal.span {(X : F[X]) ^ β})

/-- The pairs of truncated polynomials. -/
abbrev TruncatedPairs : Type := (F[X] × F[X]) ⧸ truncation F α β

variable {F α β}

/-- The class of a pair of polynomials. -/
def pairMk (α β : ℕ) (p r : F[X]) : TruncatedPairs F α β := Submodule.Quotient.mk (p, r)

theorem pairMk_eq_iff {p r p' r' : F[X]} :
    pairMk α β p r = pairMk α β p' r' ↔ X ^ α ∣ p - p' ∧ X ^ β ∣ r - r' := by
  rw [pairMk, pairMk, Submodule.Quotient.eq, truncation, Submodule.mem_prod,
    Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  rfl

theorem exists_eq_pairMk (v : TruncatedPairs F α β) : ∃ p r, v = pairMk α β p r := by
  obtain ⟨⟨p, r⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact ⟨p, r, rfl⟩

/-- The linear map of a matrix of polynomials. -/
def matrixMap (a b c d : F[X]) : F[X] × F[X] →ₗ[F[X]] F[X] × F[X] :=
  LinearMap.prod (a • LinearMap.fst F[X] F[X] F[X] + b • LinearMap.snd F[X] F[X] F[X])
    (c • LinearMap.fst F[X] F[X] F[X] + d • LinearMap.snd F[X] F[X] F[X])

theorem truncation_le_comap (h₁ : α ≤ β) (h₂ : β ≤ α + 1) (a b : F[X]) {c : F[X]} (hc : X ∣ c)
    (d : F[X]) : truncation F α β ≤ (truncation F α β).comap (matrixMap a b c d) := by
  rintro ⟨p, r⟩ ⟨hp, hr⟩
  rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hp hr
  refine ⟨Ideal.mem_span_singleton.2 (dvd_add (dvd_mul_of_dvd_right hp _)
    (dvd_mul_of_dvd_right ((pow_dvd_pow _ h₁).trans hr) _)), Ideal.mem_span_singleton.2
      (dvd_add ((pow_dvd_pow _ h₂).trans ?_) (dvd_mul_of_dvd_right hr _))⟩
  rw [pow_succ']
  exact mul_dvd_mul hc hp

/-- The endomorphism of the pairs of truncated polynomials that is given by a matrix. -/
def matrixEnd (h₁ : α ≤ β) (h₂ : β ≤ α + 1) (a b : F[X]) {c : F[X]} (hc : X ∣ c) (d : F[X]) :
    Module.End F[X] (TruncatedPairs F α β) :=
  (truncation F α β).mapQ _ (matrixMap a b c d) (truncation_le_comap h₁ h₂ a b hc d)

theorem matrixEnd_pairMk (h₁ : α ≤ β) (h₂ : β ≤ α + 1) (a b : F[X]) {c : F[X]} (hc : X ∣ c)
    (d p r : F[X]) : matrixEnd h₁ h₂ a b hc d (pairMk α β p r) =
      pairMk α β (a * p + b * r) (c * p + d * r) := rfl

theorem end_ext {f g : Module.End F[X] (TruncatedPairs F α β)}
    (h : ∀ p r, f (pairMk α β p r) = g (pairMk α β p r)) : f = g :=
  LinearMap.ext fun v => by
    obtain ⟨p, r, rfl⟩ := exists_eq_pairMk v
    exact h p r

/-! ### The two subgroups -/

/-- The unipotent matrices `A(x) = [1, x; 0, 1]`, for `b = false`, and `B(y) = [1, 0; y X, 1]`, for
`b = true`, as a homomorphism from the additive group of the field. -/
def unipotent (h₁ : α ≤ β) (h₂ : β ≤ α + 1) (b : Bool) :
    Multiplicative F →* (Module.End F[X] (TruncatedPairs F α β))ˣ :=
  MonoidHom.toHomUnits <| match b with
    | false =>
      { toFun := fun x => matrixEnd h₁ h₂ 1 (C x.toAdd) (dvd_zero X) 1
        map_one' := end_ext fun p r => by simp [matrixEnd_pairMk]
        map_mul' := fun x y => end_ext fun p r => by
          rw [mul_apply_eq_comp]
          simp only [matrixEnd_pairMk, toAdd_mul, C_add]
          congr 1 <;> ring }
    | true =>
      { toFun := fun y => matrixEnd h₁ h₂ 1 0 (c := C y.toAdd * X) (dvd_mul_left _ _) 1
        map_one' := end_ext fun p r => by simp [matrixEnd_pairMk]
        map_mul' := fun x y => end_ext fun p r => by
          rw [mul_apply_eq_comp]
          simp only [matrixEnd_pairMk, toAdd_mul, C_add]
          congr 1 <;> ring }

variable {h₁ : α ≤ β} {h₂ : β ≤ α + 1}

theorem unipotent_false_apply (x : Multiplicative F) (p r : F[X]) :
    (unipotent h₁ h₂ false x : Module.End F[X] (TruncatedPairs F α β)) (pairMk α β p r) =
      pairMk α β (p + C x.toAdd * r) r := by
  change matrixEnd h₁ h₂ 1 (C x.toAdd) (dvd_zero X) 1 (pairMk α β p r) = _
  rw [matrixEnd_pairMk]
  congr 1 <;> ring

theorem unipotent_true_apply (y : Multiplicative F) (p r : F[X]) :
    (unipotent h₁ h₂ true y : Module.End F[X] (TruncatedPairs F α β)) (pairMk α β p r) =
      pairMk α β p (r + C y.toAdd * X * p) := by
  change matrixEnd h₁ h₂ 1 0 (dvd_mul_left X (C y.toAdd)) 1 (pairMk α β p r) = _
  rw [matrixEnd_pairMk]
  congr 1 <;> ring

/-! ### The group of matrices of determinant one -/

/-- The automorphisms of the pairs of truncated polynomials that are given by a matrix
`[a, b; c, d]` of determinant `1` with `X ∣ c` and `X ∣ d - 1`. -/
def matrixGroup (F : Type) [Field F] (α β : ℕ) :
    Subgroup (Module.End F[X] (TruncatedPairs F α β))ˣ where
  carrier := {u | ∃ a b c d : F[X], X ∣ c ∧ X ∣ d - 1 ∧ a * d - b * c = 1 ∧ ∀ p r,
    (u : Module.End F[X] (TruncatedPairs F α β)) (pairMk α β p r) =
      pairMk α β (a * p + b * r) (c * p + d * r)}
  one_mem' := ⟨1, 0, 0, 1, dvd_zero X, by simp, by simp, fun p r => by simp⟩
  mul_mem' := by
    rintro u v ⟨a, b, c, d, hc, hd, h, hu⟩ ⟨a', b', c', d', hc', hd', h', hv⟩
    refine ⟨a * a' + b * c', a * b' + b * d', c * a' + d * c', c * b' + d * d',
      dvd_add (hc.mul_right _) (hc'.mul_left _), ?_, ?_, fun p r => ?_⟩
    · have : c * b' + d * d' - 1 = c * b' + (d * (d' - 1) + (d - 1)) := by ring
      rw [this]
      exact dvd_add (hc.mul_right _) (dvd_add (hd'.mul_left _) hd)
    · linear_combination (a' * d' - b' * c') * h + h'
    · rw [Units.val_mul, mul_apply_eq_comp, hv, hu]
      congr 1 <;> ring
  inv_mem' := by
    rintro u ⟨a, b, c, d, hc, hd, h, hu⟩
    refine ⟨d, -b, -c, a, (dvd_neg).2 hc, ?_, by linear_combination h, fun p r => ?_⟩
    · have : a - 1 = b * c - a * (d - 1) := by linear_combination h
      rw [this]
      exact dvd_sub (hc.mul_left _) (hd.mul_left _)
    · have h₃ : (u : Module.End F[X] (TruncatedPairs F α β))
          (pairMk α β (d * p + -b * r) (-c * p + a * r)) = pairMk α β p r := by
        rw [hu]
        congr 1
        · linear_combination p * h
        · linear_combination r * h
      rw [← h₃, ← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]

theorem unipotent_mem_matrixGroup (b : Bool) (x : Multiplicative F) :
    unipotent h₁ h₂ b x ∈ matrixGroup F α β := by
  cases b
  · exact ⟨1, C x.toAdd, 0, 1, dvd_zero X, by simp, by simp, fun p r => by
      rw [unipotent_false_apply]
      congr 1 <;> ring⟩
  · exact ⟨1, 0, C x.toAdd * X, 1, dvd_mul_left _ _, by simp, by simp, fun p r => by
      rw [unipotent_true_apply]
      congr 1 <;> ring⟩

/-- **The order of the matrix group.** The matrix of an element is determined by the coefficients of
`b` below `X^α` and the coefficients of `c` and `d` in the degrees `1, …, β - 1`. -/
theorem card_matrixGroup_le [Finite F] (h₁ : α ≤ β) (hβ : 1 ≤ β) :
    Finite (matrixGroup F α β) ∧
      Nat.card (matrixGroup F α β) ≤ Nat.card F ^ (α + 2 * (β - 1)) := by
  choose a b c d hc hd h hu using fun u : matrixGroup F α β => u.2
  let f (u : matrixGroup F α β) : (Fin α → F) × (Fin (β - 1) → F) × (Fin (β - 1) → F) :=
    (fun i => (b u).coeff i, fun i => (c u).coeff (i + 1), fun i => (d u).coeff (i + 1))
  have hf : Function.Injective f := fun u v huv => by
    have hb' : X ^ α ∣ b u - b v := X_pow_dvd_iff.2 fun i hi => by
      rw [coeff_sub, sub_eq_zero]
      exact congrFun (congrArg Prod.fst huv) ⟨i, hi⟩
    have hc' : X ^ β ∣ c u - c v := X_pow_dvd_iff.2 fun i hi => by
      rw [coeff_sub, sub_eq_zero]
      rcases i with _ | i
      · rw [X_dvd_iff.1 (hc u), X_dvd_iff.1 (hc v)]
      · exact congrFun (congrArg (fun x => x.2.1) huv) ⟨i, by omega⟩
    have hd' : X ^ β ∣ d u - d v := X_pow_dvd_iff.2 fun i hi => by
      rcases i with _ | i
      · have h₃ : d u - d v = (d u - 1) - (d v - 1) := by ring
        rw [h₃]
        exact X_dvd_iff.1 (dvd_sub (hd u) (hd v))
      · rw [coeff_sub, sub_eq_zero]
        exact congrFun (congrArg (fun x => x.2.2) huv) ⟨i, by omega⟩
    have ha' : X ^ α ∣ a u - a v := by
      have h₃ : IsCoprime (X ^ α) (d u) := by
        refine IsCoprime.pow_left ?_
        obtain ⟨e, he⟩ := hd u
        exact ⟨-e, 1, by linear_combination he⟩
      refine h₃.dvd_of_dvd_mul_right ?_
      have h₄ : (a u - a v) * d u =
          b u * (c u - c v) + (b u - b v) * c v - a v * (d u - d v) := by
        linear_combination h u - h v
      rw [h₄]
      exact dvd_sub (dvd_add (((pow_dvd_pow _ h₁).trans hc').mul_left _) (hb'.mul_right _))
        (((pow_dvd_pow _ h₁).trans hd').mul_left _)
    refine Subtype.ext (Units.ext (end_ext fun p r => ?_))
    rw [hu, hu, pairMk_eq_iff]
    constructor
    · have h₃ : a u * p + b u * r - (a v * p + b v * r) =
          (a u - a v) * p + (b u - b v) * r := by ring
      rw [h₃]
      exact dvd_add (ha'.mul_right _) (hb'.mul_right _)
    · have h₃ : c u * p + d u * r - (c v * p + d v * r) =
          (c u - c v) * p + (d u - d v) * r := by ring
      rw [h₃]
      exact dvd_add (hc'.mul_right _) (hd'.mul_right _)
  refine ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans_eq ?_⟩
  have := Fintype.ofFinite F
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [pow_add, two_mul, pow_add]

end TopComb.Girth
