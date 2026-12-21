module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Galois sums of ratios of cyclotomic factors

Let `ζ` be a primitive `c`-th root of unity in `ℂ`. For a cyclic group `C` of order `c` with
generator `γ`, a one-dimensional complex representation is `γ ↦ ζ^a`; it is nontrivial when
`c ∤ a`. For two families of nontrivial characters `V_C = ⊕ V_i` (exponents `a i`) and
`W_C = ⊕ W_j` (exponents `b j`), the virtual character `λ₋₁(W_C − V_C)` has the value
`∏_j (1 − ζ^{k b j}) / ∏_i (1 − ζ^{k a i})` at the generator `γ^k` (`lambdaRatio`), and

  `n(V − W, C) = Σ_{h ∈ C*} λ₋₁(W_C − V_C)(h)`,

the sum over the generators `h = γ^k`, `k ∈ (ℤ/c)ˣ`, of `C` (`degreeSum`). This is the number of
T. tom Dieck, *Transformation Groups* (de Gruyter 1987, p. 135) in the degree congruence II(5.9).
Its Lemma II(5.10) is proved here in the following form:

* `degreeSum` is the trace of `λ₋₁(W_C − V_C)(γ)` from `ℚ(ζ)` to `ℚ`, hence rational
  (`exists_rat_degreeSum`);
* it is an integer when each `V_i` has a power among the `W_j`, the `W_j` for distinct `i`
  distinct (`exists_int_degreeSum`): then `λ₋₁(W_C − V_C)(γ)` is an algebraic integer, by the
  geometric sum `1 − y^t = (1 − y)(1 + y + ⋯ + y^{t-1})`; this holds when `V` and `W` have the
  same fixed point dimensions for all subgroups of `C`, the case used in II(5.14);
* it is `1` for the trivial group (`degreeSum_of_eq_one`).
-/

@[expose] public section

noncomputable section

open Finset IntermediateField

namespace TopComb

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The value `∏_j (1 − z^{b j}) / ∏_i (1 − z^{a i})` of `λ₋₁(W − V)` at an element acting on the
characters `V_i`, `W_j` by `z^{a i}`, `z^{b j}`. -/
def lambdaRatio {F : Type*} [Field F] (z : F) (a : ι → ℕ) (b : κ → ℕ) : F :=
  (∏ j, (1 - z ^ b j)) / ∏ i, (1 - z ^ a i)

/-- `n(V − W, C) = Σ_{k ∈ (ℤ/c)ˣ} λ₋₁(W_C − V_C)(γ^k)` for a primitive `c`-th root of unity `ζ`
giving the values of the characters at the generator `γ`. -/
def degreeSum (c : ℕ) [NeZero c] (ζ : ℂ) (a : ι → ℕ) (b : κ → ℕ) : ℂ :=
  ∑ u : (ZMod c)ˣ, lambdaRatio (ζ ^ (u : ZMod c).val) a b

theorem map_lambdaRatio {F F' FF : Type*} [Field F] [Field F'] [FunLike FF F F']
    [RingHomClass FF F F'] (f : FF) (z : F) (a : ι → ℕ) (b : κ → ℕ) :
    f (lambdaRatio z a b) = lambdaRatio (f z) a b := by
  simp [lambdaRatio, map_div₀, map_prod]

omit [Fintype ι] in
/-- If the `V_i` are nontrivial and each has a power `W_{σ i}` among the `W_j`, then
`λ₋₁(W − V)` takes algebraically integral values: `1 − y^{t a} = (1 − y^a)(1 + ⋯ + y^{a(t-1)})`.
-/
theorem isIntegral_lambdaRatio [Fintype ι] {F : Type*} [Field F] {c : ℕ} [NeZero c] {y : F}
    (hy : IsPrimitiveRoot y c) (a : ι → ℕ) (b : κ → ℕ) (ha : ∀ i, ¬ c ∣ a i) (σ : ι ↪ κ)
    (hσ : ∀ i, ∃ t : ℕ, b (σ i) ≡ t * a i [MOD c]) : IsIntegral ℤ (lambdaRatio y a b) := by
  classical
  choose t ht using hσ
  have hne : ∀ i, (1 - y ^ a i) ≠ 0 := fun i h ↦
    ha i ((hy.pow_eq_one_iff_dvd _).1 (sub_eq_zero.1 h).symm)
  have hfac : ∀ i, 1 - y ^ b (σ i) = (1 - y ^ a i) * ∑ m ∈ range (t i), (y ^ a i) ^ m := by
    intro i
    have h := ht i
    rw [hy.eq_orderOf] at h
    rw [mul_neg_geom_sum, ← pow_mul, mul_comm (a i)]
    congr 1
    rw [← pow_mod_orderOf, h, pow_mod_orderOf]
  have hsplit : ∏ j, (1 - y ^ b j) =
      (∏ i, (1 - y ^ b (σ i))) * ∏ j ∈ (univ.map σ)ᶜ, (1 - y ^ b j) := by
    rw [← Finset.prod_map univ σ (fun j ↦ 1 - y ^ b j), Finset.prod_mul_prod_compl]
  have hval : lambdaRatio y a b =
      (∏ i, ∑ m ∈ range (t i), (y ^ a i) ^ m) * ∏ j ∈ (univ.map σ)ᶜ, (1 - y ^ b j) := by
    rw [lambdaRatio, hsplit, Finset.prod_congr rfl fun i _ ↦ hfac i, Finset.prod_mul_distrib,
      div_eq_iff (Finset.prod_ne_zero_iff.2 fun i _ ↦ hne i)]
    ring
  have hy' : IsIntegral ℤ y := hy.isIntegral (NeZero.pos c)
  rw [hval]
  exact IsIntegral.mul (IsIntegral.prod _ fun i _ ↦ IsIntegral.sum _ fun m _ ↦
    (hy'.pow _).pow _) (IsIntegral.prod _ fun j _ ↦ isIntegral_one.sub (hy'.pow _))

section Galois

variable {c : ℕ} [NeZero c] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ c)

include hζ in
/-- `n(V − W, C)` is the image of the trace of `λ₋₁(W_C − V_C)(γ)` from `ℚ(ζ)` to `ℚ`. -/
theorem degreeSum_eq_trace (a : ι → ℕ) (b : κ → ℕ) :
    degreeSum c ζ a b =
      ((Algebra.trace ℚ ℚ⟮ζ⟯ (lambdaRatio (AdjoinSimple.gen ℚ ζ) a b) : ℚ) : ℂ) := by
  have hL : IsCyclotomicExtension {c} ℚ ℚ⟮ζ⟯ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hgen : IsPrimitiveRoot (AdjoinSimple.gen ℚ ζ) c := by
    rw [← IsPrimitiveRoot.coe_submonoidClass_iff]
    exact hζ
  have hfin : FiniteDimensional ℚ ℚ⟮ζ⟯ := IsCyclotomicExtension.finiteDimensional {c} ℚ ℚ⟮ζ⟯
  have hgal : IsGalois ℚ ℚ⟮ζ⟯ := IsCyclotomicExtension.isGalois {c} ℚ ℚ⟮ζ⟯
  let e := IsCyclotomicExtension.autEquivPow ℚ⟮ζ⟯
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos c))
  have key : ((algebraMap ℚ ℚ⟮ζ⟯ (Algebra.trace ℚ ℚ⟮ζ⟯
      (lambdaRatio (AdjoinSimple.gen ℚ ζ) a b)) : ℚ⟮ζ⟯) : ℂ) = degreeSum c ζ a b := by
    rw [trace_eq_sum_automorphisms, IntermediateField.coe_sum, degreeSum]
    refine Fintype.sum_equiv e.toEquiv _ _ fun σ ↦ ?_
    rw [map_lambdaRatio,
      IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one ℚ⟮ζ⟯ _ σ hgen.pow_eq_one]
    simp [lambdaRatio]
    rfl
  rw [← key]
  simp

include hζ in
/-- **Lemma II(5.10)**, first part: `n(V − W, C)` is a rational number. -/
theorem exists_rat_degreeSum (a : ι → ℕ) (b : κ → ℕ) : ∃ q : ℚ, degreeSum c ζ a b = q :=
  ⟨_, degreeSum_eq_trace hζ a b⟩

include hζ in
/-- **Lemma II(5.10)**, integrality: if the characters `V_i` are nontrivial and each `V_i` has a
power `W_{σ i}` among the `W_j` (`b (σ i) ≡ t a i mod c`) for an injective `σ`, then
`n(V − W, C)` is an integer. -/
theorem exists_int_degreeSum (a : ι → ℕ) (b : κ → ℕ) (ha : ∀ i, ¬ c ∣ a i) (σ : ι ↪ κ)
    (hσ : ∀ i, ∃ t : ℕ, b (σ i) ≡ t * a i [MOD c]) : ∃ z : ℤ, degreeSum c ζ a b = z := by
  have hgen : IsPrimitiveRoot (AdjoinSimple.gen ℚ ζ) c := by
    rw [← IsPrimitiveRoot.coe_submonoidClass_iff]
    exact hζ
  have hint := isIntegral_lambdaRatio hgen a b ha σ hσ
  have hfin : FiniteDimensional ℚ ℚ⟮ζ⟯ := by
    have := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
    exact IsCyclotomicExtension.finiteDimensional {c} ℚ ℚ⟮ζ⟯
  have htr := Algebra.isIntegral_trace (L := ℚ) (F := ℚ⟮ζ⟯) hint
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 htr
  refine ⟨z, ?_⟩
  rw [degreeSum_eq_trace hζ, ← hz]
  simp

end Galois

/-- **Lemma II(5.10)**, last part: for the trivial group (`c = 1`), whose characters are all
trivial, `n(V − W, C) = 1`. -/
theorem degreeSum_of_eq_one (ζ : ℂ) (a : ι → ℕ) (b : κ → ℕ) (ha : ∀ i, ¬ 1 ∣ a i)
    (hb : ∀ j, ¬ 1 ∣ b j) : degreeSum 1 ζ a b = 1 := by
  have : IsEmpty ι := ⟨fun i ↦ ha i (one_dvd _)⟩
  have : IsEmpty κ := ⟨fun j ↦ hb j (one_dvd _)⟩
  simp [degreeSum, lambdaRatio]

end TopComb

end
