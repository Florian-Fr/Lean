module

public import TopComb.CircleSigns.PowerSums
public import Mathlib.RingTheory.GradedAlgebra.Basic

@[expose] public section

/-!
# Multiplicative classes in exponential form

Let `f` be a power series over a commutative `ℚ`-algebra `A` with invertible constant term `f₀`,
and let `log (f / f₀) = ∑ ℓ_k xᵏ`. For a monic polynomial `P = ∏ (T + aᵢ)` of degree `r` over `A`
the product `∏ f(aᵢ x)` is the power series `f₀ʳ exp (∑ ℓ_k s_k xᵏ)` with coefficients in `A`, `s_k`
the power sums of `P`. For the Chern polynomial `P` of a complex vector bundle this is the
multiplicative class with characteristic series `f`; the coefficient of `xⁿ` is its part of
degree `2n`. If the `aᵢ` are nilpotent, one can put `x = 1`.

* `TopComb.CircleSigns.classSeries f P`: the series `∏ f(aᵢ x)`;
* `TopComb.CircleSigns.classValue f P`: the element `∏ f(aᵢ)` for nilpotent `aᵢ`;
* `map_classSeries_eq_prod`, `map_classValue_eq_prod`: these formulas, after a homomorphism to a
  ring over which `P` is a product of linear factors;
* `map_classSeries`, `map_classValue`: naturality;
* `classSeries_mul_poly`, `classSeries_mul_series`: multiplicativity in `P` and in `f`;
* `classSeries_one_add_X`: for `f = 1 + x` one obtains `∑ cᵢ xⁱ`;
* `coeff_classSeries_mem`: the coefficients are homogeneous if the coefficients of `P` are.
-/

noncomputable section

open PowerSeries TauCeti

namespace TopComb.CircleSigns

universe u

variable {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]

omit [Algebra ℚ A] [Algebra ℚ B] in
theorem constCoeff_map (φ : A →+* B) (f : A⟦X⟧) :
    constantCoeff (PowerSeries.map φ f) = φ (constantCoeff f) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

omit [Algebra ℚ A] in
theorem constCoeff_rescale (b : A) (f : A⟦X⟧) :
    constantCoeff (rescale b f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply]

/-- The formal logarithm is compatible with homomorphisms of rings. -/
theorem map_logOf (φ : A →+* B) {f : A⟦X⟧} (hf : constantCoeff f = 1) :
    PowerSeries.map φ (logOf f) = logOf (PowerSeries.map φ f) := by
  have hf' : constantCoeff (PowerSeries.map φ f) = 1 := by
    rw [constCoeff_map, hf, map_one]
  have h1 : constantCoeff (PowerSeries.map φ (logOf f)) = 0 := by
    rw [constCoeff_map, constantCoeff_logOf hf, map_zero]
  rw [← logOf_subst_exp h1]
  congr 1
  have h := map_subst (h := φ) (HasSubst.of_constantCoeff_zero' (constantCoeff_logOf hf)) (exp A)
  rw [subst_exp_logOf hf, map_exp] at h
  exact h.symm

/-- The formal logarithm is compatible with the substitution `x ↦ b x`. -/
theorem logOf_rescale (b : A) {f : A⟦X⟧} (hf : constantCoeff f = 1) :
    logOf (rescale b f) = rescale b (logOf f) := by
  have h1 : constantCoeff (rescale b (logOf f)) = 0 := by
    rw [constCoeff_rescale, constantCoeff_logOf hf]
  rw [← logOf_subst_exp h1]
  congr 1
  rw [rescale_eq_subst, rescale_eq_subst, ← subst_comp_subst_apply
    (HasSubst.of_constantCoeff_zero' (constantCoeff_logOf hf)) (HasSubst.smul_X' b),
    subst_exp_logOf hf]

/-! ### Series with invertible constant term -/

/-- The series `f / f₀` for a power series `f` with invertible constant term `f₀`. -/
def normalized (f : A⟦X⟧) : A⟦X⟧ := C (Ring.inverse (constantCoeff f)) * f

omit [Algebra ℚ A] in
theorem constantCoeff_normalized {f : A⟦X⟧} (hf : IsUnit (constantCoeff f)) :
    constantCoeff (normalized f) = 1 := by
  rw [normalized, map_mul, constantCoeff_C, Ring.inverse_mul_cancel _ hf]

omit [Algebra ℚ A] in
theorem C_mul_normalized {f : A⟦X⟧} (hf : IsUnit (constantCoeff f)) :
    C (constantCoeff f) * normalized f = f := by
  rw [normalized, ← mul_assoc, ← map_mul, Ring.mul_inverse_cancel _ hf, map_one, one_mul]

omit [Algebra ℚ A] [Algebra ℚ B] in
theorem map_normalized (φ : A →+* B) {f : A⟦X⟧} (hf : IsUnit (constantCoeff f)) :
    PowerSeries.map φ (normalized f) = normalized (PowerSeries.map φ f) := by
  obtain ⟨u, hu⟩ := hf
  rw [normalized, normalized, constCoeff_map, ← hu, map_mul, map_C, Ring.inverse_unit,
    show φ (u : A) = (Units.map (φ : A →* B) u : B) from rfl, Ring.inverse_unit]
  rfl

omit [Algebra ℚ A] in
theorem normalized_C_mul {c : A} (hc : IsUnit c) (f : A⟦X⟧) :
    normalized (C c * f) = normalized f := by
  rw [normalized, normalized, map_mul, constantCoeff_C, Ring.mul_inverse_rev' (Commute.all _ _),
    ← mul_assoc, ← map_mul, mul_assoc, Ring.inverse_mul_cancel _ hc, mul_one]

omit [Algebra ℚ A] in
theorem normalized_mul (f g : A⟦X⟧) : normalized (f * g) = normalized f * normalized g := by
  rw [normalized, normalized, normalized, map_mul, Ring.mul_inverse_rev' (Commute.all _ _), map_mul]
  ring

/-- The coefficients `ℓ_k` of `log (f / f₀) = ∑ ℓ_k xᵏ`. -/
def logCoeff (f : A⟦X⟧) (k : ℕ) : A := coeff k (logOf (normalized f))

theorem map_logCoeff (φ : A →+* B) {f : A⟦X⟧} (hf : IsUnit (constantCoeff f)) (k : ℕ) :
    φ (logCoeff f k) = logCoeff (PowerSeries.map φ f) k := by
  rw [logCoeff, logCoeff, ← map_normalized φ hf, ← map_logOf φ (constantCoeff_normalized hf),
    coeff_map]

theorem logCoeff_zero {f : A⟦X⟧} (hf : IsUnit (constantCoeff f)) : logCoeff f 0 = 0 := by
  rw [logCoeff, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_logOf (constantCoeff_normalized hf)]

/-! ### The class as a power series -/

/-- **The multiplicative class with characteristic series `f`** of a monic polynomial
`P = ∏ (T + aᵢ)` of degree `r`: the power series `∏ f(aᵢ x) = f₀ʳ exp (∑ ℓ_k s_k xᵏ)`. -/
def classSeries (f : A⟦X⟧) (P : Polynomial A) : A⟦X⟧ :=
  C (constantCoeff f ^ P.natDegree) *
    (exp A).subst (PowerSeries.mk fun k ↦ logCoeff f k * powerSum P k : A⟦X⟧)

theorem logOf_multiset_prod (s : Multiset (A⟦X⟧)) (hs : ∀ f ∈ s, constantCoeff f = 1) :
    constantCoeff s.prod = 1 ∧ logOf s.prod = (s.map logOf).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons f s ih =>
    obtain ⟨h1, h2⟩ := ih fun g hg ↦ hs g (Multiset.mem_cons_of_mem hg)
    have h3 := hs f (Multiset.mem_cons_self f s)
    simp only [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    exact ⟨by rw [map_mul, h3, h1, one_mul], by rw [logOf_mul h3 h1, h2]⟩

/-- **The class is the product `∏ f(aᵢ x)`** over a ring over which `P = ∏ (T + aᵢ)`. -/
theorem map_classSeries_eq_prod (φ : A →+* B) {f : A⟦X⟧} (hf : IsUnit (constantCoeff f))
    {P : Polynomial A} (hP : P.Monic) {s : Multiset B}
    (hs : P.map φ = (s.map fun a ↦ Polynomial.X + Polynomial.C a).prod) :
    PowerSeries.map φ (classSeries f P) =
      (s.map fun b ↦ rescale b (PowerSeries.map φ f)).prod := by
  nontriviality B
  have : Nontrivial A := φ.domain_nontrivial
  set g := normalized (PowerSeries.map φ f) with hg
  have hf' : IsUnit (constantCoeff (PowerSeries.map φ f)) := by
    rw [constCoeff_map]; exact hf.map φ
  have hg0 : constantCoeff g = 1 := constantCoeff_normalized hf'
  have hr (b : B) : constantCoeff (rescale b g) = 1 := by rw [constCoeff_rescale, hg0]
  obtain ⟨h1, h2⟩ := logOf_multiset_prod (s.map fun b ↦ rescale b g) (by
    intro x hx
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 hx
    exact hr b)
  have h3 : PowerSeries.map φ (PowerSeries.mk fun k ↦ logCoeff f k * powerSum P k) =
      logOf (s.map fun b ↦ rescale b g).prod := by
    rw [h2, Multiset.map_map]
    ext k
    rw [coeff_map, coeff_mk, map_mul, map_logCoeff φ hf, ← powerSum_map φ hP, hs, powerSum_prod,
      ← Multiset.sum_map_mul_left, ← Multiset.sum_hom _ (coeff k), Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun b _ ↦ ?_)
    simp only [Function.comp_apply]
    rw [logOf_rescale b hg0, coeff_rescale, mul_comm]
    rfl
  have h4 : constantCoeff (PowerSeries.mk fun k ↦ logCoeff f k * powerSum P k) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, logCoeff_zero hf, zero_mul]
  have h5 : PowerSeries.map φ ((exp A).subst
      (PowerSeries.mk fun k ↦ logCoeff f k * powerSum P k : A⟦X⟧)) =
      (exp B).subst (logOf (s.map fun b ↦ rescale b g).prod) := by
    have h := map_subst (h := φ) (HasSubst.of_constantCoeff_zero' h4) (exp A)
    rw [map_exp] at h
    exact h.trans (congrArg (fun x : B⟦X⟧ ↦ (exp B).subst x) h3)
  have hc : s.card = P.natDegree := by
    rw [← hP.natDegree_map φ, hs, natDegree_prod]
  rw [classSeries, map_mul]
  rw [h5, subst_exp_logOf h1, map_C, map_pow, ← constCoeff_map, ← hc, map_pow,
    ← Multiset.prod_replicate,
    ← Multiset.map_const', ← Multiset.prod_map_mul]
  refine congrArg _ (Multiset.map_congr rfl fun b _ ↦ ?_)
  conv_rhs => rw [← C_mul_normalized hf', map_mul]
  congr 1
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h <;> simp [h]

/-- **Naturality** of the class. -/
theorem map_classSeries {A B : Type u} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (φ : A →+* B) {f : A⟦X⟧} (hf : IsUnit (constantCoeff f))
    {P : Polynomial A} (hP : P.Monic) :
    PowerSeries.map φ (classSeries f P) = classSeries (PowerSeries.map φ f) (P.map φ) := by
  obtain ⟨B', _, _, hB, s, hs⟩ := exists_eq_prod_X_add_C (hP.map φ)
  let _ : Algebra ℚ B' := ((algebraMap B B').comp (algebraMap ℚ B)).toAlgebra
  refine PowerSeries.map_injective _ hB ?_
  rw [map_classSeries_eq_prod (algebraMap B B') (by rw [constCoeff_map]; exact hf.map φ)
    (hP.map φ) hs]
  have h := map_classSeries_eq_prod ((algebraMap B B').comp φ) hf hP
    (by rw [← Polynomial.map_map]; exact hs)
  rw [PowerSeries.map_comp] at h
  exact h

/-- The class is multiplicative in the polynomial (the Whitney formula). -/
theorem classSeries_mul_poly {f : A⟦X⟧} (hf : IsUnit (constantCoeff f)) {P Q : Polynomial A}
    (hP : P.Monic) (hQ : Q.Monic) :
    classSeries f (P * Q) = classSeries f P * classSeries f Q := by
  nontriviality A
  have h0 (R : Polynomial A) :
      constantCoeff (PowerSeries.mk fun k ↦ logCoeff f k * powerSum R k) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, logCoeff_zero hf, zero_mul]
  have h1 : (PowerSeries.mk fun k ↦ logCoeff f k * powerSum (P * Q) k) =
      (PowerSeries.mk fun k ↦ logCoeff f k * powerSum P k) +
        PowerSeries.mk fun k ↦ logCoeff f k * powerSum Q k := by
    ext k
    rw [map_add, coeff_mk, coeff_mk, coeff_mk, powerSum_mul hP hQ, mul_add]
  have h2 : (exp A).subst (PowerSeries.mk fun k ↦ logCoeff f k * powerSum (P * Q) k : A⟦X⟧) =
      (exp A).subst (PowerSeries.mk fun k ↦ logCoeff f k * powerSum P k : A⟦X⟧) *
        (exp A).subst (PowerSeries.mk fun k ↦ logCoeff f k * powerSum Q k : A⟦X⟧) := by
    have hP1 := constantCoeff_subst_exp (h0 P)
    have hQ1 := constantCoeff_subst_exp (h0 Q)
    rw [← logOf_inj (constantCoeff_subst_exp (h0 _)) (by rw [map_mul, hP1, hQ1, one_mul]),
      logOf_mul hP1 hQ1, logOf_subst_exp (h0 _), logOf_subst_exp (h0 _), logOf_subst_exp (h0 _),
      h1]
  rw [classSeries, classSeries, classSeries, h2, hP.natDegree_mul hQ, pow_add, map_mul]
  ring

/-- The class is multiplicative in the characteristic series. -/
theorem classSeries_mul_series {f g : A⟦X⟧} (hf : IsUnit (constantCoeff f))
    (hg : IsUnit (constantCoeff g)) (P : Polynomial A) :
    classSeries (f * g) P = classSeries f P * classSeries g P := by
  have hfg : IsUnit (constantCoeff (f * g)) := by rw [map_mul]; exact hf.mul hg
  have h0 {h : A⟦X⟧} (hh : IsUnit (constantCoeff h)) :
      constantCoeff (PowerSeries.mk fun k ↦ logCoeff h k * powerSum P k) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, logCoeff_zero hh, zero_mul]
  have h1 : (PowerSeries.mk fun k ↦ logCoeff (f * g) k * powerSum P k) =
      (PowerSeries.mk fun k ↦ logCoeff f k * powerSum P k) +
        PowerSeries.mk fun k ↦ logCoeff g k * powerSum P k := by
    ext k
    rw [map_add, coeff_mk, coeff_mk, coeff_mk, logCoeff, normalized_mul,
      logOf_mul (constantCoeff_normalized hf) (constantCoeff_normalized hg), map_add, add_mul]
    rfl
  have hP1 := constantCoeff_subst_exp (h0 hf)
  have hQ1 := constantCoeff_subst_exp (h0 hg)
  have h2 : (exp A).subst (PowerSeries.mk fun k ↦ logCoeff (f * g) k * powerSum P k : A⟦X⟧) =
      (exp A).subst (PowerSeries.mk fun k ↦ logCoeff f k * powerSum P k : A⟦X⟧) *
        (exp A).subst (PowerSeries.mk fun k ↦ logCoeff g k * powerSum P k : A⟦X⟧) := by
    rw [← logOf_inj (constantCoeff_subst_exp (h0 hfg)) (by rw [map_mul, hP1, hQ1, one_mul]),
      logOf_mul hP1 hQ1, logOf_subst_exp (h0 hfg), logOf_subst_exp (h0 hf),
      logOf_subst_exp (h0 hg), h1]
  rw [classSeries, classSeries, classSeries, h2, map_mul, mul_pow, map_mul]
  ring

omit [Algebra ℚ A] in
theorem reflect_prod (s : Multiset A) :
    (s.map fun b ↦ Polynomial.X + Polynomial.C b).prod.reflect s.card =
      (s.map fun b ↦ (Polynomial.C b * Polynomial.X + 1 : Polynomial A)).prod := by
  nontriviality A
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm s.card 1,
      Polynomial.reflect_mul _ _ (Polynomial.natDegree_X_add_C b).le (natDegree_prod s).le, ih,
      Multiset.map_cons, Multiset.prod_cons]
    congr 1
    simp [Polynomial.reflect_add, Polynomial.reflect_C, add_comm]

/-- **The generating identity** `∑ cᵢ xⁱ = exp (∑_{k ≥ 1} (-1)ᵏ⁻¹ s_k xᵏ / k)`: the class with
characteristic series `1 + x` is the total class `∑ cᵢ xⁱ`, `cᵢ` the coefficient of `Tʳ⁻ⁱ`. -/
theorem classSeries_one_add_X {A : Type u} [CommRing A] [Algebra ℚ A] {P : Polynomial A}
    (hP : P.Monic) (i : ℕ) :
    coeff i (classSeries (1 + X : A⟦X⟧) P) =
      if i ≤ P.natDegree then P.coeff (P.natDegree - i) else 0 := by
  nontriviality A
  have h1 : IsUnit (constantCoeff (1 + X : A⟦X⟧)) := by simp
  obtain ⟨B, _, _, _, hB, s, hc, hs, -⟩ := exists_powerSum hP
  let _ : Algebra ℚ B := ((algebraMap A B).comp (algebraMap ℚ A)).toAlgebra
  refine hB ?_
  rw [← coeff_map, map_classSeries_eq_prod _ h1 hP hs]
  have h2 : (s.map fun b ↦ rescale b (PowerSeries.map (algebraMap A B) (1 + X))).prod =
      ((s.map fun b ↦ Polynomial.X + Polynomial.C b).prod.reflect s.card : B⟦X⟧) := by
    rw [reflect_prod, ← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod,
      Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun b _ ↦ ?_)
    simp [rescale_X, add_comm]
  rw [h2, Polynomial.coeff_coe, Polynomial.coeff_reflect, ← hs, Polynomial.coeff_map, hc]
  congr 1
  split_ifs with hi
  · rw [Polynomial.revAt_le hi]
  · rw [Polynomial.revAt_eq_self_of_lt (not_le.1 hi)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hi)

/-! ### Homogeneous coefficients -/

section Graded

variable {k : Type*} [CommRing k] [Algebra k A] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

/-- The subring of the power series whose `n`-th coefficient is homogeneous of degree `n`. -/
def homogeneousSeries : Subring A⟦X⟧ where
  carrier := {f | ∀ n, coeff n f ∈ 𝒜 n}
  mul_mem' {f g} hf hg n := by
    rw [coeff_mul]
    refine Submodule.sum_mem _ fun p hp ↦ ?_
    rw [← Finset.mem_antidiagonal.1 hp]
    exact SetLike.mul_mem_graded (hf _) (hg _)
  one_mem' n := by
    rw [coeff_one]
    split_ifs with h
    · subst h; exact SetLike.one_mem_graded 𝒜
    · exact Submodule.zero_mem _
  add_mem' {f g} hf hg n := by rw [map_add]; exact Submodule.add_mem _ (hf n) (hg n)
  zero_mem' n := by rw [map_zero]; exact Submodule.zero_mem _
  neg_mem' {f} hf n := by rw [map_neg]; exact Submodule.neg_mem _ (hf n)

omit [Algebra ℚ A] in
theorem mem_homogeneousSeries {f : A⟦X⟧} : f ∈ homogeneousSeries 𝒜 ↔ ∀ n, coeff n f ∈ 𝒜 n :=
  Iff.rfl

omit [Algebra ℚ A] in
/-- Substitution into a power series with coefficients in the base ring preserves homogeneity. -/
theorem subst_mem_homogeneousSeries {g : A⟦X⟧} (hg : g ∈ homogeneousSeries 𝒜)
    (h0 : constantCoeff g = 0) {f : A⟦X⟧} (hf : ∀ n, coeff n f ∈ 𝒜 0) :
    f.subst g ∈ homogeneousSeries 𝒜 := by
  intro n
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' h0)]
  refine finsum_induction (· ∈ 𝒜 n) (Submodule.zero_mem _)
    (fun _ _ ↦ Submodule.add_mem _) fun d ↦ ?_
  have h := SetLike.mul_mem_graded (hf d) ((homogeneousSeries 𝒜).pow_mem hg d n)
  rwa [zero_add] at h

end Graded

section GradedClasses

variable {k : Type*} [Field k] [CharZero k] {A : Type u} [CommRing A] [Algebra ℚ A] [Algebra k A]
  [IsScalarTower ℚ k A] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

omit [CharZero k] in
theorem algebraMap_rat_mem [CharZero k] [IsScalarTower ℚ k A] (c : ℚ) :
    algebraMap ℚ A c ∈ 𝒜 0 := by
  rw [IsScalarTower.algebraMap_apply ℚ k A]
  exact SetLike.algebraMap_mem_graded 𝒜 _

/-- The coefficient of `Tʳ⁻ⁱ` in `P` is homogeneous of degree `i`. -/
def HasHomogeneousCoeff (P : Polynomial A) : Prop :=
  ∀ i ≤ P.natDegree, P.coeff (P.natDegree - i) ∈ 𝒜 i

/-- **The power sum `s_n` is homogeneous of degree `n`** if the coefficient of `Tʳ⁻ⁱ` is homogeneous
of degree `i`. -/
theorem powerSum_mem {P : Polynomial A} (hP : P.Monic) (h : HasHomogeneousCoeff 𝒜 P) (n : ℕ) :
    powerSum P n ∈ 𝒜 n := by
  nontriviality A
  have h1 : IsUnit (constantCoeff (1 + X : A⟦X⟧)) := by simp
  set F := classSeries (1 + X : A⟦X⟧) P with hF
  set g : A⟦X⟧ := PowerSeries.mk fun k ↦ logCoeff (1 + X : A⟦X⟧) k * powerSum P k with hg
  have hg0 : constantCoeff g = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, logCoeff_zero h1, zero_mul]
  have hFg : F = (exp A).subst g := by simp [hF, classSeries, hg]
  have hF0 : constantCoeff F = 1 := by rw [hFg, constantCoeff_subst_exp hg0]
  have hFH : F ∈ homogeneousSeries 𝒜 := fun i ↦ by
    rw [classSeries_one_add_X hP]
    split_ifs with hi
    · exact h i hi
    · exact Submodule.zero_mem _
  have hL : logOf F ∈ homogeneousSeries 𝒜 := by
    rw [logOf_eq]
    refine subst_mem_homogeneousSeries 𝒜 (Subring.sub_mem _ hFH (Subring.one_mem _))
      (by simp [hF0]) fun n ↦ ?_
    rw [coeff_log]
    split_ifs
    · exact Submodule.zero_mem _
    · exact algebraMap_rat_mem 𝒜 _
  rcases eq_or_ne n 0 with rfl | hn
  · rw [powerSum_zero hP, ← map_natCast (algebraMap ℚ A)]
    exact algebraMap_rat_mem 𝒜 _
  have h2 := hL n
  have h3 : logCoeff (1 + X : A⟦X⟧) n = algebraMap ℚ A ((n : ℚ)⁻¹ * -(-1) ^ n) := by
    have h4 : (1 + X : A⟦X⟧) = 1 - C (-1) * X := by simp
    have h5 : normalized (1 + X : A⟦X⟧) = 1 + X := by simp [normalized]
    rw [logCoeff, h5, h4, logOf_one_sub_C_mul_X, coeff_mk, Algebra.smul_def, map_mul]
    simp
  rw [hFg, logOf_subst_exp hg0, hg, coeff_mk, h3] at h2
  have h6 : powerSum P n = algebraMap ℚ A (-(-1) ^ n * n) *
      (algebraMap ℚ A ((n : ℚ)⁻¹ * -(-1) ^ n) * powerSum P n) := by
    rw [← mul_assoc, ← map_mul]
    have h7 : (-(-1) ^ n * n : ℚ) * ((n : ℚ)⁻¹ * -(-1) ^ n) = 1 := by
      have : ((-1 : ℚ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
      field_simp
      linarith
    rw [h7, map_one, one_mul]
  rw [h6]
  have h8 := SetLike.mul_mem_graded (algebraMap_rat_mem 𝒜 (-(-1) ^ n * n)) h2
  rwa [zero_add] at h8

/-- **Homogeneity of the class.** If the characteristic series has coefficients in the ground field
and the coefficient of `Tʳ⁻ⁱ` in `P` is homogeneous of degree `i`, then the coefficient of `xⁿ`
in the class is homogeneous of degree `n`. -/
theorem coeff_classSeries_mem {f : k⟦X⟧} (hf : constantCoeff f ≠ 0) {P : Polynomial A}
    (hP : P.Monic) (h : HasHomogeneousCoeff 𝒜 P) (n : ℕ) :
    coeff n (classSeries (PowerSeries.map (algebraMap k A) f) P) ∈ 𝒜 n := by
  have hf' : IsUnit (constantCoeff (PowerSeries.map (algebraMap k A) f)) := by
    rw [constCoeff_map]; exact (IsUnit.mk0 _ hf).map _
  have h1 : (PowerSeries.mk fun i ↦ logCoeff (PowerSeries.map (algebraMap k A) f) i *
      powerSum P i) ∈ homogeneousSeries 𝒜 := fun i ↦ by
    rw [coeff_mk, ← map_logCoeff (algebraMap k A) (IsUnit.mk0 _ hf)]
    have h2 := SetLike.mul_mem_graded (SetLike.algebraMap_mem_graded 𝒜 (logCoeff f i))
      (powerSum_mem 𝒜 hP h i)
    rwa [zero_add] at h2
  have h3 := subst_mem_homogeneousSeries 𝒜 h1
    (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, logCoeff_zero hf', zero_mul])
    (f := exp A) fun i ↦ by rw [coeff_exp]; exact algebraMap_rat_mem 𝒜 _
  rw [classSeries, coeff_C_mul, constCoeff_map, ← map_pow, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (h3 n)

end GradedClasses

/-! ### The value for nilpotent arguments -/

/-- The coefficients of `P` below the leading one are nilpotent. -/
def LowerNilpotent (P : Polynomial A) : Prop := ∀ i < P.natDegree, IsNilpotent (P.coeff i)

omit [Algebra ℚ A] [Algebra ℚ B] in
theorem LowerNilpotent.map {P : Polynomial A} (h : LowerNilpotent P) (φ : A →+* B) :
    LowerNilpotent (P.map φ) := fun i hi ↦ by
  rw [Polynomial.coeff_map]
  exact (h i (hi.trans_le Polynomial.natDegree_map_le)).map φ

omit [Algebra ℚ A] in
/-- Almost all power sums of a polynomial with nilpotent lower coefficients vanish. -/
theorem exists_powerSum_eq_zero {P : Polynomial A} (hP : P.Monic) (h : LowerNilpotent P) :
    ∃ D : ℕ, ∀ k ≥ D, powerSum P k = 0 := by
  nontriviality A
  obtain ⟨B, _, _, _, hB, s, hc, hs, hsk⟩ := exists_powerSum hP
  have h1 (a : B) (ha : a ∈ s) : IsNilpotent a := isNilpotent_of_mem (fun i hi ↦ by
    rw [← hs]; exact h.map _ i (by rwa [hP.natDegree_map, ← hc])) ha
  obtain ⟨D, hD⟩ := exists_pow_eq_zero s h1
  refine ⟨D, fun k hk ↦ hB ?_⟩
  rw [hsk, map_zero]
  refine Multiset.sum_eq_zero fun x hx ↦ ?_
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
  exact pow_eq_zero_of_le hk (hD a ha)

/-- **The value of the multiplicative class with characteristic series `f`** for a monic polynomial
`P = ∏ (T + aᵢ)` with nilpotent `aᵢ`: the element `∏ f(aᵢ) = f₀ʳ exp (∑ ℓ_k s_k)`. -/
def classValue (f : A⟦X⟧) (P : Polynomial A) : A :=
  constantCoeff f ^ P.natDegree * IsNilpotent.exp (∑ᶠ k, logCoeff f k * powerSum P k)

/-- **The value is the product `∏ f(aᵢ)`** over a ring over which `P = ∏ (T + aᵢ)`. -/
theorem map_classValue_eq_prod (φ : A →+* B) {f : A⟦X⟧} (hf : IsUnit (constantCoeff f))
    {P : Polynomial A} (hP : P.Monic) (hn : LowerNilpotent P) {s : Multiset B}
    (hs : P.map φ = (s.map fun a ↦ Polynomial.X + Polynomial.C a).prod) :
    φ (classValue f P) = (s.map (nilEval · (PowerSeries.map φ f))).prod := by
  nontriviality B
  have : Nontrivial A := φ.domain_nontrivial
  set g := normalized (PowerSeries.map φ f) with hg
  have hf' : IsUnit (constantCoeff (PowerSeries.map φ f)) := by
    rw [constCoeff_map]; exact hf.map φ
  have hc : s.card = P.natDegree := by
    rw [← hP.natDegree_map φ, hs, natDegree_prod]
  have h1 (a : B) (ha : a ∈ s) : IsNilpotent a := isNilpotent_of_mem (fun i hi ↦ by
    rw [← hs]; exact hn.map _ i (by rwa [hP.natDegree_map, ← hc])) ha
  obtain ⟨D, hD⟩ := exists_powerSum_eq_zero hP hn
  have hsk (k : ℕ) : φ (powerSum P k) = (s.map (· ^ k)).sum := by
    rw [← powerSum_map φ hP, hs, powerSum_prod]
  have h2 := prod_nilEval h1 (constantCoeff_normalized hf') (D := D) fun k hk ↦ by
    rw [← hsk, hD k hk, map_zero]
  have h3 : ∑ᶠ k, logCoeff f k * powerSum P k =
      ∑ k ∈ Finset.range D, logCoeff f k * powerSum P k :=
    finsum_eq_sum_of_support_subset _ fun k hk ↦ by
      by_contra hkD
      exact hk (by dsimp only; rw [hD k (by simpa using hkD), mul_zero])
  have h4 : IsNilpotent (∑ᶠ k, logCoeff f k * powerSum P k) := by
    rw [h3]
    refine isNilpotent_sum fun k _ ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk
    · rw [logCoeff_zero hf, zero_mul]; exact .zero
    · exact (Commute.all _ _).isNilpotent_mul_left (isNilpotent_powerSum hP hn hk)
  have h5 : φ (∑ᶠ k, logCoeff f k * powerSum P k) =
      ∑ k ∈ Finset.range D, coeff k (logOf g) * (s.map (· ^ k)).sum := by
    rw [h3, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_logCoeff φ hf, hsk]
    rfl
  rw [classValue, map_mul, map_pow, IsNilpotent.map_exp h4, h5, ← h2, ← constCoeff_map, ← hc,
    ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
  refine congrArg _ (Multiset.map_congr rfl fun b hb ↦ ?_)
  conv_rhs => rw [← C_mul_normalized hf', nilEval_mul (h1 b hb)]
  congr 1
  obtain ⟨E, hE⟩ := h1 b hb
  rw [nilEval_eq_sum _ (pow_eq_zero_of_le (Nat.le_succ E) hE), Finset.sum_range_succ',
    Finset.sum_eq_zero fun i _ ↦ by rw [coeff_C, ite_eq_right (Nat.succ_ne_zero i), zero_mul]]
  simp

/-- **Naturality** of the value. -/
theorem map_classValue {A B : Type u} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (φ : A →+* B) {f : A⟦X⟧} (hf : IsUnit (constantCoeff f))
    {P : Polynomial A} (hP : P.Monic) (hn : LowerNilpotent P) :
    φ (classValue f P) = classValue (PowerSeries.map φ f) (P.map φ) := by
  nontriviality B
  obtain ⟨B', _, _, hB, s, hs⟩ := exists_eq_prod_X_add_C (hP.map φ)
  let _ : Algebra ℚ B' := ((algebraMap B B').comp (algebraMap ℚ B)).toAlgebra
  refine hB ?_
  rw [map_classValue_eq_prod (algebraMap B B') (by rw [constCoeff_map]; exact hf.map φ)
    (hP.map φ) (hn.map φ) hs]
  have h := map_classValue_eq_prod ((algebraMap B B').comp φ) hf hP hn
    (by rw [← Polynomial.map_map]; exact hs)
  rw [PowerSeries.map_comp] at h
  exact h

/-- A constant factor of the series. -/
theorem classValue_C_mul {c : A} (hc : IsUnit c) (f : A⟦X⟧) (P : Polynomial A) :
    classValue (C c * f) P = c ^ P.natDegree * classValue f P := by
  have h (k : ℕ) : logCoeff (C c * f) k = logCoeff f k := by
    rw [logCoeff, normalized_C_mul hc, logCoeff]
  rw [classValue, classValue, map_mul, constantCoeff_C, mul_pow, mul_assoc]
  simp only [h]

end TopComb.CircleSigns
