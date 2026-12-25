module

public import TopComb.CircleSigns.Expansion

/-!
# Multiplicative classes of conjugate and of real bundles

Let `P = ∏ (T + a_i)` be a monic polynomial of degree `r` over a `k`-algebra, for example the Chern
polynomial of a complex vector bundle `E`. The conjugate bundle has the polynomial
`P⁻ = ∏ (T - a_i)`. For a power series `f` with coefficients in the field `k` let
`f(P) = ∏ f(a_i x)` be the multiplicative class with the characteristic series `f`.
Then `f(P⁻) = f⁻(P)` for `f⁻(x) = f(-x)`.

If `f` is even, then `f(P P⁻) = f(P)²`, and the square root of the class is defined for the
polynomials of all bundles by means of the series `√f`. For the complexification of a real bundle
this is the class with the formal roots `± a_i` for which one takes one factor of each pair.

* `TopComb.StageTangent.fieldClass`: the class `f(P)`;
* `TopComb.StageTangent.conjPoly`, `TopComb.StageTangent.fieldClass_conjPoly`: conjugation;
* `TopComb.StageTangent.halfClass`, `TopComb.StageTangent.halfClass_mul_conjPoly`: the square root
  of the class, and its value `f(P)` on `P P⁻`;
* `TopComb.StageTangent.fieldClass_localSeries_conjPoly`: for the characteristic series
  `1 / (ν e^{x/2} - ν⁻¹ e^{-x/2})` conjugation replaces `ν` by `ν⁻¹` and gives the sign `(-1)ʳ`.
-/

@[expose] public section

noncomputable section

open Set Function PowerSeries TauCeti

namespace TopComb.StageTangent

open CircleSigns

universe u

variable {k : Type u} [Field k] [CharZero k]

/-! ### The square root of a power series -/

/-- The power series `√(f / f₀)` with the constant term `1`. -/
def sqrtSeries (f : k⟦X⟧) : k⟦X⟧ :=
  letI := ratAlgebra k k
  (exp k).subst (C (2⁻¹ : k) * logOf (normalized f) : k⟦X⟧)

theorem constantCoeff_half_log {f : k⟦X⟧} (hf : constantCoeff f ≠ 0) :
    letI := ratAlgebra k k
    constantCoeff (C (2⁻¹ : k) * logOf (normalized f) : k⟦X⟧) = 0 := by
  let _ := ratAlgebra k k
  rw [map_mul, constantCoeff_logOf (constantCoeff_normalized (IsUnit.mk0 _ hf)), mul_zero]

theorem constantCoeff_sqrtSeries {f : k⟦X⟧} (hf : constantCoeff f ≠ 0) :
    constantCoeff (sqrtSeries f) = 1 := by
  let _ := ratAlgebra k k
  exact constantCoeff_subst_exp (constantCoeff_half_log hf)

theorem constantCoeff_sqrtSeries_ne_zero {f : k⟦X⟧} (hf : constantCoeff f ≠ 0) :
    constantCoeff (sqrtSeries f) ≠ 0 := by
  rw [constantCoeff_sqrtSeries hf]
  exact one_ne_zero

theorem sqrtSeries_mul_self {f : k⟦X⟧} (hf : constantCoeff f ≠ 0) :
    C (constantCoeff f) * (sqrtSeries f * sqrtSeries f) = f := by
  let _ := ratAlgebra k k
  have h₁ := constantCoeff_sqrtSeries hf
  have h₂ : sqrtSeries f * sqrtSeries f = normalized f := by
    rw [← logOf_inj (by rw [map_mul, h₁, one_mul]) (constantCoeff_normalized (IsUnit.mk0 _ hf)),
      logOf_mul h₁ h₁, sqrtSeries, logOf_subst_exp (constantCoeff_half_log hf), ← add_mul,
      ← map_add, ← two_mul, mul_inv_cancel₀ two_ne_zero, map_one, one_mul]
  rw [h₂, C_mul_normalized (IsUnit.mk0 _ hf)]

theorem rescale_sqrtSeries {f : k⟦X⟧} (hf : constantCoeff f ≠ 0) (h : rescale (-1) f = f) :
    rescale (-1) (sqrtSeries f) = sqrtSeries f := by
  let _ := ratAlgebra k k
  have h₁ := constantCoeff_sqrtSeries hf
  have h₂ : constantCoeff (normalized f) = 1 := constantCoeff_normalized (IsUnit.mk0 _ hf)
  rw [← logOf_inj (by rw [constCoeff_rescale, h₁]) h₁, logOf_rescale _ h₁, sqrtSeries,
    logOf_subst_exp (constantCoeff_half_log hf), map_mul, ← logOf_rescale _ h₂]
  have h₃ (c : k) : rescale (-1) (C c : k⟦X⟧) = C c := by
    ext n
    rw [coeff_rescale, coeff_C]
    split_ifs with h
    · rw [h, pow_zero, one_mul]
    · rw [mul_zero]
  rw [h₃, normalized, map_mul, h₃, h]

/-! ### Classes over an algebra -/

variable {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- **The multiplicative class** `∏ f(a_i x)` of the polynomial `∏ (T + a_i)`, for a power series
`f` over the field `k`. -/
def fieldClass (f : k⟦X⟧) (P : Polynomial A) : A⟦X⟧ :=
  letI := ratAlgebra k A
  classSeries (PowerSeries.map (algebraMap k A) f) P

omit [CharZero k] in
theorem isUnit_constantCoeff_algebraMap {f : k⟦X⟧} (hf : constantCoeff f ≠ 0) :
    IsUnit (constantCoeff (PowerSeries.map (algebraMap k A) f)) := by
  rw [constCoeff_map]
  exact (IsUnit.mk0 _ hf).map _

theorem fieldClass_mul {f : k⟦X⟧} (hf : constantCoeff f ≠ 0) {P Q : Polynomial A} (hP : P.Monic)
    (hQ : Q.Monic) : fieldClass f (P * Q) = fieldClass f P * fieldClass f Q :=
  let _ := ratAlgebra k A
  classSeries_mul_poly (isUnit_constantCoeff_algebraMap hf) hP hQ

theorem fieldClass_mul_series {f g : k⟦X⟧} (hf : constantCoeff f ≠ 0) (hg : constantCoeff g ≠ 0)
    (P : Polynomial A) : fieldClass (f * g) P = fieldClass f P * fieldClass g P := by
  let _ := ratAlgebra k A
  rw [fieldClass, map_mul]
  exact classSeries_mul_series (isUnit_constantCoeff_algebraMap hf)
    (isUnit_constantCoeff_algebraMap hg) _

theorem map_fieldClass (φ : A →ₐ[k] B) {f : k⟦X⟧} (hf : constantCoeff f ≠ 0) {P : Polynomial A}
    (hP : P.Monic) :
    PowerSeries.map (φ : A →+* B) (fieldClass f P) = fieldClass f (P.map (φ : A →+* B)) := by
  let _ := ratAlgebra k A
  let _ := ratAlgebra k B
  have h : PowerSeries.map (φ : A →+* B) (PowerSeries.map (algebraMap k A) f) =
      PowerSeries.map (algebraMap k B) f := by
    ext n
    exact φ.commutes _
  rw [fieldClass, map_classSeries _ (isUnit_constantCoeff_algebraMap hf) hP, h]
  rfl

theorem coeff_fieldClass_mem (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] {f : k⟦X⟧}
    (hf : constantCoeff f ≠ 0) {P : Polynomial A} (hP : P.Monic) (h : HasHomogeneousCoeff 𝒜 P)
    (n : ℕ) : coeff n (fieldClass f P) ∈ 𝒜 n := by
  let _ := ratAlgebra k A
  have : IsScalarTower ℚ k A := .of_algebraMap_eq fun _ ↦ rfl
  exact coeff_classSeries_mem 𝒜 hf hP h n

/-- The class of the polynomial `1`, that is, of a bundle of rank zero. -/
theorem fieldClass_one {f : k⟦X⟧} (hf : constantCoeff f ≠ 0) :
    fieldClass f (1 : Polynomial A) = 1 := by
  let _ := ratAlgebra k A
  have h := map_classSeries_eq_prod (RingHom.id A) (isUnit_constantCoeff_algebraMap (A := A) hf)
    Polynomial.monic_one (s := 0) (by simp)
  rwa [Multiset.map_zero, Multiset.prod_zero, PowerSeries.map_id] at h

/-- Constant factors of the characteristic series. -/
theorem fieldClass_C_mul {c : k} (hc : c ≠ 0) (f : k⟦X⟧) (P : Polynomial A) :
    fieldClass (C c * f) P = C (algebraMap k A c ^ P.natDegree) * fieldClass f P := by
  let _ := ratAlgebra k A
  have h (g : A⟦X⟧) (j : ℕ) : logCoeff (C (algebraMap k A c) * g) j = logCoeff g j := by
    rw [logCoeff, normalized_C_mul ((IsUnit.mk0 _ hc).map _), logCoeff]
  rw [fieldClass, fieldClass, map_mul, map_C, classSeries, classSeries, map_mul, constantCoeff_C,
    mul_pow, map_mul, mul_assoc]
  simp only [h]

/-! ### Conjugation -/

/-- The polynomial `∏ (T - a_i)`, for `P = ∏ (T + a_i)`. -/
def conjPoly (P : Polynomial A) : Polynomial A := (-1) ^ P.natDegree * P.comp (-Polynomial.X)

omit [CommRing B] [Algebra k B] [Algebra k A] in
theorem map_conjPoly_eq_prod [CommRing B] (φ : A →+* B) {P : Polynomial A} (hP : P.Monic)
    {s : Multiset B} (hs : P.map φ = (s.map fun a ↦ Polynomial.X + Polynomial.C a).prod) :
    (conjPoly P).map φ = ((s.map Neg.neg).map fun a ↦ Polynomial.X + Polynomial.C a).prod := by
  nontriviality B
  have hc : s.card = P.natDegree := by
    rw [← natDegree_prod s, ← hs, hP.natDegree_map]
  rw [conjPoly, Polynomial.map_mul, Polynomial.map_comp, hs, ← hc, Polynomial.map_pow,
    Polynomial.multiset_prod_comp, Multiset.map_map, Multiset.map_map]
  have h₁ : (-1 : Polynomial A).map φ = -1 := by simp
  rw [h₁, ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
  refine congrArg _ (Multiset.map_congr rfl fun b _ ↦ ?_)
  simp [add_comm]

omit [Algebra k A] in
theorem monic_conjPoly {P : Polynomial A} (hP : P.Monic) : (conjPoly P).Monic := by
  obtain ⟨B, _, _, hB, s, hs⟩ := exists_eq_prod_X_add_C hP
  refine Polynomial.monic_of_injective hB ?_
  rw [map_conjPoly_eq_prod _ hP hs]
  exact monic_prod _

/-- **The class of the conjugate bundle** is the class with the characteristic series `f(-x)`. -/
theorem fieldClass_conjPoly {f : k⟦X⟧} (hf : constantCoeff f ≠ 0) {P : Polynomial A}
    (hP : P.Monic) : fieldClass f (conjPoly P) = fieldClass (rescale (-1) f) P := by
  let _ := ratAlgebra k A
  obtain ⟨B, _, _, hB, s, hs⟩ := exists_eq_prod_X_add_C hP
  let _ := ((algebraMap A B).comp (algebraMap ℚ A)).toAlgebra
  refine PowerSeries.map_injective _ hB ?_
  have hf' : constantCoeff (rescale (-1) f) ≠ 0 := by rwa [constCoeff_rescale]
  rw [fieldClass, fieldClass, map_classSeries_eq_prod _ (isUnit_constantCoeff_algebraMap hf)
      (monic_conjPoly hP) (map_conjPoly_eq_prod _ hP hs),
    map_classSeries_eq_prod _ (isUnit_constantCoeff_algebraMap hf') hP hs, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun b _ ↦ ?_)
  ext n
  simp only [Function.comp_apply, coeff_rescale, coeff_map, map_mul, map_pow, map_neg, map_one]
  rw [neg_pow]
  ring

/-! ### Square roots of classes -/

/-- **The square root of the class** `f(P)`, normalized with the power `f₀^{r/2}` of the constant
term, where `r` is the degree of `P` and `r/2` is rounded down. -/
def halfClass (f : k⟦X⟧) (P : Polynomial A) : A⟦X⟧ :=
  C (algebraMap k A (constantCoeff f) ^ (P.natDegree / 2)) * fieldClass (sqrtSeries f) P

omit [CharZero k] [Algebra k A] in
theorem natDegree_conjPoly [Nontrivial A] {P : Polynomial A} (hP : P.Monic) :
    (conjPoly P).natDegree = P.natDegree := by
  obtain ⟨B, _, _, _, hB, s, hc, hs, -⟩ := exists_powerSum hP
  rw [← (monic_conjPoly hP).natDegree_map (algebraMap A B), map_conjPoly_eq_prod _ hP hs,
    natDegree_prod, Multiset.card_map, hc]

/-- The value on `P P⁻` for an even power series `f` is `f(P)`. -/
theorem halfClass_mul_conjPoly {f : k⟦X⟧} (hf : constantCoeff f ≠ 0) (h : rescale (-1) f = f)
    {P : Polynomial A} (hP : P.Monic) : halfClass f (P * conjPoly P) = fieldClass f P := by
  nontriviality A
  have h₁ := constantCoeff_sqrtSeries_ne_zero hf
  have h₂ : (P * conjPoly P).natDegree / 2 = P.natDegree := by
    rw [hP.natDegree_mul (monic_conjPoly hP), natDegree_conjPoly hP]
    omega
  rw [halfClass, h₂, fieldClass_mul h₁ hP (monic_conjPoly hP), fieldClass_conjPoly h₁ hP,
    rescale_sqrtSeries hf h, ← fieldClass_mul_series h₁ h₁, ← fieldClass_C_mul hf,
    sqrtSeries_mul_self hf]

/-- The square root of the class is multiplicative if one of the degrees is even, or if the constant
term of the series is `1`. -/
theorem halfClass_mul {f : k⟦X⟧} (hf : constantCoeff f ≠ 0) {P Q : Polynomial A} (hP : P.Monic)
    (hQ : Q.Monic) (h : Even P.natDegree ∨ constantCoeff f = 1) :
    halfClass f (P * Q) = halfClass f P * halfClass f Q := by
  nontriviality A
  rw [halfClass, halfClass, halfClass, fieldClass_mul (constantCoeff_sqrtSeries_ne_zero hf) hP hQ]
  have h₁ : algebraMap k A (constantCoeff f) ^ ((P * Q).natDegree / 2) =
      algebraMap k A (constantCoeff f) ^ (P.natDegree / 2) *
        algebraMap k A (constantCoeff f) ^ (Q.natDegree / 2) := by
    rcases h with h | h
    · rw [← pow_add, hP.natDegree_mul hQ]
      congr 1
      obtain ⟨m, hm⟩ := h
      omega
    · rw [h, map_one, one_pow, one_pow, one_pow, one_mul]
  rw [h₁, map_mul]
  ring

theorem map_halfClass (φ : A →ₐ[k] B) {f : k⟦X⟧} (hf : constantCoeff f ≠ 0) {P : Polynomial A}
    (hP : P.Monic) :
    PowerSeries.map (φ : A →+* B) (halfClass f P) = halfClass f (P.map (φ : A →+* B)) := by
  nontriviality B
  have h : (φ : A →+* B) (algebraMap k A (constantCoeff f)) = algebraMap k B (constantCoeff f) :=
    φ.commutes _
  rw [halfClass, halfClass, map_mul, map_fieldClass φ (constantCoeff_sqrtSeries_ne_zero hf) hP,
    map_C, hP.natDegree_map, map_pow, h]

theorem coeff_halfClass_mem (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] {f : k⟦X⟧}
    (hf : constantCoeff f ≠ 0) {P : Polynomial A} (hP : P.Monic) (h : HasHomogeneousCoeff 𝒜 P)
    (n : ℕ) : coeff n (halfClass f P) ∈ 𝒜 n := by
  rw [halfClass, coeff_C_mul, ← map_pow, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _
    (coeff_fieldClass_mem 𝒜 (constantCoeff_sqrtSeries_ne_zero hf) hP h n)

theorem halfClass_one {f : k⟦X⟧} (hf : constantCoeff f ≠ 0) :
    halfClass f (1 : Polynomial A) = 1 := by
  rw [halfClass, fieldClass_one (constantCoeff_sqrtSeries_ne_zero hf), Polynomial.natDegree_one,
    Nat.zero_div, pow_zero, map_one, one_mul]

/-! ### The characteristic series of `CircleSigns` -/

theorem rescale_expDiff (ν : kˣ) : rescale (-1) (expDiff k ν : k⟦X⟧) = -expDiff k ν⁻¹ := by
  have h (c : k) : rescale (-1) (expSeries k k c) = expSeries k k (-c) := by
    rw [expSeries, expSeries, Algebra.algebraMap_self, PowerSeries.map_id, id, id, rescale_rescale,
      mul_neg_one]
  have h₃ (c : k) : rescale (-1) (C c : k⟦X⟧) = C c := by
    ext n
    rw [coeff_rescale, coeff_C]
    split_ifs with h
    · rw [h, pow_zero, one_mul]
    · rw [mul_zero]
  rw [expDiff, expDiff, map_sub, map_mul, map_mul, h, h, h₃, h₃, neg_neg, inv_inv]
  ring

/-- Conjugation of the characteristic series `1 / (ν e^{x/2} - ν⁻¹ e^{-x/2})`. -/
theorem rescale_localSeries {ν : kˣ} (hν : ν ^ 2 ≠ 1) :
    rescale (-1) (localSeries ν) = C (-1) * localSeries ν⁻¹ := by
  have hν' : ν⁻¹ ^ 2 ≠ 1 := by rwa [inv_pow, ne_eq, inv_eq_one]
  have h₁ : ν ≠ 1 := fun h ↦ hν (by rw [h, one_pow])
  have h₂ := localSeries_mul ν (.inr hν)
  have h₃ := localSeries_mul ν⁻¹ (.inr hν')
  rw [ite_eq_right h₁] at h₂
  rw [ite_eq_right (inv_ne_one.2 h₁)] at h₃
  have h₄ := congrArg (rescale (-1)) h₂
  rw [map_mul, rescale_expDiff, map_one] at h₄
  rw [map_neg, map_one]
  linear_combination -localSeries ν⁻¹ * h₄ - rescale (-1) (localSeries ν) * h₃

/-- The characteristic series is even for `ν = 1`. -/
theorem rescale_localSeries_one : rescale (-1) (localSeries (1 : kˣ)) = localSeries 1 := by
  rw [localSeries, ite_eq_left rfl]
  exact rescale_neg_one_aHatSeries k

/-- The characteristic series is even for `ν² = -1`. -/
theorem rescale_localSeries_of_sq {ν : kˣ} (hν : ν ^ 2 = -1) :
    rescale (-1) (localSeries ν) = localSeries ν := by
  have h₀ : (-1 : kˣ) ≠ 1 := fun h ↦ by
    have h₁ := congrArg Units.val h
    rw [Units.val_neg, Units.val_one] at h₁
    exact two_ne_zero (α := k) (by linear_combination -h₁)
  have h₁ : ν ≠ 1 := fun h ↦ h₀ (by rw [← hν, h, one_pow])
  have h₂ := localSeries_mul ν (.inr (by rw [hν]; exact h₀))
  rw [ite_eq_right h₁] at h₂
  have h₃ : ν⁻¹ = -ν := by
    rw [_root_.inv_eq_iff_mul_eq_one, mul_neg, ← pow_two, hν, neg_neg]
  have h₄ := congrArg (rescale (-1)) h₂
  have h₅ : -expDiff k ν⁻¹ = (expDiff k ν : k⟦X⟧) := by
    rw [expDiff, expDiff, inv_inv, h₃, Units.val_neg, map_neg]
    ring
  rw [map_mul, rescale_expDiff, map_one, h₅] at h₄
  linear_combination localSeries ν * h₄ - rescale (-1) (localSeries ν) * h₂

/-- **Conjugation replaces `ν` by `ν⁻¹`** and gives the sign `(-1)ʳ`. -/
theorem fieldClass_localSeries_conjPoly {ν : kˣ} (hν : ν ^ 2 ≠ 1) {P : Polynomial A}
    (hP : P.Monic) : fieldClass (localSeries ν) (conjPoly P) =
      C ((-1) ^ P.natDegree) * fieldClass (localSeries ν⁻¹) P := by
  rw [fieldClass_conjPoly (constantCoeff_localSeries_ne_zero ν (.inr hν)) hP,
    rescale_localSeries hν, fieldClass_C_mul (neg_ne_zero.2 one_ne_zero), map_neg, map_one]

end TopComb.StageTangent
