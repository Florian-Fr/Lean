module

public import TopComb.CircleSigns.Regularity

@[expose] public section

/-!
# The expansion of a contribution at a root of unity

Let `F` be a component of the fixed set of a circle action, `A` its even cohomology with its grading
(the classes of cohomological degree `2n` have degree `n`), `φ : A → k` a functional that vanishes
outside the degree `e`, and `z` an invertible element of `k`. For every normal weight `m_i` write
`z^{m_i} = ε_i ν_i` with `ε_i = ± 1` and with `ν_i = 1` or `ν_i² ≠ 1`. With `s = z eᵘ`

`u^{e + c} R_F(z eᵘ) = ∏ ε_i^{r_i} ∑_n φ(E⁻¹ G_n) uⁿ`.

Here `c` is the sum of the ranks `r_i` with `ν_i = 1`, `E` the product of the elements `P_i(2 m_i)`
with `ν_i = 1`, and `G_n` the part of degree `n` of the product of `t` with the multiplicative
classes of the polynomials `P_i(T + 2 m_i)`, with the characteristic series `(x/2)/sinh(x/2)` for
`ν_i = 1` and `1 / (ν_i e^{x/2} - ν_i⁻¹ e^{-x/2})` otherwise. These are the restrictions to `F` of
equivariant classes, with the generator `u` of the cohomology of the classifying space replaced by
`1`.

* `TopComb.CircleSigns.laurentMap`: the homomorphism `A((u)) → B((u))` induced by `A → B`;
* `gradedHom 𝒜`: the homomorphism `A → A[[u]]`, `a ↦ a uⁿ` for `a` of degree `n`;
* `expUnit z c`: the invertible power series `z e^{cu}`;
* `localSeries ν`: the characteristic series of the factor `ν`;
* `laurentX_pow_mul_contribution`: the expansion.
-/

noncomputable section

open PowerSeries TensorProduct LaurentSeries TauCeti

namespace TopComb.CircleSigns

universe u

/-! ### Laurent series and homomorphisms of the coefficients -/

section LaurentMap

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

/-- The homomorphism `A((u)) → B((u))` induced by a homomorphism `A → B`. -/
def laurentMap (φ : A →+* B) : A⸨X⸩ →+* B⸨X⸩ where
  toFun x := x.map φ
  map_zero' := by ext n; simp
  map_one' := by
    ext n
    rw [HahnSeries.map_coeff, HahnSeries.coeff_one, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_add' x y := by ext n; simp
  map_mul' x y := by
    ext n
    have hx : (x.map φ).support ⊆ x.support := fun i hi h ↦ hi (by simp [h])
    have hy : (y.map φ).support ⊆ y.support := fun i hi h ↦ hi (by simp [h])
    rw [HahnSeries.map_coeff, HahnSeries.coeff_mul, map_sum,
      HahnSeries.coeff_mul_left' x.isPWO_support hx]
    refine (Finset.sum_subset_zero_on_sdiff (Finset.antidiagonal_mono_right hy) ?_ ?_).symm
    · intro p hp
      have h : φ (y.coeff p.2) = 0 := by
        by_contra h0
        simp only [Finset.mem_sdiff, Finset.mem_antidiagonal, not_and] at hp
        exact hp.2 hp.1.1 h0 hp.1.2.2
      rw [map_mul, h, mul_zero]
    · intro p _
      simp

@[simp]
theorem coeff_laurentMap (φ : A →+* B) (x : A⸨X⸩) (n : ℤ) :
    (laurentMap φ x).coeff n = φ (x.coeff n) := rfl

theorem laurentMap_injective {φ : A →+* B} (h : Function.Injective φ) :
    Function.Injective (laurentMap φ) := fun x y hxy ↦ by
  ext n
  exact h (congrArg (fun w : B⸨X⸩ ↦ w.coeff n) hxy)

theorem laurentMap_coe (φ : A →+* B) (f : A⟦X⟧) :
    laurentMap φ (HahnSeries.ofPowerSeries ℤ A f) =
      HahnSeries.ofPowerSeries ℤ B (PowerSeries.map φ f) := by
  ext n
  rw [coeff_laurentMap, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs
  · exact map_zero φ
  · rw [coeff_map]

theorem coe_monomial (i : ℕ) (a : A) :
    HahnSeries.ofPowerSeries ℤ A (PowerSeries.monomial i a) = HahnSeries.single (i : ℤ) a := by
  ext j
  rw [PowerSeries.coeff_coe, HahnSeries.coeff_single, coeff_monomial]
  split_ifs <;> first | rfl | omega

theorem laurentMap_comp (φ : A →+* B) (ψ : B →+* C) (x : A⸨X⸩) :
    laurentMap ψ (laurentMap φ x) = laurentMap (ψ.comp φ) x := rfl

end LaurentMap

/-! ### The homomorphism of a grading -/

section Grading

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] (𝒜 : ℕ → Submodule k A)
  [GradedAlgebra 𝒜]

/-- The homomorphism `A → A[[u]]` with `a ↦ a uⁿ` for `a` homogeneous of degree `n`. -/
def gradedHom : A →ₐ[k] A⟦X⟧ :=
  (DirectSum.toAlgebra (R := k) (A := fun i ↦ 𝒜 i) (B := A⟦X⟧)
    (fun n ↦ ((PowerSeries.monomial (R := A) n).restrictScalars k) ∘ₗ (𝒜 n).subtype)
    (by
      change PowerSeries.monomial 0 (1 : A) = 1
      rw [monomial_zero_eq_C_apply, map_one])
    (fun {i j} a b ↦ by
      change PowerSeries.monomial (i + j) ((a : A) * (b : A)) =
        PowerSeries.monomial i (a : A) * PowerSeries.monomial j (b : A)
      rw [monomial_mul_monomial])).comp (DirectSum.decomposeAlgEquiv 𝒜 : A →ₐ[k] _)

theorem gradedHom_of_mem {n : ℕ} {a : A} (ha : a ∈ 𝒜 n) :
    gradedHom 𝒜 a = PowerSeries.monomial n a := by
  rw [gradedHom, AlgHom.comp_apply]
  have h : (DirectSum.decomposeAlgEquiv 𝒜 : A →ₐ[k] _) a = DirectSum.of (fun i ↦ 𝒜 i) n ⟨a, ha⟩ :=
    DirectSum.decompose_of_mem 𝒜 ha
  rw [h]
  exact DirectSum.toAddMonoid_of (β := fun i ↦ 𝒜 i) (fun i ↦
    (((PowerSeries.monomial (R := A) i).restrictScalars k) ∘ₗ (𝒜 i).subtype).toAddMonoidHom)
    n ⟨a, ha⟩

end Grading

/-! ### Evaluation of scalar extensions in Laurent series -/

section Evaluate

-- the tensor product uses the module structure of `k((u))` that comes from the algebra structure
attribute [-instance] HahnSeries.instModule

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]
  (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

/-- The homomorphism `k((u)) ⊗ A → A((u))` with `r ⊗ a ↦ r a uⁿ` for `a` homogeneous of degree
`n`. -/
def gradedEval : k⸨X⸩ ⊗[k] A →ₐ[k] A⸨X⸩ :=
  Algebra.TensorProduct.productMap
    { laurentMap (algebraMap k A) with
      commutes' := fun c ↦ by
        change laurentMap (algebraMap k A) (HahnSeries.ofPowerSeries ℤ k (C c)) =
          HahnSeries.ofPowerSeries ℤ A (algebraMap k A⟦X⟧ c)
        rw [laurentMap_coe, map_C, PowerSeries.algebraMap_apply] }
    { (HahnSeries.ofPowerSeries ℤ A).comp (gradedHom 𝒜 : A →+* A⟦X⟧) with
      commutes' := fun c ↦ by
        change HahnSeries.ofPowerSeries ℤ A (gradedHom 𝒜 (algebraMap k A c)) = _
        rw [AlgHom.commutes]
        rfl }

theorem gradedEval_tmul (r : k⸨X⸩) (a : A) :
    gradedEval 𝒜 (r ⊗ₜ a) =
      laurentMap (algebraMap k A) r * HahnSeries.ofPowerSeries ℤ A (gradedHom 𝒜 a) :=
  Algebra.TensorProduct.productMap_apply_tmul _ _ _ _

/-- A functional that vanishes outside the degree `e`, applied to the coefficients of the image in
the Laurent series, is `uᵉ` times its extension to `k((u)) ⊗ A`. -/
theorem map_gradedEval (φ : A →ₗ[k] k) {e : ℕ} (hφ : ∀ n ≠ e, ∀ a ∈ 𝒜 n, φ a = 0)
    (x : k⸨X⸩ ⊗[k] A) (n : ℤ) :
    φ ((gradedEval 𝒜 x).coeff n) = (functional φ k⸨X⸩ x).coeff (n - e) := by
  induction x with
  | tmul r a =>
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous i a =>
      rw [gradedEval_tmul, gradedHom_of_mem 𝒜 a.2, coe_monomial, HahnSeries.coeff_mul_single,
        coeff_laurentMap, functional_tmul, Algebra.smul_def, coeff_algebraMap_mul,
        ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
      rcases eq_or_ne i e with rfl | hi
      · rfl
      · rw [hφ i hi _ a.2, zero_mul, zero_mul]
    | add a b ha hb =>
      rw [tmul_add, map_add, map_add, HahnSeries.coeff_add, HahnSeries.coeff_add, map_add, ha, hb]
  | add x y hx hy =>
    rw [map_add, map_add, HahnSeries.coeff_add, HahnSeries.coeff_add, map_add, hx, hy]

/-- The image of a polynomial with homogeneous coefficients: `∏ (T + aⱼ)` goes to
`∏ (T + u aⱼ)`. -/
theorem map_gradedEval_poly {P : Polynomial A} (hP : P.Monic) (h : HasHomogeneousCoeff 𝒜 P)
    {B : Type u} [CommRing B] (ψ : A →+* B) {s : Multiset B}
    (hs : P.map ψ = (s.map fun a ↦ Polynomial.X + Polynomial.C a).prod) :
    (P.map (extendHom A k⸨X⸩)).map
      ((laurentMap ψ).comp (gradedEval 𝒜 : k⸨X⸩ ⊗[k] A →+* A⸨X⸩)) =
      ((s.map fun b ↦ HahnSeries.ofPowerSeries ℤ B (C b * X)).map fun a ↦
        Polynomial.X + Polynomial.C a).prod := by
  nontriviality B
  have hr (s : Multiset B) (w : B⸨X⸩) : (((s.map fun a ↦ Polynomial.X + Polynomial.C a).prod.map
      (HahnSeries.C : B →+* B⸨X⸩)).scaleRoots w) =
      ((s.map fun b ↦ HahnSeries.C b * w).map fun a ↦ Polynomial.X + Polynomial.C a).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons b s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul,
        Polynomial.mul_scaleRoots' _ _ _ ?_, ih, Multiset.map_cons, Multiset.map_cons,
        Multiset.prod_cons]
      · congr 1
        simp [Polynomial.X_add_C_scaleRoots]
      · rw [((Polynomial.monic_X_add_C b).map _).leadingCoeff,
          ((monic_prod s).map _).leadingCoeff, mul_one]
        exact one_ne_zero
  have hu (b : B) : HahnSeries.ofPowerSeries ℤ B (C b * X) =
      HahnSeries.C b * HahnSeries.single (1 : ℤ) (1 : B) := by
    rw [map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X]
  have hu' (i : ℕ) (b : B) : HahnSeries.ofPowerSeries ℤ B (PowerSeries.monomial i b) =
      HahnSeries.C b * HahnSeries.single (1 : ℤ) (1 : B) ^ i := by
    rw [coe_monomial, HahnSeries.single_pow, one_pow, HahnSeries.C_apply,
      HahnSeries.single_mul_single, zero_add, mul_one, nsmul_eq_mul, mul_one]
  simp only [hu]
  rw [← hr, ← hs]
  ext i : 2
  have hd : ((P.map ψ).map (HahnSeries.C : B →+* B⸨X⸩)).natDegree = P.natDegree := by
    rw [(hP.map ψ).natDegree_map, hP.natDegree_map]
  rw [Polynomial.coeff_scaleRoots, hd, Polynomial.coeff_map, Polynomial.coeff_map,
    Polynomial.coeff_map, Polynomial.coeff_map]
  rcases le_or_gt i P.natDegree with hi | hi
  · have h1 : P.coeff i ∈ 𝒜 (P.natDegree - i) := by
      have h2 := h (P.natDegree - i) (Nat.sub_le _ _)
      rwa [Nat.sub_sub_self hi] at h2
    have h3 : gradedEval 𝒜 (extendHom A k⸨X⸩ (P.coeff i)) =
        HahnSeries.ofPowerSeries ℤ A (PowerSeries.monomial (P.natDegree - i) (P.coeff i)) := by
      refine (gradedEval_tmul 𝒜 1 (P.coeff i)).trans ?_
      rw [map_one, one_mul, gradedHom_of_mem 𝒜 h1]
    refine (congrArg (laurentMap ψ) h3).trans ?_
    have h4 (j : ℕ) (a : A) : PowerSeries.map ψ (PowerSeries.monomial j a) =
        PowerSeries.monomial j (ψ a) := by
      ext n
      rw [coeff_map, coeff_monomial, coeff_monomial]
      split_ifs <;> simp
    rw [laurentMap_coe, h4, hu']
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi]
    simp

end Evaluate

/-! ### The factors at `z eᵘ` -/

section Factors

variable {k : Type u} [Field k] [CharZero k]

/-- The invertible power series `z e^{cu}`, as a homomorphism in the pair `(z, c)`. -/
def expUnit : kˣ × Multiplicative k →* k⟦X⟧ˣ where
  toFun p :=
    { val := C (p.1 : k) * rescale p.2.toAdd (exp k)
      inv := C ((p.1⁻¹ : kˣ) : k) * rescale (-p.2.toAdd) (exp k)
      val_inv := by
        rw [mul_mul_mul_comm, ← map_mul, exp_mul_exp_eq_exp_add]
        simp
      inv_val := by
        rw [mul_mul_mul_comm, ← map_mul, exp_mul_exp_eq_exp_add]
        simp }
  map_one' := by ext1; simp
  map_mul' p q := by
    ext1
    simp only [Units.val_mul, Prod.fst_mul, Prod.snd_mul, toAdd_mul, map_mul,
      ← exp_mul_exp_eq_exp_add]
    ring

theorem expUnit_val (z : kˣ) (c : k) :
    (expUnit (z, Multiplicative.ofAdd c) : k⟦X⟧) = C (z : k) * rescale c (exp k) := rfl

theorem expUnit_inv_val (z : kˣ) (c : k) :
    (((expUnit (z, Multiplicative.ofAdd c))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) =
      C ((z⁻¹ : kˣ) : k) * rescale (-c) (exp k) := rfl

theorem expUnit_zpow (z : kˣ) (c : k) (m : ℤ) :
    expUnit (z, Multiplicative.ofAdd c) ^ m = expUnit (z ^ m, Multiplicative.ofAdd (m * c)) := by
  rw [← map_zpow]
  congr 1
  ext1
  · rfl
  · change Multiplicative.ofAdd (m • c) = _
    rw [zsmul_eq_mul]

/-- The Laurent series `z eᵘ`, as a unit. -/
def laurentExp (z : kˣ) : k⸨X⸩ˣ :=
  Units.map (laurentHom k : k⟦X⟧ →* k⸨X⸩) (expUnit (z, Multiplicative.ofAdd 1))

theorem laurentExp_zpow (z : kˣ) (m : ℤ) : laurentExp z ^ m =
    Units.map (laurentHom k : k⟦X⟧ →* k⸨X⸩) (expUnit (z ^ m, Multiplicative.ofAdd (m : k))) := by
  rw [laurentExp, ← map_zpow, expUnit_zpow, mul_one]

/-- The characteristic series of the factor `ν`: `(x/2)/sinh(x/2)` for `ν = 1`, and
`1 / (ν e^{x/2} - ν⁻¹ e^{-x/2})` otherwise. -/
def localSeries (ν : kˣ) : k⟦X⟧ :=
  open Classical in if ν = 1 then aHatSeries k else expDiffInv k ν

omit [CharZero k] in
theorem isUnit_sub_inv (ν : kˣ) (hν : ν ^ 2 ≠ 1) :
    IsUnit ((ν : k) - ((ν⁻¹ : kˣ) : k)) := by
  rw [isUnit_iff_ne_zero, sub_ne_zero]
  refine fun h ↦ hν ?_
  rw [pow_two]
  nth_rewrite 1 [Units.ext h]
  exact inv_mul_cancel ν

/-- The product of `localSeries ν` with `ν e^{x/2} - ν⁻¹ e^{-x/2}` is `x` or `1`. -/
theorem localSeries_mul (ν : kˣ) (hν : ν = 1 ∨ ν ^ 2 ≠ 1) :
    localSeries ν * expDiff k ν = open Classical in if ν = 1 then X else 1 := by
  rcases eq_or_ne ν 1 with rfl | h1
  · have h2 := aHatSeries_mul_sub k
    have h3 : algebraMap ℚ k 2⁻¹ = 2⁻¹ := by simp
    rw [h3] at h2
    rw [localSeries, ite_eq_left rfl, ite_eq_left rfl, ← h2, expDiff, expSeries, expSeries]
    simp
  · rw [localSeries, ite_eq_right h1, ite_eq_right h1]
    exact expDiffInv_mul (isUnit_sub_inv ν (hν.resolve_left h1))

theorem constantCoeff_localSeries_ne_zero (ν : kˣ) (hν : ν = 1 ∨ ν ^ 2 ≠ 1) :
    constantCoeff (localSeries ν) ≠ 0 := by
  rcases eq_or_ne ν 1 with rfl | h1
  · rw [localSeries, ite_eq_left rfl, constantCoeff_aHatSeries]
    exact one_ne_zero
  · rw [localSeries, ite_eq_right h1]
    exact (isUnit_constantCoeff_expDiffInv (isUnit_sub_inv ν (hν.resolve_left h1))).ne_zero

end Factors

/-! ### The factor of a single root -/

section Root

variable {k : Type u} [Field k] [CharZero k] {B : Type u} [CommRing B] [Algebra k B]

theorem nilEval_sub {a : B} (ha : IsNilpotent a) (f g : B⟦X⟧) :
    nilEval a (f - g) = nilEval a f - nilEval a g := by
  obtain ⟨D, hD⟩ := ha
  rw [nilEval_eq_sum _ hD, nilEval_eq_sum _ hD, nilEval_eq_sum _ hD, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_sub, sub_mul]

theorem nilEval_C {a : B} (ha : IsNilpotent a) (b : B) : nilEval a (C b) = b := by
  obtain ⟨D, hD⟩ := ha
  rw [nilEval_eq_sum _ (pow_eq_zero_of_le (Nat.le_succ D) hD), Finset.sum_range_succ',
    Finset.sum_eq_zero fun i _ ↦ by rw [coeff_C, ite_eq_right (Nat.succ_ne_zero i), zero_mul]]
  simp

theorem rescale_expSeries (β : B) (c : k) :
    rescale β (expSeries k B c) = rescale (β * algebraMap k B c) (expSeries k B 1) := by
  ext n
  rw [coeff_rescale, coeff_rescale, expSeries, expSeries,
        coeff_map, coeff_map, coeff_rescale,
    coeff_rescale, map_mul, map_pow, mul_pow, one_pow, one_mul, mul_assoc]

theorem expSeries_mul_rescale (a b : B) :
    rescale a (expSeries k B 1) * rescale b (expSeries k B 1) =
      rescale (a + b) (expSeries k B 1) := by
  let _ : Algebra ℚ B := ratAlgebra k B
  have h : expSeries k B 1 = exp B := by
    rw [expSeries, rescale_one, RingHom.id_apply, map_exp]
  rw [h, exp_mul_exp_eq_exp_add]

variable (B) in
/-- The homomorphism `k((u)) → B((u))`. -/
abbrev scalarMap : k⸨X⸩ →+* B⸨X⸩ := laurentMap (algebraMap k B)

theorem isNilpotent_coe_C_mul_X {b : B} (hb : IsNilpotent b) :
    IsNilpotent (HahnSeries.ofPowerSeries ℤ B (C b * X)) := by
  refine IsNilpotent.map ?_ _
  exact (Commute.all _ _).isNilpotent_mul_right (hb.map C)

/-- The value of `e^{cx}` at the nilpotent element `u b` is `e^{cbu}`. -/
theorem nilEval_expSeries {b : B} (hb : IsNilpotent b) (c : k) :
    nilEval (HahnSeries.ofPowerSeries ℤ B (C b * X))
        (PowerSeries.map (scalarMap (k := k) B) (expSeries k k⸨X⸩ c)) =
      HahnSeries.ofPowerSeries ℤ B (rescale (b * algebraMap k B c) (expSeries k B 1)) := by
  obtain ⟨D, hD⟩ := hb
  have hD' : HahnSeries.ofPowerSeries ℤ B (C b * X) ^ D = 0 := by
    rw [← map_pow, mul_pow, ← map_pow, hD, map_zero, zero_mul, map_zero]
  rw [nilEval_eq_sum _ hD', ← rescale_expSeries]
  have h1 (i : ℕ) : coeff i (PowerSeries.map (scalarMap (k := k) B) (expSeries k k⸨X⸩ c)) *
      HahnSeries.ofPowerSeries ℤ B (C b * X) ^ i =
      HahnSeries.ofPowerSeries ℤ B (C (coeff i (rescale b (expSeries k B c))) * X ^ i) := by
    rw [coeff_map, expSeries, coeff_map, algebraMap_laurent, ← HahnSeries.ofPowerSeries_C,
      scalarMap, laurentMap_coe, map_C, ← map_pow, ← map_mul, coeff_rescale (expSeries k B c) b,
      expSeries, coeff_map, mul_pow, ← mul_assoc, ← map_pow, ← map_mul, mul_comm (b ^ i)]
  simp only [h1]
  rw [← map_sum]
  congr 1
  ext n
  rw [map_sum]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [coeff_rescale, pow_eq_zero_of_le (by simpa using h) hD, zero_mul]

variable {ε : k} (hε : ε * ε = 1) {w ν : kˣ} (hw : (w : k) = ε * ν)

omit [CharZero k] in
include hε hw in
theorem inv_eq_mul_inv : ((w⁻¹ : kˣ) : k) = ε * ((ν⁻¹ : kˣ) : k) := by
  have h : (w : k) * (ε * ((ν⁻¹ : kˣ) : k)) = 1 := by
    rw [hw, mul_mul_mul_comm, hε, Units.mul_inv, one_mul]
  rw [← mul_one ((w⁻¹ : kˣ) : k), ← h, Units.inv_mul_cancel_left]

include hε hw in
/-- The denominator `q e^{x/2} - q⁻¹ e^{-x/2}`, `q = ε ν e^{mu}`, at `x = u b`. -/
theorem nilEval_expDiff (m : ℤ) {b : B} (hb : IsNilpotent b) :
    nilEval (HahnSeries.ofPowerSeries ℤ B (C b * X)) (PowerSeries.map (scalarMap (k := k) B)
        (expDiff k (Units.map (laurentHom k : k⟦X⟧ →* k⸨X⸩)
          (expUnit (w, Multiplicative.ofAdd (m : k)))))) =
      HahnSeries.ofPowerSeries ℤ B (C (algebraMap k B ε) *
        rescale (algebraMap k B (2 * m) + b) (PowerSeries.map (algebraMap k B) (expDiff k ν))) := by
  have hw' := isNilpotent_coe_C_mul_X hb
  have h1 (v : k) (c : k) : scalarMap (k := k) B (laurentHom k (C v * rescale c (exp k))) =
      HahnSeries.ofPowerSeries ℤ B
        (C (algebraMap k B v) * rescale (algebraMap k B c) (expSeries k B 1)) := by
    rw [laurentHom_apply, scalarMap, laurentMap_coe, map_mul, map_C]
    congr 2
    have h2 := rescale_expSeries (k := k) (1 : B) c
    rw [one_mul, rescale_one, RingHom.id_apply] at h2
    exact h2
  have h2 (θ : k) : PowerSeries.map (algebraMap k B) (expSeries k k θ) = expSeries k B θ := by
    rw [expSeries, expSeries]; congr 1
  have h8 (v₁ v₂ : k⸨X⸩) (E₁ E₂ : k⸨X⸩⟦X⟧) :
      nilEval (HahnSeries.ofPowerSeries ℤ B (C b * X))
        (PowerSeries.map (scalarMap (k := k) B) (C v₁ * E₁ - C v₂ * E₂)) =
      scalarMap (k := k) B v₁ * nilEval (HahnSeries.ofPowerSeries ℤ B (C b * X))
        (PowerSeries.map (scalarMap (k := k) B) E₁) -
      scalarMap (k := k) B v₂ * nilEval (HahnSeries.ofPowerSeries ℤ B (C b * X))
        (PowerSeries.map (scalarMap (k := k) B) E₂) := by
    generalize HahnSeries.ofPowerSeries ℤ B (C b * X) = ω at hw'
    rw [map_sub, map_mul, map_mul, nilEval_sub hw', nilEval_mul hw', nilEval_mul hw',
      map_C, map_C, nilEval_C hw', nilEval_C hw']
  rw [expDiff, h8, nilEval_expSeries hb, nilEval_expSeries hb]
  have h3 : scalarMap (k := k) B ((Units.map (laurentHom k : k⟦X⟧ →* k⸨X⸩)
      (expUnit (w, Multiplicative.ofAdd (m : k))) : k⸨X⸩ˣ) : k⸨X⸩) = _ := h1 w m
  have h4 : scalarMap (k := k) B (((Units.map (laurentHom k : k⟦X⟧ →* k⸨X⸩)
      (expUnit (w, Multiplicative.ofAdd (m : k))))⁻¹ : k⸨X⸩ˣ) : k⸨X⸩) = _ :=
    h1 ((w⁻¹ : kˣ) : k) (-m)
  rw [h3, h4, ← map_mul, ← map_mul, ← map_sub, mul_assoc, mul_assoc, expSeries_mul_rescale,
    expSeries_mul_rescale]
  congr 1
  have h5 (β x : B) : rescale β (C x) = C x := by
    ext n
    rw [coeff_rescale, coeff_C]
    split_ifs with h <;> simp [h]
  have h9 (β : B) (v₁ v₂ : k) (E₁ E₂ : k⟦X⟧) :
      rescale β (PowerSeries.map (algebraMap k B) (C v₁ * E₁ - C v₂ * E₂)) =
        C (algebraMap k B v₁) * rescale β (PowerSeries.map (algebraMap k B) E₁) -
        C (algebraMap k B v₂) * rescale β (PowerSeries.map (algebraMap k B) E₂) := by
    rw [map_sub, map_mul, map_mul, map_C, map_C, map_sub, map_mul, map_mul, h5, h5]
  have h6 : (algebraMap k B 2) * algebraMap k B 2⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  have h7 : (algebraMap k B (2 * m) + b) * algebraMap k B 2⁻¹ =
      algebraMap k B m + b * algebraMap k B 2⁻¹ := by
    rw [map_mul]; linear_combination (algebraMap k B m) * h6
  have h10 : (algebraMap k B (2 * m) + b) * algebraMap k B (-2⁻¹) =
      algebraMap k B (-m) + b * algebraMap k B (-2⁻¹) := by
    simp only [map_neg, mul_neg]
    rw [h7]; ring
  rw [expDiff, h9, h2, h2, rescale_expSeries _ 2⁻¹, rescale_expSeries _ (-2⁻¹), h7, h10, mul_sub,
    inv_eq_mul_inv hε hw, hw, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul,
    ← map_mul]

omit [CharZero k] in
/-- The element `q - q⁻¹` is invertible for `q = w e^{mu}`, `m ≠ 0`. -/
theorem isUnit_expUnit_sub [CharZero k] (w : kˣ) {m : ℤ} (hm : m ≠ 0) :
    IsUnit (((Units.map (laurentHom k : k⟦X⟧ →* k⸨X⸩)
      (expUnit (w, Multiplicative.ofAdd (m : k))) : k⸨X⸩ˣ) : k⸨X⸩) -
      (((Units.map (laurentHom k : k⟦X⟧ →* k⸨X⸩)
        (expUnit (w, Multiplicative.ofAdd (m : k))))⁻¹ : k⸨X⸩ˣ) : k⸨X⸩)) := by
  rw [isUnit_iff_ne_zero, sub_ne_zero]
  intro h
  have h1 : (C (w : k) * rescale (m : k) (exp k) : k⟦X⟧) =
      C ((w⁻¹ : kˣ) : k) * rescale (-(m : k)) (exp k) := laurentHom_injective h
  have h2 := congrArg (coeff 0) h1
  have h3 := congrArg (coeff 1) h1
  simp only [coeff_C_mul, coeff_rescale, coeff_exp, pow_zero, pow_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, div_one, map_one, mul_one, mul_neg] at h2 h3
  rw [← h2] at h3
  have h4 : (w : k) * m = 0 := by linear_combination (1 / 2 : k) * h3
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact w.ne_zero h5
  · exact hm (Int.cast_eq_zero.1 h5)

variable (ν) in
/-- The Euler factor of a root `b` of weight `m` at a root of unity: `β u`, `β = 2m + b`, if the
factor `ν` is `1`, and `1` otherwise. -/
def rootEuler (β : B) : B⟦X⟧ := open Classical in if ν = 1 then C β * X else 1

include hε hw in
/-- The factor `1 / (q e^{x/2} - q⁻¹ e^{-x/2})`, `q = ε ν e^{mu}`, at `x = u b`. -/
theorem nilEval_expDiffInv {m : ℤ} (hm : m ≠ 0) (hν : ν = 1 ∨ ν ^ 2 ≠ 1) {b : B}
    (hb : IsNilpotent b) :
    nilEval (HahnSeries.ofPowerSeries ℤ B (C b * X)) (PowerSeries.map (scalarMap (k := k) B)
        (expDiffInv k (Units.map (laurentHom k : k⟦X⟧ →* k⸨X⸩)
          (expUnit (w, Multiplicative.ofAdd (m : k)))))) *
      HahnSeries.ofPowerSeries ℤ B (rootEuler ν (algebraMap k B (2 * m) + b)) =
      HahnSeries.ofPowerSeries ℤ B (C (algebraMap k B ε) *
        rescale (algebraMap k B (2 * m) + b)
          (PowerSeries.map (algebraMap k B) (localSeries ν))) := by
  have hw' := isNilpotent_coe_C_mul_X hb
  have h1 := nilEval_expDiff hε hw m hb
  have h2 := congrArg (fun f ↦ nilEval (HahnSeries.ofPowerSeries ℤ B (C b * X))
    (PowerSeries.map (scalarMap (k := k) B) f)) (expDiffInv_mul (k := k) (isUnit_expUnit_sub w hm))
  rw [(PowerSeries.map (scalarMap (k := k) B)).map_mul, nilEval_mul hw', h1,
    (PowerSeries.map (scalarMap (k := k) B)).map_one] at h2
  have h3 : nilEval (HahnSeries.ofPowerSeries ℤ B (C b * X)) 1 = 1 := by
    have := nilEval_C hw' 1
    rwa [map_one] at this
  rw [h3] at h2
  set β := algebraMap k B (2 * m) + b
  have h4 : rootEuler ν β = rescale β (PowerSeries.map (algebraMap k B) (localSeries ν)) *
      rescale β (PowerSeries.map (algebraMap k B) (expDiff k ν)) := by
    rw [← map_mul, ← map_mul, localSeries_mul ν hν, rootEuler]
    split_ifs
    · rw [map_X, rescale_X]
    · rw [map_one, map_one]
  have h5 : (C (algebraMap k B ε) : B⟦X⟧) * C (algebraMap k B ε) = 1 := by
    rw [← map_mul, ← map_mul, hε, map_one, map_one]
  have h6 : rootEuler ν β = (C (algebraMap k B ε) *
      rescale β (PowerSeries.map (algebraMap k B) (localSeries ν))) * (C (algebraMap k B ε) *
      rescale β (PowerSeries.map (algebraMap k B) (expDiff k ν))) := by
    rw [mul_mul_mul_comm, h5, one_mul, h4]
  have h7 (N : B⸨X⸩) (L D : B⟦X⟧) (h : N * HahnSeries.ofPowerSeries ℤ B D = 1) :
      N * HahnSeries.ofPowerSeries ℤ B (L * D) = HahnSeries.ofPowerSeries ℤ B L := by
    rw [map_mul, mul_left_comm, h, mul_one]
  rw [h6]
  exact h7 _ _ _ h2

end Root

/-! ### The factor of a weight -/

section Weight

attribute [-instance] HahnSeries.instModule

variable {k : Type u} [Field k] [CharZero k] {A : Type u} [CommRing A] [Algebra k A]

/-- The Euler factor of a bundle of weight `m` with polynomial `P` at a root of unity:
`P(2m) uʳ` if the factor `ν` is `1`, and `1` otherwise. -/
def weightEuler (ν : kˣ) (m : ℤ) (P : Polynomial A) : A⟦X⟧ :=
  open Classical in
    if ν = 1 then C (P.eval (algebraMap k A (2 * m))) * X ^ P.natDegree else 1

/-- The multiplicative class of a bundle of weight `m` with polynomial `P` and factor `ν`: the class
of `P(T + 2m)` with characteristic series `localSeries ν`. -/
def weightClass (ν : kˣ) (m : ℤ) (P : Polynomial A) : A⟦X⟧ :=
  let _ : Algebra ℚ A := ratAlgebra k A
  classSeries (PowerSeries.map (algebraMap k A) (localSeries ν))
    (Polynomial.taylor (algebraMap k A (2 * m)) P)

/-- **The factor of a normal bundle of weight `m`** in the expansion at `z eᵘ`, for
`zᵐ = w = ε ν`. -/
theorem gradedEval_extendedValue (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] {ε : k}
    (hε : ε * ε = 1) {w ν : kˣ} (hw : (w : k) = ε * ν) {m : ℤ} (hm : m ≠ 0)
    (hν : ν = 1 ∨ ν ^ 2 ≠ 1) {P : Polynomial A} (hP : P.Monic) (hn : LowerNilpotent P)
    (h : HasHomogeneousCoeff 𝒜 P) :
    gradedEval 𝒜 (extendedValue (expDiffInv k (Units.map (laurentHom k : k⟦X⟧ →* k⸨X⸩)
        (expUnit (w, Multiplicative.ofAdd (m : k))))) P) *
      HahnSeries.ofPowerSeries ℤ A (weightEuler ν m P) =
      HahnSeries.ofPowerSeries ℤ A (C (algebraMap k A ε ^ P.natDegree) * weightClass ν m P) := by
  nontriviality A
  obtain ⟨B, _, _, _, hB, s, hc, hs, -⟩ := exists_powerSum hP
  let _ : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
  have hkB (c : k) : algebraMap A B (algebraMap k A c) = algebraMap k B c := rfl
  have hsn (b : B) (hb : b ∈ s) : IsNilpotent b := isNilpotent_of_mem (fun i hi ↦ by
    rw [← hs]; exact hn.map _ i (by rwa [hP.natDegree_map, ← hc])) hb
  set q := Units.map (laurentHom k : k⟦X⟧ →* k⸨X⸩) (expUnit (w, Multiplicative.ofAdd (m : k)))
  refine laurentMap_injective hB ?_
  rw [map_mul, laurentMap_coe, laurentMap_coe]
  -- the image of the value is a product over the roots
  have h1 : laurentMap (algebraMap A B) (gradedEval 𝒜 (extendedValue (expDiffInv k q) P)) =
      (s.map fun b ↦ nilEval (HahnSeries.ofPowerSeries ℤ B (C b * X))
        (PowerSeries.map (scalarMap (k := k) B) (expDiffInv k q))).prod := by
    let _ : Algebra ℚ (k⸨X⸩ ⊗[k] A) := ratAlgebra k _
    let _ : Algebra ℚ B := ratAlgebra k B
    let _ : Algebra ℚ B⸨X⸩ := ratAlgebra k _
    have h2 := map_classValue_eq_prod ((laurentMap (algebraMap A B)).comp
      (gradedEval 𝒜 : k⸨X⸩ ⊗[k] A →+* A⸨X⸩))
      (f := PowerSeries.map (scalarHom A k⸨X⸩) (expDiffInv k q))
      (by rw [constCoeff_map]
          exact (isUnit_constantCoeff_expDiffInv (isUnit_expUnit_sub w hm)).map _)
      (hP.map (extendHom A k⸨X⸩)) (hn.map _)
      (map_gradedEval_poly 𝒜 hP h (algebraMap A B) hs)
    refine h2.trans ?_
    rw [Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun b _ ↦ ?_)
    simp only [Function.comp_apply]
    congr 1
    rw [← RingHom.comp_apply, ← PowerSeries.map_comp]
    congr 2
    ext1 x
    have h5 : gradedEval 𝒜 (x ⊗ₜ (1 : A)) = laurentMap (algebraMap k A) x := by
      rw [gradedEval_tmul, map_one, map_one, mul_one]
    exact congrArg (laurentMap (algebraMap A B)) h5
  have h3 : HahnSeries.ofPowerSeries ℤ B (PowerSeries.map (algebraMap A B) (weightEuler ν m P)) =
      (s.map fun b ↦ HahnSeries.ofPowerSeries ℤ B
        (rootEuler ν (algebraMap k B (2 * m) + b))).prod := by
    by_cases h1 : ν = 1
    · simp only [weightEuler, rootEuler, ite_eq_left h1]
      rw [← hc, ← Multiset.prod_replicate, ← Multiset.map_const', map_mul, map_C,
        ← Polynomial.eval_map_apply, hs, Polynomial.eval_multiset_prod, Multiset.map_map, hkB,
        map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map,
        ← Multiset.prod_map_mul, map_multiset_prod, Multiset.map_map]
      refine congrArg _ (Multiset.map_congr rfl fun b _ ↦ ?_)
      simp
    · simp only [weightEuler, rootEuler, ite_eq_right h1]
      simp
  have h4 : HahnSeries.ofPowerSeries ℤ B (PowerSeries.map (algebraMap A B)
      (C (algebraMap k A ε ^ P.natDegree) * weightClass ν m P)) =
      (s.map fun b ↦ HahnSeries.ofPowerSeries ℤ B (C (algebraMap k B ε) *
        rescale (algebraMap k B (2 * m) + b)
          (PowerSeries.map (algebraMap k B) (localSeries ν)))).prod := by
    let _ : Algebra ℚ A := ratAlgebra k A
    let _ : Algebra ℚ B := ratAlgebra k B
    have h5 := map_classSeries_eq_prod (algebraMap A B)
      (f := PowerSeries.map (algebraMap k A) (localSeries ν))
      (by rw [constCoeff_map]
          exact (IsUnit.mk0 _ (constantCoeff_localSeries_ne_zero ν hν)).map _)
      (monic_taylor hP (algebraMap k A (2 * m)))
      (map_taylor_eq_prod (algebraMap A B) hs (algebraMap k A (2 * m)))
    rw [map_mul, weightClass, h5, map_C, map_pow, ← hc, map_pow, ← Multiset.prod_replicate,
      ← Multiset.map_const', Multiset.map_map, ← Multiset.prod_map_mul, map_multiset_prod,
      Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun b _ ↦ ?_)
    simp only [Function.comp_apply]
    rw [hkB, hkB, add_comm b, ← RingHom.comp_apply (PowerSeries.map _), ← PowerSeries.map_comp]
    rfl
  rw [h1, h3, h4, ← Multiset.prod_map_mul]
  exact congrArg _ (Multiset.map_congr rfl fun b hb ↦
    nilEval_expDiffInv hε hw hm hν (hsn b hb))

end Weight

/-! ### The expansion -/

section Expansion

attribute [-instance] HahnSeries.instModule

variable {k : Type u} [Field k] [CharZero k] {A : Type u} [CommRing A] [Algebra k A]
  {ι : Type*} [Fintype ι]

/-- The value `P(2m)` for `m ≠ 0` and a polynomial with nilpotent lower coefficients is
invertible. -/
theorem isUnit_eval {P : Polynomial A} (hP : P.Monic) (hn : LowerNilpotent P) {m : ℤ}
    (hm : m ≠ 0) : IsUnit (P.eval (algebraMap k A (2 * m))) := by
  nontriviality A
  let _ : Algebra ℚ A := ratAlgebra k A
  have hx : (2 * m : k) ≠ 0 := mul_ne_zero two_ne_zero (Int.cast_ne_zero.2 hm)
  have hxy : algebraMap k A (2 * m) * algebraMap k A (2 * m)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  obtain ⟨D, hD⟩ := exists_powerSum_eq_zero hP hn
  rw [eval_eq_exp hP hn hxy hD]
  refine ((IsUnit.mk0 _ hx).map _ |>.pow _).mul (IsNilpotent.isUnit_exp ?_)
  refine isNilpotent_sum fun i _ ↦ ?_
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · exact ((Commute.all _ _).isNilpotent_mul_left (isNilpotent_powerSum hP hn hi)).smul _

/-- The number `c`: the sum of the ranks of the normal bundles with factor `1`. -/
def fixedRank (ν : ι → kˣ) (P : ι → Polynomial A) : ℕ :=
  open Classical in ∑ i, if ν i = 1 then (P i).natDegree else 0

/-- The restriction `E` of the Euler class: the product of the `P_i(2 m_i)` with factor `1`. -/
def fixedEuler (ν : ι → kˣ) (m : ι → ℤ) (P : ι → Polynomial A) : A :=
  open Classical in ∏ i, if ν i = 1 then (P i).eval (algebraMap k A (2 * m i)) else 1

theorem isUnit_fixedEuler (ν : ι → kˣ) {m : ι → ℤ} (hm : ∀ i, m i ≠ 0) {P : ι → Polynomial A}
    (hP : ∀ i, (P i).Monic) (hn : ∀ i, LowerNilpotent (P i)) : IsUnit (fixedEuler ν m P) := by
  classical
  rw [fixedEuler, IsUnit.prod_univ_iff]
  intro i
  split_ifs
  · exact isUnit_eval (hP i) (hn i) (hm i)
  · exact isUnit_one

omit [CharZero k] in
theorem prod_weightEuler (ν : ι → kˣ) (m : ι → ℤ) (P : ι → Polynomial A) :
    ∏ i, weightEuler (ν i) (m i) (P i) = C (fixedEuler ν m P) * X ^ fixedRank ν P := by
  classical
  rw [fixedEuler, fixedRank, ← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [weightEuler]
  split_ifs <;> simp

/-- The total class of a component: the product of `t`, with the part of degree `n` multiplied by
`uⁿ`, and of the classes of the normal bundles. -/
def totalClass (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (t : A) (ν : ι → kˣ) (m : ι → ℤ)
    (P : ι → Polynomial A) : A⟦X⟧ :=
  gradedHom 𝒜 t * ∏ i, weightClass (ν i) (m i) (P i)

/-- **The expansion of the contribution at `z eᵘ`.** Let `φ` vanish outside the degree `e`, and let
`z^{m_i} = ε_i ν_i` with `ε_i² = 1` and with `ν_i = 1` or `ν_i² ≠ 1`. Then
`u^{e + c} R_F(z eᵘ) = ∏ ε_i^{r_i} ∑_n φ(E⁻¹ G_n) uⁿ`, `G_n` the coefficients of the total class. -/
theorem laurentX_pow_mul_contribution (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    (φ : A →ₗ[k] k) {e : ℕ} (hφ : ∀ n ≠ e, ∀ a ∈ 𝒜 n, φ a = 0) (t : A) {m : ι → ℤ}
    (hm : ∀ i, m i ≠ 0) {P : ι → Polynomial A} (hP : ∀ i, (P i).Monic)
    (hn : ∀ i, LowerNilpotent (P i)) (h : ∀ i, HasHomogeneousCoeff 𝒜 (P i)) {z : kˣ}
    {ε : ι → k} (hε : ∀ i, ε i * ε i = 1) {ν : ι → kˣ}
    (hz : ∀ i, ((z ^ m i : kˣ) : k) = ε i * ν i) (hν : ∀ i, ν i = 1 ∨ ν i ^ 2 ≠ 1) :
    laurentHom k X ^ (e + fixedRank ν P) * contribution φ t m P (laurentExp z) =
      laurentHom k (C (∏ i, ε i ^ (P i).natDegree) * PowerSeries.mk fun n ↦
        φ (Ring.inverse (fixedEuler ν m P) * coeff n (totalClass 𝒜 t ν m P))) := by
  set c := fixedRank ν P
  set E := fixedEuler ν m P with hE
  have hEu : IsUnit E := isUnit_fixedEuler ν hm hP hn
  set x : k⸨X⸩ ⊗[k] A := (1 ⊗ₜ t) * ∏ i, extendedValue (expDiffInv k (laurentExp z ^ m i)) (P i)
    with hx
  -- the image of `x` in the Laurent series over `A`
  have h1 : gradedEval 𝒜 x * HahnSeries.ofPowerSeries ℤ A (C E * X ^ c) =
      HahnSeries.ofPowerSeries ℤ A
        (C (algebraMap k A (∏ i, ε i ^ (P i).natDegree)) * totalClass 𝒜 t ν m P) := by
    have h2 (i : ι) := gradedEval_extendedValue 𝒜 (hε i) (hz i) (hm i) (hν i) (hP i) (hn i) (h i)
    simp only [← laurentExp_zpow] at h2
    have h3 := Finset.prod_congr (rfl : (Finset.univ : Finset ι) = Finset.univ)
      fun i _ ↦ h2 i
    rw [Finset.prod_mul_distrib, ← map_prod, ← map_prod, ← map_prod, prod_weightEuler,
      Finset.prod_mul_distrib] at h3
    rw [hx, map_mul, mul_assoc, h3, gradedEval_tmul, map_one, one_mul, ← map_mul, totalClass]
    congr 1
    simp only [map_prod, map_pow]
    ring
  have h4 : gradedEval 𝒜 x * HahnSeries.ofPowerSeries ℤ A (X ^ c) =
      HahnSeries.ofPowerSeries ℤ A (C (algebraMap k A (∏ i, ε i ^ (P i).natDegree)) *
        (C (Ring.inverse E) * totalClass 𝒜 t ν m P)) := by
    have h5 : (C (Ring.inverse E) : A⟦X⟧) * C E = 1 := by
      rw [← map_mul, Ring.inverse_mul_cancel _ hEu, map_one]
    calc gradedEval 𝒜 x * HahnSeries.ofPowerSeries ℤ A (X ^ c)
        = HahnSeries.ofPowerSeries ℤ A (C (Ring.inverse E)) *
          (gradedEval 𝒜 x * HahnSeries.ofPowerSeries ℤ A (C E * X ^ c)) := by
          rw [mul_left_comm, ← map_mul, ← mul_assoc, h5, one_mul]
      _ = _ := by rw [h1, ← map_mul]; congr 1; ring
  -- compare the coefficients after applying `φ`
  ext n
  have h6 : (laurentHom k X ^ (e + c) * contribution φ t m P (laurentExp z)).coeff n =
      (functional φ k⸨X⸩ x).coeff (n - c - e) := by
    have h7 : laurentHom k X ^ (e + c) = HahnSeries.single ((e + c : ℕ) : ℤ) (1 : k) := by
      rw [laurentHom_apply, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow, one_pow]
      simp
    rw [h7, mul_comm, HahnSeries.coeff_mul_single, mul_one]
    congr 1
    push_cast
    ring
  have h8 := congrArg (fun y : A⸨X⸩ ↦ φ (y.coeff n)) h4
  have h9 : HahnSeries.ofPowerSeries ℤ A (X ^ c) = HahnSeries.single (c : ℤ) (1 : A) := by
    rw [map_pow, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow, one_pow]
    simp
  simp only [h9, HahnSeries.coeff_mul_single, mul_one] at h8
  rw [h6, ← map_gradedEval 𝒜 φ hφ, h8, laurentHom_apply, PowerSeries.coeff_coe,
    PowerSeries.coeff_coe]
  split_ifs
  · exact map_zero φ
  · rw [coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_mk, ← Algebra.smul_def, map_smul,
      smul_eq_mul]

end Expansion

end TopComb.CircleSigns
