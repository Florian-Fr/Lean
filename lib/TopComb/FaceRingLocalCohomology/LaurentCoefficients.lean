module

public import TopComb.FaceRing.Hochster
public import TopComb.FaceRingLocalCohomology.Cech

/-!
# Coefficients in the localizations of a face ring

Let `K` be a simplicial complex on a finite set of vertices and `k` a field. The localization
`k[K]_τ` of the face ring at the monomial `x^τ` has a basis of Laurent monomials `x^a`, `a ∈ ℤ^ι`:
the exponents `a` whose negative entries are at vertices of `τ` and for which the union of `τ` and
the vertices with positive entries is a face.

* `TopComb.FaceRingLocalCohomology.LaurentFace`: this condition on `τ` and `a`.
* `TopComb.FaceRingLocalCohomology.laurentCoeff`: the coefficient of `x^a` as a functional on
  `k[K]_τ`.
* `TopComb.FaceRingLocalCohomology.eq_zero_of_forall_laurentCoeff`,
  `TopComb.FaceRingLocalCohomology.exists_laurentCoeff_eq`,
  `TopComb.FaceRingLocalCohomology.finite_support_laurentCoeff`: an element is given by its
  coefficients, and the families of coefficients are those with finitely many nonzero entries.
* `TopComb.FaceRingLocalCohomology.laurentCoeff_cechDiff`: the differential of the Čech complex on
  coefficients.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial PreAbstractSimplicialComplex TopComb.SetChain TopComb.FaceRing

namespace TopComb.FaceRingLocalCohomology

section General

variable {ι : Type*} [Fintype ι]

/-! ### Exponents -/

/-- The vertices with a negative exponent. -/
def negSupport (a : ι → ℤ) : Finset ι := univ.filter (a · < 0)

/-- The vertices with a positive exponent. -/
def posSupport (a : ι → ℤ) : Finset ι := univ.filter (0 < a ·)

@[simp] theorem mem_negSupport {a : ι → ℤ} {v : ι} : v ∈ negSupport a ↔ a v < 0 := by
  simp [negSupport]

@[simp] theorem mem_posSupport {a : ι → ℤ} {v : ι} : v ∈ posSupport a ↔ 0 < a v := by
  simp [posSupport]

theorem disjoint_negSupport_posSupport (a : ι → ℤ) : Disjoint (negSupport a) (posSupport a) :=
  disjoint_left.mpr fun v h h' => by
    rw [mem_negSupport] at h
    rw [mem_posSupport] at h'
    omega

variable [LinearOrder ι]

/-- The Laurent monomial `x^a` occurs in the localization of the face ring at `x^τ`: the negative
entries of `a` are at vertices of `τ`, and `τ` together with the vertices with positive entries is a
face. -/
def LaurentFace (K : PreAbstractSimplicialComplex ι) (τ : Finset ι) (a : ι → ℤ) : Prop :=
  negSupport a ⊆ τ ∧ posSupport a ∪ τ ∈ augFaces K

/-- The exponent `a + n · 1_τ`, with zero instead of negative entries. -/
def shiftExp (τ : Finset ι) (n : ℕ) (a : ι → ℤ) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => (a v + if v ∈ τ then (n : ℤ) else 0).toNat

theorem shiftExp_apply (τ : Finset ι) (n : ℕ) (a : ι → ℤ) (v : ι) :
    shiftExp τ n a v = (a v + if v ∈ τ then (n : ℤ) else 0).toNat := rfl

variable {K : PreAbstractSimplicialComplex ι}

theorem LaurentFace.nonneg {τ : Finset ι} {a : ι → ℤ} (h : LaurentFace K τ a) {v : ι}
    (hv : v ∉ τ) : 0 ≤ a v := by
  by_contra! hlt
  exact hv (h.1 (mem_negSupport.mpr hlt))

theorem LaurentFace.support_shiftExp_mem {τ : Finset ι} {a : ι → ℤ} (h : LaurentFace K τ a)
    (n : ℕ) :
    (shiftExp τ n a).support ∈ augFaces K := by
  refine augFaces_down _ h.2 _ fun v hv => ?_
  rw [Finsupp.mem_support_iff, shiftExp_apply] at hv
  rw [mem_union, mem_posSupport]
  by_contra! hcon
  rw [ite_eq_right hcon.2] at hv
  omega

variable {k : Type*} [Field k]

/-- The coefficients of a product with a power of the monomial of `ρ`. -/
theorem faceCoeff_prod_pow_smul (ρ : Finset ι) (n : ℕ) {e : ι →₀ ℕ} (he : e.support ∈ augFaces K)
    (m : K.StanleyReisnerRing k) :
    faceCoeff K e ((∏ v ∈ ρ, (X v : MvPolynomial ι k)) ^ n • m) =
      if ∀ v ∈ ρ, n ≤ e v then faceCoeff K (e - n • faceExp ρ) m else 0 := by
  classical
  obtain ⟨p, rfl⟩ := stanleyReisnerMk_surjective k K.faceIdeal m
  have h1 : (∏ v ∈ ρ, (X v : MvPolynomial ι k)) = monomial (faceExp ρ) 1 := by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod, support_faceExp]
    exact prod_congr rfl fun v hv => by rw [faceExp_apply, ite_eq_left hv, pow_one]
  have h2 : (∏ v ∈ ρ, (X v : MvPolynomial ι k)) ^ n • stanleyReisnerMk k K.faceIdeal p =
      stanleyReisnerMk k K.faceIdeal (monomial (n • faceExp ρ) 1 * p) := by
    rw [h1, monomial_pow, one_pow, map_mul, stanleyReisnerMk_def]
    rfl
  have h3 : n • faceExp ρ ≤ e ↔ ∀ v ∈ ρ, n ≤ e v := by
    refine ⟨fun h v hv => ?_, fun h v => ?_⟩
    · have := h v
      rwa [Finsupp.smul_apply, faceExp_apply, ite_eq_left hv, smul_eq_mul, mul_one] at this
    · rw [Finsupp.smul_apply, faceExp_apply]
      split_ifs with hv
      · rw [smul_eq_mul, mul_one]
        exact h v hv
      · simp
  rw [h2, faceCoeff_mk he, coeff_monomial_mul', one_mul]
  refine (if_congr h3 ?_ rfl)
  exact (faceCoeff_mk (augFaces_down _ he _ Finsupp.support_tsub) p).symm

/-! ### The coefficients of a fraction -/

open scoped Classical in
/-- The coefficient of `x^a` in the fraction `m / (x^τ)^n`. -/
def fracCoeff (K : PreAbstractSimplicialComplex ι) (τ : Finset ι) (a : ι → ℤ) (n : ℕ) :
    K.StanleyReisnerRing k →ₗ[k] k :=
  if LaurentFace K τ a ∧ ∀ v ∈ τ, 0 ≤ a v + n then faceCoeff K (shiftExp τ n a) else 0

theorem fracCoeff_of_pos {τ : Finset ι} {a : ι → ℤ} {n : ℕ} (h : LaurentFace K τ a)
    (h' : ∀ v ∈ τ, 0 ≤ a v + n) : fracCoeff (k := k) K τ a n = faceCoeff K (shiftExp τ n a) :=
  ite_eq_left ⟨h, h'⟩

theorem fracCoeff_of_neg {τ : Finset ι} {a : ι → ℤ} {n : ℕ}
    (h : ¬ (LaurentFace K τ a ∧ ∀ v ∈ τ, 0 ≤ a v + n)) : fracCoeff (k := k) K τ a n = 0 :=
  ite_eq_right h

theorem fracCoeff_add_pow (τ : Finset ι) (a : ι → ℤ) (n c : ℕ) (m : K.StanleyReisnerRing k) :
    fracCoeff K τ a (n + c) ((∏ v ∈ τ, (X v : MvPolynomial ι k)) ^ c • m) =
      fracCoeff K τ a n m := by
  by_cases h : LaurentFace K τ a
  swap
  · rw [fracCoeff_of_neg fun h' => h h'.1, fracCoeff_of_neg fun h' => h h'.1]
    rfl
  by_cases h1 : ∀ v ∈ τ, 0 ≤ a v + n
  · rw [fracCoeff_of_pos h h1, fracCoeff_of_pos h fun v hv => by have := h1 v hv; push_cast; omega,
      faceCoeff_prod_pow_smul τ c (h.support_shiftExp_mem _), ite_eq_left]
    · refine congrArg (fun e => faceCoeff K e m) (Finsupp.ext fun v => ?_)
      rw [Finsupp.tsub_apply, Finsupp.smul_apply, faceExp_apply, shiftExp_apply, shiftExp_apply]
      split_ifs with hv
      · have := h1 v hv
        push_cast
        rw [smul_eq_mul, mul_one]
        omega
      · simp
    · intro v hv
      have := h1 v hv
      rw [shiftExp_apply, ite_eq_left hv]
      push_cast
      omega
  · rw [fracCoeff_of_neg fun h' => h1 h'.2]
    by_cases h2 : ∀ v ∈ τ, 0 ≤ a v + (n + c : ℕ)
    · rw [fracCoeff_of_pos h h2, faceCoeff_prod_pow_smul τ c (h.support_shiftExp_mem _),
        ite_eq_right]
      · rfl
      · push Not at h1 ⊢
        obtain ⟨v, hv, hlt⟩ := h1
        refine ⟨v, hv, ?_⟩
        have := h2 v hv
        rw [shiftExp_apply, ite_eq_left hv]
        push_cast at this ⊢
        omega
    · rw [fracCoeff_of_neg fun h' => h2 h'.2]
      rfl

theorem fracCoeff_congr {τ : Finset ι} (a : ι → ℤ) {n n' : ℕ} {m m' : K.StanleyReisnerRing k}
    (h : frac (X : ι → MvPolynomial ι k) τ n m = frac X τ n' m') :
    fracCoeff K τ a n m = fracCoeff K τ a n' m' := by
  obtain ⟨c, hc⟩ := (frac_eq_iff _).mp h
  rw [← fracCoeff_add_pow τ a n (c + n') m, hc, ← fracCoeff_add_pow τ a n' (c + n) m']
  congr 2
  omega

/-! ### The coefficients of an element of the localization -/

/-- The coefficient of the Laurent monomial `x^a` as a functional on the localization of the face
ring at `x^τ`. It is zero if this monomial does not occur in the localization. -/
def laurentCoeff (K : PreAbstractSimplicialComplex ι) (τ : Finset ι) (a : ι → ℤ) :
    CechModule (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) τ →ₗ[k] k where
  toFun y := fracCoeff K τ a (exists_eq_frac _ y).choose (exists_eq_frac _ y).choose_spec.choose
  map_add' y z := by
    have hy := (exists_eq_frac _ y).choose_spec.choose_spec
    have hz := (exists_eq_frac _ z).choose_spec.choose_spec
    have hyz := (exists_eq_frac _ (y + z)).choose_spec.choose_spec
    generalize (exists_eq_frac _ y).choose_spec.choose = m₁ at hy ⊢
    generalize (exists_eq_frac _ z).choose_spec.choose = m₂ at hz ⊢
    generalize (exists_eq_frac _ (y + z)).choose_spec.choose = m₃ at hyz ⊢
    generalize (exists_eq_frac _ y).choose = n₁ at hy ⊢
    generalize (exists_eq_frac _ z).choose = n₂ at hz ⊢
    generalize (exists_eq_frac _ (y + z)).choose = n₃ at hyz ⊢
    rw [← fracCoeff_add_pow τ a n₁ n₂ m₁, ← fracCoeff_add_pow τ a n₂ n₁ m₂, add_comm n₂ n₁,
      ← map_add]
    refine fracCoeff_congr a (hyz.symm.trans ?_)
    rw [frac_add, frac_add_pow, add_comm n₁ n₂, frac_add_pow, ← hy, ← hz]
  map_smul' c y := by
    have hy := (exists_eq_frac _ y).choose_spec.choose_spec
    have hyz := (exists_eq_frac _ (c • y)).choose_spec.choose_spec
    generalize (exists_eq_frac _ y).choose_spec.choose = m₁ at hy ⊢
    generalize (exists_eq_frac _ (c • y)).choose_spec.choose = m₃ at hyz ⊢
    generalize (exists_eq_frac _ y).choose = n₁ at hy ⊢
    generalize (exists_eq_frac _ (c • y)).choose = n₃ at hyz ⊢
    rw [RingHom.id_apply, ← map_smul]
    refine fracCoeff_congr a (hyz.symm.trans ?_)
    rw [← algebraMap_smul (MvPolynomial ι k) c m₁, frac_smul, algebraMap_smul, ← hy]

theorem laurentCoeff_frac (τ : Finset ι) (a : ι → ℤ) (n : ℕ) (m : K.StanleyReisnerRing k) :
    laurentCoeff K τ a (frac X τ n m) = fracCoeff K τ a n m :=
  fracCoeff_congr a (exists_eq_frac _ (frac X τ n m)).choose_spec.choose_spec.symm

theorem laurentCoeff_of_not {τ : Finset ι} {a : ι → ℤ} (h : ¬ LaurentFace K τ a)
    (y : CechModule (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) τ) :
    laurentCoeff K τ a y = 0 := by
  obtain ⟨n, m, rfl⟩ := exists_eq_frac _ y
  rw [laurentCoeff_frac, fracCoeff_of_neg fun h' => h h'.1]
  rfl

omit [Fintype ι] in
/-- The exponent `e - n · 1_τ`. -/
theorem laurentFace_sub {τ : Finset ι} {e : ι →₀ ℕ} [Fintype ι] (he : e.support ∪ τ ∈ augFaces K)
    (n : ℕ) : LaurentFace K τ fun v => (e v : ℤ) - if v ∈ τ then (n : ℤ) else 0 := by
  constructor
  · intro v hv
    rw [mem_negSupport] at hv
    by_contra h
    rw [ite_eq_right h] at hv
    omega
  · refine augFaces_down _ he _ (union_subset (fun v hv => ?_) subset_union_right)
    rw [mem_posSupport] at hv
    rw [mem_union, Finsupp.mem_support_iff]
    by_contra! h
    rw [ite_eq_right h.2, h.1] at hv
    omega

/-- An element of the localization is determined by its coefficients. -/
theorem eq_zero_of_forall_laurentCoeff {τ : Finset ι}
    {y : CechModule (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) τ}
    (h : ∀ a, LaurentFace K τ a → laurentCoeff K τ a y = 0) : y = 0 := by
  obtain ⟨n, m, rfl⟩ := exists_eq_frac _ y
  rw [← frac_zero _ τ 0, frac_eq_iff]
  refine ⟨1, ?_⟩
  rw [smul_zero]
  refine eq_of_forall_faceCoeff fun e he => ?_
  rw [map_zero, faceCoeff_prod_pow_smul τ _ he]
  split_ifs with h1
  swap
  · rfl
  set e' := e - (1 + 0) • faceExp τ with he'
  have hτ : τ ⊆ e.support := fun v hv => Finsupp.mem_support_iff.mpr (by have := h1 v hv; omega)
  have h2 := laurentFace_sub (τ := τ) (e := e')
    (augFaces_down _ he _ (union_subset Finsupp.support_tsub hτ)) n
  have h3 := h _ h2
  rw [laurentCoeff_frac, fracCoeff_of_pos h2 fun v hv => by simp [hv]] at h3
  refine (congrArg (fun e => faceCoeff K e m) (Finsupp.ext fun v => ?_)).trans h3
  rw [shiftExp_apply]
  split_ifs <;> simp

/-- Finitely many coefficients can be prescribed. -/
theorem exists_laurentCoeff_eq (τ : Finset ι) (φ : (ι → ℤ) → k) (hφ : (Function.support φ).Finite) :
    ∃ y : CechModule (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) τ,
      ∀ a, LaurentFace K τ a → laurentCoeff K τ a y = φ a := by
  -- A common denominator.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ a, φ a ≠ 0 → ∀ v, 0 ≤ a v + n := by
    refine ⟨∑ a ∈ hφ.toFinset, ∑ v, (a v).natAbs, fun a ha v => ?_⟩
    have h1 : (a v).natAbs ≤ ∑ v, (a v).natAbs :=
      single_le_sum (f := fun v => (a v).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ v)
    have h2 : ∑ v, (a v).natAbs ≤ ∑ a ∈ hφ.toFinset, ∑ v, (a v).natAbs :=
      single_le_sum (f := fun a : ι → ℤ => ∑ v, (a v).natAbs) (fun _ _ => Nat.zero_le _)
        (hφ.mem_toFinset.mpr ha)
    omega
  let u : (ι →₀ ℕ) → ι → ℤ := fun e v => (e v : ℤ) - if v ∈ τ then (n : ℤ) else 0
  have hu : Function.Injective u := fun e e' h => Finsupp.ext fun v => by
    have := congrFun h v
    simp only [u] at this
    omega
  obtain ⟨m, hm⟩ := exists_faceCoeff_eq (K := K) (fun e => φ (u e)) (hφ.preimage hu.injOn)
  refine ⟨frac X τ n m, fun a ha => ?_⟩
  rw [laurentCoeff_frac]
  by_cases h1 : ∀ v ∈ τ, 0 ≤ a v + n
  · rw [fracCoeff_of_pos ha h1, hm _ (ha.support_shiftExp_mem n)]
    congr 1
    funext v
    simp only [u, shiftExp_apply]
    split_ifs with hv
    · have := h1 v hv
      omega
    · have := ha.nonneg hv
      omega
  · rw [fracCoeff_of_neg fun h => h1 h.2]
    by_contra h2
    exact h1 fun v _ => hn a (Ne.symm h2) v

/-- Only finitely many coefficients are not zero. -/
theorem finite_support_laurentCoeff {τ : Finset ι}
    (y : CechModule (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) τ) :
    {a | laurentCoeff K τ a y ≠ 0}.Finite := by
  obtain ⟨n, m, rfl⟩ := exists_eq_frac _ y
  refine ((finite_support_faceCoeff m).image
    fun e v => (e v : ℤ) - if v ∈ τ then (n : ℤ) else 0).subset fun a ha => ?_
  rw [Set.mem_ofPred_eq, laurentCoeff_frac] at ha
  by_cases h : LaurentFace K τ a ∧ ∀ v ∈ τ, 0 ≤ a v + n
  · rw [fracCoeff_of_pos h.1 h.2] at ha
    refine ⟨_, ⟨h.1.support_shiftExp_mem n, ha⟩, funext fun v => ?_⟩
    dsimp only
    rw [shiftExp_apply]
    split_ifs with hv
    · have := h.2 v hv
      omega
    · have := h.1.nonneg hv
      omega
  · rw [fracCoeff_of_neg h] at ha
    exact absurd rfl ha

/-! ### The Čech complex on coefficients -/

theorem LaurentFace.mono {σ τ : Finset ι} {a : ι → ℤ} (h : LaurentFace K τ a) (hσ : σ ⊆ τ)
    (ha : negSupport a ⊆ σ) : LaurentFace K σ a :=
  ⟨ha, augFaces_down _ h.2 _ (union_subset_union_right hσ)⟩

/-- The coefficients of the image of an element of `k[K]_σ` in `k[K]_τ`. -/
theorem laurentCoeff_cechRestrict {σ τ : Finset ι} (hσ : σ ⊆ τ) {a : ι → ℤ}
    (ha : LaurentFace K τ a)
    (y : CechModule (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) σ) :
    laurentCoeff K τ a (cechRestrict X _ hσ y) =
      if negSupport a ⊆ σ then laurentCoeff K σ a y else 0 := by
  obtain ⟨n, m, rfl⟩ := exists_eq_frac _ y
  rw [cechRestrict_frac, laurentCoeff_frac, laurentCoeff_frac]
  split_ifs with h1
  · have h2 := ha.mono hσ h1
    by_cases h3 : ∀ v ∈ σ, 0 ≤ a v + n
    · have h4 : ∀ v ∈ τ, 0 ≤ a v + n := fun v hv => by
        by_cases hvσ : v ∈ σ
        · exact h3 v hvσ
        · have := h2.nonneg hvσ
          omega
      rw [fracCoeff_of_pos h2 h3, fracCoeff_of_pos ha h4,
        faceCoeff_prod_pow_smul _ _ (ha.support_shiftExp_mem n), ite_eq_left]
      · refine congrArg (fun e => faceCoeff K e m) (Finsupp.ext fun v => ?_)
        rw [Finsupp.tsub_apply, Finsupp.smul_apply, faceExp_apply, shiftExp_apply, shiftExp_apply]
        by_cases hvσ : v ∈ σ
        · simp [hvσ, hσ hvσ]
        · by_cases hvτ : v ∈ τ
          · have := h2.nonneg hvσ
            simp [hvσ, hvτ]
            omega
          · simp [hvσ, hvτ]
      · intro v hv
        obtain ⟨hvτ, hvσ⟩ := mem_sdiff.mp hv
        have := h2.nonneg hvσ
        rw [shiftExp_apply, ite_eq_left hvτ]
        omega
    · rw [fracCoeff_of_neg fun h => h3 h.2, fracCoeff_of_neg fun h => h3 fun v hv => h.2 v (hσ hv)]
      rfl
  · obtain ⟨v, hv, hvσ⟩ := not_subset.mp h1
    have hvτ := ha.1 hv
    rw [mem_negSupport] at hv
    by_cases h4 : ∀ v ∈ τ, 0 ≤ a v + n
    · rw [fracCoeff_of_pos ha h4, faceCoeff_prod_pow_smul _ _ (ha.support_shiftExp_mem n),
        ite_eq_right]
      intro h
      have h5 := h v (mem_sdiff.mpr ⟨hvτ, hvσ⟩)
      have := h4 v hvτ
      rw [shiftExp_apply, ite_eq_left hvτ] at h5
      omega
    · rw [fracCoeff_of_neg fun h => h4 h.2]
      rfl

end General

section Order

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {K : PreAbstractSimplicialComplex ι} {k : Type*}
  [Field k]

theorem laurentCoeff_sgn_smul (τ σ : Finset ι) (a : ι → ℤ) (v : ι)
    (y : CechModule (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) τ) :
    laurentCoeff K τ a (sgn (MvPolynomial ι k) σ v • y) = sgn k σ v * laurentCoeff K τ a y := by
  have h : sgn (MvPolynomial ι k) σ v = algebraMap k (MvPolynomial ι k) (sgn k σ v) := by
    rw [sgn, sgn, map_pow, map_neg, map_one]
  rw [h, algebraMap_smul, map_smul, smul_eq_mul]

/-- **The differential of the Čech complex on coefficients.** The coefficient of `x^a` in `(δ f)(τ)`
is the sum of `±` the coefficients of `x^a` in `f(τ ∖ v)`, for the vertices `v` of `τ` with
`a_v ≥ 0`. -/
theorem laurentCoeff_cechDiff
    (f : ∀ τ, CechModule (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) τ) {τ : Finset ι}
    {a : ι → ℤ} (ha : LaurentFace K τ a) :
    laurentCoeff K τ a (cechDiff X _ f τ) =
      ∑ v ∈ τ \ negSupport a, sgn k τ v * laurentCoeff K (τ.erase v) a (f (τ.erase v)) := by
  rw [cechDiff_apply, map_sum, ← filter_notMem_eq_sdiff, sum_filter]
  refine sum_congr rfl fun v hv => ?_
  rw [laurentCoeff_sgn_smul, laurentCoeff_cechRestrict _ ha, mul_ite, mul_zero]
  refine if_congr ?_ rfl rfl
  rw [subset_erase, and_iff_right ha.1]

end Order

end TopComb.FaceRingLocalCohomology
