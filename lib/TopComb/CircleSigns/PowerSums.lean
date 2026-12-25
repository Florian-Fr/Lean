module

public import TauCeti.RingTheory.PowerSeries.Log
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.NewtonPolynomial
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section

/-!
# Power sums of a monic polynomial

Let `P = Tʳ + c₁ Tʳ⁻¹ + … + c_r` be a monic polynomial over a commutative ring `A`. Over an
extension of `A` it is a product `∏ (T + aᵢ)`; the coefficients `cᵢ` are the elementary symmetric
functions of the `aᵢ`. The power sums `s_k = ∑ aᵢᵏ` are integral polynomials in the coefficients,
the Newton polynomials.

* `TopComb.CircleSigns.powerSum P k`: the power sum `s_k`;
* `powerSum_mul`: `s_k(P Q) = s_k(P) + s_k(Q)`;
* `powerSum_taylor`: `s_k(P(T + a)) = ∑ᵢ binom(k, i) s_i(P) aᵏ⁻ⁱ`;
* `prod_nilEval`: `∏ f(aᵢ) = exp (∑_k ℓ_k s_k)`, `log f = ∑ ℓ_k xᵏ`, for nilpotent `aᵢ`;
* `eval_eq_exp`: if the `cᵢ` are nilpotent and `x` is invertible, then
  `P(x) = xʳ exp (∑_{k ≥ 1} (-1)ᵏ⁻¹ s_k / (k xᵏ))`.
-/

noncomputable section

open Polynomial Module TauCeti

namespace TopComb.CircleSigns

universe u

/-! ### Linear factors over an extension -/

/-- A monic polynomial is a product of factors `T + a` over an extension of the ring. -/
theorem exists_eq_prod_X_add_C {A : Type u} [CommRing A] {P : A[X]} (hP : P.Monic) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B), Function.Injective (algebraMap A B) ∧
      ∃ s : Multiset B, P.map (algebraMap A B) = (s.map fun a ↦ X + C a).prod := by
  induction hn : P.natDegree generalizing A with
  | zero =>
    exact ⟨A, _, Algebra.id A, fun _ _ h ↦ h, 0, by
      rw [hP.natDegree_eq_zero.1 hn]; simp⟩
  | succ n ih =>
    have : Nontrivial A := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      rw [Subsingleton.elim P 0, natDegree_zero] at hn
      omega
    have hinj : Function.Injective (algebraMap A (AdjoinRoot P)) := by
      have h1 : Module.Free A (AdjoinRoot P) := hP.free_adjoinRoot
      have h2 : Nontrivial (AdjoinRoot P) := (AdjoinRoot.nontrivial_iff_of_monic hP).2
        (natDegree_pos_iff_degree_pos.1 (by omega))
      exact FaithfulSMul.algebraMap_injective A (AdjoinRoot P)
    let ρ := AdjoinRoot.root P
    let P' := P.map (algebraMap A (AdjoinRoot P))
    have hP' : P'.Monic := hP.map _
    have hnt : Nontrivial (AdjoinRoot P) := hinj.nontrivial
    have hroot : P'.IsRoot ρ := AdjoinRoot.isRoot_root P
    obtain ⟨R, hR⟩ := dvd_iff_isRoot.2 hroot
    have hRm : R.Monic := (monic_X_sub_C ρ).of_mul_monic_left (hR ▸ hP')
    have hRn : R.natDegree = n := by
      have h := congrArg natDegree hR
      rw [(monic_X_sub_C ρ).natDegree_mul hRm, natDegree_X_sub_C, hP.natDegree_map, hn] at h
      omega
    obtain ⟨B, _, _, hB, s, hs⟩ := ih hRm hRn
    let _ : Algebra A B :=
      ((algebraMap (AdjoinRoot P) B).comp (algebraMap A (AdjoinRoot P))).toAlgebra
    refine ⟨B, _, inferInstance, hB.comp hinj, algebraMap (AdjoinRoot P) B (-ρ) ::ₘ s, ?_⟩
    change P.map ((algebraMap (AdjoinRoot P) B).comp (algebraMap A (AdjoinRoot P))) = _
    rw [← Polynomial.map_map, Multiset.map_cons, Multiset.prod_cons, ← hs]
    change P'.map _ = _
    rw [hR, Polynomial.map_mul]
    simp [sub_eq_add_neg]

/-! ### Power sums -/

variable {A : Type u} [CommRing A]

/-- The **power sum** `s_k = ∑ aᵢᵏ` of a monic polynomial `P = ∏ (T + aᵢ)`, as a polynomial in the
coefficients of `P`. -/
def powerSum (P : A[X]) (k : ℕ) : A :=
  MvPolynomial.aeval (fun j : Fin P.natDegree ↦ P.coeff (P.natDegree - (j + 1)))
    (newtonMvPolynomial ℤ P.natDegree k)

theorem monic_prod (s : Multiset A) : (s.map fun a ↦ X + C a).prod.Monic :=
  monic_multiset_prod_of_monic _ _ fun a _ ↦ monic_X_add_C a

theorem natDegree_prod [Nontrivial A] (s : Multiset A) :
    (s.map fun a ↦ X + C a).prod.natDegree = s.card := by
  rw [natDegree_multiset_prod_of_monic _ fun f hf ↦ ?_, Multiset.map_map]
  · simp
  · obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hf
    exact monic_X_add_C a

theorem powerSum_prod [Nontrivial A] (s : Multiset A) (k : ℕ) :
    powerSum (s.map fun a ↦ X + C a).prod k = (s.map (· ^ k)).sum := by
  have hn : (s.map fun a ↦ X + C a).prod.natDegree = s.card := natDegree_prod s
  rw [powerSum, ← Multiset.aeval_esymm_newtonMvPolynomial (R := ℤ) s hn.symm]
  congr 1
  refine congrArg _ (_root_.funext fun j ↦ ?_)
  have hj := j.2
  rw [Multiset.prod_X_add_C_coeff s (by omega)]
  congr 1
  omega

/-- Power sums are compatible with homomorphisms of rings. -/
theorem powerSum_map {B : Type*} [CommRing B] [Nontrivial B] (φ : A →+* B) {P : A[X]}
    (hP : P.Monic) (k : ℕ) : powerSum (P.map φ) k = φ (powerSum P k) := by
  have hn : (P.map φ).natDegree = P.natDegree := hP.natDegree_map φ
  rw [powerSum, powerSum]
  generalize (P.map φ).natDegree = n at hn
  subst hn
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
  simp only [coeff_map]
  congr 1
  exact RingHom.ext_int _ _

/-- Identities between power sums may be checked over an extension with linear factors. -/
theorem exists_powerSum [Nontrivial A] {P : A[X]} (hP : P.Monic) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Nontrivial B) (_ : Algebra A B),
      Function.Injective (algebraMap A B) ∧ ∃ s : Multiset B, s.card = P.natDegree ∧
        P.map (algebraMap A B) = (s.map fun a ↦ X + C a).prod ∧
        ∀ k, algebraMap A B (powerSum P k) = (s.map (· ^ k)).sum := by
  obtain ⟨B, _, _, hB, s, hs⟩ := exists_eq_prod_X_add_C hP
  have : Nontrivial B := hB.nontrivial
  refine ⟨B, _, this, _, hB, s, ?_, hs, fun k ↦ ?_⟩
  · rw [← hP.natDegree_map (algebraMap A B), hs, natDegree_prod]
  · rw [← powerSum_map _ hP, hs, powerSum_prod]

theorem powerSum_zero [Nontrivial A] {P : A[X]} (hP : P.Monic) : powerSum P 0 = P.natDegree := by
  obtain ⟨B, _, _, _, hB, s, hc, -, hk⟩ := exists_powerSum hP
  refine hB ?_
  rw [hk, map_natCast, ← hc]
  simp

/-- The first power sum is the first coefficient `c₁`. -/
theorem powerSum_one [Nontrivial A] {P : A[X]} (hP : P.Monic) : powerSum P 1 = P.nextCoeff := by
  obtain ⟨B, _, _, _, hB, s, -, hs, hk⟩ := exists_powerSum hP
  refine hB ?_
  have h1 : (P.map (algebraMap A B)).nextCoeff = algebraMap A B P.nextCoeff := by
    rw [nextCoeff, nextCoeff, hP.natDegree_map]
    split_ifs
    · rw [map_zero]
    · rw [coeff_map]
  rw [hk, ← h1, hs, Monic.nextCoeff_multiset_prod _ _ fun a _ ↦ monic_X_add_C a]
  simp

theorem powerSum_X_add_C [Nontrivial A] (a : A) (k : ℕ) : powerSum (X + C a) k = a ^ k := by
  simpa using powerSum_prod {a} k

/-- **Power sums are additive** for products of monic polynomials. -/
theorem powerSum_mul {P Q : A[X]} (hP : P.Monic) (hQ : Q.Monic) (k : ℕ) :
    powerSum (P * Q) k = powerSum P k + powerSum Q k := by
  nontriviality A
  obtain ⟨B, _, _, _, hB, s, -, hs, hsk⟩ := exists_powerSum hP
  have hQ' : (Q.map (algebraMap A B)).Monic := hQ.map _
  obtain ⟨B', _, _, _, hB', t, -, ht, htk⟩ := exists_powerSum hQ'
  let φ := (algebraMap B B').comp (algebraMap A B)
  have hP1 : P.map φ = ((s.map (algebraMap B B')).map fun a ↦ X + C a).prod := by
    rw [← Polynomial.map_map, hs, ← coe_mapRingHom, map_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    simp
  have hQ1 : Q.map φ = (t.map fun a ↦ X + C a).prod := by rw [← Polynomial.map_map, ht]
  refine (hB'.comp hB : Function.Injective φ) ?_
  change φ _ = φ _
  rw [map_add, ← powerSum_map φ (hP.mul hQ), ← powerSum_map φ hP, ← powerSum_map φ hQ,
    Polynomial.map_mul, hP1, hQ1, ← Multiset.prod_add, ← Multiset.map_add, powerSum_prod,
    powerSum_prod, powerSum_prod, Multiset.map_add, Multiset.sum_add]

theorem sum_add_pow (s : Multiset A) (a : A) (k : ℕ) :
    (s.map fun b ↦ (b + a) ^ k).sum =
      ∑ i ∈ Finset.range (k + 1), k.choose i * (s.map (· ^ i)).sum * a ^ (k - i) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, mul_add, add_mul,
      Finset.sum_add_distrib]
    congr 1
    rw [add_pow]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem monic_taylor {P : A[X]} (hP : P.Monic) (a : A) : (taylor a P).Monic := by
  rw [Monic, leadingCoeff_taylor, hP.leadingCoeff]

/-- The translation `T ↦ T + a` replaces the factors `T + b` by `T + (b + a)`. -/
theorem map_taylor_eq_prod {B : Type*} [CommRing B] (φ : A →+* B) {P : A[X]} {s : Multiset B}
    (hs : P.map φ = (s.map fun a ↦ X + C a).prod) (a : A) :
    (taylor a P).map φ = ((s.map (· + φ a)).map fun a ↦ X + C a).prod := by
  rw [taylor_apply, Polynomial.map_comp, hs, multiset_prod_comp, Multiset.map_map, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun b _ ↦ ?_)
  simp [add_assoc, add_comm (C b)]

/-- **Power sums after a translation** `T ↦ T + a`. -/
theorem powerSum_taylor {P : A[X]} (hP : P.Monic) (a : A) (k : ℕ) :
    powerSum (taylor a P) k =
      ∑ i ∈ Finset.range (k + 1), k.choose i * powerSum P i * a ^ (k - i) := by
  nontriviality A
  obtain ⟨B, _, _, _, hB, s, -, hs, hk⟩ := exists_powerSum hP
  refine hB ?_
  rw [← powerSum_map _ (monic_taylor hP a), map_taylor_eq_prod _ hs, powerSum_prod, map_sum]
  simp only [map_mul, hk, map_natCast, map_pow]
  rw [Multiset.map_map]
  exact sum_add_pow s _ k

/-! ### Power series at nilpotent elements -/

section Nilpotent

variable [Algebra ℚ A]

/-- The value `f(a) = ∑ fᵢ aⁱ` of a power series at a nilpotent element. -/
def nilEval (a : A) (f : PowerSeries A) : A :=
  PowerSeries.constantCoeff (f.subst (PowerSeries.C a))

omit [Algebra ℚ A] in
theorem hasSubst_C {a : A} (ha : IsNilpotent a) :
    PowerSeries.HasSubst (PowerSeries.C a : PowerSeries A) := by
  have h : MvPowerSeries.constantCoeff (PowerSeries.C a : PowerSeries A) = a :=
    PowerSeries.constantCoeff_C a
  rwa [PowerSeries.HasSubst, h]

omit [Algebra ℚ A] in
theorem nilEval_eq_sum {a : A} (f : PowerSeries A) {D : ℕ} (hD : a ^ D = 0) :
    nilEval a f = ∑ i ∈ Finset.range D, PowerSeries.coeff i f * a ^ i := by
  have h := PowerSeries.constantCoeff_subst (hasSubst_C ⟨D, hD⟩) f
  refine h.trans ?_
  have h2 (d : ℕ) : MvPowerSeries.constantCoeff ((PowerSeries.C a : PowerSeries A) ^ d) =
      a ^ d := by
    rw [← map_pow]
    exact PowerSeries.constantCoeff_C _
  simp only [h2, smul_eq_mul]
  refine finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hiD
  exact hi (by dsimp only; rw [pow_eq_zero_of_le (not_lt.1 hiD) hD, mul_zero])

omit [Algebra ℚ A] in
theorem nilEval_mul {a : A} (ha : IsNilpotent a) (f g : PowerSeries A) :
    nilEval a (f * g) = nilEval a f * nilEval a g := by
  rw [nilEval, PowerSeries.subst_mul (hasSubst_C ha), map_mul]
  rfl

theorem nilEval_exp {a : A} (ha : IsNilpotent a) :
    nilEval a (PowerSeries.exp A) = IsNilpotent.exp a := by
  obtain ⟨D, hD⟩ := ha
  rw [nilEval_eq_sum _ hD, IsNilpotent.exp_eq_sum hD]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PowerSeries.coeff_exp, one_div, Algebra.smul_def]

omit [Algebra ℚ A] in
theorem isNilpotent_nilEval {a : A} (ha : IsNilpotent a) {f : PowerSeries A}
    (hf : PowerSeries.constantCoeff f = 0) : IsNilpotent (nilEval a f) := by
  obtain ⟨D, hD⟩ := ha
  rw [nilEval_eq_sum _ hD]
  refine isNilpotent_sum fun i _ ↦ ?_
  rcases eq_or_ne i 0 with rfl | hi
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hf, zero_mul]
    exact .zero
  · exact ((Commute.all _ _).isNilpotent_mul_left ((IsNilpotent.pow_iff_pos hi).2 ⟨D, hD⟩))

omit [Algebra ℚ A] in
theorem nilEval_subst {a : A} (ha : IsNilpotent a) (f : PowerSeries A) {g : PowerSeries A}
    (hg : PowerSeries.constantCoeff g = 0) :
    nilEval a (f.subst g) = nilEval (nilEval a g) f := by
  have h1 := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  have h2 := isNilpotent_nilEval ha hg
  have h3 := h1.comp (hasSubst_C ha)
  rw [PowerSeries.coe_substAlgHom] at h3
  rw [nilEval, PowerSeries.subst_comp_subst_apply h1 (hasSubst_C ha), nilEval]
  refine (PowerSeries.constantCoeff_subst h3 f).trans
    (Eq.trans ?_ (PowerSeries.constantCoeff_subst (hasSubst_C h2) f).symm)
  refine finsum_congr fun d ↦ ?_
  rw [map_pow, map_pow]
  congr 2

/-- `f(a) = exp((log f)(a))` for a power series with constant term 1. -/
theorem nilEval_eq_exp {a : A} (ha : IsNilpotent a) {f : PowerSeries A}
    (hf : PowerSeries.constantCoeff f = 1) :
    nilEval a f = IsNilpotent.exp (nilEval a (PowerSeries.logOf f)) := by
  have h := PowerSeries.constantCoeff_logOf hf
  rw [← nilEval_exp (isNilpotent_nilEval ha h), ← nilEval_subst ha _ h,
    PowerSeries.subst_exp_logOf hf]

/-- The exponential turns finite sums of nilpotent elements into products. -/
theorem exp_multiset_sum (s : Multiset A) (hs : ∀ a ∈ s, IsNilpotent a) :
    IsNilpotent s.sum ∧ IsNilpotent.exp s.sum = (s.map IsNilpotent.exp).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [IsNilpotent.exp_zero]
  | cons a s ih =>
    obtain ⟨h1, h2⟩ := ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
    have h3 := hs a (Multiset.mem_cons_self a s)
    rw [Multiset.sum_cons, Multiset.map_cons, Multiset.prod_cons,
      IsNilpotent.exp_add_of_commute (Commute.all _ _) h3 h1, h2]
    exact ⟨(Commute.all _ _).isNilpotent_add h3 h1, rfl⟩

omit [Algebra ℚ A] in
/-- The nilpotent elements of a finite family have a common exponent. -/
theorem exists_pow_eq_zero (s : Multiset A) (hs : ∀ a ∈ s, IsNilpotent a) :
    ∃ D : ℕ, ∀ a ∈ s, a ^ D = 0 := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a s ih =>
    obtain ⟨D, hD⟩ := ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
    obtain ⟨D', hD'⟩ := hs a (Multiset.mem_cons_self a s)
    refine ⟨max D D', fun b hb ↦ ?_⟩
    rcases Multiset.mem_cons.1 hb with rfl | hb
    · exact pow_eq_zero_of_le (le_max_right _ _) hD'
    · exact pow_eq_zero_of_le (le_max_left _ _) (hD b hb)

/-- **Multiplicative classes and power sums.** For nilpotent `aᵢ` and a power series `f` with
constant term 1, `∏ f(aᵢ) = exp (∑_k ℓ_k s_k)`, where `log f = ∑ ℓ_k xᵏ` and `s_k = ∑ aᵢᵏ`. -/
theorem prod_nilEval {s : Multiset A} (hs : ∀ a ∈ s, IsNilpotent a) {f : PowerSeries A}
    (hf : PowerSeries.constantCoeff f = 1) {D : ℕ} (hD : ∀ k ≥ D, (s.map (· ^ k)).sum = 0) :
    (s.map (nilEval · f)).prod = IsNilpotent.exp
      (∑ k ∈ Finset.range D, PowerSeries.coeff k (PowerSeries.logOf f) * (s.map (· ^ k)).sum) := by
  have h0 := PowerSeries.constantCoeff_logOf hf
  obtain ⟨D', hD'⟩ := exists_pow_eq_zero s hs
  have h1 (E : ℕ) (hE : D ≤ E) :
      ∑ k ∈ Finset.range D, PowerSeries.coeff k (PowerSeries.logOf f) * (s.map (· ^ k)).sum =
      ∑ k ∈ Finset.range E, PowerSeries.coeff k (PowerSeries.logOf f) * (s.map (· ^ k)).sum :=
    Finset.sum_subset (Finset.range_subset_range.2 hE) fun k _ hk ↦ by
      rw [hD k (not_lt.1 (Finset.mem_range.not.1 hk)), mul_zero]
  have h2 : (s.map (nilEval · (PowerSeries.logOf f))).sum =
      ∑ k ∈ Finset.range (max D D'),
        PowerSeries.coeff k (PowerSeries.logOf f) * (s.map (· ^ k)).sum := by
    simp only [← Multiset.sum_map_mul_left]
    rw [← Multiset.sum_map_sum]
    exact congrArg _ (Multiset.map_congr rfl fun a ha ↦
      nilEval_eq_sum _ (pow_eq_zero_of_le (le_max_right _ _) (hD' a ha)))
  rw [h1 _ (le_max_left D D'), ← h2, (exp_multiset_sum _ ?_).2, Multiset.map_map]
  · exact congrArg _ (Multiset.map_congr rfl fun a ha ↦ nilEval_eq_exp (hs a ha) hf)
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
    exact isNilpotent_nilEval (hs a ha) h0

omit [Algebra ℚ A] in
/-- If the coefficients `c₁, …, c_r` of `P = ∏ (T + aᵢ)` are nilpotent, so are the `aᵢ`. -/
theorem isNilpotent_of_mem [Nontrivial A] {s : Multiset A}
    (h : ∀ i < s.card, IsNilpotent ((s.map fun a ↦ X + C a).prod.coeff i)) {a : A} (ha : a ∈ s) :
    IsNilpotent a := by
  set P := (s.map fun a ↦ X + C a).prod
  have hP : P.Monic := monic_prod s
  have hn : P.natDegree = s.card := natDegree_prod s
  have h1 : IsNilpotent (P - X ^ s.card) := by
    refine Polynomial.isNilpotent_iff.2 fun i ↦ ?_
    rw [coeff_sub, coeff_X_pow]
    rcases lt_trichotomy i s.card with hi | rfl | hi
    · rw [ite_eq_right hi.ne, sub_zero]; exact h i hi
    · rw [ite_eq_left rfl, ← hn, hP.coeff_natDegree, sub_self]; exact .zero
    · rw [ite_eq_right hi.ne', sub_zero, coeff_eq_zero_of_natDegree_lt (hn ▸ hi)]; exact .zero
  have h2 := h1.map (evalRingHom (-a))
  have h3 : P.eval (-a) = 0 := by
    rw [eval_multiset_prod, Multiset.map_map]
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨a, ha, by simp⟩)
  rw [coe_evalRingHom, eval_sub, h3, zero_sub, eval_pow, eval_X, isNilpotent_neg_iff] at h2
  exact (isNilpotent_neg_iff).1 (IsNilpotent.of_pow h2)

omit [Algebra ℚ A] in
/-- The power sums of a polynomial with nilpotent coefficients are nilpotent. -/
theorem isNilpotent_powerSum [Nontrivial A] {P : A[X]} (hP : P.Monic)
    (h : ∀ i < P.natDegree, IsNilpotent (P.coeff i)) {k : ℕ} (hk : k ≠ 0) :
    IsNilpotent (powerSum P k) := by
  obtain ⟨B, _, _, _, hB, s, hc, hs, hsk⟩ := exists_powerSum hP
  have h1 (a : B) (ha : a ∈ s) : IsNilpotent a := isNilpotent_of_mem (fun i hi ↦ by
    rw [← hs, coeff_map]; exact (h i (hc ▸ hi)).map _) ha
  refine (IsNilpotent.map_iff hB).1 ?_
  rw [hsk]
  refine Multiset.sum_induction _ _ (fun a b ↦ (Commute.all a b).isNilpotent_add) .zero
    fun b hb ↦ ?_
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
  exact (IsNilpotent.pow_iff_pos hk).2 (h1 a ha)

/-- **The value of a monic polynomial through the power sums.** Let `P = Tʳ + c₁ Tʳ⁻¹ + … + c_r`
with nilpotent `cᵢ` and let `x y = 1`. Then
`P(x) = xʳ exp (∑_{k ≥ 1} (-1)ᵏ⁻¹ s_k yᵏ / k)`. -/
theorem eval_eq_exp [Nontrivial A] {P : A[X]} (hP : P.Monic)
    (h : ∀ i < P.natDegree, IsNilpotent (P.coeff i)) {x y : A} (hxy : x * y = 1) {D : ℕ}
    (hD : ∀ k ≥ D, powerSum P k = 0) :
    P.eval x = x ^ P.natDegree * IsNilpotent.exp
      (∑ k ∈ Finset.range D, (k : ℚ)⁻¹ • (-(-y) ^ k * powerSum P k)) := by
  obtain ⟨B, _, _, _, hB, s, hc, hs, hsk⟩ := exists_powerSum hP
  let _ : Algebra ℚ B := ((algebraMap A B).comp (algebraMap ℚ A)).toAlgebra
  have h1 (a : B) (ha : a ∈ s) : IsNilpotent a := isNilpotent_of_mem (fun i hi ↦ by
    rw [← hs, coeff_map]; exact (h i (hc ▸ hi)).map _) ha
  have hn : IsNilpotent (∑ k ∈ Finset.range D, (k : ℚ)⁻¹ • (-(-y) ^ k * powerSum P k)) := by
    refine isNilpotent_sum fun k _ ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · exact ((Commute.all _ _).isNilpotent_mul_left (isNilpotent_powerSum hP h hk)).smul _
  refine hB ?_
  let φ := algebraMap A B
  let f : PowerSeries B := 1 - PowerSeries.C (-φ y) * PowerSeries.X
  have hf : PowerSeries.constantCoeff f = 1 := by simp [f]
  have h2 := prod_nilEval h1 hf (D := D) fun k hk ↦ by rw [← hsk, hD k hk, map_zero]
  have h3 : φ (P.eval x) = (s.map fun a ↦ φ x + a).prod := by
    rw [← eval_map_apply, hs, eval_multiset_prod, Multiset.map_map]
    simp
  have h4 : (s.map fun a ↦ φ x + a).prod = φ x ^ s.card * (s.map (nilEval · f)).prod := by
    rw [← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
    refine congrArg _ (Multiset.map_congr rfl fun a ha ↦ ?_)
    have hyx : φ x * φ y = 1 := by rw [← map_mul, hxy, map_one]
    have h5 : nilEval a f = 1 + φ y * a := by
      obtain ⟨E, hE⟩ := h1 a ha
      rw [nilEval_eq_sum f (pow_eq_zero_of_le (Nat.le_add_left E 2) hE), add_comm 2 E,
        Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun i _ ↦ ?_]
      · simp [f, PowerSeries.coeff_one, add_comm]
      · simp [f, PowerSeries.coeff_one]
    rw [h5, mul_add, mul_one, ← mul_assoc, hyx, one_mul]
  rw [h3, h4, h2, hc, map_mul, map_pow, IsNilpotent.map_exp hn, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.logOf_one_sub_C_mul_X, PowerSeries.coeff_mk, ← hsk, map_rat_smul, map_mul,
    map_neg, map_pow, map_neg, smul_mul_assoc]

end Nilpotent

end TopComb.CircleSigns
