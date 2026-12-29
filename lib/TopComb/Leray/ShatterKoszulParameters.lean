module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RingTheory.Finiteness.Defs

/-!
# Linear parameters for squarefree support of bounded size

The Vandermonde forms span each coordinate restriction of size at most their number.
Modulo these forms and the products of any (t+1) distinct variables, every
monomial of degree greater than (t) vanishes. The resulting annihilator
criterion makes a finite polynomial module finite-dimensional over the field.
-/

@[expose] public section

noncomputable section
open MvPolynomial Finset
namespace TopComb.Leray.ShatterKoszul

variable {ι K : Type*} [Fintype ι] [Field K]

/-- Linear forms with coefficient (a_j^i). -/
def vandermondeForm {t : ℕ} (a : ι → K) (i : Fin t) : MvPolynomial ι K :=
  ∑ j, C (a j ^ (i : ℕ)) * X j

omit [Fintype ι] in
/-- These forms span all the coordinate restrictions of size at most (t). -/
theorem vandermonde_restrict_surjective {t : ℕ} {a : ι → K}
    (ha : Function.Injective a) (S : Finset ι) (hS : S.card ≤ t) (y : S → K) :
    ∃ c : Fin t → K, ∀ j : S, ∑ i, c i * a j ^ (i : ℕ) = y j := by
  classical
  have hδ : ∀ v : S, ∃ c : Fin t → K, ∀ j : S,
      ∑ i, c i * a j ^ (i : ℕ) = if v = j then 1 else 0 := by
    intro v
    refine ⟨fun i => (Lagrange.basis S a v).coeff i, ?_⟩
    intro j
    have hdeg : (Lagrange.basis S a v).natDegree < t := by
      have h1 := Lagrange.natDegree_basis (s := S) (v := a) ha.injOn v.2
      have h2 : 0 < S.card := Finset.card_pos.mpr ⟨v, v.2⟩
      omega
    have h := Polynomial.eval_eq_sum_range' hdeg (a j)
    rw [Finset.sum_range] at h
    rw [← h]
    split_ifs with hv
    · subst j
      exact Lagrange.eval_basis_self ha.injOn v.2
    · exact Lagrange.eval_basis_of_ne (fun h' => hv (Subtype.ext h')) j.2
  choose c hc using hδ
  refine ⟨fun i => ∑ v, y v * c v i, ?_⟩
  intro j
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hc]
  rw [Finset.sum_eq_single j]
  · simp
  · intro v _ hv
    simp [hv]
  · simp

/-- Distinct parameters are available over any infinite field. -/
theorem exists_vandermonde_restrict_surjective [Infinite K] (t : ℕ) :
    ∃ a : ι → K, Function.Injective a ∧
      ∀ (S : Finset ι), S.card ≤ t → ∀ y : S → K,
        ∃ c : Fin t → K, ∀ j : S, ∑ i, c i * a j ^ (i : ℕ) = y j := by
  let e : ι ↪ K := (Finite.equivFin ι).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding K))
  exact ⟨e, e.injective, fun S hS y => vandermonde_restrict_surjective e.injective S hS y⟩

/-- The ideal consisting of the chosen linear parameters and all squarefree monomials of
degree (t+1), and their polynomial combinations. -/
def parameterIdeal {t : ℕ} (a : ι → K) : Ideal (MvPolynomial ι K) :=
  Ideal.span (Set.range (vandermondeForm (t := t) a) ∪
    {p | ∃ S : Finset ι, S.card = t + 1 ∧ p = ∏ j ∈ S, X j})

theorem vandermondeForm_mem_parameterIdeal {t : ℕ} (a : ι → K) (i : Fin t) :
    vandermondeForm a i ∈ parameterIdeal (t := t) a :=
  Ideal.subset_span (Or.inl ⟨i, rfl⟩)

theorem squarefree_mem_parameterIdeal {t : ℕ} (a : ι → K) (S : Finset ι)
    (hS : S.card = t + 1) : ∏ j ∈ S, X j ∈ parameterIdeal (t := t) a :=
  Ideal.subset_span (Or.inr ⟨S, hS, rfl⟩)

/-- A variable in a small support can be expressed, modulo the parameters, using only
variables outside that support. -/
theorem exists_elimination [DecidableEq ι] {t : ℕ} {a : ι → K} (ha : Function.Injective a)
    {S : Finset ι} (hS : S.card ≤ t) {v : ι} (hv : v ∈ S) :
    ∃ b : ι → K, X v + ∑ j ∈ univ \ S, C (b j) * X j ∈ parameterIdeal (t := t) a := by
  classical
  obtain ⟨c, hc⟩ := vandermonde_restrict_surjective ha S hS
    (fun j => if (⟨v, hv⟩ : S) = j then 1 else 0)
  let b : ι → K := fun j => ∑ i, c i * a j ^ (i : ℕ)
  have hlin : (∑ j, C (b j) * X j) ∈ parameterIdeal (t := t) a := by
    have heq : (∑ j, C (b j) * X j) = ∑ i, C (c i) * vandermondeForm a i := by
      dsimp [b, vandermondeForm]
      simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, map_mul, mul_assoc]
      rw [Finset.sum_comm]
    rw [heq]
    exact Ideal.sum_mem _ fun i _ =>
      Ideal.mul_mem_left _ _ (vandermondeForm_mem_parameterIdeal a i)
  have hsmall : (∑ j ∈ S, C (b j) * X j) = X v := by
    rw [Finset.sum_eq_single v]
    · simp [b, hc ⟨v,hv⟩]
    · intro j hj hjv
      have hn : (⟨v,hv⟩ : S) ≠ ⟨j,hj⟩ := fun h => hjv (congrArg Subtype.val h).symm
      have hb : b j = 0 := by
        change (∑ i, c i * a j ^ (i : ℕ)) = 0
        rw [hc ⟨j,hj⟩, ite_eq_right hn]
      simp [hb]
    · simp [hv]
  refine ⟨b, ?_⟩
  have heq := Finset.sum_sdiff (s₁ := S) (s₂ := univ) (Finset.subset_univ S)
    (f := fun j => C (b j) * X j)
  rw [hsmall, add_comm] at heq
  rwa [heq]

omit [Fintype ι] in
theorem monomial_mem_of_le {I : Ideal (MvPolynomial ι K)}
    {m n : ι →₀ ℕ} (hmn : m ≤ n) (hm : monomial m (1 : K) ∈ I) :
    monomial n (1 : K) ∈ I := by
  have he : monomial (n - m) (1 : K) * monomial m 1 = monomial n 1 := by
    rw [monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hmn]
  rw [← he]
  exact I.mul_mem_left _ hm

/-- Every monomial whose support is larger than (t) is visibly a multiple of a generator. -/
theorem monomial_mem_parameterIdeal_of_card_lt {t : ℕ} (a : ι → K) (m : ι →₀ ℕ)
    (hm : t < m.support.card) : monomial m (1 : K) ∈ parameterIdeal (t := t) a := by
  classical
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (show t + 1 ≤ m.support.card by omega)
  have hgen := squarefree_mem_parameterIdeal a S hcard
  have heq : (∏ j ∈ S, X j : MvPolynomial ι K) =
      monomial (Finsupp.indicator S (fun _ _ => 1)) 1 := by
    simpa only [pow_one] using (MvPolynomial.prod_X_pow (R := K) (fun _ : ι => 1) S)
  rw [heq] at hgen
  apply monomial_mem_of_le _ hgen
  intro j
  by_cases hj : j ∈ S
  · have hj' := Finsupp.mem_support_iff.mp (hS hj)
    simp [Finsupp.indicator, hj]
    omega
  · simp [Finsupp.indicator, hj]

/-- Support-increasing reduction: monomials of degree greater than (t) are all in the
parameter ideal. -/
theorem monomial_mem_parameterIdeal_of_degree_lt {t : ℕ} {a : ι → K}
    (ha : Function.Injective a) (m : ι →₀ ℕ) (hm : t < m.degree) :
    monomial m (1 : K) ∈ parameterIdeal (t := t) a := by
  classical
  let N := Fintype.card ι
  have H : ∀ k : ℕ, ∀ m : ι →₀ ℕ, N - m.support.card = k → t < m.degree →
      monomial m (1 : K) ∈ parameterIdeal (t := t) a := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro m hk hd
      by_cases hc : t < m.support.card
      · exact monomial_mem_parameterIdeal_of_card_lt a m hc
      have hs : m.support.card ≤ t := by omega
      obtain ⟨v, hv⟩ : ∃ v : ι, 1 < m v := by
        by_contra! h
        have he : m.degree ≤ m.support.card := by
          rw [Finsupp.degree_apply]
          simpa using Finset.sum_le_sum (fun i (_ : i ∈ m.support) => h i)
        omega
      have hvm : v ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
      obtain ⟨b, hb⟩ := exists_elimination ha hs hvm
      let m' := m - Finsupp.single v 1
      have hsingle : Finsupp.single v 1 ≤ m := by
        intro j
        by_cases h : j = v
        · subst j; simp; omega
        · simp [Finsupp.single_eq_of_ne h]
      have hsum : m' + Finsupp.single v 1 = m := tsub_add_cancel_of_le hsingle
      have hsupp : m'.support = m.support := by
        apply Finset.Subset.antisymm Finsupp.support_tsub
        intro j hj
        rw [Finsupp.mem_support_iff] at hj ⊢
        by_cases h : j = v
        · subst j
          simp [Finsupp.tsub_apply]
          omega
        · simpa [m', Finsupp.tsub_apply, Finsupp.single_eq_of_ne h] using hj
      have hdeg : m'.degree + 1 = m.degree := by
        rw [← Finsupp.degree_single v (R := ℕ) 1, ← map_add, hsum]
      have hterm : ∀ j ∈ univ \ m.support,
          monomial m' (1 : K) * X j ∈ parameterIdeal (t := t) a := by
        intro j hj
        have hj' : j ∉ m.support := (Finset.mem_sdiff.mp hj).2
        have hsupp' : (m' + Finsupp.single j 1).support = insert j m.support := by
          rw [Finsupp.support_add_eq_union, hsupp, Finsupp.support_single _ one_ne_zero,
            Finset.union_comm, Finset.singleton_union]
        have hcard : (m' + Finsupp.single j 1).support.card = m.support.card + 1 := by
          rw [hsupp', Finset.card_insert_of_notMem hj']
        have hle : (m' + Finsupp.single j 1).support.card ≤ N := Finset.card_le_univ _
        have hlt : N - (m' + Finsupp.single j 1).support.card < k := by omega
        have hd' : t < (m' + Finsupp.single j 1).degree := by
          rw [map_add, Finsupp.degree_single]
          omega
        have hi := ih _ hlt _ rfl hd'
        simpa only [X, monomial_mul_monomial, mul_one] using hi
      have hmul := (parameterIdeal (t := t) a).mul_mem_left (monomial m' (1 : K)) hb
      rw [mul_add, Finset.mul_sum] at hmul
      have hrest : ∑ j ∈ univ \ m.support, monomial m' (1 : K) * (C (b j) * X j)
          ∈ parameterIdeal (t := t) a := by
        apply Ideal.sum_mem
        intro j hj
        rw [show monomial m' (1 : K) * (C (b j) * X j) =
          C (b j) * (monomial m' (1 : K) * X j) by ring]
        exact Ideal.mul_mem_left _ _ (hterm j hj)
      have hmain := sub_mem hmul hrest
      rw [add_sub_cancel_right] at hmain
      simpa only [X, monomial_mul_monomial, mul_one, hsum] using hmain
  exact H _ m rfl hm


section Modules

variable {M : Type*} [AddCommGroup M] [Module (MvPolynomial ι K) M]
    [Module K M] [IsScalarTower K (MvPolynomial ι K) M]

/-- If every monomial above a fixed degree annihilates a finite polynomial module, it
is finite over the coefficient field. Its generators over the field can be chosen as
the finitely many monomial multiples, up to that degree, of its polynomial generators. -/
theorem module_finite_of_high_monomials_annihilate [Module.Finite (MvPolynomial ι K) M]
    {t : ℕ} (h : ∀ m : ι →₀ ℕ, t < m.degree →
      ∀ z : M, monomial m (1 : K) • z = 0) :
    Module.Finite K M := by
  classical
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := MvPolynomial ι K) (M := M)
  let D := {m : ι →₀ ℕ // m.degree ≤ t}
  have : Finite D := (Finsupp.finite_of_degree_le t).to_subtype
  let f : D × Fin n → M := fun x => monomial x.1.val (1 : K) • g x.2
  let W := Submodule.span K (Set.range f)
  have hp : ∀ (p : MvPolynomial ι K) (j : Fin n), p • g j ∈ W := by
    intro p j
    rw [p.as_sum, Finset.sum_smul]
    apply Submodule.sum_mem
    intro m hm
    rw [show monomial m (p.coeff m) = C (p.coeff m) * monomial m 1 by
      rw [C_mul_monomial, mul_one], mul_smul, ← algebraMap_eq,
      IsScalarTower.algebraMap_smul]
    by_cases hd : t < m.degree
    · rw [h m hd, smul_zero]
      exact W.zero_mem
    · apply W.smul_mem
      exact Submodule.subset_span ⟨(⟨m, by omega⟩, j), rfl⟩
  have hW : W = ⊤ := by
    apply top_unique
    intro z hz
    have hz' : z ∈ Submodule.span (MvPolynomial ι K) (Set.range g) := by
      rw [hg]
      exact Submodule.mem_top
    obtain ⟨q, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial ι K)).mp hz'
    exact Submodule.sum_mem W fun j _ => hp (q j) j
  apply Module.Finite.of_fg_top
  rw [← hW]
  exact Submodule.fg_span (Set.finite_range _)

/-- The parameter ideal is sufficient as an annihilator for a finite polynomial module. -/
theorem module_finite_of_parameterIdeal_le_annihilator
    [Module.Finite (MvPolynomial ι K) M] {t : ℕ} {a : ι → K}
    (ha : Function.Injective a)
    (hI : parameterIdeal (t := t) a ≤ Module.annihilator (MvPolynomial ι K) M) :
    Module.Finite K M :=
  module_finite_of_high_monomials_annihilate (fun m hm =>
    Module.mem_annihilator.mp (hI (monomial_mem_parameterIdeal_of_degree_lt ha m hm)))

/-- In particular, it suffices that the Vandermonde forms and squarefree products of
degree \(t+1\) act by zero. This is the finite-length bridge for the partial Koszul cohomology
in the fractional Helly argument. -/
theorem module_finite_of_parameter_annihilation
    [Module.Finite (MvPolynomial ι K) M] {t : ℕ} {a : ι → K}
    (ha : Function.Injective a)
    (hlin : ∀ (i : Fin t) (z : M), vandermondeForm a i • z = 0)
    (hsq : ∀ (S : Finset ι), S.card = t + 1 → ∀ z : M,
      (∏ j ∈ S, X j : MvPolynomial ι K) • z = 0) :
    Module.Finite K M := by
  apply module_finite_of_parameterIdeal_le_annihilator ha
  apply Ideal.span_le.mpr
  rintro p (⟨i, rfl⟩ | ⟨S, hS, rfl⟩)
  · exact Module.mem_annihilator.mpr (hlin i)
  · exact Module.mem_annihilator.mpr (hsq S hS)

/-- A graded finite polynomial module with the parameter annihilators has only finitely
many nonzero graded pieces. Independence here is precisely the direct-sum condition of an
internal grading, so an upper bound exists on the internal degrees that can occur. -/
theorem finite_nonzero_graded_pieces_of_parameter_annihilation
    [Module.Finite (MvPolynomial ι K) M] {t : ℕ} {a : ι → K}
    (ha : Function.Injective a)
    (hlin : ∀ (i : Fin t) (z : M), vandermondeForm a i • z = 0)
    (hsq : ∀ (S : Finset ι), S.card = t + 1 → ∀ z : M,
      (∏ j ∈ S, X j : MvPolynomial ι K) • z = 0)
    {J : Type*} (N : J → Submodule K M) (hN : iSupIndep N) :
    {j | N j ≠ ⊥}.Finite := by
  have : Module.Finite K M := module_finite_of_parameter_annihilation ha hlin hsq
  exact WellFoundedGT.finite_ne_bot_of_iSupIndep hN

/-- The resulting uniform upper degree bound for a grading indexed by the integers. -/
theorem exists_graded_degree_bound_of_parameter_annihilation
    [Module.Finite (MvPolynomial ι K) M] {t : ℕ} {a : ι → K}
    (ha : Function.Injective a)
    (hlin : ∀ (i : Fin t) (z : M), vandermondeForm a i • z = 0)
    (hsq : ∀ (S : Finset ι), S.card = t + 1 → ∀ z : M,
      (∏ j ∈ S, X j : MvPolynomial ι K) • z = 0)
    (N : ℤ → Submodule K M) (hN : iSupIndep N) :
    ∃ b : ℤ, ∀ j : ℤ, b < j → N j = ⊥ := by
  obtain ⟨b, hb⟩ :=
    (finite_nonzero_graded_pieces_of_parameter_annihilation ha hlin hsq N hN).bddAbove
  refine ⟨b, fun j hj => ?_⟩
  by_contra hn
  exact (not_le.mpr hj) (hb (show j ∈ {j | N j ≠ ⊥} from hn))

end Modules

end TopComb.Leray.ShatterKoszul
