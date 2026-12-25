module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

/-!
# The product of the translates of a variable by a space of linear forms

Let `F` be a finite field with `q` elements, `A` a commutative `F`-algebra, `v : ι → A` a family
and `s` a finite set of indices. The polynomial

`spanProd F v s = ∏_{c : s → F} (T + ∑_{i ∈ s} cᵢ vᵢ)`

is the product of the translates of `T` by the elements of the span of the `vᵢ`, `i ∈ s` (with
multiplicity if the `vᵢ` are dependent). For the variables of a polynomial ring its coefficients
are the Dickson invariants.

* `spanProd_insert`: if `f = spanProd F v s` and `a ∉ s`, then
  `spanProd F v (insert a s) = f^q - f(v_a)^{q-1} f`.
* `spanProd_eq_sum`: `spanProd F v s = ∑_{i ≤ n} dᵢ T^{q^i}` with `n = |s|`; only powers of `q`
  occur as exponents. In particular `T ↦ spanProd F v s` is an `F`-linear map
  (`eval_spanProd_add`, `eval_spanProd_smul`).
* `coeff_spanProd_insert_succ`, `coeff_spanProd_insert_zero`: the recursion of the coefficients.
* `isHomogeneous_coeff_spanProd`: if the `vᵢ` are homogeneous of degree one, then `dᵢ` is
  homogeneous of degree `q^n - q^i`.

For `q = 2` this is the recursion of Proposition 7.14 of P. V. M. Blagojević, F. R. Cohen,
M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2*,
arXiv:2004.12350; see also C. Wilkerson, *A primer on the Dickson invariants* (1983).
-/

noncomputable section

open Finset Polynomial

namespace TopComb.InvariantTheory

variable (F : Type*) [Field F] [Fintype F]

/-! ### The product over the field -/

/-- `∏_{c ∈ F} (T - c) = T^q - T`. -/
theorem prod_X_sub_C_univ :
    ∏ c : F, (X - C c) = (X ^ Fintype.card F - X : F[X]) := by
  have hdeg : (X ^ Fintype.card F - X : F[X]).natDegree = Fintype.card F :=
    natDegree_X_pow_sub_X Fintype.one_lt_card
  have hmonic : (X ^ Fintype.card F - X : F[X]).Monic := by
    apply monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast Fintype.one_lt_card (α := F)
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic
    (by rw [FiniteField.roots_X_pow_card_sub_X, hdeg]; rfl)
  rw [FiniteField.roots_X_pow_card_sub_X] at h
  exact h

variable {F} in
/-- The homogeneous form in a field. -/
private theorem prod_add_smul_field {K : Type*} [Field K] [Algebra F K] (y z : K) :
    ∏ c : F, (y + c • z) = y ^ Fintype.card F - z ^ (Fintype.card F - 1) * y := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  rcases eq_or_ne z 0 with rfl | hz
  · rw [zero_pow (by omega)]
    simp
  have h := congrArg (eval₂ (algebraMap F K) (-(y / z))) (prod_X_sub_C_univ F)
  simp only [eval₂_finsetProd, eval₂_sub, eval₂_X, eval₂_C, eval₂_pow] at h
  have h1 : ∏ c : F, (y + c • z) =
      (-z) ^ Fintype.card F * ∏ c : F, (-(y / z) - algebraMap F K c) := by
    rw [← Finset.card_univ, ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun c _ => ?_
    rw [Algebra.smul_def]
    field_simp
    ring
  have h2 : (-z) ^ Fintype.card F = (-z) ^ (Fintype.card F - 1) * (-z) := by
    rw [← pow_succ]
    congr 1
    omega
  have h3 : (-1 : K) ^ (Fintype.card F - 1) = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one (-1 : F) (by simp)
    simpa using congrArg (algebraMap F K) this
  rw [h1, h, mul_sub, ← mul_pow]
  congr 1
  · congr 1
    field_simp
  · rw [h2, neg_pow z, h3]
    field_simp

/-- **The homogeneous form of `∏ (T - c) = T^q - T`**: in every commutative `F`-algebra
`∏_{c ∈ F} (y + c z) = y^q - z^{q-1} y`. -/
theorem prod_add_smul {A : Type*} [CommRing A] [Algebra F A] (y z : A) :
    ∏ c : F, (y + c • z) = y ^ Fintype.card F - z ^ (Fintype.card F - 1) * y := by
  let B := MvPolynomial (Fin 2) F
  have key : ∏ c : F, ((MvPolynomial.X 0 : B) + c • MvPolynomial.X 1) =
      MvPolynomial.X 0 ^ Fintype.card F -
        MvPolynomial.X 1 ^ (Fintype.card F - 1) * MvPolynomial.X 0 := by
    apply IsFractionRing.injective B (FractionRing B)
    have hs (c : F) (x : B) : algebraMap B (FractionRing B) (c • x) =
        c • algebraMap B (FractionRing B) x :=
      map_smul (IsScalarTower.toAlgHom F B (FractionRing B)) c x
    simpa only [map_prod, map_add, map_sub, map_mul, map_pow, hs] using
      prod_add_smul_field (F := F) (algebraMap B (FractionRing B) (MvPolynomial.X 0))
        (algebraMap B (FractionRing B) (MvPolynomial.X 1))
  have h := congrArg (MvPolynomial.aeval ![y, z]) key
  simpa [map_prod] using h

/-! ### The product over a span -/

variable {F}
variable {A B : Type*} [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]
variable {ι : Type*} [DecidableEq ι]

variable (F) in
/-- The product `∏_{c : s → F} (T + ∑_{i ∈ s} cᵢ vᵢ)` of the translates of the variable `T` by the
linear combinations of the `vᵢ`, `i ∈ s`. -/
def spanProd (v : ι → A) (s : Finset ι) : A[X] :=
  ∏ c : s → F, (X + C (∑ i, c i • v i))

theorem eval_spanProd (v : ι → A) (s : Finset ι) (x : A) :
    (spanProd F v s).eval x = ∏ c : s → F, (x + ∑ i, c i • v i) := by
  simp only [spanProd, eval_prod, eval_add, eval_X, eval_C]

theorem map_spanProd (φ : A →ₐ[F] B) (v : ι → A) (s : Finset ι) :
    (spanProd F v s).map (φ : A →+* B) = spanProd F (φ ∘ v) s := by
  simp only [spanProd, Polynomial.map_prod, Polynomial.map_add, map_X, map_C, Function.comp_apply]
  refine prod_congr rfl fun c _ => ?_
  congr 2
  simp only [RingHom.coe_coe, map_sum, map_smul]

theorem map_eval_spanProd (φ : A →ₐ[F] B) (v : ι → A) (s : Finset ι) (x : A) :
    φ ((spanProd F v s).eval x) = (spanProd F (φ ∘ v) s).eval (φ x) := by
  rw [← map_spanProd]
  exact (Polynomial.eval_map_apply (φ : A →+* B) x).symm

theorem monic_spanProd (v : ι → A) (s : Finset ι) : (spanProd F v s).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _

theorem natDegree_spanProd [Nontrivial A] (v : ι → A) (s : Finset ι) :
    (spanProd F v s).natDegree = Fintype.card F ^ #s := by
  rw [spanProd, natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _]
  simp only [natDegree_X_add_C]
  simp

@[simp]
theorem spanProd_empty (v : ι → A) : spanProd F v ∅ = X := by
  rw [spanProd, Fintype.prod_unique]
  simp

/-- The product does not change if the family is reindexed. -/
theorem spanProd_map {κ : Type*} [DecidableEq κ] (e : κ ↪ ι) (v : ι → A) (s : Finset κ) :
    spanProd F v (s.map e) = spanProd F (v ∘ e) s := by
  let f : s ≃ s.map e := Equiv.ofBijective (fun i => ⟨e i, mem_map_of_mem e i.2⟩)
    ⟨fun i j h => Subtype.ext (e.injective (congrArg Subtype.val h)), fun j => by
      obtain ⟨i, hi, h⟩ := mem_map.1 j.2
      exact ⟨⟨i, hi⟩, Subtype.ext h⟩⟩
  refine Fintype.prod_equiv (f.symm.arrowCongr (Equiv.refl F)) _ _ fun c => ?_
  congr 2
  exact (Fintype.sum_equiv f _ _ fun i => rfl).symm

theorem spanProd_congr {v w : ι → A} {s : Finset ι} (h : ∀ i ∈ s, v i = w i) :
    spanProd F v s = spanProd F w s := by
  refine prod_congr rfl fun c _ => ?_
  congr 2
  exact sum_congr rfl fun i _ => by rw [h i i.2]

/-- The product over all functions on a finite type. -/
theorem spanProd_univ [Fintype ι] (v : ι → A) :
    spanProd F v univ = ∏ c : ι → F, (X + C (∑ i, c i • v i)) := by
  refine Fintype.prod_equiv ((Equiv.subtypeUnivEquiv mem_univ).arrowCongr (Equiv.refl F)) _ _
    fun c => ?_
  congr 2
  refine Fintype.sum_equiv (Equiv.subtypeUnivEquiv mem_univ) _ _ fun i => ?_
  rfl

private theorem spanProd_insert_comp (v : ι → A) {s : Finset ι} {a : ι}
    (ha : a ∉ s) :
    spanProd F v (insert a s) = ∏ c : F, (spanProd F v s).comp (X + C (c • v a)) := by
  simp only [spanProd, Polynomial.prod_comp]
  rw [← Fintype.prod_prod_type']
  refine Fintype.prod_equiv ((((subtypeInsertEquivOption ha).arrowCongr (Equiv.refl F))).trans
    (Equiv.piOptionEquivProd (β := fun _ => F))) _ _ fun c => ?_
  have h : ∑ i, c i • v i = c ⟨a, mem_insert_self _ _⟩ • v a +
      ∑ i : s, c ⟨i, mem_insert_of_mem i.2⟩ • v i := by
    rw [← Fintype.sum_equiv (subtypeInsertEquivOption ha).symm
      (fun o => c ((subtypeInsertEquivOption ha).symm o) • v ((subtypeInsertEquivOption ha).symm o))
      _ fun _ => rfl, Fintype.sum_option]
    rfl
  rw [h]
  simp only [add_comp, X_comp, C_comp, C_add, add_assoc]
  rfl

/-- The map `x ↦ x^{q^i}` is additive on `F`-algebras. -/
theorem add_pow_card_pow (x y : A) (i : ℕ) :
    (x + y) ^ Fintype.card F ^ i = x ^ Fintype.card F ^ i + y ^ Fintype.card F ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
    exact map_add (FiniteField.frobeniusAlgHom F A) _ _

variable (F) in
/-- The sum over the powers of `q` that describes `spanProd`. -/
private def qSum (d : ℕ → A) (n : ℕ) : A[X] :=
  ∑ i ∈ range (n + 1), C (d i) * X ^ Fintype.card F ^ i

private theorem eval_qSum_add_smul (d : ℕ → A) (n : ℕ) (x y : A) (c : F) :
    (qSum F d n).eval (x + c • y) = (qSum F d n).eval x + c • (qSum F d n).eval y := by
  simp only [qSum, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, smul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [add_pow_card_pow (F := F), smul_pow, FiniteField.pow_card_pow, mul_add, mul_smul_comm]

private theorem qSum_comp (d : ℕ → A) (n : ℕ) (y : A) (c : F) :
    (qSum F d n).comp (X + C (c • y)) = qSum F d n + c • C ((qSum F d n).eval y) := by
  have h := eval_qSum_add_smul (F := F) (fun i => (C (d i) : A[X])) n X (C y) c
  have hm (z : A[X]) : (qSum F (fun i => (C (d i) : A[X])) n).eval z = (qSum F d n).comp z := by
    simp [qSum, eval_finsetSum, comp, eval₂_finsetSum]
  rw [hm, hm, hm, comp_X, comp_C, smul_C] at h
  rw [h]

private theorem exists_eq_qSum (v : ι → A) (s : Finset ι) :
    ∃ d : ℕ → A, spanProd F v s = qSum F d #s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, by simp [qSum]⟩
  | insert a s ha ih =>
    obtain ⟨d, hd⟩ := ih
    let z := (qSum F d #s).eval (v a) ^ (Fintype.card F - 1)
    refine ⟨fun i => (if i = 0 then 0 else d (i - 1) ^ Fintype.card F) -
      z * if i ≤ #s then d i else 0, ?_⟩
    have hq (x : A[X]) : x ^ Fintype.card F = FiniteField.frobeniusAlgHom F A[X] x := rfl
    rw [spanProd_insert_comp v ha, hd]
    simp only [qSum_comp, prod_add_smul]
    rw [card_insert_of_notMem ha]
    conv_rhs => rw [qSum]
    simp only [C_sub, sub_mul, sum_sub_distrib, C_mul]
    congr 1
    · rw [sum_range_succ']
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, map_zero, zero_mul,
        add_zero, Nat.add_sub_cancel]
      rw [hq, qSum, map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← hq, mul_pow, C_pow, ← pow_mul, pow_succ]
    · rw [sum_range_succ, ite_eq_right (by omega), map_zero, mul_zero, zero_mul, add_zero, qSum,
        mul_sum, C_pow]
      refine sum_congr rfl fun i hi => ?_
      rw [ite_eq_left (by simpa [Nat.lt_succ_iff] using hi), mul_assoc]
      rfl

/-- **Only the powers of `q` occur as exponents** of the product of the translates of `T` by the
linear forms in `n` elements: `∏ (T + ∑ cᵢ vᵢ) = ∑_{i ≤ n} dᵢ T^{q^i}`. -/
theorem spanProd_eq_sum (v : ι → A) (s : Finset ι) :
    spanProd F v s = ∑ i ∈ range (#s + 1),
      C ((spanProd F v s).coeff (Fintype.card F ^ i)) * X ^ Fintype.card F ^ i := by
  obtain ⟨d, hd⟩ := exists_eq_qSum (F := F) v s
  have hc (i : ℕ) (hi : i ∈ range (#s + 1)) :
      (spanProd F v s).coeff (Fintype.card F ^ i) = d i := by
    rw [hd, qSum, finsetSum_coeff, sum_eq_single i]
    · simp
    · intro j _ hj
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right, mul_zero]
      exact fun h => hj (Nat.pow_right_injective (Fintype.one_lt_card (α := F)) h).symm
    · exact fun h => absurd hi h
  conv_lhs => rw [hd, qSum]
  exact sum_congr rfl fun i hi => by rw [hc i hi]

theorem coeff_spanProd_eq_zero (v : ι → A) (s : Finset ι) {k : ℕ}
    (hk : ∀ i ≤ #s, k ≠ Fintype.card F ^ i) : (spanProd F v s).coeff k = 0 := by
  rw [spanProd_eq_sum, finsetSum_coeff]
  refine sum_eq_zero fun i hi => ?_
  rw [coeff_C_mul, coeff_X_pow, ite_eq_right (hk i (by simpa [Nat.lt_succ_iff] using hi)), mul_zero]

/-- The leading coefficient is one. -/
@[simp]
theorem coeff_spanProd_card (v : ι → A) (s : Finset ι) :
    (spanProd F v s).coeff (Fintype.card F ^ #s) = 1 := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  · rw [← natDegree_spanProd (F := F) v s]
    exact monic_spanProd v s

/-- The product of the translates is an additive function of the variable and commutes with the
scalars. -/
theorem eval_spanProd_add_smul (v : ι → A) (s : Finset ι) (x y : A) (c : F) :
    (spanProd F v s).eval (x + c • y) =
      (spanProd F v s).eval x + c • (spanProd F v s).eval y := by
  obtain ⟨d, hd⟩ := exists_eq_qSum (F := F) v s
  rw [hd, eval_qSum_add_smul]

theorem eval_spanProd_add (v : ι → A) (s : Finset ι) (x y : A) :
    (spanProd F v s).eval (x + y) = (spanProd F v s).eval x + (spanProd F v s).eval y := by
  simpa using eval_spanProd_add_smul (F := F) v s x y 1

theorem eval_spanProd_sub (v : ι → A) (s : Finset ι) (x y : A) :
    (spanProd F v s).eval (x - y) = (spanProd F v s).eval x - (spanProd F v s).eval y := by
  simpa [sub_eq_add_neg] using eval_spanProd_add_smul (F := F) v s x y (-1)

/-- **The recursion**: for `f = spanProd F v s` and a further element `vₐ` the product over the
larger span is `f^q - f(vₐ)^{q-1} f`. -/
theorem spanProd_insert (v : ι → A) {s : Finset ι} {a : ι} (ha : a ∉ s) :
    spanProd F v (insert a s) = spanProd F v s ^ Fintype.card F -
      C ((spanProd F v s).eval (v a) ^ (Fintype.card F - 1)) * spanProd F v s := by
  obtain ⟨d, hd⟩ := exists_eq_qSum (F := F) v s
  rw [spanProd_insert_comp v ha, hd]
  simp only [qSum_comp, prod_add_smul, C_pow]

/-- The coefficients of the `q`-th power. -/
private theorem coeff_spanProd_pow (v : ι → A) (s : Finset ι) (k : ℕ) :
    (spanProd F v s ^ Fintype.card F).coeff k =
      ∑ i ∈ range (#s + 1), if k = Fintype.card F ^ (i + 1) then
        (spanProd F v s).coeff (Fintype.card F ^ i) ^ Fintype.card F else 0 := by
  have hq (x : A[X]) : x ^ Fintype.card F = FiniteField.frobeniusAlgHom F A[X] x := rfl
  conv_lhs => rw [spanProd_eq_sum, hq, map_sum, finsetSum_coeff]
  refine sum_congr rfl fun i _ => ?_
  rw [← hq, mul_pow, ← C_pow, ← pow_mul, ← pow_succ, coeff_C_mul, coeff_X_pow]
  simp

/-- **The recursion of the coefficients**:
`d_{n+1, i+1} = d_{n, i}^q - f(vₐ)^{q-1} d_{n, i+1}`. -/
theorem coeff_spanProd_insert_succ (v : ι → A) {s : Finset ι} {a : ι} (ha : a ∉ s) (i : ℕ) :
    (spanProd F v (insert a s)).coeff (Fintype.card F ^ (i + 1)) =
      (spanProd F v s).coeff (Fintype.card F ^ i) ^ Fintype.card F -
        (spanProd F v s).eval (v a) ^ (Fintype.card F - 1) *
          (spanProd F v s).coeff (Fintype.card F ^ (i + 1)) := by
  have hinj := Nat.pow_right_injective (Fintype.one_lt_card (α := F))
  rw [spanProd_insert v ha, coeff_sub, coeff_C_mul, coeff_spanProd_pow]
  congr 1
  by_cases hi : i ∈ range (#s + 1)
  · rw [sum_eq_single i, ite_eq_left rfl]
    · intro j _ hj
      exact ite_eq_right fun h => hj (by have := hinj h; omega)
    · exact fun h => absurd hi h
  · rw [coeff_spanProd_eq_zero v s, zero_pow (Fintype.card_ne_zero), sum_eq_zero]
    · intro j hj
      refine ite_eq_right fun h => hi ?_
      have := hinj h
      rwa [show i = j by omega]
    · intro j hj h
      have := hinj h
      simp only [mem_range] at hi
      omega

/-- **The recursion of the linear coefficient**: `d_{n+1, 0} = - f(vₐ)^{q-1} d_{n, 0}`. -/
theorem coeff_spanProd_insert_zero (v : ι → A) {s : Finset ι} {a : ι} (ha : a ∉ s) :
    (spanProd F v (insert a s)).coeff 1 =
      -((spanProd F v s).eval (v a) ^ (Fintype.card F - 1) * (spanProd F v s).coeff 1) := by
  rw [spanProd_insert v ha, coeff_sub, coeff_C_mul, coeff_spanProd_pow, sum_eq_zero, zero_sub]
  intro j _
  refine ite_eq_right fun h => ?_
  exact absurd h (Nat.one_lt_pow (by omega) (Fintype.one_lt_card (α := F))).ne

/-! ### Degrees -/

/-- If the `vᵢ` are homogeneous of degree one, then the coefficient of `T^k` is homogeneous of
degree `q^n - k`. -/
theorem isHomogeneous_coeff_spanProd {σ : Type*} {v : ι → MvPolynomial σ F}
    (hv : ∀ i, (v i).IsHomogeneous 1) (s : Finset ι) (k : ℕ) (hk : k ≤ Fintype.card F ^ #s) :
    ((spanProd F v s).coeff k).IsHomogeneous (Fintype.card F ^ #s - k) := by
  have hcard : #(univ : Finset (s → F)) = Fintype.card F ^ #s := by simp
  rw [spanProd, Finset.prod_X_add_C_coeff _ _ (hcard.symm ▸ hk), hcard]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun t ht => ?_
  rw [← (mem_powersetCard.1 ht).2, card_eq_sum_ones]
  refine MvPolynomial.IsHomogeneous.prod _ _ _ fun c _ => ?_
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
    rw [MvPolynomial.smul_eq_C_mul]
    simpa using (MvPolynomial.isHomogeneous_C σ (c i)).mul (hv i)

/-- If the `vᵢ` and `x` are homogeneous of degree one, then the value at `x` is homogeneous of
degree `q^n`. -/
theorem isHomogeneous_eval_spanProd {σ : Type*} {v : ι → MvPolynomial σ F}
    (hv : ∀ i, (v i).IsHomogeneous 1) (s : Finset ι) {x : MvPolynomial σ F}
    (hx : x.IsHomogeneous 1) :
    ((spanProd F v s).eval x).IsHomogeneous (Fintype.card F ^ #s) := by
  rw [eval_spanProd]
  have hcard : Fintype.card F ^ #s = ∑ _c : s → F, 1 := by simp
  rw [hcard]
  refine MvPolynomial.IsHomogeneous.prod _ _ _ fun c _ => hx.add ?_
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
    rw [MvPolynomial.smul_eq_C_mul]
    simpa using (MvPolynomial.isHomogeneous_C σ (c i)).mul (hv i)

end TopComb.InvariantTheory
