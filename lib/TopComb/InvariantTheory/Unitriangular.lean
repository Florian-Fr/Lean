module

public import TopComb.InvariantTheory.Dickson
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

/-!
# The invariants of the unitriangular groups

Let `F` be a finite field with `q` elements and `ι` a finite linearly ordered set. The group
`lowerUnitriangular ι F` of lower triangular matrices with ones on the diagonal acts on
`F[xᵢ | i ∈ ι]` by `xⱼ ↦ xⱼ + ∑_{i > j} gᵢⱼ xᵢ`. The product of the orbit of `xⱼ`,

`lowerOrbit F j = ∏_c (xⱼ + ∑_{i > j} cᵢ xᵢ)`,

is an invariant of degree `q^{#{i > j}}`.

* `invariants_lowerUnitriangular`, `algebraicIndependent_lowerOrbit` (Huỳnh Mùi): the ring of
  invariants is the polynomial ring on the products `lowerOrbit F j`. `lowerEquiv` is the
  isomorphism from a polynomial ring.
* `invariants_upperUnitriangular`, `algebraicIndependent_upperOrbit`: the same for the upper
  triangular matrices and the products `upperOrbit F j = ∏_c (xⱼ + ∑_{i < j} cᵢ xᵢ)`.
* `eq_C_mul_lowerOrbit`: an invariant of the lower unitriangular group of degree at most
  `q^{#{i > j}}` that is divisible by `xⱼ` is a scalar multiple of `lowerOrbit F j`. Over `𝔽₂`
  this identifies the restrictions of cohomology classes in (45) of the paper cited below.

The case of the field `𝔽₂` is Theorem 7.12 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb,
W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2*,
arXiv:2004.12350. The theorem is due to Huỳnh Mùi, *Modular invariant theory and cohomology
algebras of symmetric groups* (1975).
-/

noncomputable section

open Finset MvPolynomial

namespace TopComb.InvariantTheory

variable (ι F : Type*) [Fintype ι] [LinearOrder ι] [Field F]

/-- **The lower unitriangular group**: the lower triangular matrices with ones on the diagonal. -/
def lowerUnitriangular : Subgroup (GL ι F) where
  carrier := {g | (∀ i, (g : Matrix ι ι F) i i = 1) ∧ ∀ i j, i < j → (g : Matrix ι ι F) i j = 0}
  one_mem' := ⟨fun i => by simp, fun i j h => by simp [h.ne]⟩
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [Units.val_mul, Matrix.mul_apply, sum_eq_single i, hg, hh, one_mul]
      · intro k _ hk
        rcases hk.lt_or_gt with h | h
        · rw [hh' k i h, mul_zero]
        · rw [hg' i k h, zero_mul]
      · exact fun h => absurd (mem_univ i) h
    · rw [Units.val_mul, Matrix.mul_apply]
      refine sum_eq_zero fun k _ => ?_
      rcases lt_or_ge i k with h | h
      · rw [hg' i k h, zero_mul]
      · rw [hh' k j (h.trans_lt hij), mul_zero]
  inv_mem' := by
    -- The lower triangular matrices are the upper triangular ones for the reversed order.
    rintro g ⟨hg, hg'⟩
    have h : (show GL ιᵒᵈ F from g) ∈ TauCeti.upperUnitriangularGroup ιᵒᵈ F :=
      TauCeti.UpperUnitriangularGroup.mem_iff.2
        ((Matrix.isUpperUnitriangular_def _).2 ⟨fun i j hij => hg' i j hij, hg⟩)
    have h' := (Matrix.isUpperUnitriangular_def _).1
      (TauCeti.UpperUnitriangularGroup.mem_iff.1 (inv_mem h))
    exact ⟨h'.2, fun i j hij => h'.1 hij⟩

variable {ι F}

theorem mem_lowerUnitriangular {g : GL ι F} : g ∈ lowerUnitriangular ι F ↔
    (∀ i, (g : Matrix ι ι F) i i = 1) ∧ ∀ i j, i < j → (g : Matrix ι ι F) i j = 0 := Iff.rfl

/-- The finite set of the elements above `j`. -/
def above (j : ι) : Finset ι := univ.filter (j < ·)

@[simp]
theorem mem_above {i j : ι} : i ∈ above j ↔ j < i := by simp [above]

theorem isUpperSet_above (j : ι) : IsUpperSet (above j : Set ι) := fun x y hxy hx => by
  rw [mem_coe, mem_above] at hx ⊢
  exact hx.trans_le hxy

/-- A lower unitriangular matrix sends `xⱼ` to `xⱼ + ∑_{i > j} gᵢⱼ xᵢ`. -/
theorem linSubst_X_of_mem {g : GL ι F} (hg : g ∈ lowerUnitriangular ι F) (j : ι) :
    linSubst (g : Matrix ι ι F) (X j) = X j + ∑ i ∈ above j, (g : Matrix ι ι F) i j • X i := by
  rw [linSubst_X, ← sum_subset (subset_univ (insert j (above j))),
    sum_insert (by simp), hg.1 j, one_smul]
  intro i _ hi
  rw [mem_insert, mem_above, not_or] at hi
  rw [hg.2 i j (lt_of_le_of_ne (not_lt.1 hi.2) hi.1), zero_smul]

variable [Fintype F]

variable (F) in
/-- **The orbit product** of the variable `xⱼ` under the lower unitriangular group:
`∏_c (xⱼ + ∑_{i > j} cᵢ xᵢ)`, a polynomial of degree `q^{#{i > j}}`. -/
def lowerOrbit (j : ι) : MvPolynomial ι F :=
  ∏ c : {i // j < i} → F, (X j + ∑ i, c i • X (i : ι))

theorem lowerOrbit_eq_eval (j : ι) :
    lowerOrbit F j = (spanProd F X (above j)).eval (X j) := by
  rw [eval_spanProd]
  let e : {i // j < i} ≃ above j := Equiv.subtypeEquivRight fun i => mem_above.symm
  refine Fintype.prod_equiv (e.arrowCongr (Equiv.refl F)) _ _ fun c => ?_
  congr 1
  exact Fintype.sum_equiv e _ _ fun i => rfl

/-- The orbit product of `xⱼ` is homogeneous of degree `q^{#{i > j}}`. -/
theorem isHomogeneous_lowerOrbit (j : ι) :
    (lowerOrbit F j).IsHomogeneous (Fintype.card F ^ #(above j)) := by
  rw [lowerOrbit_eq_eval]
  exact isHomogeneous_eval_spanProd (fun i => isHomogeneous_X F i) _ (isHomogeneous_X F j)

/-- Induction over the upper sets of a finite linearly ordered set. -/
theorem upperSet_induction {p : Finset ι → Prop} (h0 : p ∅)
    (h1 : ∀ a, p (above a) → p (insert a (above a))) {s : Finset ι} (hs : IsUpperSet (s : Set ι)) :
    p s := by
  induction s using Finset.induction_on_min with
  | empty => exact h0
  | insert a s ha ih =>
    have h : s = above a := by
      ext x
      rw [mem_above]
      refine ⟨ha x, fun hx => ?_⟩
      have := hs hx.le (mem_coe.2 (mem_insert_self a s))
      exact (mem_insert.1 (mem_coe.1 this)).resolve_left hx.ne'
    subst h
    exact h1 a (ih fun x y hxy hx => mem_coe.2 (mem_above.2 ((ha x hx).trans_le hxy)))

/-- For an upper set `s` the coefficients of `∏_c (T + ∑_{i ∈ s} cᵢ xᵢ)` are polynomials in the
orbit products. -/
theorem coeff_spanProd_mem_of_isUpperSet {S : Subalgebra F (MvPolynomial ι F)}
    (hS : ∀ j, lowerOrbit F j ∈ S) {s : Finset ι} (hs : IsUpperSet (s : Set ι)) (k : ℕ) :
    (spanProd F X s).coeff k ∈ S := by
  suffices h : ∃ p : Polynomial S, p.map (algebraMap S _) = spanProd F X s by
    obtain ⟨p, hp⟩ := h
    rw [← hp, Polynomial.coeff_map]
    exact (p.coeff k).2
  refine upperSet_induction (p := fun s => ∃ p : Polynomial S,
    p.map (algebraMap S _) = spanProd F X s) ⟨Polynomial.X, by simp⟩ (fun a ih => ?_) hs
  · obtain ⟨p, hp⟩ := ih
    refine ⟨p ^ Fintype.card F - Polynomial.C (⟨_, hS a⟩ ^ (Fintype.card F - 1)) * p, ?_⟩
    rw [spanProd_insert _ (by simp), ← lowerOrbit_eq_eval, ← hp]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_C,
      map_pow]
    rfl

omit [Fintype ι] in
/-- The elements `xᵢ`, `i ∈ s`, are roots of the product `∏_c (T + ∑_{i ∈ s} cᵢ xᵢ)`. -/
theorem eval_spanProd_X_of_mem {s : Finset ι} {i : ι} (hi : i ∈ s) :
    (spanProd F X s).eval (X i : MvPolynomial ι F) = 0 := by
  rw [eval_spanProd]
  refine prod_eq_zero (mem_univ (Pi.single ⟨i, hi⟩ (-1))) ?_
  rw [sum_eq_single ⟨i, hi⟩]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_smul]
  · exact fun h => absurd (mem_univ _) h

/-- The value of `∏_c (T + ∑_{i > j} cᵢ xᵢ)` at `g xⱼ` is the value at `xⱼ`. -/
private theorem eval_linSubst_X {g : GL ι F} (hg : g ∈ lowerUnitriangular ι F) (j : ι) :
    (spanProd F X (above j)).eval (linSubst (g : Matrix ι ι F) (X j)) = lowerOrbit F j := by
  rw [linSubst_X_of_mem hg, eval_spanProd_add, lowerOrbit_eq_eval, add_eq_left]
  have h (t : Finset ι) (ht : t ⊆ above j) :
      (spanProd F X (above j)).eval
        (∑ i ∈ t, (g : Matrix ι ι F) i j • (X i : MvPolynomial ι F)) = 0 := by
    induction t using Finset.induction_on with
    | empty =>
      rw [sum_empty]
      simpa using eval_spanProd_sub (F := F) (X : ι → MvPolynomial ι F) (above j) 0 0
    | insert a t ha ih =>
      rw [sum_insert ha, add_comm, eval_spanProd_add_smul,
        ih fun x hx => ht (mem_insert_of_mem hx),
        eval_spanProd_X_of_mem (ht (mem_insert_self a t)), smul_zero, add_zero]
  exact h _ subset_rfl

/-- For an upper set `s` the product `∏_c (T + ∑_{i ∈ s} cᵢ xᵢ)` is fixed by the lower
unitriangular substitutions. -/
theorem map_spanProd_of_isUpperSet {g : GL ι F} (hg : g ∈ lowerUnitriangular ι F)
    {s : Finset ι} (hs : IsUpperSet (s : Set ι)) :
    spanProd F (linSubst (g : Matrix ι ι F) ∘ X) s = spanProd F X s := by
  refine upperSet_induction (p := fun s => spanProd F (linSubst (g : Matrix ι ι F) ∘ X) s =
    spanProd F X s) (by simp) (fun a ih => ?_) hs
  · rw [spanProd_insert _ (by simp), spanProd_insert _ (by simp), ih, Function.comp_apply,
      eval_linSubst_X hg, lowerOrbit_eq_eval]

/-- The orbit products are invariant. -/
theorem lowerOrbit_mem_invariants (j : ι) :
    lowerOrbit F j ∈ invariants (lowerUnitriangular ι F) := fun g hg => by
  rw [lowerOrbit_eq_eval, map_eval_spanProd,
    map_spanProd_of_isUpperSet hg (isUpperSet_above j), eval_linSubst_X hg, lowerOrbit_eq_eval]

/-- The roots of `∏_c (T + ∑_{i ∈ s} cᵢ xᵢ)` are linear forms in the `xᵢ`, `i ∈ s`. -/
theorem exists_eq_of_eval_spanProd_eq_zero {s : Finset ι} {x : MvPolynomial ι F}
    (hx : (spanProd F X s).eval x = 0) : ∃ c : ι → F, (∀ i ∉ s, c i = 0) ∧ x = linForm c := by
  rw [eval_spanProd, prod_eq_zero_iff] at hx
  obtain ⟨c, -, hc⟩ := hx
  refine ⟨fun i => if h : i ∈ s then -c ⟨i, h⟩ else 0, fun i hi => by simp [hi], ?_⟩
  rw [eq_neg_of_add_eq_zero_left hc, linForm, ← sum_subset (subset_univ s), ← sum_attach s,
    ← sum_neg_distrib]
  · exact sum_congr rfl fun i _ => by simp
  · intro i _ hi
    simp [hi]

private theorem lower_main :
    AlgebraicIndependent F (lowerOrbit F : ι → MvPolynomial ι F) ∧
      invariants (lowerUnitriangular ι F) =
        Algebra.adjoin F (Set.range (lowerOrbit F : ι → MvPolynomial ι F)) := by
  have hmem (j : ι) : lowerOrbit F j ∈
      Algebra.adjoin F (Set.range (lowerOrbit F : ι → MvPolynomial ι F)) :=
    Algebra.subset_adjoin ⟨j, rfl⟩
  refine invariants_eq_adjoin (by simp) _ _ lowerOrbit_mem_invariants (fun i _ => ?_) ?_
  · exact coeff_spanProd_mem_of_isUpperSet hmem (by simpa using isUpperSet_univ) _
  intro g hg
  -- The substitution fixes the coefficients of the products over the upper sets `{i > j}`.
  have hfix (p : MvPolynomial ι F)
      (hp : p ∈ Algebra.adjoin F (Set.range (lowerOrbit F : ι → MvPolynomial ι F))) :
      linSubst (g : Matrix ι ι F) p = p := by
    have h : Algebra.adjoin F (Set.range (lowerOrbit F : ι → MvPolynomial ι F)) ≤
        AlgHom.equalizer (linSubst (g : Matrix ι ι F)) (AlgHom.id F _) :=
      Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hg j)
    exact h hp
  have hroot (j : ι) : ∃ c : ι → F, (∀ i ∉ above j, c i = 0) ∧
      linSubst (g : Matrix ι ι F) (X j) - X j = linForm c := by
    refine exists_eq_of_eval_spanProd_eq_zero ?_
    have hmap : spanProd F (linSubst (g : Matrix ι ι F) ∘ X) (above j) =
        spanProd F X (above j) := by
      rw [← map_spanProd]
      ext k : 2
      rw [Polynomial.coeff_map]
      exact hfix _ (coeff_spanProd_mem_of_isUpperSet hmem (isUpperSet_above j) k)
    rw [eval_spanProd_sub, sub_eq_zero]
    conv_lhs => rw [← hmap, ← map_eval_spanProd]
    rw [← lowerOrbit_eq_eval, hg j]
  have hentry (i j : ι) : ∃ c : ι → F, (∀ i ∉ above j, c i = 0) ∧
      (g : Matrix ι ι F) i j = c i + (Pi.single j (1 : F) : ι → F) i := by
    obtain ⟨c, hc, h⟩ := hroot j
    refine ⟨c, hc, ?_⟩
    rw [sub_eq_iff_eq_add, linSubst_X_eq_linForm, ← linForm_single j] at h
    rw [← linForm_add] at h
    exact congrFun (linForm_injective h) i
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · obtain ⟨c, hc, h⟩ := hentry i i
    rw [h, hc i (by simp), Pi.single_eq_same, zero_add]
  · obtain ⟨c, hc, h⟩ := hentry i j
    rw [h, hc i (by simpa using hij.le), Pi.single_eq_of_ne hij.ne, zero_add]

variable (ι F)

/-- The orbit products of the variables under the lower unitriangular group are algebraically
independent. -/
theorem algebraicIndependent_lowerOrbit :
    AlgebraicIndependent F (lowerOrbit F : ι → MvPolynomial ι F) := lower_main.1

/-- **Mùi's theorem**: the ring of invariants of the group of lower triangular matrices with ones
on the diagonal over a finite field is generated by the orbit products of the variables. By
`algebraicIndependent_lowerOrbit` it is the polynomial ring on them. -/
theorem invariants_lowerUnitriangular :
    invariants (lowerUnitriangular ι F) =
      Algebra.adjoin F (Set.range (lowerOrbit F : ι → MvPolynomial ι F)) := lower_main.2

/-- The isomorphism of the polynomial ring with the ring of invariants of the lower unitriangular
group that sends the variables to their orbit products. -/
def lowerEquiv : MvPolynomial ι F ≃ₐ[F] invariants (lowerUnitriangular ι F) :=
  equivInvariants ⟨algebraicIndependent_lowerOrbit ι F, invariants_lowerUnitriangular ι F⟩

@[simp]
theorem coe_lowerEquiv_X (j : ι) :
    (lowerEquiv ι F (X j) : MvPolynomial ι F) = lowerOrbit F j :=
  coe_equivInvariants_X
    ⟨algebraicIndependent_lowerOrbit ι F, invariants_lowerUnitriangular ι F⟩ j

/-! ### Invariants divisible by a variable -/

variable {ι F}

omit [Fintype F] in
/-- A lower triangular matrix with ones on the diagonal is invertible and lies in the group. -/
theorem exists_mem_lowerUnitriangular (M : Matrix ι ι F) (h1 : ∀ i, M i i = 1)
    (h0 : ∀ i j, i < j → M i j = 0) :
    ∃ g ∈ lowerUnitriangular ι F, (g : Matrix ι ι F) = M := by
  have h : (show Matrix ιᵒᵈ ιᵒᵈ F from M).IsUpperUnitriangular :=
    (Matrix.isUpperUnitriangular_def _).2 ⟨fun i j hij => h0 i j hij, h1⟩
  refine ⟨h.toGL, ?_, h.coe_toGL⟩
  have hc : ((h.toGL : GL ιᵒᵈ F) : Matrix ιᵒᵈ ιᵒᵈ F) = M := h.coe_toGL
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · exact (congrFun (congrFun hc i) i).trans (h1 i)
  · exact (congrFun (congrFun hc i) j).trans (h0 i j hij)

/-- The coefficient vector of the linear form `xⱼ + ∑_{i > j} cᵢ xᵢ`. -/
private def orbitVec (j : ι) (c : {i // j < i} → F) (i : ι) : F :=
  if i = j then 1 else if h : j < i then c ⟨i, h⟩ else 0

omit [Fintype F] in
private theorem linForm_orbitVec (j : ι) (c : {i // j < i} → F) :
    linForm (orbitVec j c) = X j + ∑ i, c i • X (i : ι) := by
  rw [linForm, ← sum_subset (subset_univ (insert j (above j))), sum_insert (by simp)]
  · rw [orbitVec, ite_eq_left rfl, one_smul]
    congr 1
    rw [← sum_coe_sort]
    let e : {i // j < i} ≃ above j := Equiv.subtypeEquivRight fun i => mem_above.symm
    refine (Fintype.sum_equiv e _ _ fun i => ?_).symm
    have h1 : (i : ι) ≠ j := i.2.ne'
    simp [e, orbitVec, h1, i.2]
  · intro i _ hi
    rw [mem_insert, mem_above, not_or] at hi
    rw [orbitVec, ite_eq_right hi.1, dite_eq_right hi.2, zero_smul]

omit [Fintype F] in
/-- The elements of the orbit of `xⱼ` are the linear forms `xⱼ + ∑_{i > j} cᵢ xᵢ`. -/
theorem exists_linSubst_X_eq (j : ι) (c : {i // j < i} → F) :
    ∃ g ∈ lowerUnitriangular ι F,
      linSubst (g : Matrix ι ι F) (X j) = X j + ∑ i, c i • X (i : ι) := by
  obtain ⟨g, hg, h⟩ := exists_mem_lowerUnitriangular
    (Matrix.of fun i k => if k = j then orbitVec j c i else if i = k then 1 else 0)
    (fun i => by by_cases h : i = j <;> simp [h, orbitVec]) (fun i k hik => by
      rw [Matrix.of_apply]
      split_ifs with h h'
      · subst h
        rw [orbitVec, ite_eq_right hik.ne, dite_eq_right hik.not_gt]
      · exact absurd h' hik.ne
      · rfl)
  refine ⟨g, hg, ?_⟩
  rw [linSubst_X_eq_linForm, h, ← linForm_orbitVec]
  simp

omit [Fintype F] in
/-- Two linear forms with coefficient one at `xⱼ` are equal if one divides the other. -/
private theorem orbitVec_eq_of_dvd {j : ι} {c d : {i // j < i} → F}
    (h : linForm (orbitVec j c) ∣ linForm (orbitVec j d)) : c = d := by
  have hne (c : {i // j < i} → F) : linForm (orbitVec j c) ≠ 0 := fun h => by
    have := congrFun (linForm_injective (h.trans (by simp [linForm] : (0 : MvPolynomial ι F) =
      linForm (0 : ι → F)))) j
    simp [orbitVec] at this
  have hdeg (c : {i // j < i} → F) : (linForm (orbitVec j c)).totalDegree = 1 :=
    (isHomogeneous_linForm _).totalDegree (hne c)
  obtain ⟨r, hr⟩ := h
  have hr0 : r ≠ 0 := fun h => hne d (by rw [hr, h, mul_zero])
  have h1 := congrArg totalDegree hr
  rw [totalDegree_mul_of_isDomain (hne c) hr0, hdeg, hdeg] at h1
  have h2 : r = C (r.coeff 0) := totalDegree_eq_zero_iff_eq_C.1 (by omega)
  rw [h2, mul_comm, ← smul_eq_C_mul, ← linForm_smul] at hr
  have h3 := linForm_injective hr
  have h4 : r.coeff 0 = 1 := by simpa [orbitVec] using (congrFun h3 j).symm
  rw [h4, one_smul] at h3
  funext i
  have h5 := congrFun h3 i
  have h6 : (i : ι) ≠ j := i.2.ne'
  simpa [orbitVec, h6, i.2] using h5.symm

omit [Fintype F] in
private theorem prime_orbitVec (j : ι) (c : {i // j < i} → F) :
    Prime (linForm (orbitVec j c)) := by
  obtain ⟨g, -, h⟩ := exists_linSubst_X_eq j c
  rw [linForm_orbitVec, ← h, ← polyAut_apply]
  exact (MulEquiv.prime_iff (polyAut ι F g)).2 prime_X

/-- The orbit product of `xⱼ` divides every invariant that is divisible by `xⱼ`. -/
theorem lowerOrbit_dvd {j : ι} {p : MvPolynomial ι F}
    (hp : p ∈ invariants (lowerUnitriangular ι F)) (hj : X j ∣ p) : lowerOrbit F j ∣ p := by
  simp only [lowerOrbit, ← linForm_orbitVec]
  refine Finset.prod_dvd_of_isRelPrime (fun c _ d _ hcd => ?_) fun c _ => ?_
  · exact (prime_orbitVec j c).irreducible.isRelPrime_iff_not_dvd.2 fun h =>
      hcd (orbitVec_eq_of_dvd h)
  · obtain ⟨g, hg, h⟩ := exists_linSubst_X_eq j c
    rw [linForm_orbitVec, ← h, ← hp g hg]
    exact map_dvd _ hj

theorem lowerOrbit_ne_zero (j : ι) : lowerOrbit F j ≠ 0 :=
  (algebraicIndependent_lowerOrbit ι F).ne_zero j

/-- The degree of the orbit product of `xⱼ` is `q^{#{i > j}}`. -/
theorem totalDegree_lowerOrbit (j : ι) :
    (lowerOrbit F j).totalDegree = Fintype.card F ^ #(above j) :=
  (isHomogeneous_lowerOrbit j).totalDegree (lowerOrbit_ne_zero j)

/-- **Invariants divisible by a variable.** An invariant of the lower unitriangular group that is
divisible by `xⱼ` and whose degree is at most `q^{#{i > j}}` is a scalar multiple of the orbit
product of `xⱼ`. -/
theorem eq_C_mul_lowerOrbit {j : ι} {p : MvPolynomial ι F}
    (hp : p ∈ invariants (lowerUnitriangular ι F)) (hj : X j ∣ p)
    (hdeg : p.totalDegree ≤ Fintype.card F ^ #(above j)) : ∃ a : F, p = C a * lowerOrbit F j := by
  obtain ⟨r, rfl⟩ := lowerOrbit_dvd hp hj
  rcases eq_or_ne r 0 with rfl | hr
  · exact ⟨0, by simp⟩
  rw [totalDegree_mul_of_isDomain (lowerOrbit_ne_zero j) hr, totalDegree_lowerOrbit] at hdeg
  refine ⟨r.coeff 0, ?_⟩
  rw [← totalDegree_eq_zero_iff_eq_C.1 (by omega : r.totalDegree = 0), mul_comm]

/-! ### Upper triangular matrices -/

variable (ι F)

omit [Fintype F] in
/-- The upper unitriangular group is the lower one for the reversed order. -/
theorem upperUnitriangularGroup_eq :
    TauCeti.upperUnitriangularGroup ι F = lowerUnitriangular ιᵒᵈ F := by
  ext g
  refine TauCeti.UpperUnitriangularGroup.mem_iff.trans ?_
  refine (Matrix.isUpperUnitriangular_def _).trans ?_
  exact ⟨fun h => ⟨h.2, fun i j hij => h.1 hij⟩, fun h => ⟨fun i j hij => h.2 i j hij, h.1⟩⟩

variable {ι} in
/-- The orbit product of the variable `xⱼ` under the upper unitriangular group:
`∏_c (xⱼ + ∑_{i < j} cᵢ xᵢ)`, a polynomial of degree `q^{#{i < j}}`. -/
def upperOrbit (j : ι) : MvPolynomial ι F :=
  ∏ c : {i // i < j} → F, (X j + ∑ i, c i • X (i : ι))

theorem upperOrbit_eq : (upperOrbit F : ι → MvPolynomial ι F) = lowerOrbit (ι := ιᵒᵈ) F := rfl

/-- The orbit products of the variables under the upper unitriangular group are algebraically
independent. -/
theorem algebraicIndependent_upperOrbit :
    AlgebraicIndependent F (upperOrbit F : ι → MvPolynomial ι F) :=
  algebraicIndependent_lowerOrbit ιᵒᵈ F

/-- The ring of invariants of the group of upper triangular matrices with ones on the diagonal over
a finite field is generated by the orbit products `∏_c (xⱼ + ∑_{i < j} cᵢ xᵢ)`. By
`algebraicIndependent_upperOrbit` it is the polynomial ring on them. -/
theorem invariants_upperUnitriangular :
    invariants (TauCeti.upperUnitriangularGroup ι F) =
      Algebra.adjoin F (Set.range (upperOrbit F : ι → MvPolynomial ι F)) := by
  rw [upperUnitriangularGroup_eq]
  exact invariants_lowerUnitriangular ιᵒᵈ F

end TopComb.InvariantTheory
