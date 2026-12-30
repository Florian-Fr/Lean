module

public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic

/-!
# Multiplicities of polynomials on grids and specializations of polynomial matrices

The multiplicity of a multivariate polynomial `p` at a point `c` is the least total degree of a
monomial of `p (X + c)`.

* `TopComb.DisjointRank.Multiplicity.grid_mult_sum_le`: for a nonzero polynomial `p` in `n`
  variables over any field and a finite set `S`, `|S|` times the sum of the multiplicities of `p`
  over the points of `S ^ n` is at most `deg p * |S| ^ n` (the multiplicity Schwartz–Zippel
  lemma).
* `TopComb.DisjointRank.Multiplicity.rank_defect_le_mult`: the rank deficiency of a specialized
  square polynomial matrix is at most the multiplicity of its determinant.
* `TopComb.DisjointRank.Multiplicity.grid_rank_deficiency_sum_le`: the sum over a grid of the rank
  deficiencies of the specializations of a polynomial matrix.
* `TopComb.DisjointRank.Multiplicity.exists_grid_half_rank`: if the grid has more than twice the
  entry degree many elements, some specialization has at least half of the generic rank.
-/

@[expose] public section

open scoped BigOperators
namespace TopComb.DisjointRank.Multiplicity
variable {F : Type*} [Field F]

/-- Translation at a point. Coefficients of this polynomial are Hasse coefficients. -/
noncomputable def shift {I : Type*} (c : I → F) :
    MvPolynomial I F →ₐ[F] MvPolynomial I F :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (c i))

@[simp] lemma shift_X {I : Type*} (c : I → F) (i : I) :
    shift c (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (c i) := by
  simp [shift]

lemma shift_C {I : Type*} (c : I → F) (x : F) :
    shift c (MvPolynomial.C x) = MvPolynomial.C x := by
  simp [shift]

lemma shift_leftInverse {I : Type*} (c : I → F) :
    Function.LeftInverse (shift (fun i => -c i)) (shift c) := by
  have h : (shift (fun i => -c i)).comp (shift c) = AlgHom.id F _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  exact fun p => DFunLike.congr_fun h p

lemma shift_ne_zero {I : Type*} (c : I → F) {p : MvPolynomial I F} (hp : p ≠ 0) :
    shift c p ≠ 0 := fun h => hp ((shift_leftInverse c).injective (h.trans (map_zero _).symm))

/-- The total degree of a monomial index. -/
def weight {I : Type*} (d : I →₀ ℕ) : ℕ := d.sum (fun _ n => n)

lemma weight_cons {n : ℕ} (i : ℕ) (d : Fin n →₀ ℕ) :
    weight (Finsupp.cons i d) = i + weight d := Finsupp.sum_cons n d i

/-- Minimum monomial weight of a nonzero polynomial (set to zero at zero). -/
noncomputable def order {I : Type*} (p : MvPolynomial I F) : ℕ := by
  classical
  exact if hp : p ≠ 0 then
    (p.support.image weight).min' ((MvPolynomial.support_nonempty.mpr hp).image _)
  else 0

lemma order_le_of_coeff {I : Type*} {p : MvPolynomial I F}
    {d : I →₀ ℕ} (h : p.coeff d ≠ 0) : order p ≤ weight d := by
  classical
  have hp : p ≠ 0 := by intro he; simp [he] at h
  unfold order
  rw [dite_eq_left hp]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨d,MvPolynomial.mem_support_iff.mpr h,rfl⟩)

lemma exists_coeff_order {I : Type*} {p : MvPolynomial I F} (hp : p ≠ 0) :
    ∃ d : I →₀ ℕ, p.coeff d ≠ 0 ∧ weight d = order p := by
  classical
  unfold order
  rw [dite_eq_left hp]
  obtain ⟨d, hd, he⟩ := Finset.mem_image.mp
    (Finset.min'_mem (p.support.image weight)
      ((MvPolynomial.support_nonempty.mpr hp).image _))
  exact ⟨d, MvPolynomial.mem_support_iff.mp hd, he⟩

/-- The multiplicity of `p` at `c`: the least total degree of a monomial of the translate of `p` by
`c`. -/
noncomputable def mult {I : Type*} (p : MvPolynomial I F) (c : I → F) : ℕ :=
  order (shift c p)

lemma mult_le_of_coeff {I : Type*} {p : MvPolynomial I F} {c : I → F}
    {d : I →₀ ℕ} (h : (shift c p).coeff d ≠ 0) : mult p c ≤ weight d :=
  order_le_of_coeff h

/-- A nonzero polynomial has a monomial of total degree equal to its multiplicity at `c` in its
translate by `c`. -/
lemma exists_coeff_mult {I : Type*} {p : MvPolynomial I F} (hp : p ≠ 0) (c : I → F) :
    ∃ d : I →₀ ℕ, (shift c p).coeff d ≠ 0 ∧ weight d = mult p c :=
  exists_coeff_order (shift_ne_zero c hp)

/-- Separate the first variable from the remaining variables in a translation. -/
lemma shift_finSucc {n : ℕ} (p : MvPolynomial (Fin (n+1)) F) (x : F) (c : Fin n → F) :
    MvPolynomial.finSuccEquiv F n (shift (Fin.cons x c) p) =
      (((MvPolynomial.finSuccEquiv F n p).map (shift c).toRingHom).comp
        (Polynomial.X + Polynomial.C (MvPolynomial.C x))) := by
  let e := (MvPolynomial.finSuccEquiv F n).toRingEquiv.toRingHom
  let f := e.comp (shift (Fin.cons x c)).toRingHom
  let g := (Polynomial.compRingHom
      (Polynomial.X + Polynomial.C (MvPolynomial.C x))).comp
      ((Polynomial.mapRingHom (shift c).toRingHom).comp e)
  have h : f = g := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [f, g, e, MvPolynomial.finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [f, g, e, MvPolynomial.finSuccEquiv_apply]
      · simp [f, g, e, MvPolynomial.finSuccEquiv_apply, map_add]
  exact DFunLike.congr_fun h p

/-- Take a fixed multivariate coefficient in every coefficient of a polynomial. -/
noncomputable def tailExtract {I : Type*} (d : I →₀ ℕ)
    (p : Polynomial (MvPolynomial I F)) : Polynomial F :=
  AddMonoidAlgebra.map
    ({ toFun := fun q => q.coeff d
       map_zero' := rfl
       map_add' := by intros; rfl } : MvPolynomial I F →+ F) p

@[simp] lemma tailExtract_coeff {I : Type*} (d : I →₀ ℕ)
    (p : Polynomial (MvPolynomial I F)) (j : ℕ) :
    (tailExtract d p).coeff j = (p.coeff j).coeff d := rfl

lemma tailExtract_add {I : Type*} (d : I →₀ ℕ)
    (p q : Polynomial (MvPolynomial I F)) :
    tailExtract d (p+q) = tailExtract d p + tailExtract d q := by
  ext j
  simp

lemma tailExtract_monomial {I : Type*} (d : I →₀ ℕ) (j : ℕ) (v : MvPolynomial I F) :
    tailExtract d (Polynomial.monomial j v) = Polynomial.monomial j (v.coeff d) := by
  ext i
  by_cases h : i = j <;> simp [Polynomial.coeff_monomial, h]

lemma tailExtract_natDegree_le {I : Type*} (d : I →₀ ℕ)
    (p : Polynomial (MvPolynomial I F)) :
    (tailExtract d p).natDegree ≤ p.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [tailExtract_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hj]
  rfl

/-- This extraction commutes with translation in the one remaining variable, over every
characteristic (in particular, no derivative factorials are used). -/
lemma tailExtract_taylor {I : Type*} (d : I →₀ ℕ) (x : F)
    (p : Polynomial (MvPolynomial I F)) :
    tailExtract d (Polynomial.taylor (MvPolynomial.C x) p) =
      Polynomial.taylor x (tailExtract d p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [tailExtract_add, hp, hq]
  | monomial j v =>
    rw [Polynomial.taylor_monomial, tailExtract_monomial, Polynomial.taylor_monomial]
    ext k
    simp only [tailExtract_coeff, Polynomial.coeff_C_mul]
    have hmap : (Polynomial.X + Polynomial.C (MvPolynomial.C x : MvPolynomial I F)) ^ j =
      Polynomial.map MvPolynomial.C ((Polynomial.X + Polynomial.C x) ^ j) := by
      simp
    rw [hmap, Polynomial.coeff_map, mul_comm v, MvPolynomial.coeff_C_mul, mul_comm]

lemma sum_rootMultiplicity_le (p : Polynomial F) (S : Finset F) :
    ∑ x : S, p.rootMultiplicity (x : F) ≤ p.natDegree := by
  classical
  change ∑ x ∈ S.attach, p.rootMultiplicity (x : F) ≤ p.natDegree
  rw [Finset.sum_attach S (fun x => p.rootMultiplicity x)]
  simp_rw [← Polynomial.count_roots]
  calc
    _ ≤ ∑ x ∈ S ∪ p.roots.toFinset, Multiset.count x p.roots :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = p.roots.card :=
      Multiset.sum_count_eq_card (fun x hx => Finset.mem_union_right _ (by simpa using hx))
    _ ≤ _ := p.card_roots'

/-- The multiplicity bound on a one-dimensional fiber, using one nonzero tail Hasse
coefficient of the leading coefficient polynomial. -/
lemma fiber_mult_sum_le {n : ℕ} (p : MvPolynomial (Fin (n+1)) F) (hp : p ≠ 0)
    (S : Finset F) (c : Fin n → F) :
    ∑ x : S, mult p (Fin.cons (x : F) c) ≤
      S.card * mult (MvPolynomial.finSuccEquiv F n p).leadingCoeff c +
        (MvPolynomial.finSuccEquiv F n p).natDegree := by
  classical
  let p' := MvPolynomial.finSuccEquiv F n p
  let q := p'.leadingCoeff
  let k := p'.natDegree
  have hp' : p' ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hp
  have hq : q ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp'
  obtain ⟨d, hd, hweight⟩ := exists_coeff_mult hq c
  let Q := tailExtract d (p'.map (shift c).toRingHom)
  have hQcoeff : Q.coeff k = (shift c q).coeff d := by
    simp [Q, q, k, Polynomial.coeff_natDegree]
  have hQ : Q ≠ 0 := by intro he; rw [he] at hQcoeff; exact hd hQcoeff.symm
  have hdegree : Q.natDegree ≤ k :=
    (tailExtract_natDegree_le _ _).trans Polynomial.natDegree_map_le
  have hpoint (x : F) : mult p (Fin.cons x c) ≤ mult q c + Q.rootMultiplicity x := by
    let j := (Polynomial.taylor x Q).natTrailingDegree
    have hj : (Polynomial.taylor x Q).coeff j ≠ 0 :=
      Polynomial.coeff_natTrailingDegree_ne_zero.mpr
        (fun he => hQ ((Polynomial.taylor_eq_zero _ _).mp he))
    have hcoeff : (shift (Fin.cons x c) p).coeff (Finsupp.cons j d) =
        (Polynomial.taylor x Q).coeff j := by
      rw [← MvPolynomial.finSuccEquiv_coeff_coeff, shift_finSucc, ← Polynomial.taylor_apply,
        ← tailExtract_coeff, tailExtract_taylor]
    have hm := mult_le_of_coeff (hcoeff.symm ▸ hj)
    rw [weight_cons, hweight] at hm
    have hroot : Q.rootMultiplicity x = j := Polynomial.rootMultiplicity_eq_natTrailingDegree
    omega
  calc
    _ ≤ ∑ x : S, (mult q c + Q.rootMultiplicity (x : F)) :=
      Finset.sum_le_sum (fun x _ => hpoint x)
    _ = S.card * mult q c + ∑ x : S, Q.rootMultiplicity (x : F) := by
      rw [Finset.sum_add_distrib]
      simp
    _ ≤ S.card * mult q c + k := Nat.add_le_add_left ((sum_rootMultiplicity_le Q S).trans hdegree) _

/-- Multiplicity Schwartz--Zippel, in a denominator-free form also valid for n=0.
The coefficient-field characteristic is arbitrary. -/
theorem grid_mult_sum_le : ∀ {n : ℕ} (p : MvPolynomial (Fin n) F), p ≠ 0 →
    ∀ S : Finset F,
      S.card * (∑ c : Fin n → S, mult p (fun i => (c i : F))) ≤
        p.totalDegree * S.card ^ n
  | 0, p, hp, S => by
    classical
    have hm (c : Fin 0 → S) : mult p (fun i => (c i : F)) = 0 := by
      have hc : p.coeff 0 ≠ 0 := by
        intro h
        exact hp (p.eq_C_of_isEmpty.trans (by simp [h]))
      have he : (shift (fun i => (c i : F)) p).coeff 0 =
          p.coeff 0 := by
        conv_lhs => rw [p.eq_C_of_isEmpty, shift_C, MvPolynomial.coeff_C]
        simp
      have hh := mult_le_of_coeff (d := 0) (he.symm ▸ hc)
      simpa [weight] using hh
    simp [hm]
  | n+1,p,hp,S => by
    classical
    let p' := MvPolynomial.finSuccEquiv F n p
    let q := p'.leadingCoeff
    let k := p'.natDegree
    have hp' : p' ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hp
    have hq : q ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp'
    have hdeg : q.totalDegree + k ≤ p.totalDegree :=
      MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le p k
        (by
          change p'.coeff k ≠ 0
          rw [show p'.coeff k = q from Polynomial.coeff_natDegree]
          exact hq)
    have hsum : (∑ c : Fin (n+1) → S, mult p (fun i => (c i : F))) =
        ∑ c : Fin n → S, ∑ x : S, mult p (Fin.cons (x : F) (fun i => (c i : F))) := by
      let e : ((Fin n → S) × S) ≃ (Fin (n+1) → S) :=
        (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => S))
      rw [← Fintype.sum_prod_type (fun z : (Fin n → S) × S =>
        mult p (Fin.cons (z.2 : F) (fun i => (z.1 i : F))))]
      symm
      apply Fintype.sum_equiv e
      intro z
      congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [e]
    have hsum' : (∑ c : Fin n → S, ∑ x : S,
          mult p (Fin.cons (x : F) (fun i => (c i : F)))) ≤
        S.card * (∑ c : Fin n → S, mult q (fun i => (c i : F))) + S.card ^ n * k := by
      calc
        _ ≤ ∑ c : Fin n → S, (S.card * mult q (fun i => (c i : F)) + k) :=
          Finset.sum_le_sum (fun c _ => fiber_mult_sum_le p hp S (fun i => (c i : F)))
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
    have hrec := grid_mult_sum_le q hq S
    rw [hsum]
    calc
      _ ≤ S.card * (S.card * (∑ c : Fin n → S, mult q (fun i => (c i : F))) + S.card ^ n * k) :=
        Nat.mul_le_mul_left _ hsum'
      _ ≤ S.card * (q.totalDegree * S.card ^ n + S.card ^ n * k) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right hrec _)
      _ = (q.totalDegree + k) * S.card ^ (n+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hdeg

section Vanishing

lemma weight_add {I : Type*} (d e : I →₀ ℕ) : weight (d+e) = weight d + weight e := by
  unfold weight
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

lemma weight_eq_zero {I : Type*} {d : I →₀ ℕ} (h : weight d = 0) : d = 0 := by
  classical
  by_contra hn
  have hh : 0 < weight d := Finsupp.sum_pos
    (fun i hi => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)) hn
  omega

/-- All monomials of total degree less than k have zero coefficient. -/
def vanishesBelow {I : Type*} (p : MvPolynomial I F) (k : ℕ) : Prop :=
  ∀ d : I →₀ ℕ, weight d < k → p.coeff d = 0

lemma vanishesBelow_zero {I : Type*} (p : MvPolynomial I F) :
    vanishesBelow p 0 := fun _ h => (Nat.not_lt_zero _ h).elim

lemma vanishesBelow_one {I : Type*} {p : MvPolynomial I F} (h : p.coeff 0 = 0) :
    vanishesBelow p 1 := by
  intro d hd
  have hd' : weight d = 0 := by omega
  simpa [weight_eq_zero hd'] using h

lemma vanishesBelow_add {I : Type*} {p q : MvPolynomial I F} {k : ℕ}
    (hp : vanishesBelow p k) (hq : vanishesBelow q k) :
    vanishesBelow (p+q) k := by
  intro d hd
  change p.coeff d + q.coeff d = 0
  rw [hp d hd, hq d hd, zero_add]

/-- Orders of vanishing add under multiplication. -/
lemma vanishesBelow_mul {I : Type*} {p q : MvPolynomial I F} {k l : ℕ}
    (hp : vanishesBelow p k) (hq : vanishesBelow q l) :
    vanishesBelow (p*q) (k+l) := by
  classical
  intro d hd
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro z hz
  have hh : z.1 + z.2 = d := Finset.mem_antidiagonal.mp hz
  have hw : weight z.1 + weight z.2 = weight d := by rw [← weight_add, hh]
  by_cases h : weight z.1 < k
  · rw [hp _ h, zero_mul]
  · rw [hq _ (by omega), mul_zero]

lemma vanishesBelow_prod {I J : Type*} (S : Finset J) (p : J → MvPolynomial I F)
    (k : J → ℕ) (h : ∀ j ∈ S, vanishesBelow (p j) (k j)) :
    vanishesBelow (∏ j ∈ S, p j) (∑ j ∈ S, k j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp; exact vanishesBelow_zero _
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact vanishesBelow_mul (h j (Finset.mem_insert_self ..))
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

lemma vanishesBelow_sum {I J : Type*} (S : Finset J) (p : J → MvPolynomial I F)
    (k : ℕ) (h : ∀ j ∈ S, vanishesBelow (p j) k) :
    vanishesBelow (∑ j ∈ S, p j) k := by
  classical
  intro d hd
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero (fun j hj => h j hj _ hd)

lemma le_order_of_vanishesBelow {I : Type*} {p : MvPolynomial I F}
    (hp : p ≠ 0) {k : ℕ} (h : vanishesBelow p k) : k ≤ order p := by
  obtain ⟨d, hd, hweight⟩ := exists_coeff_order hp
  by_contra hn
  exact hd (h d (by omega))

lemma shift_constantCoeff {I : Type*} (c : I → F) (p : MvPolynomial I F) :
    (shift c p).coeff 0 = MvPolynomial.eval c p := by
  have h : MvPolynomial.constantCoeff.comp (shift c).toRingHom = MvPolynomial.eval c := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp
  exact DFunLike.congr_fun h p

end Vanishing

section Determinants
open Matrix
variable {I ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every determinant term contains one entry from each row. -/
theorem det_vanishesBelow (M : Matrix ι ι (MvPolynomial I F))
    (k : ι → ℕ) (h : ∀ i j, vanishesBelow (M i j) (k i)) :
    vanishesBelow M.det (∑ i, k i) := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply']
  apply vanishesBelow_sum
  intro σ _
  simpa only [zero_add, Matrix.transpose_apply] using
    vanishesBelow_mul (vanishesBelow_zero (↑↑(Equiv.Perm.sign σ) : MvPolynomial I F))
      (vanishesBelow_prod Finset.univ (fun i => M i (σ i)) k (fun i _ => h i (σ i)))

/-- The deficiency of an evaluated matrix's rank is no greater than the Hasse multiplicity
of its determinant. -/
theorem rank_defect_le_mult (M : Matrix ι ι (MvPolynomial I F)) (hM : M.det ≠ 0)
    (c : I → F) :
    Fintype.card ι - (M.map (MvPolynomial.eval c)).rank ≤ mult M.det c := by
  classical
  let A := M.map (MvPolynomial.eval c)
  obtain ⟨V,U,e,hV,hU,hform⟩ := Matrix.exists_rank_normal_form A
  let N : Matrix ι ι (MvPolynomial I F) :=
    V.map MvPolynomial.C * M.map (shift c).toRingHom * U.map MvPolynomial.C
  have hN : N.map MvPolynomial.constantCoeff = V * A * U := by
    unfold N
    simp only [Matrix.map_mul]
    congr 1
    · congr 1
      · ext i j; simp
      · ext i j
        exact shift_constantCoeff c (M i j)
    · ext i j; simp
  let k : ι → ℕ := fun i => match e i with
    | Sum.inl _ => 0
    | Sum.inr _ => 1
  have hk : (∑ i, k i) = Fintype.card ι - A.rank := by
    have hh := Fintype.sum_equiv e k (fun i => match i with
      | Sum.inl _ => (0:ℕ)
      | Sum.inr _ => 1) (fun _ => rfl)
    rw [hh, Fintype.sum_sum_type]
    simp
  have hv : vanishesBelow N.det (Fintype.card ι - A.rank) := by
    rw [← hk]
    apply det_vanishesBelow
    intro i j
    cases hi : e i with
    | inl u => simpa [k,hi] using vanishesBelow_zero (N i j)
    | inr u =>
      have hn : (N i j).coeff 0 = 0 := by
        have hh := congrFun (congrFun (hN.trans hform) i) j
        change (N i j).coeff 0 =
          (Matrix.fromBlocks 1 0 0 0 : Matrix _ _ F) (e i) (e j) at hh
        rwa [hi, show (Matrix.fromBlocks 1 0 0 0 : Matrix _ _ F)
          (Sum.inr u) (e j) = 0 by cases e j <;> simp] at hh
      simpa [k,hi] using vanishesBelow_one hn
  have hdet : N.det = MvPolynomial.C (V.det * U.det) * shift c M.det := by
    unfold N
    rw [Matrix.det_mul, Matrix.det_mul]
    simp only [← RingHom.mapMatrix_apply, ← RingHom.map_det, AlgHom.toRingHom_eq_coe]
    rw [map_mul MvPolynomial.C]
    change MvPolynomial.C V.det * shift c M.det * MvPolynomial.C U.det =
      MvPolynomial.C V.det * MvPolynomial.C U.det * shift c M.det
    ac_rfl
  have hc : V.det * U.det ≠ 0 :=
    mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp hV).ne_zero
      ((Matrix.isUnit_iff_isUnit_det _).mp hU).ne_zero
  have hvan : vanishesBelow (shift c M.det) (Fintype.card ι - A.rank) := by
    intro d hd
    have hh := hv d hd
    rw [hdet, MvPolynomial.coeff_C_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left hc
  exact le_order_of_vanishesBelow (shift_ne_zero c hM) hvan

end Determinants

section DegreeAndMinor
open Matrix

variable {I u v : Type*} [Fintype u] [Fintype v]

/-- A matrix with entries of degree at most D has determinant degree at most D times
its size. -/
theorem det_totalDegree_le [DecidableEq u] (M : Matrix u u (MvPolynomial I F)) (D : ℕ)
    (h : ∀ i j, (M i j).totalDegree ≤ D) :
    M.det.totalDegree ≤ Fintype.card u * D := by
  classical
  rw [Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro σ _
  calc
    _ ≤ (∏ i, M (σ i) i).totalDegree := MvPolynomial.totalDegree_smul_le _ _
    _ ≤ ∑ i, (M (σ i) i).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _i : u, D := Finset.sum_le_sum (fun i _ => h (σ i) i)
    _ = _ := by simp

/-- A full rank square matrix has nonzero determinant, via a right inverse. -/
lemma det_ne_zero_of_fullRank [DecidableEq u] (M : Matrix u u F)
    (h : M.rank = Fintype.card u) : M.det ≠ 0 := by
  classical
  have hs := Matrix.mulVec_surjective_iff_rank_eq_card.mpr h
  have hcol : ∀ j : u, ∃ w : u → F, M.mulVec w = (1 : Matrix u u F).col j :=
    fun j => hs _
  choose w hw using hcol
  let B : Matrix u u F := fun i j => w j i
  apply Matrix.det_ne_zero_of_right_inverse (B:=B)
  ext i j
  exact congrFun (hw j) i

/-- Select a determinant minor of size exactly the rank. -/
theorem exists_rank_minor (M : Matrix u v F) :
    ∃ a : Fin M.rank → u, ∃ b : Fin M.rank → v,
      (M.submatrix a b).det ≠ 0 := by
  classical
  obtain ⟨f,hf,_,hli⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range M.row)
  have hr := M.rank_eq_finrank_span_row
  let a' : Fin (Module.finrank F (Submodule.span F (Set.range M.row))) → u :=
    fun i => Classical.choose (hf i)
  have ha' : ∀ i, M.row (a' i) = f i := fun i => Classical.choose_spec (hf i)
  let a : Fin M.rank → u := fun i => a' (Fin.cast hr i)
  let B : Matrix (Fin M.rank) v F := M.submatrix a id
  have hBrow : B.row = f ∘ Fin.cast hr := by
    funext i j
    exact congrFun (ha' (Fin.cast hr i)) j
  have hB : B.rank = M.rank := by
    have hi : LinearIndependent F B.row := by
      rw [hBrow]
      exact hli.comp _ (Fin.cast_injective _)
    simpa using hi.rank_matrix
  obtain ⟨g,hg,_,hgi⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range B.col)
  have hr' : M.rank = Module.finrank F (Submodule.span F (Set.range B.col)) :=
    hB.symm.trans B.rank_eq_finrank_span_cols
  let b' : Fin (Module.finrank F (Submodule.span F (Set.range B.col))) → v :=
    fun i => Classical.choose (hg i)
  have hb' : ∀ i, B.col (b' i) = g i := fun i => Classical.choose_spec (hg i)
  let b : Fin M.rank → v := fun i => b' (Fin.cast hr' i)
  let C : Matrix (Fin M.rank) (Fin M.rank) F := B.submatrix id b
  have hCcol : C.col = g ∘ Fin.cast hr' := by
    funext i j
    exact congrFun (hb' (Fin.cast hr' i)) j
  have hC : C.rank = Fintype.card (Fin M.rank) := by
    rw [← Matrix.rank_transpose]
    apply LinearIndependent.rank_matrix
    rw [Matrix.row_transpose, hCcol]
    exact hgi.comp _ (Fin.cast_injective _)
  exact ⟨a,b, det_ne_zero_of_fullRank C hC⟩

end DegreeAndMinor

section GridRank
open Matrix
variable {u v : Type*} [Fintype u] [Fintype v] {n : ℕ}

/-- The matrix rank before specialization. -/
noncomputable def genericRank (M : Matrix u v (MvPolynomial (Fin n) F)) : ℕ :=
  (M.map (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)))).rank

/-- Polynomial matrix specialization cannot increase generic rank. -/
theorem eval_rank_le_generic (M : Matrix u v (MvPolynomial (Fin n) F)) (c : Fin n → F) :
    (M.map (MvPolynomial.eval c)).rank ≤ genericRank M := by
  classical
  let M' := M.map (MvPolynomial.eval c)
  obtain ⟨a,b,hdet⟩ := exists_rank_minor M'
  let B := M.submatrix a b
  have hb : B.det ≠ 0 := by
    have he : (MvPolynomial.eval c) B.det = (M'.submatrix a b).det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map]
    intro h
    rw [h,map_zero] at he
    exact hdet he.symm
  let ϕ := algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))
  have hϕ : Function.Injective ϕ := IsFractionRing.injective _ _
  have hb' : (B.map ϕ).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact fun hh => hb (hϕ (hh.trans (map_zero ϕ).symm))
  have hr : (B.map ϕ).rank = M'.rank := by simp [Matrix.rank_of_det_ne_zero hb']
  have hsub := Matrix.rank_submatrix_le (M.map ϕ) a b
  rwa [Matrix.submatrix_map, ← show B = M.submatrix a b from rfl, hr] at hsub

/-- Exact sum of rank deficiency bound on any grid. A higher-dimensional matrix can
be treated just by a generic maximal minor. -/
theorem grid_rank_deficiency_sum_le (M : Matrix u v (MvPolynomial (Fin n) F))
    (D : ℕ) (hD : ∀ i j, (M i j).totalDegree ≤ D) (S : Finset F) :
    S.card * (∑ c : Fin n → S, (genericRank M - (M.map
        (MvPolynomial.eval (fun i => (c i : F)))).rank)) ≤
      (genericRank M * D) * S.card ^ n := by
  classical
  let ϕ := algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))
  let M' := M.map ϕ
  obtain ⟨a,b,hdet⟩ := exists_rank_minor M'
  let B := M.submatrix a b
  have hb : B.det ≠ 0 := by
    have he : ϕ B.det = (M'.submatrix a b).det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map]
    intro h
    rw [h,map_zero] at he
    exact hdet he.symm
  have hdeg : B.det.totalDegree ≤ genericRank M * D := by
    change B.det.totalDegree ≤ M'.rank * D
    simpa using det_totalDegree_le B D (fun i j => hD (a i) (b j))
  have hpoint (c : Fin n → F) :
      genericRank M - (M.map (MvPolynomial.eval c)).rank ≤ mult B.det c := by
    have h := rank_defect_le_mult B hb c
    have hs := Matrix.rank_submatrix_le (M.map (MvPolynomial.eval c)) a b
    rw [Matrix.submatrix_map, ← show B = M.submatrix a b from rfl] at hs
    have h' : genericRank M = Fintype.card (Fin M'.rank) := by rw [Fintype.card_fin]; rfl
    rw [← h'] at h
    omega
  calc
    _ ≤ S.card * ∑ c : Fin n → S, mult B.det (fun i => (c i : F)) :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun c _ => hpoint _))
    _ ≤ B.det.totalDegree * S.card ^ n := grid_mult_sum_le B.det hb S
    _ ≤ _ := Nat.mul_le_mul_right _ hdeg

/-- If the grid has more than twice the entry degree many elements, some specialization
retains at least half of generic rank. -/
theorem exists_grid_half_rank (M : Matrix u v (MvPolynomial (Fin n) F))
    (D : ℕ) (hD : ∀ i j, (M i j).totalDegree ≤ D) (S : Finset F)
    (hS : 2*D < S.card) :
    ∃ c : Fin n → S, genericRank M ≤ 2 * (M.map
      (MvPolynomial.eval (fun i => (c i : F)))).rank := by
  classical
  have hSpos : 0 < S.card := by omega
  have hSn : 0 < S.card ^ n := pow_pos hSpos _
  let g := genericRank M
  have hdef := grid_rank_deficiency_sum_le M D hD S
  by_contra hn
  push Not at hn
  have hpoint (c : Fin n → S) :
      g ≤ 2 * (g - (M.map (MvPolynomial.eval (fun i => (c i : F)))).rank) := by
    have h := hn c
    change 2 * (M.map (MvPolynomial.eval (fun i => (c i : F)))).rank < g at h
    omega
  have hg : 0 < g := by
    have hne : S.Nonempty := Finset.card_pos.mp hSpos
    obtain ⟨x,hx⟩ := hne
    have hh := hn (fun _ => ⟨x,hx⟩)
    change 2 * _ < g at hh
    omega
  have hsum : S.card ^ n * g ≤
      2 * ∑ c : Fin n → S, (g - (M.map
        (MvPolynomial.eval (fun i => (c i : F)))).rank) := by
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n → S)))
      (fun c _ => hpoint c)
    rw [← Finset.mul_sum] at hh
    simpa using hh
  change S.card * (∑ c : Fin n → S, (g - _)) ≤ (g * D) * S.card ^ n at hdef
  have hineq : (S.card * g) * S.card ^ n ≤ (2*D*g) * S.card ^ n := by
    calc
      _ = S.card * (S.card ^ n * g) := by ring
      _ ≤ S.card * (2 * ∑ c : Fin n → S, (g - (M.map
        (MvPolynomial.eval (fun i => (c i : F)))).rank)) := Nat.mul_le_mul_left _ hsum
      _ = 2 * (S.card * ∑ c : Fin n → S, (g - (M.map
        (MvPolynomial.eval (fun i => (c i : F)))).rank)) := by ring
      _ ≤ 2 * ((g*D)*S.card^n) := Nat.mul_le_mul_left _ hdef
      _ = _ := by ring
  have hh := Nat.le_of_mul_le_mul_right hineq hSn
  have hh' := Nat.le_of_mul_le_mul_right hh hg
  omega

end GridRank

end TopComb.DisjointRank.Multiplicity
