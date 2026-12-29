module

public import TopComb.SimonProductTverberg.OddTwoCoefficients
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.FieldTheory.Finite.Polynomial

@[expose] public section

/-!
# Moore determinants for odd-prime balanced coefficients

The product of the normalized linear forms (last nonzero coefficient one) is the
Moore determinant. The proof is by replacing the last column by the additive polynomial
of the preceding variables.
-/

noncomputable section

open Finset MvPolynomial

namespace TopComb.SimonProductTverberg

section Moore

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {A : Type*} [CommRing A] [Algebra (ZMod p) A]

/-- The product of linear forms normalized at their highest nonzero coefficient. -/
def normalizedMoore {k : ℕ} (v : Fin k → A) : A :=
  ∏ i, ∏ a : Fin i.val → ZMod p,
    (v i + ∑ j : Fin i.val, a j • v ⟨j.val,j.isLt.trans i.isLt⟩)

/-- The Moore matrix with rows indexed by variables and columns by Frobenius powers. -/
def mooreMatrix {k : ℕ} (v : Fin k → A) : Matrix (Fin k) (Fin k) A :=
  Matrix.of fun i j => v i ^ p^j.val

private theorem eval_spanProd_univ_eq_sum {k : ℕ} (v : Fin k → A) (x : A) :
    (InvariantTheory.spanProd (ZMod p) v univ).eval x =
      ∑ j : Fin (k+1), (InvariantTheory.spanProd (ZMod p) v univ).coeff (p^j.val) * x^p^j.val := by
  conv_lhs => rw [InvariantTheory.spanProd_eq_sum]
  simp only [Fintype.card_fin, Finset.card_univ, ZMod.card, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  exact (Fin.sum_univ_eq_sum_range (fun j => (InvariantTheory.spanProd (ZMod p) v univ).coeff (p^j) * x^p^j) (k+1)).symm

private theorem eval_spanProd_univ_zero {k : ℕ} (v : Fin k → A) (i : Fin k) :
    (InvariantTheory.spanProd (ZMod p) v univ).eval (v i) = 0 := by
  rw [InvariantTheory.spanProd_univ, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ (Pi.single i (-1 : ZMod p))) ?_
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- The normalized Moore product is the determinant, by the additive-polynomial
column operation. -/
theorem normalizedMoore_eq_det : ∀ {k : ℕ} (v : Fin k → A),
    normalizedMoore (p := p) v = (mooreMatrix (p := p) v).det
  | 0, v => by simp [normalizedMoore, Matrix.det_isEmpty]
  | k+1, v => by
    classical
    let u : Fin k → A := fun i => v i.castSucc
    let M := mooreMatrix (p := p) v
    let L := InvariantTheory.spanProd (ZMod p) u univ
    let c : Fin (k+1) → A := fun j => L.coeff (p^j.val)
    have hc : c (Fin.last k) = 1 := by
      simpa [c,L,ZMod.card] using
        InvariantTheory.coeff_spanProd_card (F := ZMod p) u (univ : Finset (Fin k))
    have h1 := M.det_updateCol_sum (Fin.last k) c
    have hcol : (fun i => ∑ j, c j • M i j) = fun i => L.eval (v i) :=
      funext fun i => (eval_spanProd_univ_eq_sum u (v i)).symm
    have h0 (i : Fin k) : L.eval (v i.castSucc) = 0 := eval_spanProd_univ_zero u i
    rw [hc, one_smul, hcol, Matrix.det_succ_column _ (Fin.last k), Fin.sum_univ_castSucc] at h1
    simp only [Matrix.updateCol_self, h0, mul_zero, zero_mul, sum_const_zero, zero_add,
      Fin.val_last] at h1
    have hsign : (-1 : A) ^ (k+k) = 1 := by rw [← two_mul, pow_mul]; simp
    rw [hsign, one_mul] at h1
    have hsub : (M.updateCol (Fin.last k) fun i => L.eval (v i)).submatrix
        (Fin.last k).succAbove (Fin.last k).succAbove = mooreMatrix (p := p) u := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.updateCol_ne (Fin.succAbove_ne _ _)]
      simp [M,mooreMatrix,u]
    rw [hsub, ← normalizedMoore_eq_det u] at h1
    change _ = M.det
    rw [← h1, normalizedMoore, Fin.prod_univ_castSucc]
    have hfirst : (∏ i : Fin k, ∏ a : Fin i.castSucc.val → ZMod p,
        (v i.castSucc + ∑ j : Fin i.castSucc.val, a j • v ⟨j.val,j.isLt.trans i.castSucc.isLt⟩)) =
        normalizedMoore (p := p) u := by
      rfl
    rw [hfirst]
    simp only [Fin.val_last]
    rw [mul_comm]
    congr 1
    simp only [L, InvariantTheory.spanProd_univ, Polynomial.eval_prod,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    rfl

end Moore



section EulerFactor

variable {p ell : ℕ} [Fact (Nat.Prime p)]

private def pivotValue (b : Fin ((p-1)/2)) : ZMod p := ((b.val+1 : ℕ) : ZMod p)

private theorem pivotValue_ne_zero (b : Fin ((p-1)/2)) : pivotValue b ≠ 0 := by
  have hp := (Fact.out : Nat.Prime p).pos
  have hb := b.isLt
  apply ZMod.val_pos.mp
  rw [pivotValue, ZMod.val_natCast_of_lt (by omega)]
  omega

private theorem pivotLinearFormula (i : Fin ell)
    (a : Fin i.val → ZMod p) (b : Fin ((p-1)/2)) :
    oddLinear ((pivotFiberEquiv i).symm (a,b)).val.val =
      C (pivotValue b) * (MvPolynomial.X i : MvPolynomial (Fin ell) (ZMod p)) +
      ∑ j : Fin i.val, C (a j) * MvPolynomial.X ⟨j.val,j.isLt.trans i.isLt⟩ := by
  classical
  let v := ((pivotFiberEquiv i).symm (a,b)).val.val
  have hvj (j : Fin ell) : v j =
      if h : j < i then a ⟨j.val,h⟩ else if j = i then pivotValue b else 0 :=
    pivotFiberEquiv_symm_apply i (a,b) j
  change (∑ j, C (v j) * MvPolynomial.X j) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.Iic i)) (fun j _ hj => ?_)]
  · rw [← Finset.insert_Iio, Finset.sum_insert Finset.notMem_Iio_self, hvj]
    simp only [lt_irrefl, dite_false, ite_true]
    congr 1
    have hio : Finset.Iio i = univ.map (Fin.castLEEmb (Nat.le_of_lt i.isLt)) := by
      ext j
      simp only [Finset.mem_Iio, Finset.mem_map, Finset.mem_univ, true_and]
      constructor
      · intro h
        exact ⟨⟨j.val,h⟩, Fin.ext rfl⟩
      · rintro ⟨j', rfl⟩
        exact j'.isLt
    rw [hio, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro j _
    have hj : (Fin.castLEEmb (Nat.le_of_lt i.isLt) j : Fin ell) < i := j.isLt
    rw [hvj, dite_eq_left hj]
    rfl
  · simp only [Finset.mem_Iic, not_le] at hj
    rw [hvj, dite_eq_right (not_lt_of_ge hj.le), ite_eq_right (ne_of_gt hj), map_zero, zero_mul]

private theorem pivotLinearScaled (i : Fin ell)
    (a : Fin i.val → ZMod p) (b : Fin ((p-1)/2)) :
    oddLinear ((pivotFiberEquiv i).symm (a,b)).val.val =
      C (pivotValue b) *
        ((MvPolynomial.X i : MvPolynomial (Fin ell) (ZMod p)) +
        ∑ j : Fin i.val, (a j / pivotValue b) • MvPolynomial.X ⟨j.val,j.isLt.trans i.isLt⟩) := by
  rw [pivotLinearFormula, mul_add, mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ (pivotValue_ne_zero b)]

private theorem pivotFiberProduct (i : Fin ell) (b : Fin ((p-1)/2)) :
    (∏ a : Fin i.val → ZMod p, oddLinear ((pivotFiberEquiv i).symm (a,b)).val.val) =
      C ((pivotValue b)^p^i.val) *
        (∏ a : Fin i.val → ZMod p,
          ((MvPolynomial.X i : MvPolynomial (Fin ell) (ZMod p)) +
            ∑ j : Fin i.val, a j • MvPolynomial.X ⟨j.val,j.isLt.trans i.isLt⟩)) := by
  simp_rw [pivotLinearScaled, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← map_pow]
  congr 1
  let e : (Fin i.val → ZMod p) ≃ (Fin i.val → ZMod p) :=
    { toFun := fun a j => a j / pivotValue b
      invFun := fun a j => a j * pivotValue b
      left_inv := fun a => funext fun j => div_mul_cancel₀ _ (pivotValue_ne_zero b)
      right_inv := fun a => funext fun j => mul_div_cancel_right₀ _ (pivotValue_ne_zero b) }
  exact Fintype.prod_equiv e _ _ fun _ => rfl

/-- The odd Euler polynomial is a nonzero scalar times the half-power of the Moore
determinant, in arbitrary rank. -/
theorem exists_oddEuler_moore_scalar :
    ∃ c : ZMod p, c ≠ 0 ∧
      oddEulerPolynomial p ell = C c *
        (mooreMatrix (p := p) (fun i : Fin ell => (MvPolynomial.X i : MvPolynomial (Fin ell) (ZMod p)))).det ^ ((p-1)/2) := by
  classical
  let c : ZMod p := ∏ i : Fin ell, ∏ b : Fin ((p-1)/2), (pivotValue b)^p^i.val
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
    Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (pivotValue_ne_zero b)
  refine ⟨c,hc,?_⟩
  rw [← normalizedMoore_eq_det]
  have hfib : oddEulerPolynomial p ell =
      ∏ i : Fin ell, ∏ a : {a : OddReps p ell // oddPivot a = i}, oddLinear a.val.val := by
    change (∏ a : OddReps p ell, oddLinear a.val) = _
    calc
      (∏ a : OddReps p ell, oddLinear a.val) =
          ∏ z : (Σ i : Fin ell, {a : OddReps p ell // oddPivot a = i}), oddLinear z.2.val.val :=
        Fintype.prod_equiv (Equiv.sigmaFiberEquiv (oddPivot (ell := ell) (p := p))).symm
          _ _ fun _ => rfl
      _ = _ := by rw [Fintype.prod_sigma]
  have hprod (i : Fin ell) :
      (∏ a : {a : OddReps p ell // oddPivot a = i}, oddLinear a.val.val) =
      ∏ b : Fin ((p-1)/2), ∏ a : Fin i.val → ZMod p,
        oddLinear ((pivotFiberEquiv i).symm (a,b)).val.val := by
    calc
      _ = ∏ z : (Fin i.val → ZMod p) × Fin ((p-1)/2),
          oddLinear ((pivotFiberEquiv i).symm z).val.val :=
        Fintype.prod_equiv (pivotFiberEquiv i) _ _ fun a => by simp
      _ = _ := Fintype.prod_prod_type_right _
  simp_rw [hfib,hprod,pivotFiberProduct,Finset.prod_mul_distrib,
    ← map_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_pow]
  rfl

end EulerFactor



section Pairing

/-- For a base at least three, a sum of two powers determines the two exponents
up to their order. -/
private theorem two_powers_eq_pair {p a b c d : ℕ} (hp : 3 ≤ p)
    (h : p^a + p^b = p^c + p^d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hm : max a b = max c d := by
    have hbound (x y : ℕ) : p^x + p^y ≤ 2*p^(max x y) := by
      have hx := Nat.pow_le_pow_right (by omega : 0 < p) (le_max_left x y)
      have hy := Nat.pow_le_pow_right (by omega : 0 < p) (le_max_right x y)
      omega
    have hlt (x y : ℕ) (hxy : x < y) : 2*p^x < p^y := by
      apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by omega : 0 < p) (Nat.succ_le_of_lt hxy))
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
    have hmax (x y : ℕ) : p^(max x y) ≤ p^x + p^y := by
      rcases le_total x y with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    rcases lt_trichotomy (max a b) (max c d) with hh | hh | hh
    · have := (hbound a b).trans_lt (hlt _ _ hh)
      have := hmax c d
      omega
    · exact hh
    · have := (hbound c d).trans_lt (hlt _ _ hh)
      have := hmax a b
      omega
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
  · rw [max_eq_right hab, max_eq_right hcd] at hm
    subst d
    exact Or.inl ⟨Nat.pow_right_injective (by omega) (Nat.add_right_cancel h),rfl⟩
  · rw [max_eq_right hab, max_eq_left hcd] at hm
    subst c
    have he : p^a = p^d := by omega
    exact Or.inr ⟨Nat.pow_right_injective (by omega) he,rfl⟩
  · rw [max_eq_left hab, max_eq_right hcd] at hm
    subst d
    have he : p^b = p^c := by omega
    exact Or.inr ⟨rfl,Nat.pow_right_injective (by omega) he⟩
  · rw [max_eq_left hab, max_eq_left hcd] at hm
    subst c
    exact Or.inl ⟨rfl,Nat.pow_right_injective (by omega) (Nat.add_left_cancel h)⟩

private def pairIdx {r : ℕ} (i : Fin (r+r)) : Fin r :=
  ⟨min i.val i.rev.val, by have := i.isLt; rw [Fin.val_rev]; omega⟩

private def pairLow {r : ℕ} (j : Fin r) : Fin (r+r) :=
  ⟨j.val, by have := j.isLt; omega⟩

private theorem pairIdx_rev {r : ℕ} (i : Fin (r+r)) : pairIdx i.rev = pairIdx i := by
  ext
  simp [pairIdx, min_comm]

private theorem pairIdx_low {r : ℕ} (j : Fin r) : pairIdx (pairLow j) = j := by
  ext
  simp only [pairIdx, pairLow, Fin.val_rev]
  have := j.isLt
  omega

private theorem pairLow_idx {r : ℕ} (i : Fin (r+r)) :
    pairLow (pairIdx i) = i ∨ pairLow (pairIdx i) = i.rev := by
  rcases le_total i.val i.rev.val with h | h
  · left; apply Fin.ext; exact min_eq_left h
  · right; apply Fin.ext; exact min_eq_right h

private theorem pair_not_fixed {r : ℕ} (i : Fin (r+r)) : i.rev ≠ i := by
  intro h
  have h' := congrArg Fin.val h
  rw [Fin.val_rev] at h'
  have := i.isLt
  omega

/-- A permutation preserving each reversed pair is determined by which pairs it swaps. -/
def PairPerm (r : ℕ) := {σ : Equiv.Perm (Fin (r+r)) // ∀ i, σ i = i ∨ σ i = i.rev}

private def swapPairs {r : ℕ} (b : Fin r → Bool) : Equiv.Perm (Fin (r+r)) where
  toFun i := if b (pairIdx i) then i.rev else i
  invFun i := if b (pairIdx i) then i.rev else i
  left_inv i := by cases hb : b (pairIdx i) <;> simp [hb,pairIdx_rev]
  right_inv i := by cases hb : b (pairIdx i) <;> simp [hb,pairIdx_rev]

/-- There are precisely two choices on every reversed pair. -/
private def pairPermEquiv (r : ℕ) : PairPerm r ≃ (Fin r → Bool) := by
  classical
  refine
    { toFun := fun σ j => decide (σ.val (pairLow j) = (pairLow j).rev)
      invFun := fun b => ⟨swapPairs b, fun i => by
        change (if b (pairIdx i) then i.rev else i) = i ∨
          (if b (pairIdx i) then i.rev else i) = i.rev
        cases b (pairIdx i) <;> simp⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro σ
    apply Subtype.ext
    apply Equiv.ext
    intro i
    change (if decide (σ.val (pairLow (pairIdx i)) = (pairLow (pairIdx i)).rev)
      then i.rev else i) = σ.val i
    have hσ := σ.2
    rcases pairLow_idx i with hlow | hlow
    · rw [hlow]
      rcases hσ i with h | h
      · simp [h, Ne.symm (pair_not_fixed i)]
      · simp [h]
    · rw [hlow, Fin.rev_rev]
      rcases hσ i with hi | hi <;> rcases hσ i.rev with hj | hj
      · simp [hi,hj,pair_not_fixed i]
      · exfalso
        rw [Fin.rev_rev] at hj
        exact pair_not_fixed i (σ.val.injective (hj.trans hi.symm))
      · exfalso
        exact pair_not_fixed i (σ.val.injective (hj.trans hi.symm))
      · simp [hi,hj]
  · intro b
    funext j
    change decide ((if b (pairIdx (pairLow j)) then (pairLow j).rev else pairLow j) =
      (pairLow j).rev) = b j
    rw [pairIdx_low]
    cases b j <;> simp [Ne.symm (pair_not_fixed (pairLow j))]

/-- The cardinality of the permutations preserving all reversed pairs. -/
theorem pairPerm_card (r : ℕ) : Nat.card (PairPerm r) = 2^r := by
  rw [Nat.card_congr (pairPermEquiv r)]
  simp [Nat.card_eq_fintype_card]

section Square

variable {p : ℕ} [Fact (Nat.Prime p)]

private def permExp {k : ℕ} (σ : Equiv.Perm (Fin k)) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => p^(σ i).val

/-- The sign of a permutation as an element of `ZMod p`. -/
def permSign {k : ℕ} (σ : Equiv.Perm (Fin k)) : ZMod p :=
  ((Equiv.Perm.sign σ : ℤˣ) : ℤ)

private theorem moore_det_sum {k : ℕ} :
    (mooreMatrix (p := p) (fun i : Fin k => (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod p)))).det =
      ∑ σ : Equiv.Perm (Fin k), monomial (permExp (p := p) σ) (permSign (p := p) σ) := by
  classical
  rw [Matrix.det_apply']
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun σ => ?_
  have hprod : (∏ i, (MvPolynomial.X (σ i) : MvPolynomial (Fin k) (ZMod p)) ^ p^i.val) =
      ∏ i, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod p)) ^ p^(σ⁻¹ i).val :=
    Fintype.prod_equiv σ _ _ fun i => by simp
  simp only [mooreMatrix, Matrix.of_apply]
  rw [hprod, TopComb.prod_X_pow_eq_monomial]
  simp only [permExp, permSign, Equiv.inv_apply, Equiv.Perm.sign_inv]
  rw [← map_intCast (C : ZMod p →+* MvPolynomial (Fin k) (ZMod p)), C_mul_monomial, mul_one]

/-- The exponent assigning the sum of opposite powers to every coordinate. -/
def balancedExp (p r : ℕ) : Fin (r+r) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => p^i.val+p^i.rev.val

omit [Fact (Nat.Prime p)] in
private theorem permExp_add_eq {r : ℕ} (hp : 3 ≤ p)
    (σ τ : Equiv.Perm (Fin (r+r))) :
    permExp (p := p) σ + permExp (p := p) τ = balancedExp p r ↔
      (∀ i, σ i = i ∨ σ i = i.rev) ∧ τ = Fin.revPerm * σ := by
  constructor
  · intro h
    have hpair (i : Fin (r+r)) : (σ i = i ∧ τ i = i.rev) ∨ (σ i = i.rev ∧ τ i = i) := by
      have he := congrArg (fun f : Fin (r+r) →₀ ℕ => f i) h
      have he' : p^(σ i).val + p^(τ i).val = p^i.val+p^i.rev.val := by
        simpa [permExp,balancedExp] using he
      rcases two_powers_eq_pair hp he' with h | h
      · exact Or.inl ⟨Fin.ext h.1,Fin.ext h.2⟩
      · exact Or.inr ⟨Fin.ext h.1,Fin.ext h.2⟩
    refine ⟨fun i => (hpair i).imp And.left And.left, ?_⟩
    apply Equiv.ext
    intro i
    rcases hpair i with h | h <;> simp [Equiv.Perm.mul_apply,h.1,h.2]
  · rintro ⟨h, rfl⟩
    ext i
    rcases h i with h | h
    · simp [permExp,balancedExp,Equiv.Perm.mul_apply,h]
    · simp only [Finsupp.add_apply,permExp,balancedExp,Finsupp.equivFunOnFinite_symm_apply_apply,Equiv.Perm.mul_apply,Fin.revPerm_apply,h,Fin.rev_rev,add_comm]

private theorem permSign_pair {k : ℕ} (ρ σ : Equiv.Perm (Fin k)) :
    permSign (p := p) σ * permSign (ρ * σ) = permSign ρ := by
  simp only [permSign, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- The opposite-pair exponent in the square of the Moore determinant has coefficient
the sign of reversal times two to the number of pairs. -/
theorem moore_sq_balanced_coeff (hp : 3 ≤ p) (r : ℕ) :
    ((mooreMatrix (p := p) (fun i : Fin (r+r) => (MvPolynomial.X i : MvPolynomial (Fin (r+r)) (ZMod p)))).det ^ 2).coeff (balancedExp p r) =
      permSign (p := p) (Fin.revPerm : Equiv.Perm (Fin (r+r))) * (2 : ZMod p)^r := by
  classical
  let P (σ : Equiv.Perm (Fin (r+r))) := ∀ i, σ i = i ∨ σ i = i.rev
  rw [pow_two, moore_det_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, coeff_sum, monomial_mul_monomial, coeff_monomial]
  have hinner (σ : Equiv.Perm (Fin (r+r))) :
      (∑ τ : Equiv.Perm (Fin (r+r)), if permExp (p := p) σ + permExp (p := p) τ = balancedExp p r
          then permSign (p := p) σ * permSign (p := p) τ else 0) =
        if P σ then permSign (p := p) (Fin.revPerm : Equiv.Perm (Fin (r+r))) else 0 := by
    by_cases h : P σ
    · rw [ite_eq_left h, Finset.sum_eq_single (Fin.revPerm * σ)]
      · rw [ite_eq_left ((permExp_add_eq hp σ _).2 ⟨h,rfl⟩), permSign_pair]
      · intro τ _ ht
        rw [ite_eq_right (fun he => ht ((permExp_add_eq hp σ τ).1 he).2)]
      · simp
    · rw [ite_eq_right h]
      apply Finset.sum_eq_zero
      intro τ _
      rw [ite_eq_right (fun he => h ((permExp_add_eq hp σ τ).1 he).1)]
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  have hcard : (univ.filter P).card = 2^r := by
    rw [← Fintype.card_subtype]
    rw [← Nat.card_eq_fintype_card]
    exact pairPerm_card r
  simp [hcard, mul_comm]

private theorem expand_prime_pow {k : ℕ} (s : ℕ)
    (f : MvPolynomial (Fin k) (ZMod p)) : expand (p^s) f = f ^ (p^s) := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ,expand_mul,expand_zmod, map_pow, ih,pow_mul]

/-- Theorem 1.5(d) coefficient for all ranks and all d such that
d times the half-order is twice a power of p (including the stated p=3 and p=5 cases). -/
theorem oddEuler_balanced_coeff_nonzero (hp : 3 ≤ p) (r d s : ℕ)
    (hd : d*((p-1)/2) = 2*p^s) :
    (oddEulerPolynomial p (r+r) ^ d).coeff (p^s • balancedExp p r) ≠ 0 := by
  obtain ⟨c,hc,he⟩ := exists_oddEuler_moore_scalar (p := p) (ell := r+r)
  rw [he,mul_pow,← map_pow,← pow_mul,mul_comm ((p-1)/2) d,hd,pow_mul,
    ← expand_prime_pow,coeff_C_mul,coeff_expand_smul _ (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero),
    moore_sq_balanced_coeff hp]
  have hs : permSign (p := p) (Fin.revPerm : Equiv.Perm (Fin (r+r))) ≠ 0 := by
    unfold permSign
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (r+r)))) with h | h <;> simp [h]
  have htwo : (2 : ZMod p) ≠ 0 := by
    have h : (2 : ZMod p) = ((2 : ℕ) : ZMod p) := by norm_num
    rw [h]
    intro hz
    have hz' := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (by omega : 2 < p), ZMod.val_zero] at hz'
    omega
  exact mul_ne_zero (pow_ne_zero _ hc) (mul_ne_zero hs (pow_ne_zero _ htwo))

end Square
end Pairing

end TopComb.SimonProductTverberg
