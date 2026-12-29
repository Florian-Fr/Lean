module

public import TopComb.SimonProductTverberg.OddConsequences
public import TopComb.SimonProductTverberg.OddBalancedCoefficients
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

/-! # The balanced odd-prime grouped theorem (Simon, Theorem 1.5(d)) -/

noncomputable section

open Finset MvPolynomial

namespace TopComb.SimonProductTverberg

variable {p d : ℕ} [Fact p.Prime]

/-- Two equal blocks of consecutive coordinates. -/
def twoBlockEquiv (r : ℕ) : (Σ _ : Fin 2, Fin r) ≃ Fin (r+r) :=
  finSigmaFinEquiv.trans (finCongr (by simp [two_mul]))

private theorem twoBlockEquiv_zero (r : ℕ) (t : Fin r) :
    twoBlockEquiv r ⟨0,t⟩ = t.castAdd r := by
  ext
  simp [twoBlockEquiv]

private theorem twoBlockEquiv_one (r : ℕ) (t : Fin r) :
    twoBlockEquiv r ⟨1,t⟩ = t.natAdd r := by
  ext
  simp [twoBlockEquiv, add_comm]

private theorem rev_castAdd_eq (r : ℕ) (t : Fin r) :
    (t.castAdd r).rev = (t.rev).natAdd r := by
  ext
  simp [Fin.val_rev]
  omega

private theorem rev_natAdd_eq (r : ℕ) (t : Fin r) :
    (t.natAdd r).rev = (t.rev).castAdd r := by
  ext
  simp [Fin.val_rev]
  omega

/-- The opposite-pair exponent has identical block sums for the two equal halves. -/
theorem balanced_block_sum (p r s : ℕ) (j : Fin 2) :
    (∑ t : Fin r, (p^s • balancedExp p r) (twoBlockEquiv r ⟨j,t⟩)) =
      p^s * ∑ a : Fin (r+r), p^a.val := by
  simp only [Finsupp.smul_apply, nsmul_eq_mul, balancedExp,
    Finsupp.equivFunOnFinite_symm_apply_apply, ← Finset.mul_sum, Fin.sum_univ_add]
  congr 1
  fin_cases j
  · change (∑ t : Fin r, (p^(twoBlockEquiv r ⟨0,t⟩).val + p^(twoBlockEquiv r ⟨0,t⟩).rev.val)) = _
    simp only [twoBlockEquiv_zero, rev_castAdd_eq, sum_add_distrib]
    congr 1
    exact Fintype.sum_equiv Fin.revPerm _ _ fun t => rfl
  · change (∑ t : Fin r, (p^(twoBlockEquiv r ⟨1,t⟩).val + p^(twoBlockEquiv r ⟨1,t⟩).rev.val)) = _
    simp only [twoBlockEquiv_one, rev_natAdd_eq, sum_add_distrib]
    rw [add_comm (∑ t : Fin r, p^(t.natAdd r).val)]
    congr 1
    exact Fintype.sum_equiv Fin.revPerm _ _ fun t => rfl

/-- The balanced dimension identity in Theorem 1.5(d). -/
theorem balanced_dimension_identity (hp : p ≠ 2) (r s : ℕ)
    (hd : d*((p-1)/2) = 2*p^s) :
    2*(p^s*∑ a : Fin (r+r), p^a.val)+p^r =
      (p^r-1)*(d*(p^r+1)/2+1)+1 := by
  let z := p^r
  let S := ∑ a : Fin (r+r), p^a.val
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hz1 : 1 ≤ z := Nat.one_le_pow r p hp1
  have hpodd := (Fact.out : p.Prime).odd_of_ne_two hp
  have hphalf : 2*((p-1)/2) = p-1 := by
    obtain ⟨a,ha⟩ := hpodd
    omega
  have hze : z+1 = 2*((z+1)/2) := by
    obtain ⟨b,hb⟩ := hpodd.pow (n := r)
    change z = 2*b+1 at hb
    omega
  have hgeom : S*(p-1) = z*z-1 := by
    unfold S z
    rw [Fin.sum_univ_eq_sum_range, geom_sum_mul_of_one_le hp1, pow_add]
  have hzz : z*z-1 = (z-1)*(z+1) := by
    rw [Nat.sub_mul]
    rw [Nat.mul_add, mul_one, one_mul]
    omega
  have hsum : 2*(2*(p^s*S)) = d*(z*z-1) := calc
    2*(2*(p^s*S)) = 2*(2*p^s)*S := by ring
    _ = 2*(d*((p-1)/2))*S := by rw [hd]
    _ = d*(2*((p-1)/2))*S := by ring
    _ = d*(p-1)*S := by rw [hphalf]
    _ = d*(S*(p-1)) := by ring
    _ = _ := by rw [hgeom]
  have hmul : d*(z+1)/2 = d*((z+1)/2) := by
    conv_lhs => rw [show z+1 = ((z+1)/2)*2 by omega, ← mul_assoc]
    rw [Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have hrhs : d*(z*z-1) = 2*((z-1)*(d*(z+1)/2)) := calc
    d*(z*z-1) = d*((z-1)*(z+1)) := congrArg (fun a => d*a) hzz
    _ = d*((z-1)*(2*((z+1)/2))) := congrArg (fun a => d*((z-1)*a)) hze
    _ = 2*((z-1)*(d*((z+1)/2))) := by ring
    _ = _ := by rw [hmul]
  change 2*(p^s*S)+z = (z-1)*(d*(z+1)/2+1)+1
  rw [Nat.mul_add, mul_one]
  rw [hrhs] at hsum
  omega

/-- Simon's Theorem 1.5(d), in its printed dimensions, for arbitrary ranks.
The hypothesis includes, in particular, the stated cases p=3 and p=5. -/
theorem admissible_grouped_odd_balanced (hp : p ≠ 2) (r s : ℕ)
    (hd : d*((p-1)/2) = 2*p^s) :
    Admissible (fun _ : Fin 2 => PrimeGroup p r) d
      (fun _ => (p^r-1)*(d*(p^r+1)/2+1)) := by
  let m : Fin (r+r) → ℕ := Finsupp.equivFunOnFinite (p^s • balancedExp p r)
  have hcoeff : (oddEulerPolynomial p (r+r) ^ d).coeff (Finsupp.equivFunOnFinite.symm m) ≠ 0 := by
    dsimp only [m]
    rw [Equiv.symm_apply_apply]
    exact oddEuler_balanced_coeff_nonzero (by have := (Fact.out : p.Prime).two_le; omega) r d s hd
  apply admissible_grouped_odd hp (twoBlockEquiv r) hcoeff
  intro j
  change (p^r-1)*(d*(p^r+1)/2+1)+1 =
    (∑ t : Fin r, 2*((p^s • balancedExp p r) (twoBlockEquiv r ⟨j,t⟩)))+p^r
  rw [← Finset.mul_sum, balanced_block_sum]
  exact (balanced_dimension_identity hp r s hd).symm

end TopComb.SimonProductTverberg
