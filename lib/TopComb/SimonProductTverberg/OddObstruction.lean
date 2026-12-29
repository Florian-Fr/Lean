module

public import TopComb.ChernClasses.EvenCohomology
public import TopComb.Volovikov.Borel
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

/-! # Product character obstruction over an odd prime
The character class argument for Simon, arXiv:2608.02979v2, Proposition 3.1(b).
-/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology TauCeti TopologicalSpace
open Finset MvPolynomial TopComb.Volovikov

namespace TopComb.SimonProductTverberg

section Algebra

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {k : ℕ}

/-- A homogeneous polynomial of the top degree of a rectangular truncation evaluates
to its top coefficient times the top monomial. -/
theorem aeval_eq_top {m : Fin k → ℕ} (u : Fin k → R)
    (hvan : ∀ i, u i ^ (m i + 1) = 0) (P : MvPolynomial (Fin k) K)
    (hP : P.IsHomogeneous (∑ i, m i)) :
    MvPolynomial.aeval u P =
      algebraMap K R (P.coeff (Finsupp.equivFunOnFinite.symm m)) * ∏ i, u i ^ m i := by
  classical
  let a : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm m
  have hx (b : Fin k →₀ ℕ) (hb : b ∈ P.support) (hne : b ≠ a) :
      ∃ i, m i < b i := by
    have hdeg := hP.degree_eq_sum_deg_support hb
    change (∑ i, m i) = b.sum (fun _ n => n) at hdeg
    rw [Finsupp.sum_fintype _ _ (by simp)] at hdeg
    by_contra! h
    have hle : ∑ i, b i ≤ ∑ i, m i := sum_le_sum fun i _ => h i
    have heq : ∀ i, b i = m i := by
      intro i
      by_contra hi
      have hs := Finset.sum_lt_sum (s := (univ : Finset (Fin k)))
        (fun j _ => h j) ⟨i, mem_univ _, lt_of_le_of_ne (h i) hi⟩
      omega
    exact hne (Finsupp.ext fun i => by simpa [a] using heq i)
  have hz (b : Fin k →₀ ℕ) (hb : b ∈ P.support) (hne : b ≠ a) :
      MvPolynomial.aeval u (monomial b (P.coeff b)) = 0 := by
    obtain ⟨i, hi⟩ := hx b hb hne
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    have hpow : u i ^ b i = 0 := by
      obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le (show m i + 1 ≤ b i by omega)
      rw [hz, pow_add, hvan i, zero_mul]
    rw [Finset.prod_eq_zero (mem_univ i) hpow, mul_zero]
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  by_cases ha : a ∈ P.support
  · rw [Finset.sum_eq_single a (fun b hb hba => hz b hb hba) (fun hn => (hn ha).elim)]
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    rfl
  · have hc : P.coeff a = 0 := MvPolynomial.notMem_support_iff.mp ha
    rw [show P.coeff (Finsupp.equivFunOnFinite.symm m) = 0 from hc, map_zero, zero_mul]
    exact Finset.sum_eq_zero fun b hb => hz b hb fun h => ha (h ▸ hb)

theorem aeval_ne_zero_of_top {m : Fin k → ℕ} (u : Fin k → R)
    (hvan : ∀ i, u i ^ (m i + 1) = 0) (htop : ∏ i, u i ^ m i ≠ 0)
    (P : MvPolynomial (Fin k) K) (hP : P.IsHomogeneous (∑ i, m i))
    (hc : P.coeff (Finsupp.equivFunOnFinite.symm m) ≠ 0) :
    MvPolynomial.aeval u P ≠ 0 := by
  rw [aeval_eq_top u hvan P hP]
  intro h
  have h1 := congrArg (fun x => algebraMap K R ((P.coeff (Finsupp.equivFunOnFinite.symm m))⁻¹) * x) h
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul, mul_zero] at h1
  exact htop h1

end Algebra

section External

variable {K : Type} [Field K] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private theorem exists_pairing_nonzero {a : ℕ}
    (v : CohomologyGroup K (TopCat.of X) a) (hv : v ≠ 0) :
    ∃ z, (TopCat.of X).singularKronecker K a v z ≠ 0 := by
  by_contra! h
  apply hv
  apply ((TopCat.of X).singularKroneckerEquivOfProjectiveHomology (ModuleCat.of K K)
    (ModuleCat.of K K) a).injective
  rw [map_zero, TopCat.singularKroneckerEquivOfProjectiveHomology_apply]
  ext z
  exact h z

/-- An external product of nonzero classes over a field does not vanish. -/
theorem field_external_cup_ne_zero {a b : ℕ} (v : CohomologyGroup K (TopCat.of X) a)
    (w : CohomologyGroup K (TopCat.of Y) b) (hv : v ≠ 0) (hw : w ≠ 0) :
    cohomologyCup (show a+b=a+b from rfl)
      (cohomologyMap (TopCat.ofHom (ContinuousMap.fst : C(X×Y,X))) a v)
      (cohomologyMap (TopCat.ofHom (ContinuousMap.snd : C(X×Y,Y))) b w) ≠ 0 := by
  obtain ⟨z, hz⟩ := exists_pairing_nonzero v hv
  obtain ⟨t, ht⟩ := exists_pairing_nonzero w hw
  obtain ⟨q, hq⟩ := TopCat.exists_singularKronecker_singularCup_fst_snd_eq_mul (k := K)
    (TopCat.of X) (TopCat.of Y) (show a+b=a+b from rfl) v w z t
  intro h
  change (TopCat.of (X×Y)).singularKronecker K (a+b) (cohomologyCup rfl
    (cohomologyMap (TopCat.ofHom ContinuousMap.fst) a v)
    (cohomologyMap (TopCat.ofHom ContinuousMap.snd) b w)) q = _ at hq
  rw [h, map_zero] at hq
  exact (mul_ne_zero hz ht) hq.symm

/-- A product of pulled-back homogeneous even classes is nonzero if every class is. -/
theorem even_product_nonzero {k : ℕ} {B : Fin k → Type} [∀ i, TopologicalSpace (B i)]
    (m : Fin k → ℕ) (v : ∀ i, CohomologyGroup K (TopCat.of (B i)) (2*m i))
    (hv : ∀ i, v i ≠ 0) :
    (∏ i, evenMap (TopCat.ofHom (ContinuousMap.eval i : C((∀ j, B j), B i)))
      (evenClass (even_two_mul (m i)) (v i))) ≠ 0 := by
  induction k with
  | zero =>
    simp only [Fin.prod_univ_zero]
    have : Nonempty (∀ i, B i) := ⟨fun i => i.elim0⟩
    intro h
    have h0 : (1 : CohomologyRing K (TopCat.of (∀ i, B i))) = 0 :=
      congrArg EvenCohomology.val h
    have hh := congrArg (fun x : CohomologyRing K (TopCat.of (∀ i, B i)) => x 0) h0
    rw [← cohomologyOf_one, cohomologyOf_apply_same, DirectSum.zero_apply] at hh
    exact Volovikov.singularCohomologyZeroOne_ne_zero (F := K)
      (X := TopCat.of (∀ i, B i)) (fun i => i.elim0) hh
  | succ k ih =>
    let P : C(B 0 × (∀ i : Fin k, B i.succ), ∀ i, B i) :=
      ⟨fun z => Fin.cons z.1 z.2, continuous_fst.finCons continuous_snd⟩
    let w : EvenCohomology K (TopCat.of (∀ i : Fin k, B i.succ)) :=
      ∏ i : Fin k, evenMap (TopCat.ofHom
        (ContinuousMap.eval i : C((∀ j : Fin k, B j.succ), B i.succ)))
        (evenClass (even_two_mul (m i.succ)) (v i.succ))
    have hw : w ≠ 0 := ih (fun i => m i.succ) (fun i => v i.succ) (fun i => hv i.succ)
    have hww : w.val ≠ 0 := fun h => hw (EvenCohomology.val_injective (h.trans (map_zero _).symm))
    obtain ⟨n, hn⟩ : ∃ n, w.val n ≠ 0 := by
      by_contra! h
      exact hww (DFinsupp.ext h)
    intro h0
    have h := congrArg (evenMap (TopCat.ofHom P)) h0
    rw [map_zero, map_prod, Fin.prod_univ_succ] at h
    simp_rw [← evenMap_comp] at h
    have htail (i : Fin k) : TopCat.ofHom P ≫ TopCat.ofHom
        (ContinuousMap.eval i.succ : C((∀ j, B j), B i.succ)) =
      TopCat.ofHom (ContinuousMap.snd : C(B 0 × (∀ j : Fin k, B j.succ),
        ∀ j : Fin k, B j.succ)) ≫ TopCat.ofHom (ContinuousMap.eval i) := rfl
    simp_rw [htail, evenMap_comp] at h
    rw [← map_prod, ← evenMap_comp] at h
    change evenMap (TopCat.ofHom (ContinuousMap.fst : C(B 0 × (∀ j : Fin k, B j.succ),B 0)))
        (evenClass (even_two_mul (m 0)) (v 0)) *
      evenMap (TopCat.ofHom ContinuousMap.snd) w = 0 at h
    rw [mul_comm] at h
    have h' := congrArg EvenCohomology.val h
    simp only [map_mul, map_zero, val_evenMap, val_evenClass, cohomologyRingMap_of] at h'
    have hh := congrArg (fun z : CohomologyRing K (TopCat.of (B 0 × (∀ i : Fin k, B i.succ))) =>
      z (n + 2*m 0)) h'
    rw [mul_homogeneous_apply rfl, cohomologyRingMap_apply, DirectSum.zero_apply] at hh
    have hc := field_external_cup_ne_zero (w.val n) (v 0) hn (hv 0)
    -- Exchange the two factors in the product and pull back the vanishing along the swap.
    have hswap := congrArg (cohomologyMap (K := K)
      (TopCat.ofHom (ContinuousMap.prodSwap : C((∀ i : Fin k, B i.succ) × B 0,
        B 0 × (∀ i : Fin k, B i.succ)))) (n + 2*m 0)) hh
    rw [map_zero, cohomologyMap_cup] at hswap
    simp_rw [← cohomologyMap_comp] at hswap
    exact hc hswap

end External

end TopComb.SimonProductTverberg
