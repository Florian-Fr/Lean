module

public import TopComb.GTheorem.PoincareDuality

/-!
# Anisotropy and the strong Lefschetz property

Let `H = K[L] / (Θ)` be the reduction of the face ring of a complex `L` by `n` linear forms over a
field `K` of characteristic two, as in `TopComb.GTheorem.PoincareDuality`, with Poincaré duality.
The field `K` has to have derivations that are the partial derivatives with respect to the entries
of `Θ`.

* `TopComb.GTheorem.IsFacetSystem.reduction_sq_ne_zero`: **anisotropy** (S. Papadakis and
  V. Petrotou, arXiv:2012.09815): if `u ≠ 0` is an element of `H` of degree `i` with `2 i ≤ n`, then
  `u ^ 2 ≠ 0`.
* `TopComb.GTheorem.IsFacetSystem.reduction_genericForm_mul_sq_ne_zero`: let `ℓ = ∑ v, c_v x_v` be a
  linear form such that there are also derivations with respect to the `c_v`. If `u ≠ 0` is an
  element of degree `i` with `2 i < n`, then `ℓ u ^ 2 ≠ 0`.
* `TopComb.GTheorem.IsFacetSystem.reduction_genericForm_mul_ne_zero` and
  `TopComb.GTheorem.IsFacetSystem.reduction_genericForm_pow_mul_ne_zero`: so the multiplication by
  `ℓ` is injective in the degrees `i` with `2 i < n`, and the multiplication by `ℓ ^ (n - 2 i)` is
  injective in degree `i` for `2 i ≤ n`: **the strong Lefschetz property**.

The Lefschetz property of generic reductions is due to K. Adiprasito, *Combinatorial Lefschetz
theorems beyond positivity*, arXiv:1812.10454. Its proof by anisotropy is due to Papadakis and
Petrotou, and in the form with one
more row of variables to K. Adiprasito, S. Papadakis, V. Petrotou, *Anisotropy, biased pairings, and
the Lefschetz property for pseudomanifolds and cycles*, arXiv:2101.07245, and K. Karu, E. Xiao, *On
the anisotropy theorem of Papadakis and Petrotou*, arXiv:2204.07758. Here the differential identity
is used for all degrees `2 i ≤ n` at once, so suspensions are not needed.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing Module

namespace TopComb.GTheorem

variable {ι K φ : Type*} [DecidableEq ι] [Fintype ι] [Field K] {n : ℕ} [Fintype φ]

/-! ### Derivations that vanish on the linear forms -/

section Constant

variable {Θ : Matrix (Fin n) ι K} {t : Fin n → K} {D : Derivation ℤ K K}

omit [Fintype ι] in
theorem derivation_facetInv_of_forall (hΘ : ∀ i v, D (Θ i v) = 0) (g : Fin n → ι) (v : ι)
    (i : Fin n) : D (facetInv Θ g v i) = 0 := by
  rw [facetInv, map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  split_ifs
  · rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul, Derivation.leibniz,
      Derivation.leibniz_inv, derivation_det_of_forall (A := facetMatrix Θ g) fun i a => hΘ i (g a),
      Matrix.adjugate_apply, derivation_det_of_forall, smul_zero, smul_zero, smul_zero, add_zero]
    intro i a
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact D.map_one_eq_zero
      · exact map_zero D
    · exact hΘ _ _
  · exact map_zero D

omit [Fintype ι] in
theorem derivation_facetPoint_of_forall (hΘ : ∀ i v, D (Θ i v) = 0) (ht : ∀ i, D (t i) = 0)
    (g : Fin n → ι) (v : ι) : D (facetPoint Θ t g v) = 0 := by
  rw [facetPoint, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Derivation.leibniz, ht, derivation_facetInv_of_forall hΘ, smul_zero, smul_zero, add_zero]

theorem derivation_prod_of_forall {κ : Type*} (s : Finset κ) (y : κ → K)
    (hy : ∀ a ∈ s, D (y a) = 0) : D (∏ a ∈ s, y a) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, D.map_one_eq_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz,
      ih fun b hb => hy b (Finset.mem_insert_of_mem hb),
      hy a (Finset.mem_insert_self a s), smul_zero, smul_zero, add_zero]

omit [Fintype ι] in
theorem derivation_degreeMap_of_forall [CharP K 2] (hΘ : ∀ i v, D (Θ i v) = 0)
    (ht : ∀ i, D (t i) = 0) (g : φ → Fin n → ι) (p : MvPolynomial ι K) (m : ι →₀ ℕ) :
    D (degreeMap Θ t g (p ^ 2 * monomial m 1)) = 0 := by
  have h2 : (2 : MvPolynomial ι K) = 0 := by
    rw [show (2 : MvPolynomial ι K) = C 2 from (map_ofNat C 2).symm, CharTwo.two_eq_zero, C_0]
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    have h3 : (p + q) ^ 2 * monomial m 1 = p ^ 2 * monomial m 1 + q ^ 2 * monomial m (1 : K) := by
      linear_combination (p * q * monomial m 1) * h2
    rw [h3, map_add, map_add, hp, hq, add_zero]
  | monomial e c =>
    have h4 : (monomial e c ^ 2 * monomial m 1 : MvPolynomial ι K) =
        monomial (e + e + m) (c ^ 2) := by
      rw [_root_.sq, monomial_mul_monomial, monomial_mul_monomial, mul_one, _root_.sq]
    rw [h4, degreeMap_apply, map_sum]
    refine Finset.sum_eq_zero fun f _ => ?_
    have h5 : D (facetWeight Θ t (g f)) = 0 := by
      rw [facetWeight, Derivation.leibniz, Derivation.leibniz_inv, Derivation.leibniz_inv,
        derivation_det_of_forall (A := facetMatrix Θ (g f)) fun i a => hΘ i (g f a),
        derivation_prod_of_forall _ _ fun a _ =>
          derivation_facetPoint_of_forall hΘ ht (g f) (g f a)]
      simp only [smul_zero, add_zero]
    have h6 : D (c ^ 2) = 0 := by
      rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat, CharTwo.two_eq_zero,
        zero_smul]
    have h7 : D ((e + e + m).prod fun v k => facetPoint Θ t (g f) v ^ k) = 0 := by
      rw [Finsupp.prod]
      refine derivation_prod_of_forall _ _ fun v _ => ?_
      rw [Derivation.leibniz_pow, derivation_facetPoint_of_forall hΘ ht, smul_zero, smul_zero]
    rw [eval_monomial, Derivation.leibniz, Derivation.leibniz, h5, h6, h7]
    simp only [smul_zero, add_zero]

end Constant

variable {L : PreAbstractSimplicialComplex ι} {Θ : Matrix (Fin n) ι K} {t : Fin n → K}
  {g : φ → Fin n → ι} [CharP K 2]

omit [DecidableEq ι] [Fintype ι] in
/-- A multiset with `n` elements is the image of a map on `Fin n`. -/
theorem exists_map_eq_multiset (M : Multiset ι) (hM : M.card = n) :
    ∃ w : Fin n → ι, Finset.univ.val.map w = M := by
  subst hM
  induction M using Quotient.inductionOn with
  | _ l => exact ⟨l.get, (Fin.univ_val_map l.get).trans (congrArg _ (List.ofFn_get l))⟩

omit [DecidableEq ι] [Fintype ι] in
theorem exists_multiset_le_card_eq {N : Multiset ι} {k : ℕ} (hk : k ≤ N.card) :
    ∃ M ≤ N, M.card = k := by
  obtain ⟨M, hM⟩ := Multiset.card_pos_iff_exists_mem.mp
    ((Nat.choose_pos hk).trans_eq (Multiset.card_powersetCard k N).symm)
  exact ⟨M, Multiset.mem_powersetCard.mp hM⟩

section Sq

variable (hL : IsFacetSystem L Θ t g)
  (hsum : ∑ i ∈ Finset.range (n + 1), finrank K (gradedPiece L Θ i) = Fintype.card φ)
  (hsymm : ∀ i ≤ n, finrank K (gradedPiece L Θ (n - i)) = finrank K (gradedPiece L Θ i))
  {D : Fin n → ι → Derivation ℤ K K}
  (hD : ∀ j w i v, D j w (Θ i v) = if i = j ∧ v = w then 1 else 0) (hDt : ∀ j w i, D j w (t i) = 0)
include hL hsum hsymm hD hDt

/-- For a nonzero class of degree `i` with `2 i ≤ n` there is a monomial of degree `n - 2 i` such
that the degree of its product with the square is not zero. -/
theorem IsFacetSystem.exists_degreeMap_sq_ne_zero {i : ℕ} (hi : 2 * i ≤ n) {p : MvPolynomial ι K}
    (hp : p.IsHomogeneous i) (h : reduction L Θ p ≠ 0) :
    ∃ m : ι →₀ ℕ, m.degree = n - 2 * i ∧ degreeMap Θ t g (p ^ 2 * monomial m 1) ≠ 0 := by
  obtain ⟨N, hN, hne⟩ := hL.exists_degreeMap_ne_zero hsum hsymm (by omega) hp h
  have hNc : N.toMultiset.card = n - i := by rw [Finsupp.card_toMultiset, ← hN]; rfl
  obtain ⟨M, hMN, hMc⟩ := exists_multiset_le_card_eq (N := N.toMultiset)
    (k := n - 2 * i) (by omega)
  obtain ⟨w, hw⟩ := exists_map_eq_multiset (n := n) (N.toMultiset + (N.toMultiset - M)) (by
    rw [Multiset.card_add, Multiset.card_sub hMN]
    omega)
  refine ⟨Multiset.toFinsupp M, ?_, fun h0 => hne ?_⟩
  · rw [← hMc]
    conv_rhs => rw [← Multiset.toFinsupp_toMultiset M, Finsupp.card_toMultiset]
    rfl
  · have h1 := iterateD_degreeMap hL.injective hL.det_ne_zero hL.facetPoint_ne_zero
      (D := fun j => D j (w j)) (fun j i v => hD j (w j) i v) (fun j i => hDt j (w j) i)
      (m := Multiset.toFinsupp M) (N := N) (by
        rw [hw, Multiset.toFinsupp_toMultiset, add_assoc, Multiset.sub_add_cancel hMN]) p
    rw [h0, iterateD_zero_of_map_zero fun j => map_zero _] at h1
    exact pow_eq_zero_iff two_ne_zero |>.mp h1.symm

/-- **Anisotropy** (S. Papadakis and V. Petrotou, arXiv:2012.09815). The square of a nonzero class
of degree `i ≤ n / 2` is not zero. -/
theorem IsFacetSystem.reduction_sq_ne_zero {i : ℕ} (hi : 2 * i ≤ n) {p : MvPolynomial ι K}
    (hp : p.IsHomogeneous i) (h : reduction L Θ p ≠ 0) : reduction L Θ p ^ 2 ≠ 0 := by
  obtain ⟨m, hm, hne⟩ := hL.exists_degreeMap_sq_ne_zero hsum hsymm hD hDt hi hp h
  intro h0
  refine hne (hL.degreeMap_eq_zero_of_isHomogeneous ?_ ?_)
  · have := (hp.pow 2).mul (isHomogeneous_monomial (1 : K) hm)
    rwa [show i * 2 + (n - 2 * i) = n by omega] at this
  · rw [map_mul, map_pow, h0, zero_mul]

variable {c : ι → K} {E : ι → Derivation ℤ K K} (hE : ∀ u v, E u (c v) = if v = u then 1 else 0)
  (hEΘ : ∀ u i v, E u (Θ i v) = 0) (hEt : ∀ u i, E u (t i) = 0)

omit [DecidableEq ι] [CharP K 2] hL hsum hsymm hD hDt in
variable (c) in
/-- The linear form with the coefficients `c`. -/
noncomputable def genericForm : MvPolynomial ι K := ∑ v, C (c v) * X v

omit [DecidableEq ι] [CharP K 2] hL hsum hsymm hD hDt in
theorem isHomogeneous_genericForm : (genericForm c).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

include hE hEΘ hEt

/-- **Anisotropy of the form `u ↦ ℓ u ^ 2`** for a linear form `ℓ` with generic coefficients: if `u`
is a nonzero class of degree `i` with `2 i < n`, then `ℓ u ^ 2 ≠ 0`. -/
theorem IsFacetSystem.reduction_genericForm_mul_sq_ne_zero {i : ℕ} (hi : 2 * i < n)
    {p : MvPolynomial ι K} (hp : p.IsHomogeneous i) (h : reduction L Θ p ≠ 0) :
    reduction L Θ (genericForm c) * reduction L Θ p ^ 2 ≠ 0 := by
  obtain ⟨m, hm, hne⟩ := hL.exists_degreeMap_sq_ne_zero hsum hsymm hD hDt hi.le hp h
  -- Write `x^m` as the product of a variable and a monomial.
  obtain ⟨u, hu⟩ : ∃ u, m u ≠ 0 := by
    by_contra h'
    push Not at h'
    rw [show m = 0 from Finsupp.ext h', map_zero] at hm
    omega
  set m' := m - Finsupp.single u 1 with hm'
  have hmm : m' + Finsupp.single u 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have hdeg : m'.degree + 1 = m.degree := by
    conv_rhs => rw [← hmm, map_add, Finsupp.degree_single]
  intro h0
  have h1 : degreeMap Θ t g (genericForm c * p ^ 2 * monomial m' 1) = 0 := by
    refine hL.degreeMap_eq_zero_of_isHomogeneous ?_ ?_
    · have := (isHomogeneous_genericForm (c := c)).mul (hp.pow 2) |>.mul
        (isHomogeneous_monomial (1 : K) (rfl : m'.degree = m'.degree))
      rwa [show 1 + i * 2 + m'.degree = n by omega] at this
    · rw [map_mul, map_mul, map_pow, h0, zero_mul]
  have h2 : degreeMap Θ t g (genericForm c * p ^ 2 * monomial m' 1) =
      ∑ v, c v * degreeMap Θ t g (p ^ 2 * monomial (m' + Finsupp.single v 1) 1) := by
    rw [genericForm, Finset.sum_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h3 : C (c v) * X v * p ^ 2 * monomial m' 1 =
        c v • (p ^ 2 * monomial (m' + Finsupp.single v 1) 1) := by
      rw [monomial_add_single, pow_one, smul_eq_C_mul]
      ring
    rw [h3, map_smul, smul_eq_mul]
  refine hne ?_
  have h3 := congrArg (E u) (h2.symm.trans h1)
  rw [map_zero, map_sum, Finset.sum_eq_single u] at h3
  · rw [Derivation.leibniz, derivation_degreeMap_of_forall (hEΘ u) (hEt u), hE, ite_eq_left rfl,
      smul_zero, zero_add, smul_eq_mul, mul_one, hmm] at h3
    exact h3
  · intro v _ hv
    rw [Derivation.leibniz, derivation_degreeMap_of_forall (hEΘ u) (hEt u), hE, ite_eq_right hv,
      smul_zero, smul_zero, add_zero]
  · exact fun h => absurd (Finset.mem_univ u) h

/-- **The weak Lefschetz property** in low degrees: multiplication by `ℓ` is injective on the
classes of degree `i` for `2 i < n`. -/
theorem IsFacetSystem.reduction_genericForm_mul_ne_zero {i : ℕ} (hi : 2 * i < n)
    {p : MvPolynomial ι K} (hp : p.IsHomogeneous i) (h : reduction L Θ p ≠ 0) :
    reduction L Θ (genericForm c * p) ≠ 0 := by
  have h1 := hL.reduction_genericForm_mul_sq_ne_zero hsum hsymm hD hDt hE hEΘ hEt hi hp h
  rw [map_mul]
  intro h0
  refine h1 ?_
  rw [_root_.sq, ← mul_assoc, h0, zero_mul]

/-- **The strong Lefschetz property**: multiplication by `ℓ ^ (n - 2 i)` is injective on the classes
of degree `i` for `2 i ≤ n`. -/
theorem IsFacetSystem.reduction_genericForm_pow_mul_ne_zero {i : ℕ} (hi : 2 * i ≤ n)
    {p : MvPolynomial ι K} (hp : p.IsHomogeneous i) (h : reduction L Θ p ≠ 0) :
    reduction L Θ (genericForm c ^ (n - 2 * i) * p) ≠ 0 := by
  have key : ∀ e, 2 * (i + e) ≤ n + 1 → reduction L Θ (genericForm c ^ e * p) ≠ 0 := by
    intro e
    induction e with
    | zero => intro _; rwa [pow_zero, one_mul]
    | succ e ih =>
      intro he
      have h1 := (isHomogeneous_genericForm (c := c)).pow e |>.mul hp
      have h2 := hL.reduction_genericForm_mul_ne_zero hsum hsymm hD hDt hE hEΘ hEt
        (show 2 * (1 * e + i) < n by omega) h1 (ih (by omega))
      rwa [← mul_assoc, ← pow_succ'] at h2
  obtain ⟨e, he | he⟩ := Nat.even_or_odd' (n - 2 * i)
  · have h1 := (isHomogeneous_genericForm (c := c)).pow e |>.mul hp
    have h2 := hL.reduction_sq_ne_zero hsum hsymm hD hDt (show 2 * (1 * e + i) ≤ n by omega) h1
      (key e (by omega))
    rw [he]
    intro h0
    refine h2 ?_
    rw [← map_pow, show (genericForm c ^ e * p) ^ 2 = genericForm c ^ (2 * e) * p * p by ring,
      map_mul, h0, zero_mul]
  · have h1 := (isHomogeneous_genericForm (c := c)).pow e |>.mul hp
    have h2 := hL.reduction_genericForm_mul_sq_ne_zero hsum hsymm hD hDt hE hEΘ hEt
      (show 2 * (1 * e + i) < n by omega) h1 (key e (by omega))
    rw [he]
    intro h0
    refine h2 ?_
    rw [← map_pow, ← map_mul,
      show genericForm c * (genericForm c ^ e * p) ^ 2 =
        genericForm c ^ (2 * e + 1) * p * p by ring,
      map_mul, h0, zero_mul]

end Sq

end TopComb.GTheorem
