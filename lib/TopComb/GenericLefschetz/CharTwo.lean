module

public import TopComb.GenericLefschetz.Reduction
public import TopComb.GTheorem.Generic

/-!
# Anisotropy of the Hodge–Riemann forms in characteristic two

Let `L` be a complex of dimension `d` on the finite set `ι` that is Gorenstein* over a field `K`,
let `Θ` be a linear system of parameters, and `H = K[L] / (Θ)`. The top degree of `H` is `d + 1`.

* `TopComb.GenericLefschetz.linearClass`: the class in `H` of the linear form with coefficients `c`.
* `TopComb.GenericLefschetz.isLefschetzAlgebra_of_isGorensteinStar`: if the forms
  `(a, b) ↦ a b ℓ ^ (d + 1 - 2 i)` on `H_i` are nondegenerate for `2 i ≤ d + 1`, then `H` is a
  Lefschetz algebra in the sense of `TopComb.GenericLefschetz.IsLefschetzAlgebra`: the assumptions
  on the dimensions are the Dehn–Sommerville equations.
* `TopComb.GenericLefschetz.isAnisotropicFamily_of_charTwo`: **anisotropy of the Hodge–Riemann
  forms in characteristic two**: for the generic system of parameters and the generic linear form
  `ℓ` over a field of characteristic two, `u ^ 2 ℓ ^ (d + 1 - 2 i) ≠ 0` for all `u ≠ 0` in `H_i` and
  `2 i ≤ d + 1`. This is Theorem 1.2 of K. Karu and E. Xiao, *On the anisotropy theorem of Papadakis
  and Petrotou*, arXiv:2204.07758, with a generic linear form in place of the sum of the variables.
  The case `2 i = d + 1` is the anisotropy theorem of S. Papadakis and V. Petrotou, *The
  characteristic 2 anisotropicity of simplicial spheres*, arXiv:2012.09815.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.GTheorem Module

namespace TopComb.GenericLefschetz

variable {ι : Type*} [Fintype ι] {L : PreAbstractSimplicialComplex ι}

/-! ### Linear forms -/

section LinearClass

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ} {Θ : Matrix (Fin n) ι R}

/-- The class of the linear form with the coefficients `c` in the reduction. -/
noncomputable def linearClass (L : PreAbstractSimplicialComplex ι) (Θ : Matrix (Fin n) ι R)
    (c : ι → R) : ParamQuotient L Θ := ringReduction L Θ (∑ v, C (c v) * X v)

theorem linearClass_mem (c : ι → R) : linearClass L Θ c ∈ gradedPiece L Θ 1 :=
  ringReduction_mem_gradedPiece (IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _)

/-- Every class of degree one is the class of a linear form. -/
theorem exists_linearClass_eq {x : ParamQuotient L Θ} (hx : x ∈ gradedPiece L Θ 1) :
    ∃ c : ι → R, linearClass L Θ c = x := by
  classical
  rw [gradedPiece_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨m, hm⟩, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := (Finsupp.sum_eq_one_iff m).mp hm
    refine ⟨Pi.single v 1, ?_⟩
    rw [linearClass, Finset.sum_eq_single v (fun w _ hw => by
      rw [Pi.single_eq_of_ne hw, C_0, zero_mul]) fun h => absurd (Finset.mem_univ v) h,
      Pi.single_eq_same, C_1, one_mul]
    rfl
  | zero => exact ⟨0, by simp [linearClass]⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨c', rfl⟩ := hy
    refine ⟨c + c', ?_⟩
    simp only [linearClass, Pi.add_apply, add_mul, Finset.sum_add_distrib, map_add]
  | smul a x _ hx =>
    obtain ⟨c, rfl⟩ := hx
    refine ⟨a • c, ?_⟩
    rw [linearClass, linearClass, ← map_smul, Finset.smul_sum]
    simp only [Pi.smul_apply, smul_eq_mul, C_mul, smul_eq_C_mul, mul_assoc]

theorem specialize_linearClass (φ : R →+* S) (c : ι → R) :
    specialize φ L Θ (linearClass L Θ c) = linearClass L (Θ.map φ) (φ ∘ c) := by
  rw [linearClass, specialize_ringReduction, linearClass, map_sum]
  simp only [map_mul, map_C, map_X, Function.comp_apply]

theorem linearClass_eq_reduction {K : Type*} [Field K] (Θ : Matrix (Fin n) ι K) (c : ι → K) :
    linearClass L Θ c = reduction L Θ (genericForm c) := rfl

end LinearClass

/-! ### Dimensions -/

section Dimension

variable [DecidableEq ι] {K : Type*} [Field K] {d : ℕ} {Θ : Matrix (Fin (d + 1)) ι K}
  (hL : IsGorensteinStar K L d) (hΘ : ∀ σ ∈ L, SpansFace Θ σ)
include hL hΘ

/-- The dimensions of the graded pieces are the `h`-numbers. -/
theorem finrank_gradedPiece_of_isGorensteinStar (i : ℕ) :
    (finrank K (gradedPiece L Θ i) : ℤ) = L.hNumber (d + 1) i :=
  finrank_gradedPiece_of_spansFace hL.isCohenMacaulay hL.isPure hL.ne_bot hΘ i

theorem finrank_gradedPiece_top : finrank K (gradedPiece L Θ (d + 1)) = 1 := by
  have h := hL.hNumber_sub_eq (Nat.zero_le _)
  rw [Nat.sub_zero, hNumber_zero, ← finrank_gradedPiece_of_isGorensteinStar hL hΘ] at h
  exact_mod_cast h

/-- **The reduction of a Gorenstein\* complex as a Lefschetz algebra.** -/
theorem isLefschetzAlgebra_of_isGorensteinStar {ℓ : ParamQuotient L Θ}
    (hℓ : ℓ ∈ gradedPiece L Θ 1) (h : ∀ i, 2 * i ≤ d + 1 →
      IsNondegenerateOn ℓ (d + 1 - 2 * i) (gradedPiece L Θ i)) :
    IsLefschetzAlgebra (gradedPiece L Θ) ℓ (d + 1) where
  mem := hℓ
  finrank_sub i hi := by
    have h := hL.hNumber_sub_eq hi
    rw [← finrank_gradedPiece_of_isGorensteinStar hL hΘ,
      ← finrank_gradedPiece_of_isGorensteinStar hL hΘ] at h
    exact_mod_cast h
  finrank_top := finrank_gradedPiece_top hL hΘ
  eq_bot i hi := by
    have h := finrank_gradedPiece_of_isGorensteinStar hL hΘ i
    rw [hNumber_eq_zero_of_lt hi] at h
    exact Submodule.finrank_eq_zero.mp (by exact_mod_cast h)
  isNondegenerateOn := h

end Dimension

/-! ### Characteristic two -/

section CharTwo

variable {k : Type*} [Field k] [DecidableEq ι] {d : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem spansFace_genericMatrix (hpure : L.IsPure d) :
    ∀ σ ∈ L, SpansFace (genericMatrix k ι (d + 1)) σ :=
  spansFace_of_isPure hpure fun _ hg => det_genericMatrix_ne_zero hg

/-- **Anisotropy of the Hodge–Riemann forms in characteristic two** (K. Karu and E. Xiao, Theorem
1.2 of arXiv:2204.07758; S. Papadakis and V. Petrotou, arXiv:2012.09815). Let `L` be a Gorenstein*
complex of dimension `d` over a field `k` of characteristic two, `H` the reduction of its face ring
by the generic linear system of parameters, over the field of rational functions in its
coefficients and in the coefficients of the linear form `ℓ`. Then
`u ^ 2 ℓ ^ (d + 1 - 2 i) ≠ 0` for every `u ≠ 0` in `H_i`, if `2 i ≤ d + 1`. -/
theorem isAnisotropicFamily_of_charTwo [CharP k 2] (hL : IsGorensteinStar k L d) :
    IsAnisotropicFamily (gradedPiece L (genericMatrix k ι (d + 1)))
      (linearClass L _ (genericRow k ι (d + 1))) (d + 1) := by
  intro i hi u hu hne
  set ℓ := linearClass L _ (genericRow k ι (d + 1)) with hℓ
  have h1 : ∀ a, 2 * (i + a) ≤ d + 1 → u * ℓ ^ a ≠ 0 ∧
      u * ℓ ^ a ∈ gradedPiece L (genericMatrix k ι (d + 1)) (i + a) := fun a ha => by
    refine ⟨fun h0 => genericForm_pow_mul_ne_zero_of_isGorensteinStar hL hi hu hne ?_,
      mul_pow_mem (linearClass_mem _) rfl hu⟩
    rw [← linearClass_eq_reduction, ← hℓ, mul_comm,
      show d + 1 - 2 * i = a + (d + 1 - 2 * i - a) by omega, pow_add, ← mul_assoc, h0, zero_mul]
  obtain ⟨a, ha | ha⟩ := Nat.even_or_odd' (d + 1 - 2 * i)
  · obtain ⟨h2, h3⟩ := h1 a (by omega)
    have h4 := sq_ne_zero_of_isGorensteinStar hL (by omega) h3 h2
    rwa [mul_pow, ← pow_mul, mul_comm a, ← ha] at h4
  · obtain ⟨h2, h3⟩ := h1 a (by omega)
    obtain ⟨p, hp, h4⟩ := mem_gradedPiece_iff.mp h3
    rw [← h4] at h2
    have h5 := (isFacetSystem_genericMatrix hL).reduction_genericForm_mul_sq_ne_zero
      (sum_finrank_gradedPiece_genericMatrix hL) (finrank_gradedPiece_genericMatrix_sub hL)
      (D := fun j w => genericDeriv k ι (d + 1) (j.castSucc, w))
      genericDeriv_genericMatrix
      (fun _ _ i => genericDeriv_firstUnitVector _ i) (c := genericRow k ι (d + 1))
      (E := fun u => genericDeriv k ι (d + 1) (Fin.last _, u))
      genericDeriv_genericRow genericDeriv_last_genericMatrix
      (fun _ i => genericDeriv_firstUnitVector _ i) (i := i + a) (by omega) hp h2
    rw [← linearClass_eq_reduction, reduction_eq_ringReduction, h4, ← hℓ] at h5
    rw [ha]
    convert h5 using 1
    ring

end CharTwo

end TopComb.GenericLefschetz
