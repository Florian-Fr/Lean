module

public import TopComb.GenericLefschetz.Specialization
public import TopComb.KuehnelBounds.RationalBetti
public import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Anisotropy of the Hodge–Riemann forms in characteristic zero

Let `L` be a complex of dimension `d` on a finite set that is Gorenstein* over the field with two
elements, for instance a triangulated sphere. Let `k` be a field of characteristic zero, `Θ` the
generic linear system of parameters, `ℓ` the generic linear form, and `H` the reduction of the face
ring over the field of rational functions over `k` in the coefficients of `Θ` and `ℓ`.

* `TopComb.GenericLefschetz.isAnisotropicFamily_of_charZero`: **anisotropy in characteristic
  zero**: `u ^ 2 ℓ ^ (d + 1 - 2 i) ≠ 0` for `0 ≠ u ∈ H_i` and `2 i ≤ d + 1`. For `k = ℚ` this is
  Theorem 1.3 of K. Karu and E. Xiao, *On the anisotropy theorem of Papadakis and Petrotou*,
  arXiv:2204.07758, with a generic linear form in place of the sum of the variables.
* `TopComb.GenericLefschetz.isLefschetzAlgebra_genericMatrix`: the strong Lefschetz property and
  Poincaré duality for `H`.

There is a valuation ring `O` of `k` whose residue field `κ` has characteristic two. The form is
compared with the form over the rational functions over `κ`. Coefficients in `O[a]` can be divided
by the coefficient with the largest value, so that their images in `κ[a]` are not all zero.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.GTheorem Module

namespace TopComb.GenericLefschetz

/-! ### Valuation rings with residue characteristic two -/

/-- A field of characteristic zero has a valuation ring whose residue field has characteristic two.
-/
theorem exists_valuationSubring_charTwo (k : Type*) [Field k] [CharZero k] :
    ∃ O : ValuationSubring k, CharP (IsLocalRing.ResidueField O) 2 := by
  have hp : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime two_ne_zero).mpr Int.prime_two
  let Z := Localization.AtPrime (Ideal.span {(2 : ℤ)})
  let f : Z →+* k := IsLocalization.lift (M := (Ideal.span {(2 : ℤ)}).primeCompl)
    (g := Int.castRingHom k) fun y => isUnit_iff_ne_zero.mpr fun h => y.2 (by
      rw [show (y : ℤ) = 0 from Int.cast_eq_zero.mp h]
      exact zero_mem _)
  obtain ⟨O, h, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨O, CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero ?_⟩
  have h1 : ¬ IsUnit (2 : Z) := by
    have h2 := IsLocalization.AtPrime.to_map_mem_maximal_iff Z (Ideal.span {(2 : ℤ)}) 2
    have h3 := h2.mpr (Ideal.mem_span_singleton_self 2)
    rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, map_ofNat] at h3
  have h4 : ¬ IsUnit (2 : O) := fun h5 => h1 (hloc.map_nonunit _ (by
    rw [map_ofNat]
    exact h5))
  have h6 := (IsLocalRing.residue_eq_zero_iff (2 : O)).mpr h4
  rwa [map_ofNat] at h6

/-- In a valuation ring some element of a nonempty finite set divides all others. -/
theorem exists_forall_dvd {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O] {s : Finset O}
    (hs : s.Nonempty) : ∃ e ∈ s, ∀ x ∈ s, e ∣ x := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp, by simp⟩
  | cons a s ha hs ih =>
    obtain ⟨e, he, h⟩ := ih
    rcases ValuationRing.dvd_total a e with h1 | h1
    · refine ⟨a, Finset.mem_cons_self a s, fun x hx => ?_⟩
      rcases Finset.mem_cons.mp hx with rfl | hx
      · exact dvd_rfl
      · exact h1.trans (h x hx)
    · refine ⟨e, Finset.mem_cons_of_mem he, fun x hx => ?_⟩
      rcases Finset.mem_cons.mp hx with rfl | hx
      · exact h1
      · exact h x hx

/-- **Primitive multiples.** A nonzero finite family of polynomials over a valuation ring is a
multiple `C e * p'` of a family `p'` in which one polynomial has a coefficient `1`. -/
theorem exists_eq_C_mul {O σ : Type*} [CommRing O] [IsDomain O] [ValuationRing O] {N : ℕ}
    {p : Fin N → MvPolynomial σ O} (hp : p ≠ 0) : ∃ e : O, e ≠ 0 ∧
      ∃ p' : Fin N → MvPolynomial σ O, (∀ a, p a = C e * p' a) ∧ ∃ a m, (p' a).coeff m = 1 := by
  classical
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hp
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.ne_zero_iff.mp ha₀
  obtain ⟨e, he, hdvd⟩ := exists_forall_dvd (s := Finset.univ.biUnion fun a =>
    (p a).support.image (p a).coeff) ⟨_, Finset.mem_biUnion.mpr ⟨a₀, Finset.mem_univ _,
      Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.mpr hm₀)⟩⟩
  obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.mp he
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ha
  have he0 := MvPolynomial.mem_support_iff.mp hm
  have h1 : ∀ b, C ((p a).coeff m) ∣ p b := fun b => (C_dvd_iff_dvd_coeff _ _).mpr fun m' => by
    by_cases h : m' ∈ (p b).support
    · exact hdvd _ (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_image_of_mem _ h⟩)
    · rw [MvPolynomial.notMem_support_iff.mp h]
      exact dvd_zero _
  choose p' hp' using h1
  refine ⟨_, he0, p', hp', a, m, mul_left_cancel₀ he0 ?_⟩
  rw [mul_one]
  conv_rhs => rw [hp' a, coeff_C_mul]

/-! ### The generic point in characteristic zero -/

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : PreAbstractSimplicialComplex ι} {d : ℕ}

omit [Fintype ι] in
/-- The Gorenstein\* property over the field with two elements passes to all fields of
characteristic two. -/
theorem isGorensteinStar_of_zmod_two [Finite ι] {κ : Type*} [Field κ] [CharP κ 2]
    (hL : IsGorensteinStar (ZMod 2) L d) : IsGorensteinStar κ L d := by
  rw [isGorensteinStar_iff] at hL ⊢
  exact ⟨hL.1, hL.2.1.ringHom (ZMod.castHom dvd_rfl κ), hL.2.2⟩

omit [Fintype ι] in
/-- The Gorenstein\* property passes to the field of rational functions. -/
theorem isGorensteinStar_genericField [Finite ι] {k : Type*} [Field k]
    (hL : IsGorensteinStar k L d) (n : ℕ) : IsGorensteinStar (GenericField k ι n) L d := by
  rw [isGorensteinStar_iff] at hL ⊢
  exact ⟨hL.1, hL.2.1.ringHom (algebraMap k _), hL.2.2⟩

/-- **Anisotropy of the Hodge–Riemann forms in characteristic zero** (K. Karu and E. Xiao, Theorem
1.3 of arXiv:2204.07758). Let `L` be a complex of dimension `d` that is Gorenstein* over the field
with two elements, `k` a field of characteristic zero, and `H` the reduction of the face ring of `L`
by the generic linear system of parameters, over the field of rational functions over `k` in its
coefficients and in the coefficients of the linear form `ℓ`. Then `u ^ 2 ℓ ^ (d + 1 - 2 i) ≠ 0` for
every `u ≠ 0` in `H_i`, if `2 i ≤ d + 1`. -/
theorem isAnisotropicFamily_of_charZero (k : Type*) [Field k] [CharZero k]
    (hL : IsGorensteinStar (ZMod 2) L d) :
    IsAnisotropicFamily (gradedPiece L (genericMatrix k ι (d + 1)))
      (linearClass L _ (genericRow k ι (d + 1))) (d + 1) := by
  obtain ⟨O, hO⟩ := exists_valuationSubring_charTwo k
  let κ := IsLocalRing.ResidueField O
  let σ := Fin (d + 1 + 1) × ι
  let P := MvPolynomial σ O
  let F := GenericField k ι (d + 1)
  let F' := GenericField κ ι (d + 1)
  let ψ : P →+* F := (algebraMap (MvPolynomial σ k) F).comp (map (algebraMap O k))
  let φ : P →+* F' := (algebraMap (MvPolynomial σ κ) F').comp (map (IsLocalRing.residue O))
  let _ : Algebra P F := ψ.toAlgebra
  have hψinj : Function.Injective ψ := (IsFractionRing.injective (MvPolynomial σ k) F).comp
    (map_injective _ (IsFractionRing.injective O k))
  have : FaithfulSMul P F := (faithfulSMul_iff_algebraMap_injective P F).mpr hψinj
  have : IsFractionRing P F := IsFractionRing.of_field P F fun z => by
    obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ k) z
    obtain ⟨r, hr, h⟩ := exists_map_eq_smul (R := O) fun a : Bool => bif a then x else y
    obtain ⟨x', hx'⟩ := h true
    obtain ⟨y', hy'⟩ := h false
    refine ⟨x', y', ?_⟩
    change _ = algebraMap (MvPolynomial σ k) F (map (algebraMap O k) x') /
      algebraMap (MvPolynomial σ k) F (map (algebraMap O k) y')
    rw [hx', hy', Bool.cond_true, Bool.cond_false, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_mul]
    refine (mul_div_mul_left _ _ ?_).symm
    rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff, C_eq_zero]
    exact fun h => hr ((map_eq_zero_iff _ (IsFractionRing.injective O k)).mp h)
  let Θ : Matrix (Fin (d + 1)) ι P := fun i v => X (i.castSucc, v)
  let c : ι → P := fun v => X (Fin.last _, v)
  have h1 : Θ.map (algebraMap P F) = genericMatrix k ι (d + 1) := by
    ext i v
    exact congrArg (algebraMap (MvPolynomial σ k) F) (map_X (algebraMap O k) (i.castSucc, v))
  have h2 : algebraMap P F ∘ c = genericRow k ι (d + 1) := by
    ext v
    exact congrArg (algebraMap (MvPolynomial σ k) F) (map_X (algebraMap O k) (Fin.last _, v))
  have h3 : Θ.map φ = genericMatrix κ ι (d + 1) := by
    ext i v
    exact congrArg (algebraMap (MvPolynomial σ κ) F')
      (map_X (IsLocalRing.residue O) (i.castSucc, v))
  have h4 : φ ∘ c = genericRow κ ι (d + 1) := by
    ext v
    exact congrArg (algebraMap (MvPolynomial σ κ) F')
      (map_X (IsLocalRing.residue O) (Fin.last _, v))
  have hκ : IsGorensteinStar κ L d := isGorensteinStar_of_zmod_two hL
  have hk : IsGorensteinStar k L d := KuehnelBounds.isGorensteinStar_of_charZero k hL
  have h5 := isAnisotropicFamily_of_specialize (P := P) (F := F) (F' := F') (φ := φ) (L := L)
    (Θ := Θ) (c := c) (fun x => ?_) (fun N p hp => ?_) (fun i => ?_) ?_
  · rwa [h1, h2] at h5
  · obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ κ) x
    obtain ⟨p, rfl⟩ := map_surjective _ (IsLocalRing.residue_surjective (R := O)) p
    obtain ⟨q, rfl⟩ := map_surjective _ (IsLocalRing.residue_surjective (R := O)) q
    refine ⟨p, q, fun h => nonZeroDivisors.ne_zero hq ?_, rfl⟩
    exact (FaithfulSMul.algebraMap_eq_zero_iff _ F').mp h
  · obtain ⟨e, he, p', hp', a, m, ham⟩ := exists_eq_C_mul hp
    refine ⟨C e, fun h => he ((C_eq_zero (σ := σ)).mp h), p', hp', a, fun h => ?_⟩
    have h6 : map (IsLocalRing.residue O) (p' a) = 0 :=
      (FaithfulSMul.algebraMap_eq_zero_iff _ F').mp h
    have h7 : (map (IsLocalRing.residue O) (p' a)).coeff m = 0 := by rw [h6]; rfl
    rw [coeff_map, ham, map_one] at h7
    exact one_ne_zero h7
  · rw [h1, h3]
    have h6 := finrank_gradedPiece_genericMatrix hk i
    rw [← finrank_gradedPiece_genericMatrix hκ i] at h6
    exact_mod_cast h6
  · rw [h3, h4]
    exact isAnisotropicFamily_of_charTwo hκ

/-- An anisotropic family of Hodge–Riemann forms on the generic reduction of a Gorenstein* complex
gives the strong Lefschetz property and Poincaré duality. -/
theorem isLefschetzAlgebra_genericMatrix {k : Type*} [Field k] (hL : IsGorensteinStar k L d)
    (h : IsAnisotropicFamily (gradedPiece L (genericMatrix k ι (d + 1)))
      (linearClass L _ (genericRow k ι (d + 1))) (d + 1)) :
    IsLefschetzAlgebra (gradedPiece L (genericMatrix k ι (d + 1)))
      (linearClass L _ (genericRow k ι (d + 1))) (d + 1) :=
  isLefschetzAlgebra_of_isGorensteinStar (isGorensteinStar_genericField hL _)
    (spansFace_genericMatrix hL.isPure) (linearClass_mem _) fun _ hi =>
      h.isNondegenerateOn hi le_rfl

end Generic

end TopComb.GenericLefschetz
