module

public import TopComb.Algebra.HomogeneousComponentMul
public import TopComb.GenericLefschetz.CharTwo
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Nakayama

/-!
# Specialization of anisotropic forms

Let `R` be a domain with field of fractions `F`, and `φ : R → F'` a homomorphism to a field `F'`
that is the field of fractions of the image of `φ`. Let `Θ` be a matrix of linear forms and `ℓ` a
linear form with coefficients in `R`. The reductions `F[L] / (Θ)` and `F'[L] / (φ Θ)` are compared
with each other through `R[L] / (Θ)`, under the assumption that their graded pieces have the same
dimensions.

* `TopComb.GenericLefschetz.eq_zero_of_specialize_eq_zero`: if `R` is a local ring and `φ` the map
  to the residue field, the graded pieces of `R[L] / (Θ)` have no torsion.
* `TopComb.GenericLefschetz.isAnisotropicFamily_of_specialize`: **anisotropy lifts from the special
  point to the generic point**: if `u ^ 2 ℓ ^ (n - 2 i) ≠ 0` for all `u ≠ 0` of degree `i` in the
  reduction over `F'`, then the same holds over `F`.

This is the specialization argument of Section 5 of K. Karu and E. Xiao, *On the anisotropy theorem
of Papadakis and Petrotou*, arXiv:2204.07758. A nonzero element `u` over `F` is scaled such that it
comes from an element over `R` with nonzero image over `F'`. Here the argument is given for local
rings, with Nakayama's lemma.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.GTheorem Module

namespace TopComb.GenericLefschetz

variable {ι R F F' : Type*} [Fintype ι] [CommRing R] [Field F] [Field F'] {n : ℕ}
  {L : PreAbstractSimplicialComplex ι} {Θ : Matrix (Fin n) ι R}

/-! ### The kernel of the specialization -/

/-- The kernel of the reduction is homogeneous. -/
theorem ringReduction_homogeneousComponent {p : MvPolynomial ι R} (h : ringReduction L Θ p = 0)
    (i : ℕ) : ringReduction L Θ (homogeneousComponent i p) = 0 := by
  classical
  obtain ⟨r, q, hr, rfl⟩ := ringReduction_eq_zero_iff.mp h
  have hθ : ∀ j x, ringReduction L Θ (x * Θ.toMvPolynomial j) = 0 := fun j x =>
    ringReduction_eq_zero_iff.mpr ⟨0, Pi.single j x, by simp, by
      rw [zero_add, Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul])
        fun h => absurd (Finset.mem_univ j) h, Pi.single_eq_same]⟩
  have h1 : ringReduction L Θ (homogeneousComponent i r) = 0 := by
    refine ringReduction_eq_zero_iff.mpr ⟨homogeneousComponent i r, 0, fun m hm => hr m ?_,
      by simp⟩
    rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
    exact MvPolynomial.mem_support_iff.mpr fun h => hm (by rw [h, ite_self])
  rw [map_add, map_add, h1, zero_add, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj : (Θ.toMvPolynomial j).IsHomogeneous 1 := Matrix.toMvPolynomial_isHomogeneous Θ j
  cases i with
  | zero => rw [mul_comm, homogeneousComponent_zero_mul hj, map_zero]
  | succ i => rw [mul_comm, homogeneousComponent_succ_mul hj, mul_comm, hθ]

omit [Fintype ι] in
/-- Polynomials can be lifted along a surjective homomorphism of the coefficients, monomial by
monomial. -/
theorem exists_map_eq_of_surjective {φ : R →+* F'} (hφ : Function.Surjective φ)
    (q : MvPolynomial ι F') : ∃ p : MvPolynomial ι R, map φ p = q ∧ p.support ⊆ q.support := by
  classical
  choose s hs using hφ
  refine ⟨∑ m ∈ q.support, monomial m (s (q.coeff m)), ?_, fun m hm => ?_⟩
  · conv_rhs => rw [q.as_sum]
    simp only [map_sum, map_monomial, hs]
  · rw [MvPolynomial.mem_support_iff] at hm ⊢
    intro h0
    refine hm ?_
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun m' hm' => ?_
    rw [coeff_monomial, ite_eq_right]
    rintro rfl
    exact MvPolynomial.mem_support_iff.mp hm' h0

/-- Let `φ` be surjective. A class of degree `i` whose specialization is zero is a combination of
classes of degree `i` with coefficients in the kernel of `φ`. -/
theorem mem_ker_smul_of_specialize_eq_zero {φ : R →+* F'} (hφ : Function.Surjective φ) {i : ℕ}
    {x : ParamQuotient L Θ} (hx : x ∈ gradedPiece L Θ i) (h : specialize φ L Θ x = 0) :
    x ∈ RingHom.ker φ • gradedPiece L Θ i := by
  classical
  obtain ⟨p, hp, rfl⟩ := mem_gradedPiece_iff.mp hx
  rw [specialize_ringReduction, ringReduction_eq_zero_iff] at h
  obtain ⟨r, q, hr, hpr⟩ := h
  -- Lift the coefficients.
  choose lift hlift hsupp using exists_map_eq_of_surjective (ι := ι) hφ
  set e := p - (lift r + ∑ j, lift (q j) * Θ.toMvPolynomial j) with he
  have h1 : ringReduction L Θ (lift r + ∑ j, lift (q j) * Θ.toMvPolynomial j) = 0 :=
    ringReduction_eq_zero_iff.mpr ⟨lift r, fun j => lift (q j), fun m hm => hr m (hsupp r hm), rfl⟩
  have h2 : map φ e = 0 := by
    have hΘ : ∀ j, map φ (Θ.toMvPolynomial j) = (Θ.map φ).toMvPolynomial j := fun j => by
      simp only [Matrix.toMvPolynomial, map_sum, map_monomial, Matrix.map_apply]
    rw [he, map_sub, map_add, map_sum, hlift, sub_eq_zero, hpr]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, hlift, hΘ]
  have h3 : ringReduction L Θ p = ringReduction L Θ (homogeneousComponent i e) := by
    have h4 := ringReduction_homogeneousComponent h1 i
    rw [he, map_sub, homogeneousComponent_eq_self hp, map_sub, h4, sub_zero]
  rw [h3, ringReduction_eq_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hd : m.degree = i := by
    by_contra hne
    exact MvPolynomial.mem_support_iff.mp hm
      ((homogeneousComponent_isHomogeneous i e).coeff_eq_zero hne)
  refine Submodule.smul_mem_smul ?_ (hd ▸ monomialClass_mem_gradedPiece m)
  rw [RingHom.mem_ker, coeff_homogeneousComponent, ite_eq_left hd, ← coeff_map, h2]
  rfl

theorem fg_gradedPiece (i : ℕ) : (gradedPiece L Θ i).FG := by
  rw [gradedPiece_eq_span]
  exact Submodule.fg_span (Set.finite_range _)

/-! ### Local rings -/

section Local

variable [IsLocalRing R] {φ : R →+* F'} (hφ : Function.Surjective φ)
include hφ

/-- **Lifting of generators.** Classes of degree `i` over a local ring whose images over the residue
field span the part of degree `i` generate the part of degree `i`. -/
theorem gradedPiece_le_span_of_specialize {κ : Type*} {i : ℕ} {b : κ → ParamQuotient L Θ}
    (hb : ∀ a, b a ∈ gradedPiece L Θ i) (hspan : gradedPiece L (Θ.map φ) i ≤
      Submodule.span F' (Set.range fun a => specialize φ L Θ (b a))) :
    gradedPiece L Θ i ≤ Submodule.span R (Set.range b) := by
  refine Submodule.le_of_le_smul_of_le_jacobson (I := RingHom.ker φ) (fg_gradedPiece i)
    ((IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top φ)).trans
      (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge) fun x hx => ?_
  have h1 := hspan (specialize_mem_gradedPiece φ hx)
  have h2 : ∀ y ∈ Submodule.span F' (Set.range fun a => specialize φ L Θ (b a)),
      ∃ z ∈ Submodule.span R (Set.range b), specialize φ L Θ z = y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      exact ⟨b a, Submodule.subset_span ⟨a, rfl⟩, rfl⟩
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add y y' _ _ hy hy' =>
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨z', hz', rfl⟩ := hy'
      exact ⟨z + z', add_mem hz hz', map_add _ _ _⟩
    | smul c y _ hy =>
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨r, rfl⟩ := hφ c
      exact ⟨r • z, Submodule.smul_mem _ _ hz, specialize_smul _ _ _⟩
  obtain ⟨z, hz, hzx⟩ := h2 _ h1
  have hzi : z ∈ gradedPiece L Θ i := Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hb a) hz
  rw [← add_sub_cancel z x]
  exact Submodule.add_mem_sup hz (mem_ker_smul_of_specialize_eq_zero hφ (sub_mem hx hzi)
    (by rw [map_sub, hzx, sub_self]))

variable [IsDomain R] [Algebra R F] [IsFractionRing R F] {i : ℕ}
  (hdim : finrank F (gradedPiece L (Θ.map (algebraMap R F)) i) =
    finrank F' (gradedPiece L (Θ.map φ) i))
include hdim

variable (F) in
/-- If the dimensions of the parts of degree `i` over the field of fractions and over the residue
field are equal, there are classes of degree `i` over the local ring that generate the part of
degree `i` and whose images are bases over both fields. -/
theorem exists_basis_gradedPiece : ∃ b : Fin (finrank F' (gradedPiece L (Θ.map φ) i)) →
      ParamQuotient L Θ, (∀ a, b a ∈ gradedPiece L Θ i) ∧
    gradedPiece L Θ i ≤ Submodule.span R (Set.range b) ∧
    LinearIndependent F' (fun a => specialize φ L Θ (b a)) ∧
    LinearIndependent F (fun a => specialize (algebraMap R F) L Θ (b a)) ∧
    gradedPiece L (Θ.map (algebraMap R F)) i ≤
      Submodule.span F (Set.range fun a => specialize (algebraMap R F) L Θ (b a)) := by
  have hsurj : ∀ y ∈ gradedPiece L (Θ.map φ) i, ∃ x ∈ gradedPiece L Θ i,
      specialize φ L Θ x = y := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := mem_gradedPiece_iff.mp hy
    obtain ⟨q, hq, hs⟩ := exists_map_eq_of_surjective hφ p
    refine ⟨ringReduction L Θ q, ringReduction_mem_gradedPiece fun {m} hm =>
      hp (MvPolynomial.mem_support_iff.mp (hs (MvPolynomial.mem_support_iff.mpr hm))), ?_⟩
    rw [specialize_ringReduction, hq]
  let β := finBasis F' (gradedPiece L (Θ.map φ) i)
  choose b hb hbβ using fun a => hsurj (β a) (β a).2
  have h1 : (fun a => specialize φ L Θ (b a)) = fun a => (β a : ParamQuotient L (Θ.map φ)) :=
    funext hbβ
  have h2 : LinearIndependent F' fun a => specialize φ L Θ (b a) := by
    rw [h1]
    exact β.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  have h3 : gradedPiece L Θ i ≤ Submodule.span R (Set.range b) := by
    refine gradedPiece_le_span_of_specialize hφ hb ?_
    have h4 := congrArg (Submodule.map (Submodule.subtype _)) β.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at h4
    rw [h1]
    exact h4.ge
  have h4 : gradedPiece L (Θ.map (algebraMap R F)) i ≤
      Submodule.span F (Set.range fun a => specialize (algebraMap R F) L Θ (b a)) := by
    intro x hx
    obtain ⟨r, hr, h5⟩ := exists_specialize_eq_smul (R := R) (κ := Unit) (x := fun _ => x)
      fun _ => hx
    obtain ⟨y, hy, h6⟩ := h5 ()
    have h7 : ∀ y ∈ Submodule.span R (Set.range b), specialize (algebraMap R F) L Θ y ∈
        Submodule.span F (Set.range fun a => specialize (algebraMap R F) L Θ (b a)) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, rfl⟩ := hy
        exact Submodule.subset_span ⟨a, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add y y' _ _ hy hy' => rw [map_add]; exact add_mem hy hy'
      | smul c y _ hy => rw [specialize_smul]; exact Submodule.smul_mem _ _ hy
    have h8 := h7 y (h3 hy)
    rw [h6] at h8
    have hr' : algebraMap R F r ≠ 0 := fun h => hr
      ((map_eq_zero_iff _ (IsFractionRing.injective R F)).mp h)
    exact (Submodule.smul_mem_iff _ hr').mp h8
  refine ⟨b, hb, h3, h2, ?_, h4⟩
  have h5 : Submodule.span F (Set.range fun a => specialize (algebraMap R F) L Θ (b a)) =
      gradedPiece L (Θ.map (algebraMap R F)) i :=
    le_antisymm (Submodule.span_le.mpr (by
      rintro _ ⟨a, rfl⟩
      exact specialize_mem_gradedPiece _ (hb a))) h4
  refine linearIndependent_iff_card_eq_finrank_span.mpr ?_
  rw [Set.finrank, h5, hdim, Fintype.card_fin]

/-- **The graded pieces over the local ring have no torsion**, if their dimensions over the field of
fractions and over the residue field are equal. -/
theorem eq_zero_of_specialize_eq_zero {x : ParamQuotient L Θ} (hx : x ∈ gradedPiece L Θ i)
    (h : specialize (algebraMap R F) L Θ x = 0) : x = 0 := by
  obtain ⟨b, -, h1, -, h2, -⟩ := exists_basis_gradedPiece F hφ hdim
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp (h1 hx)
  rw [map_sum] at h
  simp only [specialize_smul] at h
  have h3 := Fintype.linearIndependent_iff.mp h2 _ h
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [(map_eq_zero_iff _ (IsFractionRing.injective R F)).mp (h3 a), zero_smul]

/-- If families of elements of `F` can be scaled such that they have entries in `R` and one of them
is a unit, then every nonzero class of degree `i` over the field of fractions has a multiple that
comes from a class over `R` with nonzero image over the residue field. -/
theorem exists_specialize_ne_zero (hscale : ∀ (N : ℕ) (c : Fin N → F), c ≠ 0 →
      ∃ e : F, e ≠ 0 ∧ ∃ c' : Fin N → R, (∀ a, algebraMap R F (c' a) = e * c a) ∧
        ∃ a, φ (c' a) ≠ 0)
    {u : ParamQuotient L (Θ.map (algebraMap R F))} (hu : u ∈ gradedPiece L _ i) (hne : u ≠ 0) :
    ∃ e : F, e ≠ 0 ∧ ∃ x ∈ gradedPiece L Θ i, specialize (algebraMap R F) L Θ x = e • u ∧
      specialize φ L Θ x ≠ 0 := by
  obtain ⟨b, hb, -, h1, -, h2⟩ := exists_basis_gradedPiece F hφ hdim
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp (h2 hu)
  obtain ⟨e, he, c', hc', a, ha⟩ := hscale _ c (by
    rintro rfl
    exact hne (by simp))
  refine ⟨e, he, ∑ a, c' a • b a, Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hb a),
    ?_, fun h0 => ha ?_⟩
  · rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [specialize_smul, hc', mul_smul]
  · rw [map_sum] at h0
    simp only [specialize_smul] at h0
    exact Fintype.linearIndependent_iff.mp h1 _ h0 a

end Local

/-- **Specialization of anisotropy, for local rings.** -/
theorem isAnisotropicFamily_of_specialize_of_isLocalRing [IsLocalRing R] [IsDomain R] [Algebra R F]
    [IsFractionRing R F] {φ : R →+* F'} (hφ : Function.Surjective φ)
    (hscale : ∀ (N : ℕ) (c : Fin N → F), c ≠ 0 → ∃ e : F, e ≠ 0 ∧ ∃ c' : Fin N → R,
      (∀ a, algebraMap R F (c' a) = e * c a) ∧ ∃ a, φ (c' a) ≠ 0)
    (hdim : ∀ i, finrank F (gradedPiece L (Θ.map (algebraMap R F)) i) =
      finrank F' (gradedPiece L (Θ.map φ) i))
    {c : ι → R} (h : IsAnisotropicFamily (gradedPiece L (Θ.map φ)) (linearClass L _ (φ ∘ c)) n) :
    IsAnisotropicFamily (gradedPiece L (Θ.map (algebraMap R F)))
      (linearClass L _ (algebraMap R F ∘ c)) n := by
  intro i hi u hu hne h0
  obtain ⟨e, he, x, hx, hxu, hx'⟩ := exists_specialize_ne_zero hφ (hdim i) hscale hu hne
  have h1 : x ^ 2 * linearClass L Θ c ^ (n - 2 * i) ∈ gradedPiece L Θ n := by
    have h2 := SetLike.mul_mem_graded hx hx
    rw [← sq] at h2
    exact mul_pow_mem (A := gradedPiece L Θ) (linearClass_mem c)
      (show i + i + (n - 2 * i) = n by omega) h2
  have h2 : x ^ 2 * linearClass L Θ c ^ (n - 2 * i) = 0 := by
    refine eq_zero_of_specialize_eq_zero (F := F) hφ (hdim n) h1 ?_
    rw [map_mul, map_pow, map_pow, hxu, specialize_linearClass, smul_pow, smul_mul_assoc, h0,
      smul_zero]
  refine h i hi _ (specialize_mem_gradedPiece φ hx) hx' ?_
  rw [← specialize_linearClass, ← map_pow, ← map_pow, ← map_mul, h2, map_zero]

/-- **Specialization of anisotropy** (compare K. Karu and E. Xiao, Section 5 of arXiv:2204.07758).
Let `P` be a domain with field of fractions `F`, and `φ : P → F'` a homomorphism to a field such
that every element of `F'` is a quotient of elements of the image. Suppose that every nonzero family
of elements of `P` is a multiple `c = e c'` of a family `c'` with nonzero image in `F'`. If the
dimensions of the graded pieces over `F` and `F'` are equal and `u ^ 2 ℓ ^ (n - 2 i) ≠ 0` for all
`u ≠ 0` of degree `i` over `F'`, `2 i ≤ n`, then the same holds over `F`. -/
theorem isAnisotropicFamily_of_specialize {P : Type*} [CommRing P] [IsDomain P] [Algebra P F]
    [IsFractionRing P F] {φ : P →+* F'} (hφ : ∀ x : F', ∃ p q, φ q ≠ 0 ∧ x = φ p / φ q)
    (hscale : ∀ (N : ℕ) (c : Fin N → P), c ≠ 0 →
      ∃ e : P, e ≠ 0 ∧ ∃ c' : Fin N → P, (∀ a, c a = e * c' a) ∧ ∃ a, φ (c' a) ≠ 0)
    {Θ : Matrix (Fin n) ι P}
    (hdim : ∀ i, finrank F (gradedPiece L (Θ.map (algebraMap P F)) i) =
      finrank F' (gradedPiece L (Θ.map φ) i))
    {c : ι → P} (h : IsAnisotropicFamily (gradedPiece L (Θ.map φ)) (linearClass L _ (φ ∘ c)) n) :
    IsAnisotropicFamily (gradedPiece L (Θ.map (algebraMap P F)))
      (linearClass L _ (algebraMap P F ∘ c)) n := by
  classical
  have hprime : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  let R := Localization.AtPrime (RingHom.ker φ)
  have hle : (RingHom.ker φ).primeCompl ≤ nonZeroDivisors P := fun a ha =>
    mem_nonZeroDivisors_of_ne_zero fun h => ha (h ▸ zero_mem _)
  let _ : Algebra R F := IsLocalization.localizationAlgebraOfSubmonoidLe R F
    (RingHom.ker φ).primeCompl (nonZeroDivisors P) hle
  have : IsScalarTower P R F := IsLocalization.localization_isScalarTower_of_submonoid_le R F
    (RingHom.ker φ).primeCompl (nonZeroDivisors P) hle
  have : IsDomain R := IsLocalization.isDomain_localization hle
  have : IsFractionRing R F :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (RingHom.ker φ).primeCompl R F
  let ψ : R →+* F' := IsLocalization.lift (M := (RingHom.ker φ).primeCompl) (g := φ)
    fun y => isUnit_iff_ne_zero.mpr y.2
  have hψ : ψ.comp (algebraMap P R) = φ := IsLocalization.lift_comp _
  have hψ' : ∀ p, ψ (algebraMap P R p) = φ p := fun p => RingHom.congr_fun hψ p
  have h1 : (Θ.map (algebraMap P R)).map ψ = Θ.map φ := by
    ext i v
    exact hψ' _
  have h2 : (Θ.map (algebraMap P R)).map (algebraMap R F) = Θ.map (algebraMap P F) := by
    ext i v
    exact (IsScalarTower.algebraMap_apply P R F _).symm
  have h3 : ψ ∘ algebraMap P R ∘ c = φ ∘ c := funext fun v => hψ' _
  have h4 : algebraMap R F ∘ algebraMap P R ∘ c = algebraMap P F ∘ c := funext fun v =>
    (IsScalarTower.algebraMap_apply P R F _).symm
  have h5 := isAnisotropicFamily_of_specialize_of_isLocalRing (R := R) (F := F) (F' := F') (L := L)
    (Θ := Θ.map (algebraMap P R)) (φ := ψ) (c := algebraMap P R ∘ c) ?_ ?_ ?_ ?_
  · rwa [h2, h4] at h5
  · intro x
    obtain ⟨p, q, hq, rfl⟩ := hφ x
    refine ⟨IsLocalization.mk' R p (⟨q, hq⟩ : (RingHom.ker φ).primeCompl), ?_⟩
    rw [IsLocalization.lift_mk'_spec, mul_div_cancel₀ _ hq]
  · intro N c hc
    obtain ⟨⟨r, hr⟩, h6⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors P) c
    choose y hy using h6
    have hinj := IsFractionRing.injective P F
    have hr0 : algebraMap P F r ≠ 0 := fun h => nonZeroDivisors.ne_zero hr
      ((map_eq_zero_iff _ hinj).mp h)
    have hy' : ∀ a, algebraMap P F (y a) = algebraMap P F r * c a := fun a =>
      (hy a).trans (Algebra.smul_def _ _)
    obtain ⟨e, he, c', hc', a, ha⟩ := hscale N y (by
      rintro rfl
      refine hc (funext fun a => ?_)
      have := hy' a
      rw [Pi.zero_apply, map_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hr0)
    have he0 : algebraMap P F e ≠ 0 := fun h => he ((map_eq_zero_iff _ hinj).mp h)
    refine ⟨algebraMap P F r / algebraMap P F e, div_ne_zero hr0 he0,
      fun a => algebraMap P R (c' a), fun a => ?_, a, by rwa [hψ']⟩
    rw [← IsScalarTower.algebraMap_apply P R F, div_mul_eq_mul_div, ← hy', hc', map_mul,
      mul_div_cancel_left₀ _ he0]
  · rwa [h1, h2]
  · rwa [h1, h3]

end TopComb.GenericLefschetz
