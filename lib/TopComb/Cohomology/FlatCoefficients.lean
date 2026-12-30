module

public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Singular homology with flat coefficients

For a flat module `A` over a commutative ring `R` there is an isomorphism
`A ⊗ H_n(X; R) ≅ H_n(X; A)`, natural in `X` (`TopComb.Cohomology.flatCoefficientsIso`). It follows
that `H_n(X; A) = 0` if a number `r` annihilates `H_n(X; R)` and `r A = A`
(`TopComb.Cohomology.isZero_homology_of_nsmul`), for instance for `R = ℤ`, `A = ℤ₍₂₎` and odd `r`
(`TopComb.Cohomology.isZero_homology_localization`). Conversely, every element of `H_n(X; ℤ)` is
annihilated by a number prime to `p` if `H_n(X; ℤ₍ₚ₎) = 0`
(`TopComb.Cohomology.exists_nsmul_eq_zero_of_isZero_homology_localization`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), Section 3.A.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology
open scoped TensorProduct

namespace TopComb.Cohomology

section Flat

variable {R : Type} [CommRing R] (A : ModuleCat.{0} R) [hA : Module.Flat R A]

instance preservesHomology_tensorLeft : (tensorLeft A).PreservesHomology := by
  have := (Module.Flat.iff_preservesFiniteLimits_tensorLeft (M := A)).mp hA
  infer_instance

/-- **Singular homology with flat coefficients**: `A ⊗ H_n(X; R) ≅ H_n(X; A)`. -/
def flatCoefficientsIso (n : ℕ) :
    (singularHomologyFunctor (ModuleCat.{0} R) n).obj (𝟙_ (ModuleCat.{0} R)) ⋙ tensorLeft A ≅
      (singularHomologyFunctor (ModuleCat.{0} R) n).obj A :=
  (tensorLeft A).singularHomologyFunctorObjCompIso (𝟙_ (ModuleCat.{0} R)) n ≪≫
    (singularHomologyFunctor (ModuleCat.{0} R) n).mapIso (ρ_ A)

/-- If `r` annihilates `H_n(X; R)` and `r A = A` for a flat module `A`, then `H_n(X; A) = 0`. -/
theorem isZero_homology_of_nsmul {r n : ℕ} {X : TopCat.{0}}
    (h : ∀ x : ((singularHomologyFunctor (ModuleCat.{0} R) n).obj (ModuleCat.of R R)).obj X,
      r • x = 0) (hr : ∀ a : A, ∃ b, r • b = a) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} R) n).obj A).obj X) := by
  refine IsZero.of_iso ?_ ((flatCoefficientsIso A n).app X).symm
  let H := ((singularHomologyFunctor (ModuleCat.{0} R) n).obj (ModuleCat.of R R)).obj X
  have : Subsingleton (A ⊗[R] H) := by
    refine subsingleton_of_forall_eq 0 fun z => ?_
    induction z using TensorProduct.inductionOn with
    | tmul a x =>
      obtain ⟨b, rfl⟩ := hr a
      rw [TensorProduct.smul_tmul, h x, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of R (A ⊗[R] H))

end Flat

instance isPrime_span_natCast (p : ℕ) [hp : Fact p.Prime] : (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.out.ne_zero)).mpr
    (_root_.Nat.prime_iff_prime_int.mp hp.out)

/-- `ℤ₍ₚ₎` as a coefficient group. -/
abbrev localInt (p : ℕ) [Fact p.Prime] : ModuleCat.{0} ℤ :=
  ModuleCat.of ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)}))

/-- The two structures of an abelian group on `ℤ₍ₚ₎` agree. -/
theorem localInt_module (p : ℕ) [Fact p.Prime] :
    (localInt p).isModule = (Algebra.toModule : Module ℤ (Localization.AtPrime
      (Ideal.span {(p : ℤ)}))) :=
  Subsingleton.elim (α := Module ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)}))) _ _

instance flat_localInt (p : ℕ) [Fact p.Prime] : Module.Flat ℤ (localInt p) := by
  have h1 := IsLocalization.flat (Localization.AtPrime (Ideal.span {(p : ℤ)}))
    (Ideal.span {(p : ℤ)}).primeCompl
  convert h1
  exact localInt_module p

/-- If a number `r` that is prime to the prime number `p` annihilates `H_n(X; ℤ)`, then
`H_n(X; ℤ₍ₚ₎) = 0`. -/
theorem isZero_homology_localization (p : ℕ) [hp : Fact p.Prime] {r n : ℕ} (hr : r.Coprime p)
    {X : TopCat.{0}}
    (h : ∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X,
      r • x = 0) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (localInt p)).obj X) := by
  let L := Localization.AtPrime (Ideal.span {(p : ℤ)})
  refine isZero_homology_of_nsmul (localInt p) h fun a => ?_
  have hu : IsUnit (algebraMap ℤ L r) :=
    IsLocalization.map_units L (⟨(r : ℤ), fun hm => by
      rw [SetLike.mem_coe, Ideal.mem_span_singleton, Int.natCast_dvd_natCast] at hm
      exact hp.out.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hr hm dvd_rfl)⟩ :
        (Ideal.span {(p : ℤ)}).primeCompl)
  obtain ⟨u, hu⟩ := hu
  refine ⟨(↑u⁻¹ * a : L), ?_⟩
  change r • (↑u⁻¹ * a : L) = a
  rw [nsmul_eq_mul, ← map_natCast (algebraMap ℤ L), ← hu, ← mul_assoc, Units.mul_inv, one_mul]

/-- An element of a module that vanishes in the localization at `S` is annihilated by an element of
`S`. -/
theorem exists_smul_eq_zero_of_tmul {R A M : Type} [CommRing R] (S : Submonoid R) [CommRing A]
    [Algebra R A] [IsLocalization S A] [AddCommGroup M] [Module R M] {x : M}
    (h : (1 : A) ⊗ₜ[R] x = 0) : ∃ s ∈ S, s • x = 0 := by
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff S (TensorProduct.mk R A M 1)).mp h
  exact ⟨s.1, s.2, hs⟩

/-- `TopComb.Cohomology.exists_smul_eq_zero_of_tmul` over `ℤ`, where the localization may carry any
structure of a `ℤ`-module. -/
theorem exists_zsmul_eq_zero_of_tmul (S : Submonoid ℤ) (A : Type) [CommRing A] [Algebra ℤ A]
    [IsLocalization S A] {M : Type} [AddCommGroup M] (i : Module ℤ A) (j : Module ℤ M) {x : M}
    (h : @TensorProduct.tmul ℤ _ A M _ _ i j 1 x = 0) : ∃ s ∈ S, s • x = 0 := by
  obtain rfl := Subsingleton.elim i Algebra.toModule
  obtain rfl := Subsingleton.elim j (AddCommGroup.toIntModule M)
  exact exists_smul_eq_zero_of_tmul S h

/-- If `H_n(X; ℤ₍ₚ₎) = 0`, then every element of `H_n(X; ℤ)` is annihilated by a number that is
prime to `p`. -/
theorem exists_nsmul_eq_zero_of_isZero_homology_localization (p : ℕ) [hp : Fact p.Prime] {n : ℕ}
    {X : TopCat.{0}}
    (h : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (localInt p)).obj X))
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X) :
    ∃ r : ℕ, r.Coprime p ∧ r • x = 0 := by
  let H := ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X
  have h1 := ModuleCat.subsingleton_of_isZero
    (h.of_iso ((flatCoefficientsIso (localInt p) n).app X))
  have h2 : (1 : localInt p) ⊗ₜ[ℤ] x = 0 := h1.elim _ _
  obtain ⟨s, hS, hs⟩ := exists_zsmul_eq_zero_of_tmul (Ideal.span {(p : ℤ)}).primeCompl
    (Localization.AtPrime (Ideal.span {(p : ℤ)})) (localInt p).isModule H.isModule h2
  refine ⟨s.natAbs, ?_, ?_⟩
  · have h4 : ¬ (p : ℤ) ∣ s := fun hd => hS (Ideal.mem_span_singleton.mpr hd)
    exact ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr
      fun hd => h4 (Int.natCast_dvd.mpr hd)).symm
  · rcases Int.natAbs_eq s with h6 | h6
    · rw [h6] at hs
      exact (natCast_zsmul x _).symm.trans hs
    · rw [h6] at hs
      exact (natCast_zsmul x _).symm.trans (neg_eq_zero.mp ((neg_zsmul x _).symm.trans hs))

end TopComb.Cohomology
