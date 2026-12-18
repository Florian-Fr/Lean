module

public import Mathlib.Data.Nat.Factorization.Basic
public import MetricReconstruction.RotationQuotientCodimensionThree

import MetricReconstruction.RotationQuotientSecondHomology
import MetricReconstruction.RotationQuotientThirdTorsion
import TopComb.GroupTheory.CentralExtensionCohomology

public section

/-!
# Prime-power cancellation from the central-extension criterion

Splitting the central extensions with kernels of exponent dividing a prime
makes multiplication by that prime surjective on second integral homology.
The complementary part of any annihilator then suffices.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Limits TauCeti TopComb

namespace MetricReconstruction

open RegularFrame

/-- Every central extension of the binary simplex group whose kernel has exponent
dividing `p` admits a section. -/
abbrev BinarySimplexCentralExtensionsSplit (n p : ℕ) : Prop :=
  letI : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  ∀ {E : Type} [Group E] (q : E →* SpinSimplexGroup n),
    Function.Surjective q → q.ker ≤ Subgroup.center E →
    (∀ x ∈ q.ker, x ^ p = 1) → ∃ s : SpinSimplexGroup n →* E, q.comp s = MonoidHom.id _

private theorem subsingleton_binaryGroupSecondCohomology_of_split_central_extensions
    (n p : ℕ) [NeZero (n + 1)] (hsplit : BinarySimplexCentralExtensionsSplit n p) :
    Subsingleton (groupCohomology (Rep.trivial (ZMod p) (SpinSimplexGroup n).op (ZMod p)) 2) := by
  apply subsingleton_groupCohomologyTwo_trivial_zmod_of_split_central_extensions
  intro E _ q hq hc hpow
  let e := (MulEquiv.inv' (SpinSimplexGroup n)).trans (SpinSimplexGroup n).mopMulEquivOp
  let r := e.symm.toMonoidHom.comp q
  have hker : r.ker = q.ker := by
    ext x
    change e.symm (q x) = 1 ↔ q x = 1
    rw [← e.symm.map_one, e.symm.injective.eq_iff]
  obtain ⟨s, hs⟩ := hsplit r (e.symm.surjective.comp hq) (hker.symm ▸ hc) (hker.symm ▸ hpow)
  refine ⟨s.comp e.symm.toMonoidHom, ?_⟩
  apply MonoidHom.ext
  intro x
  have h := DFunLike.congr_fun hs (e.symm x)
  change e.symm (q (s (e.symm x))) = e.symm x at h
  exact e.symm.injective h

/-- If the exponent-`p` central extensions split, multiplication by the prime `p`
is surjective on second integral homology of the rotation quotient. -/
theorem surjective_nsmul_rotationQuotientSecondHomology_of_split_central_extensions
    (n p : ℕ) (hn : 2 ≤ n) (hp : p.Prime) (hsplit : BinarySimplexCentralExtensionsSplit n p) :
    Function.Surjective fun x :
      ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2 => p • x := by
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  let : Fact p.Prime := ⟨hp⟩
  let X := TopCat.of (SimplexRotationQuotient n)
  let H := ((singularChains ℤ).obj X).homology 2
  let e := binaryGroupSecondCohomologyIsoDual (ZMod p) n hn
  let : Subsingleton (groupCohomology (Rep.trivial (ZMod p) (SpinSimplexGroup n).op (ZMod p)) 2) :=
    subsingleton_binaryGroupSecondCohomology_of_split_central_extensions n p hsplit
  have hdual : Subsingleton (Module.Dual (ZMod p) (((singularChains (ZMod p)).obj X).homology 2)) :=
    e.toLinearEquiv.symm.injective.subsingleton
  have hfield : Subsingleton (((singularChains (ZMod p)).obj X).homology 2) :=
    (Module.subsingleton_dual_iff (ZMod p)).mp hdual
  let S := modCoefficients p
  let hS := modCoefficients_shortExact p hp.ne_zero
  let f := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map S.f).app X
  have hz : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj S.X₃).obj X) := by
    let er := singularHomologyRestrictModPrimeIso X p 2
    let : Subsingleton ((ModuleCat.restrictScalars (Int.castRingHom (ZMod p))).obj
        (((singularChains (ZMod p)).obj X).homology 2)) := hfield
    exact ModuleCat.isZero_iff_subsingleton.mpr er.toLinearEquiv.surjective.subsingleton
  have hf : Epi f := (X.singularHomology_exact_coefficient₂ hS 2).epi_f (hz.eq_of_tgt _ _)
  have hs : Function.Surjective (f : H → H) := (ModuleCat.epi_iff_surjective _).mp hf
  have hmap : f = p • 𝟙 H := coefficientMultiplicationHomology X p 2
  rw [hmap] at hs
  exact hs

private theorem surjective_pow_nsmul {A : Type} [AddMonoid A] (p : ℕ)
    (hp : Function.Surjective (fun x : A => p • x)) (k : ℕ) :
    Function.Surjective fun x : A => p ^ k • x := by
  induction k with
  | zero =>
    intro x
    exact ⟨x, by simp⟩
  | succ k ih => simpa only [pow_succ, mul_nsmul, Function.comp_def] using hp.comp ih

/-- If the exponent-`p` central extensions split, one can remove the `p`-power part
of any annihilator of second integral homology of the rotation quotient. -/
theorem ordCompl_nsmul_id_rotationQuotientSecondHomology_eq_zero_of_split_central_extensions
    (n p m : ℕ) (hn : 2 ≤ n) (hp : p.Prime)
    (hm : m • 𝟙 (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2) = 0)
    (hsplit : BinarySimplexCentralExtensionsSplit n p) :
    ordCompl[p] m • 𝟙 (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2) = 0 := by
  have hs := surjective_nsmul_rotationQuotientSecondHomology_of_split_central_extensions n p hn hp hsplit
  apply ModuleCat.hom_ext
  ext x
  obtain ⟨y, rfl⟩ := surjective_pow_nsmul p hs (m.factorization p) x
  change ordCompl[p] m • (ordProj[p] m • y) = 0
  rw [← mul_nsmul, Nat.ordProj_mul_ordCompl_eq_self]
  exact ConcreteCategory.congr_hom hm y

/-- The odd part of an annihilator still annihilates second integral homology if
all exponent-two central extensions of the binary simplex group split. -/
theorem ordCompl_two_nsmul_id_rotationQuotientSecondHomology_eq_zero_of_split_central_extensions
    (n : ℕ) (hn : 2 ≤ n) (m : ℕ)
    (hm : m • 𝟙 (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2) = 0)
    (hsplit : BinarySimplexCentralExtensionsSplit n 2) :
    ordCompl[2] m • 𝟙 (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2) = 0 :=
  ordCompl_nsmul_id_rotationQuotientSecondHomology_eq_zero_of_split_central_extensions
    n 2 m hn Nat.prime_two hm hsplit

/-- An annihilator can be reduced to one if the central extensions split at each
of its prime factors. -/
theorem isZero_rotationQuotientSecondHomology_of_annihilator_of_split_central_extensions
    (n m : ℕ) (hn : 2 ≤ n) (hm₀ : m ≠ 0)
    (hm : m • 𝟙 (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2) = 0)
    (hsplit : ∀ p, p.Prime → p ∣ m → BinarySimplexCentralExtensionsSplit n p) :
    IsZero (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm₁ : m = 1
    · subst m
      exact (IsZero.iff_id_eq_zero _).mpr (by simpa only [one_nsmul] using hm)
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm₁
    obtain ⟨k, rfl⟩ := hpm
    have hk : k ≠ 0 := (Nat.mul_ne_zero_iff.mp hm₀).2
    have hlt : k < p * k := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hk)
    have hs := surjective_nsmul_rotationQuotientSecondHomology_of_split_central_extensions n p hn hp
      (hsplit p hp (dvd_mul_right p k))
    have hkAnn : k • 𝟙 (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2) =
        0 := by
      apply ModuleCat.hom_ext
      ext x
      obtain ⟨y, rfl⟩ := hs x
      change k • (p • y) = 0
      rw [← mul_nsmul]
      exact ConcreteCategory.congr_hom hm y
    exact ih k hlt hk hkAnn fun q hq hqk => hsplit q hq (hqk.trans (dvd_mul_left k p))

/-- Second integral homology of a rotation quotient vanishes if the central
extensions split for every prime exponent. -/
theorem isZero_rotationQuotientSecondHomology_of_split_central_extensions_all_primes
    (n : ℕ) (hn : 2 ≤ n)
    (hsplit : ∀ p, p.Prime → BinarySimplexCentralExtensionsSplit n p) :
    IsZero (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2) :=
  isZero_rotationQuotientSecondHomology_of_annihilator_of_split_central_extensions
    n (n + 2).factorial hn (Nat.factorial_ne_zero _) (factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero n hn)
    (fun p hp _ => hsplit p hp)

end MetricReconstruction
