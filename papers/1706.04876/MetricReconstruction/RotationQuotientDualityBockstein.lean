module

public import MetricReconstruction.RotationQuotientCodimensionTwo
public import MetricReconstruction.RotationQuotientIntegralCodimensionOne
public import Mathlib.Data.Nat.Prime.Factorial

public section

/-!
# Prime torsion in codimension two of the simplex rotation quotient

The integral homology in codimension one vanishes, so the Bockstein embeds the
homology in that degree with `ZMod p` coefficients into the integral homology
one degree lower. Its image is the subgroup annihilated by `p`. The factorial
annihilator reduces integral vanishing in codimension two to this coefficient
test at the primes at most `n + 2`.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Limits TauCeti TopComb

namespace MetricReconstruction

open RegularFrame

/-- When integral homology in the next degree vanishes, the Bockstein identifies
homology with residue coefficients in that degree with the multiplication
kernel in the integral homology of the given degree. -/
def singularHomologyZModLinearEquivKerNsmul (X : TopCat.{0}) (j p : ℕ) (hp : p ≠ 0)
    (hz : IsZero (((singularChains ℤ).obj X).homology (j + 1))) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (j + 1)).obj (ModuleCat.of ℤ (ZMod p))).obj X ≃ₗ[ℤ]
      LinearMap.ker (p • (LinearMap.id : ((singularChains ℤ).obj X).homology j →ₗ[ℤ]
        ((singularChains ℤ).obj X).homology j)) := by
  let S := modCoefficients p
  let hS := modCoefficients_shortExact p hp
  let δ := X.singularHomologyBockstein hS (j + 1) j
  let f := ((singularHomologyFunctor (ModuleCat.{0} ℤ) j).map S.f).app X
  have hf : f = p • 𝟙 (((singularChains ℤ).obj X).homology j) := by
    let H := singularChainComplexFunctor (ModuleCat.{0} ℤ) ⋙
      (evaluation _ _).obj X ⋙ HomologicalComplex.homologyFunctor _ _ j
    change H.map (p • 𝟙 (ModuleCat.of ℤ ℤ)) = p • 𝟙 (H.obj (ModuleCat.of ℤ ℤ))
    rw [Functor.map_nsmul, H.map_id]
  have hδ : Function.Injective δ := by
    apply (ModuleCat.mono_iff_injective _).mp
    apply (X.singularHomology_exact_coefficient₃ hS (j + 1) j).mono_g
    exact hz.eq_of_src _ _
  have hker : LinearMap.range δ.hom = LinearMap.ker
      (p • (LinearMap.id : ((singularChains ℤ).obj X).homology j →ₗ[ℤ]
        ((singularChains ℤ).obj X).homology j)) := by
    calc
      LinearMap.range δ.hom = LinearMap.ker f.hom :=
        (X.singularHomology_exact_coefficient₁ hS (j + 1) j).moduleCat_range_eq_ker
      _ = _ := by rw [hf]; rfl
  let K := LinearMap.ker (p • (LinearMap.id : ((singularChains ℤ).obj X).homology j →ₗ[ℤ]
    ((singularChains ℤ).obj X).homology j))
  have hδK (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (j + 1)).obj S.X₃).obj X) :
      δ.hom x ∈ K := by
    rw [show K = LinearMap.range δ.hom from hker.symm]
    exact LinearMap.mem_range_self _ x
  let b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (j + 1)).obj
      (ModuleCat.of ℤ (ZMod p))).obj X →+ K :=
    { toFun := fun x => ⟨δ.hom x, hδK x⟩
      map_zero' := Subtype.ext (map_zero δ.hom)
      map_add' := fun x y => Subtype.ext (map_add δ.hom x y) }
  have hb : Function.Bijective b := by
    refine ⟨fun x y hxy => hδ (congrArg Subtype.val hxy), fun z => ?_⟩
    have hz' : (z : ((singularChains ℤ).obj X).homology j) ∈ LinearMap.range δ.hom :=
      hker.symm ▸ z.property
    obtain ⟨x, hx⟩ := hz'
    exact ⟨x, Subtype.ext hx⟩
  exact (AddEquiv.ofBijective b hb).toIntLinearEquiv

private theorem rotationQuotient_codimensionOne_eq_succ_codimensionTwo (n : ℕ) (hn : 2 ≤ n) :
    (n + 1).choose 2 - 1 = ((n + 1).choose 2 - 2) + 1 := by
  have h : 3 ≤ (n + 1).choose 2 := Nat.choose_le_choose 2 (by omega : 3 ≤ n + 1)
  omega

/-- The codimension-one homology of the rotation quotient with `ZMod p` coefficients
is the subgroup of the integral codimension-two homology annihilated by `p`. -/
def rotationQuotientCodimensionOneZModLinearEquivKerNsmul (n : ℕ) (hn : 2 ≤ n)
    (p : ℕ) (hp : p ≠ 0) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) ((n + 1).choose 2 - 1)).obj
      (ModuleCat.of ℤ (ZMod p))).obj (TopCat.of (SimplexRotationQuotient n)) ≃ₗ[ℤ]
      LinearMap.ker (p • (LinearMap.id :
        ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology
          ((n + 1).choose 2 - 2) →ₗ[ℤ]
        ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology
          ((n + 1).choose 2 - 2))) := by
  have hz := isZero_rotationQuotientCodimensionOneHomology n hn
  rw [rotationQuotient_codimensionOne_eq_succ_codimensionTwo n hn] at hz ⊢
  exact singularHomologyZModLinearEquivKerNsmul _ _ p hp hz

/-- With residue coefficients modulo the order of the binary rotation group,
the Bockstein identifies the codimension-one group with the whole integral
codimension-two group. -/
def rotationQuotientCodimensionOneFactorialZModLinearEquiv (n : ℕ) (hn : 3 ≤ n) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) ((n + 1).choose 2 - 1)).obj
      (ModuleCat.of ℤ (ZMod (n + 2).factorial))).obj (TopCat.of (SimplexRotationQuotient n)) ≃ₗ[ℤ]
    ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology
      ((n + 1).choose 2 - 2) := by
  let H := ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology
    ((n + 1).choose 2 - 2)
  have h := factorial_nsmul_id_rotationQuotientCodimensionTwoHomology_eq_zero n hn
  have hker : LinearMap.ker ((n + 2).factorial • (LinearMap.id : H →ₗ[ℤ] H)) = ⊤ := by
    change LinearMap.ker ((n + 2).factorial • 𝟙 H).hom = ⊤
    rw [h, ModuleCat.hom_zero, LinearMap.ker_zero]
  let e := rotationQuotientCodimensionOneZModLinearEquivKerNsmul n (by omega) _
    (Nat.factorial_ne_zero (n + 2))
  let f : LinearMap.ker ((n + 2).factorial • (LinearMap.id : H →ₗ[ℤ] H)) ≃+ H :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, hker.symm ▸ Submodule.mem_top⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact (e.toAddEquiv.trans f).toIntLinearEquiv

/-- Only the primes dividing the order of the binary simplex rotation group can
contribute to the integral homology in codimension two. -/
theorem isZero_rotationQuotientCodimensionTwoHomology_iff_forall_prime (n : ℕ) (hn : 3 ≤ n) :
    IsZero (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology
      ((n + 1).choose 2 - 2)) ↔
    ∀ p : ℕ, p.Prime → p ≤ n + 2 →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) ((n + 1).choose 2 - 1)).obj
        (ModuleCat.of ℤ (ZMod p))).obj (TopCat.of (SimplexRotationQuotient n))) := by
  let H := ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology
    ((n + 1).choose 2 - 2)
  constructor
  · intro hz p hp _
    let : Subsingleton H := ModuleCat.isZero_iff_subsingleton.mp hz
    apply ModuleCat.isZero_iff_subsingleton.mpr
    exact (rotationQuotientCodimensionOneZModLinearEquivKerNsmul n (by omega) p hp.ne_zero).injective
      |>.subsingleton
  · intro h
    have hmul (m : ℕ) : m ∣ (n + 2).factorial → Function.Injective (fun x : H => m • x) := by
      induction m using Nat.recOnMul with
      | zero => simp [Nat.factorial_ne_zero]
      | one =>
        intro _ x y hxy
        simpa only [one_nsmul] using hxy
      | prime p hp =>
        intro hdvd x y hxy
        have hp' := (hp.dvd_factorial).mp hdvd
        let E := rotationQuotientCodimensionOneZModLinearEquivKerNsmul n (by omega) p hp.ne_zero
        let := ModuleCat.isZero_iff_subsingleton.mp (h p hp hp')
        have hsub : x - y ∈ LinearMap.ker (p • (LinearMap.id : H →ₗ[ℤ] H)) := by
          change p • (x - y) = 0
          rw [nsmul_sub]
          exact sub_eq_zero.mpr hxy
        have he := E.symm.injective (Subsingleton.elim (E.symm ⟨x - y, hsub⟩) (E.symm 0))
        exact sub_eq_zero.mp (congrArg Subtype.val he)
      | mul a b ha hb =>
        intro hdvd x y hxy
        exact ha ((Nat.dvd_mul_right a b).trans hdvd) <|
          hb ((Nat.dvd_mul_left b a).trans hdvd) (by simpa only [mul_nsmul] using hxy)
    apply ModuleCat.isZero_iff_subsingleton.mpr
    have hz := factorial_nsmul_id_rotationQuotientCodimensionTwoHomology_eq_zero n hn
    refine ⟨fun x y => hmul _ (dvd_refl _) ?_⟩
    have hx : (n + 2).factorial • x = 0 := ConcreteCategory.congr_hom hz x
    have hy : (n + 2).factorial • y = 0 := ConcreteCategory.congr_hom hz y
    exact hx.trans hy.symm

end MetricReconstruction
