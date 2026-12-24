module

public import TopComb.Cech.EuclideanSpheres
public import TopComb.Cech.GradedFinite
public import TopComb.Cech.InvolutionParity.CoefficientSequence
public import TopComb.Cech.InvolutionParity.RestrictScalars
public import TopComb.Cech.ProductFiberCovering
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Rational and integral Čech cohomology of compact spaces

Let `X` be compact and `A ⊆ X`. A class of `Ȟⁿ(X, A; M)` is given by a cocycle of the nerve of a
finite covering, which has finitely many values.

* `TopComb.Cech.exists_nsmul_eq_zero_of_torsion_coeff`: if every element of `M` has finite order,
  every element of `Ȟⁿ(X, A; M)` has finite order;
* `TopComb.Cech.rank_rat_eq_rank_int`: `rk_ℚ Ȟⁿ(X, A; ℚ) = rk Ȟⁿ(X, A; ℤ)`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits AbstractSimplicialComplex

namespace TopComb.Cech

universe u

/- The cochains over `ℤ` are built with the `ℤ`-linear structure of `ModuleCat ℤ`, and the
`ℤ`-module structure of a `ℚ`-module is the one of `ModuleCat.restrictScalars`. -/
attribute [local instance 2000] ModuleCat.instLinear
attribute [local instance 2000] ModuleCat.isModule

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] {A : Set X}

/-- Classes of a compact space come from finite coverings. -/
theorem exists_finite_rep_toCohomology {M : ModuleCat.{u} ℤ} {n : ℕ}
    (x : cohomology PUnit.{1} X A M n) : ∃ 𝒱 : Covering X, 𝒱.sets.Finite ∧
      ∃ y, (toCohomology .rel A M n 𝒱).hom y = x := by
  obtain ⟨𝒲, y, hy⟩ := exists_rep_toCohomology x
  obtain ⟨b, hb, hfinite, hcov⟩ := isCompact_univ.elim_finite_subcover_image
    (b := 𝒲.sets) (c := id) (fun U hU => 𝒲.isOpen U hU) (by
      rw [univ_subset_iff, ← 𝒲.sUnion_eq, sUnion_eq_biUnion]
      rfl)
  let 𝒱 : Covering X := GCovering.ofSets b (fun U hU => 𝒲.isOpen U (hb hU))
    (by rw [sUnion_eq_biUnion]; exact univ_subset_iff.1 hcov)
  have hre : 𝒱.Refines 𝒲 := fun U hU => ⟨U, hb hU, subset_rfl⟩
  obtain ⟨z, hz⟩ := exists_toCohomology_eq_of_refines hre y
  exact ⟨𝒱, hfinite, z, hz.trans hy⟩

/-- **Torsion coefficients**: if every element of the coefficient group `M` has finite order and `X`
is compact, every element of `Ȟⁿ(X, A; M)` has finite order. -/
theorem exists_nsmul_eq_zero_of_torsion_coeff {M : ModuleCat.{u} ℤ}
    (hM : ∀ m : M, ∃ k : ℕ, k ≠ 0 ∧ k • m = 0) {n : ℕ} (x : cohomology PUnit.{1} X A M n) :
    ∃ k : ℕ, k ≠ 0 ∧ k • x = 0 := by
  obtain ⟨𝒱, h𝒱, y, rfl⟩ := exists_finite_rep_toCohomology x
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ n y
  have := GCovering.finite_vertex_of_finite h𝒱
  let φ := (Smith.relCochainComplex 𝒱.nerve (𝒱.subnerve .rel A) ℤ M).iCycles n a
  have : Finite (Smith.RelCell 𝒱.nerve (𝒱.subnerve .rel A) n) :=
    Finite.of_injective (fun c => c.cell.1.1) fun c d h => by
      obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := c
      obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := d
      cases h
      rfl
  have := Fintype.ofFinite (Smith.RelCell 𝒱.nerve (𝒱.subnerve .rel A) n)
  choose k hk hk' using fun c => hM (Smith.cochainHom φ (Finsupp.single c 1))
  refine ⟨∏ c, k c, Finset.prod_ne_zero_iff.2 fun c _ => hk c, ?_⟩
  have h₁ : (∏ c, k c) • a = 0 := by
    refine (ModuleCat.mono_iff_injective ((Smith.relCochainComplex 𝒱.nerve (𝒱.subnerve .rel A) ℤ
      M).iCycles n)).1 inferInstance ?_
    rw [map_nsmul, map_zero]
    refine Smith.cochain_ext fun c => ?_
    change (∏ c, k c) • Smith.cochainHom φ (Finsupp.single c 1) = 0
    obtain ⟨l, hl⟩ := Finset.dvd_prod_of_mem k (Finset.mem_univ c)
    rw [hl, mul_comm, mul_smul, hk', smul_zero]
  rw [← map_nsmul, ← map_nsmul, h₁, map_zero, map_zero]

section Rational

/-- **Ranks and homomorphisms with torsion kernel and cokernel**: let `c : M → V` be a homomorphism
from an abelian group to a rational vector space such that the elements of the kernel have finite
order and every element of `V` has a nonzero multiple in the image. Then `rk_ℚ V = rk M`. -/
theorem rank_rat_eq_rank_int_of_hom {M V : Type u} [AddCommGroup M] [inst : Module ℤ M]
    [AddCommGroup V] [Module ℚ V] (c : M →+ V)
    (hker : ∀ x, c x = 0 → ∃ k : ℕ, k ≠ 0 ∧ k • x = 0)
    (hsurj : ∀ y, ∃ k : ℕ, k ≠ 0 ∧ ∃ x, k • y = c x) :
    Module.rank ℚ V = Module.rank ℤ M := by
  obtain rfl : inst = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  have h₁ : IsLocalizedModule (nonZeroDivisors ℤ) c.toIntLinearMap := by
    refine ⟨fun x => ?_, fun y => ?_, fun {x₁ x₂} h => ?_⟩
    · have hx : ((x : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero x.2)
      refine (Module.End.isUnit_iff _).2 (Function.bijective_iff_has_inverse.2
        ⟨fun v => ((x : ℤ) : ℚ)⁻¹ • v, fun v => ?_, fun v => ?_⟩)
      · change ((x : ℤ) : ℚ)⁻¹ • ((x : ℤ) • v) = v
        rw [← Int.cast_smul_eq_zsmul ℚ, inv_smul_smul₀ hx]
      · change (x : ℤ) • (((x : ℤ) : ℚ)⁻¹ • v) = v
        rw [← Int.cast_smul_eq_zsmul ℚ, smul_inv_smul₀ hx]
    · obtain ⟨k, hk, x, hx⟩ := hsurj y
      exact ⟨(x, ⟨(k : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.2 hk)⟩),
        (natCast_zsmul y k).trans hx⟩
    · obtain ⟨k, hk, hx⟩ := hker (x₁ - x₂) (by
        rw [map_sub]; exact sub_eq_zero.2 h)
      refine ⟨⟨(k : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.2 hk)⟩, ?_⟩
      have h₂ : (k : ℤ) • (x₁ - x₂) = 0 := (natCast_zsmul _ k).trans hx
      exact sub_eq_zero.1 ((smul_sub (k : ℤ) x₁ x₂).symm.trans h₂)
  exact (IsFractionRing.rank_right_eq ℤ ℚ V).trans
    (IsLocalizedModule.rank_eq (nonZeroDivisors ℤ) le_rfl c.toIntLinearMap)

/-- The coefficients `ℚ` as an abelian group. -/
abbrev ratIntCoeff : ModuleCat.{u} ℤ := (restrictInt ℚ).obj (Smith.fieldCoeff.{0, u} ℚ)

/-- The inclusion `ℤ → ℚ` of the coefficients. -/
def intToRat : intCoeff.{u} ⟶ ratIntCoeff.{u} :=
  ModuleCat.ofHom (Y := ratIntCoeff.{u})
    { toFun := fun x => (⟨(x.down : ℚ)⟩ : ULift.{u} ℚ)
      map_add' := fun _ _ => ULift.ext (Int.cast_add _ _)
      map_smul' := fun z x => ULift.ext (Int.cast_mul z x.down) }

/-- The sequence of coefficients `0 → ℤ → ℚ → ℚ/ℤ → 0`. -/
def ratShortComplex : ShortComplex (ModuleCat.{u} ℤ) :=
  ShortComplex.mk intToRat.{u} (ModuleCat.ofHom (LinearMap.range intToRat.{u}.hom).mkQ)
    (ModuleCat.hom_ext (LinearMap.range_mkQ_comp _))

/-- The sequence of coefficients `0 → ℤ → ℚ → ℚ/ℤ → 0` is exact. -/
theorem ratShortComplex_shortExact : (ratShortComplex.{u}).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    exact fun x hx => (Submodule.Quotient.mk_eq_zero _).1 hx
  · rw [ModuleCat.mono_iff_injective]
    exact fun x y h => ULift.ext (Int.cast_injective (α := ℚ) (congrArg ULift.down h))
  · rw [ModuleCat.epi_iff_surjective]
    exact Submodule.mkQ_surjective _

/-- Every element of `ℚ/ℤ` has finite order. -/
theorem exists_nsmul_eq_zero_ratShortComplex (m : (ratShortComplex.{u}).X₃) :
    ∃ k : ℕ, k ≠ 0 ∧ k • m = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ m
  let y : ULift.{u} ℚ := x
  refine ⟨y.down.den, y.down.den_nz, ?_⟩
  refine (map_nsmul (LinearMap.range intToRat.{u}.hom).mkQ y.down.den x).symm.trans ?_
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨(⟨y.down.num⟩ : ULift.{u} ℤ), ULift.ext ?_⟩
  exact (Rat.den_mul_eq_num y.down).symm.trans (nsmul_eq_mul _ _).symm

/-- **Universal coefficients for the rational cohomology of compact spaces**: for a compact space
`X` and `A ⊆ X`, `rk_ℚ Ȟⁿ(X, A; ℚ) = rk Ȟⁿ(X, A; ℤ)`. -/
theorem rank_rat_eq_rank_int (X : Type u) [TopologicalSpace X] [CompactSpace X] (A : Set X)
    (n : ℕ) : Module.rank ℚ (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} ℚ) n) =
      Module.rank ℤ (cohomology PUnit.{1} X A intCoeff.{u} n) := by
  let e : cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} ℚ) n ≃+
      cohomology PUnit.{1} X A ratIntCoeff.{u} n := (integralCohomologyIso (G := PUnit.{1})
    (Smith.fieldCoeff.{0, u} ℚ) .rel A n).toLinearEquiv.toAddEquiv
  let j : cohomology PUnit.{1} X A intCoeff.{u} n →+ cohomology PUnit.{1} X A ratIntCoeff.{u} n :=
    (coefficientMap (G := PUnit.{1}) .rel A intToRat.{u} n).hom.toAddMonoidHom
  refine rank_rat_eq_rank_int_of_hom (e.symm.toAddMonoidHom.comp j) (fun x hx => ?_)
    fun y => ?_
  · have hx' : j x = 0 := e.symm.map_eq_zero_iff.1 hx
    rcases n with _ | n
    · exact ⟨1, one_ne_zero, (one_smul ℕ x).trans
        (injective_coefficientMap_f_zero ratShortComplex_shortExact.{u} .rel A
          (hx'.trans (map_zero _).symm))⟩
    · obtain ⟨z, hz⟩ := (exact_connecting_coefficientMap_f (G := PUnit.{1})
        ratShortComplex_shortExact.{u} .rel A n x).1 hx'
      obtain ⟨k, hk, hz'⟩ := exists_nsmul_eq_zero_of_torsion_coeff
        exists_nsmul_eq_zero_ratShortComplex z
      let δ := (coefficientConnecting (G := PUnit.{1}) ratShortComplex_shortExact.{u} .rel A n).hom
      refine ⟨k, hk, (congrArg (k • ·) hz.symm).trans ((map_nsmul δ k z).symm.trans ?_)⟩
      exact (congrArg δ hz').trans (map_zero δ)
  · let γ := (coefficientMap (G := PUnit.{1}) .rel A (ratShortComplex.{u}).g n).hom
    obtain ⟨k, hk, hz⟩ := exists_nsmul_eq_zero_of_torsion_coeff
      exists_nsmul_eq_zero_ratShortComplex (γ (e y))
    obtain ⟨x, hx⟩ := (exact_coefficientMap_f_g (G := PUnit.{1}) ratShortComplex_shortExact.{u}
      .rel A n (k • e y)).1 ((map_nsmul γ k (e y)).trans hz)
    refine ⟨k, hk, x, ?_⟩
    refine e.injective ((map_nsmul e k y).trans (hx.symm.trans ?_))
    exact (e.apply_symm_apply _).symm

end Rational

end TopComb.Cech
