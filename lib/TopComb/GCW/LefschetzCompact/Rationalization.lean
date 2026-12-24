module

public import TopComb.Cech.Bockstein
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.RingTheory.Localization.Finiteness

@[expose] public section

/-!
# Homomorphisms that become isomorphisms over the rational numbers

An additive map `f : U → V` is called a *rational isomorphism* (`IsRationalIso`) if every element of
its kernel and every element of its cokernel is annihilated by a nonzero integer.

* `IsRationalIso.homologyMap`: a map of cochain complexes that is a rational isomorphism in every
  degree induces rational isomorphisms in cohomology;
* `IsRationalIso.finrank_eq`: if `V` is a rational vector space and `f : U → V` a rational
  isomorphism, then `dim_ℚ V` is the rank of `U`.
-/

noncomputable section

open CategoryTheory Limits

universe u v w

namespace TopComb

/-- A map `f : U → V` of abelian groups is a **rational isomorphism** if every element of the kernel
and every element of the cokernel is annihilated by a nonzero integer. -/
structure IsRationalIso {U : Type*} {V : Type*} [AddCommGroup U] [AddCommGroup V] (f : U → V) :
    Prop where
  /-- An element of the kernel has a nonzero multiple that vanishes. -/
  exists_smul_eq_zero : ∀ x, f x = 0 → ∃ N : ℤ, N ≠ 0 ∧ N • x = 0
  /-- Every element of the target has a nonzero multiple in the image. -/
  exists_eq_smul : ∀ y, ∃ N : ℤ, N ≠ 0 ∧ ∃ x, f x = N • y

namespace IsRationalIso

section Rank

variable {U : Type v} {V : Type w} [AddCommGroup U] [AddCommGroup V] [Module ℚ V] (f : U →+ V)

/-- A rational isomorphism into a rational vector space is a localization at the nonzero
integers. -/
theorem isLocalizedModule (hf : IsRationalIso f) :
    IsLocalizedModule (nonZeroDivisors ℤ) f.toIntLinearMap where
  map_units s := by
    have hs : ((s : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero s
    refine (Module.End.isUnit_iff _).2 ⟨fun x y h => ?_, fun y => ⟨((s : ℤ) : ℚ)⁻¹ • y, ?_⟩⟩
    · have h : (s : ℤ) • x = (s : ℤ) • y := h
      rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ] at h
      exact smul_right_injective V hs h
    · change (s : ℤ) • (((s : ℤ) : ℚ)⁻¹ • y) = y
      rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_inv_cancel₀ hs, one_smul]
  surj y := by
    obtain ⟨N, hN, x, hx⟩ := hf.exists_eq_smul y
    exact ⟨(x, ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩), hx.symm⟩
  exists_of_eq {x y} h := by
    obtain ⟨N, hN, h'⟩ := hf.exists_smul_eq_zero (x - y) (by
      rw [map_sub, sub_eq_zero]
      exact h)
    exact ⟨⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩, sub_eq_zero.1 (by rw [← smul_sub]; exact h')⟩

/-- **The rank of a group is the dimension of its rationalization.** -/
theorem finrank_eq [inst : Module ℤ U] (hf : IsRationalIso f) :
    Module.finrank ℚ V = Module.finrank ℤ U := by
  obtain rfl : inst = AddCommGroup.toIntModule U := Subsingleton.elim _ _
  have := hf.isLocalizedModule
  rw [IsLocalization.finrank_eq (R := ℤ) ℚ (nonZeroDivisors ℤ) le_rfl,
    IsLocalizedModule.finrank_eq (nonZeroDivisors ℤ) f.toIntLinearMap le_rfl]

/-- The rationalization of a finitely generated group is finite-dimensional. -/
theorem finite [inst : Module ℤ U] [Module.Finite ℤ U] (hf : IsRationalIso f) :
    Module.Finite ℚ V := by
  obtain rfl : inst = AddCommGroup.toIntModule U := Subsingleton.elim _ _
  have := hf.isLocalizedModule
  exact Module.Finite.of_isLocalizedModule (R := ℤ) (Rₚ := ℚ) (nonZeroDivisors ℤ) f.toIntLinearMap

end Rank

section Homology

variable {ι : Type*} {c : ComplexShape ι} {C D : HomologicalComplex (ModuleCat.{u} ℤ) c}

/-- A cycle whose homology class vanishes is a boundary. -/
theorem exists_toCycles_eq (C : HomologicalComplex (ModuleCat.{u} ℤ) c) (i j : ι)
    (hij : c.prev j = i) (z : C.cycles j) (hz : (C.homologyπ j).hom z = 0) :
    ∃ w : C.X i, (C.toCycles i j).hom w = z :=
  (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk _ _ (C.toCycles_comp_homologyπ i j)) (C.homologyIsCokernel i j hij)) z hz

/-- **A map of complexes that is a rational isomorphism in every degree** induces a rational
isomorphism in homology. -/
theorem homologyMap (f : C ⟶ D) (hf : ∀ i, IsRationalIso (f.f i).hom) (j : ι) :
    IsRationalIso (HomologicalComplex.homologyMap f j).hom where
  exists_smul_eq_zero x hx := by
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ j)).1 inferInstance x
    have h0 : (D.homologyπ j).hom ((HomologicalComplex.cyclesMap f j).hom z) = 0 := by
      rw [← hx]
      exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (HomologicalComplex.homologyπ_naturality f j)) z).symm
    obtain ⟨w, hw⟩ := exists_toCycles_eq D _ j rfl _ h0
    obtain ⟨N, hN, u, hu⟩ := (hf _).exists_eq_smul w
    have h1 : (D.d (c.prev j) j).hom w = (f.f j).hom ((C.iCycles j).hom z) := by
      have h2 := congrArg (D.iCycles j).hom hw
      have h3 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (D.toCycles_i (c.prev j) j)) w
      have h4 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (HomologicalComplex.cyclesMap_i f j)) z
      exact h3.symm.trans (h2.trans h4)
    have h5 : (f.f j).hom ((C.d (c.prev j) j).hom u) = N • (D.d (c.prev j) j).hom w := by
      have h6 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.comm (c.prev j) j)) u
      refine h6.symm.trans ?_
      change (D.d (c.prev j) j).hom ((f.f _).hom u) = _
      rw [hu, map_zsmul]
    obtain ⟨M, hM, hu'⟩ := (hf j).exists_smul_eq_zero
      (N • (C.iCycles j).hom z - (C.d (c.prev j) j).hom u) (by
        rw [map_sub, map_zsmul, h5, h1, sub_self])
    refine ⟨M * N, mul_ne_zero hM hN, ?_⟩
    have h7 : (M * N) • z = (C.toCycles (c.prev j) j).hom (M • u) := by
      refine (ModuleCat.mono_iff_injective (C.iCycles j)).1 inferInstance ?_
      have h8 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (C.toCycles_i (c.prev j) j)) (M • u)
      refine Eq.trans ?_ h8.symm
      rw [zsmul_sub, sub_eq_zero, smul_smul] at hu'
      rw [map_zsmul, map_zsmul, hu']
    rw [← map_zsmul, h7]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (C.toCycles_comp_homologyπ (c.prev j) j)) (M • u)
  exists_eq_smul y := by
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (D.homologyπ j)).1 inferInstance y
    obtain ⟨N, hN, u, hu⟩ := (hf j).exists_eq_smul ((D.iCycles j).hom z)
    obtain ⟨M, hM, hMu⟩ := (hf (c.next j)).exists_smul_eq_zero ((C.d j (c.next j)).hom u) (by
      have h6 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.comm j (c.next j))) u
      refine h6.symm.trans ?_
      change (D.d j (c.next j)).hom ((f.f _).hom u) = _
      rw [hu, map_zsmul]
      have h7 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (D.iCycles_d j (c.next j))) z
      exact (congrArg (N • ·) h7).trans (zsmul_zero N))
    have hcyc : (C.d j (c.next j)).hom (M • u) = 0 := by rw [map_zsmul, hMu]
    let z' : C.cycles j := C.cyclesMk (M • u) (c.next j) rfl hcyc
    have hz' : (C.iCycles j).hom z' = M • u := C.i_cyclesMk (M • u) (c.next j) rfl hcyc
    refine ⟨M * N, mul_ne_zero hM hN, (C.homologyπ j).hom z', ?_⟩
    have h8 : (HomologicalComplex.cyclesMap f j).hom z' = (M * N) • z := by
      refine (ModuleCat.mono_iff_injective (D.iCycles j)).1 inferInstance ?_
      have h4 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (HomologicalComplex.cyclesMap_i f j)) z'
      refine h4.trans ?_
      change (f.f j).hom ((C.iCycles j).hom z') = _
      rw [hz', map_zsmul, hu, map_zsmul, smul_smul]
    have h9 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.homologyπ_naturality f j)) z'
    refine h9.trans ?_
    change (D.homologyπ j).hom ((HomologicalComplex.cyclesMap f j).hom z') = _
    rw [h8, map_zsmul]

end Homology

end IsRationalIso

end TopComb
