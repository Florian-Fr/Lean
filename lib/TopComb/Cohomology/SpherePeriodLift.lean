module

public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.AlgebraicTopology.Cohomology.Bockstein
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# Detecting integral homology from cohomology

If the next integral cohomology group is torsion-free, Bockstein exactness
and the universal coefficient theorem lift every cyclic character of homology
to an integral one. This rules out torsion summands when the homology group
is finitely generated.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex AlgebraicTopology

namespace TopComb.SpherePeriod

attribute [local instance 2000] ModuleCat.instLinear

/-- The underlying integral homology module. -/
abbrev H (X : TopCat.{0}) (i : ℕ) :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj (ModuleCat.of ℤ ℤ)).obj X

/-- The integral singular cohomology module. -/
abbrev Coh (X : TopCat.{0}) (i : ℕ) :=
  X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) i

local notation "A" => ModuleCat.of ℤ ℤ

private def reduction (m : ℕ) : A ⟶ ModuleCat.of ℤ (ZMod m) :=
  ModuleCat.ofHom (Int.castRingHom (ZMod m)).toAddMonoidHom.toIntLinearMap

private abbrev modSeq (m : ℕ) : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (m • 𝟙 A) (reduction m) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ((m • x : ℤ) : ZMod m) = 0
    simp)

private theorem modSeq_exact {m : ℕ} (hm : 0 < m) : (modSeq m).ShortExact where
  mono_f := (ModuleCat.mono_iff_injective _).mpr fun (x y : ℤ) h => by
    change (m • x : ℤ) = m • y at h
    simpa only [nsmul_eq_mul, mul_right_inj' (Nat.cast_ne_zero.mpr hm.ne')] using h
  exact := (ShortComplex.moduleCat_exact_iff _).mpr fun x hx => by
    obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x m).mp hx
    exact ⟨y, (nsmul_eq_mul m y).trans hy.symm⟩
  epi_g := (ModuleCat.epi_iff_surjective _).mpr ZMod.intCast_surjective

private theorem bockstein_zero {m : ℕ} (hm : 0 < m) (X : TopCat.{0}) (i : ℕ)
    (ht : ∀ x : Coh X (i + 1), m • x = 0 → x = 0) :
    X.singularCohomologyBockstein A ℤ (modSeq_exact hm) i (i + 1) = 0 := by
  let F := ((TopCat.toSSet.obj X).chainComplex A).linearYonedaObjFunctor ℤ ⋙
    homologyFunctor _ _ (i + 1)
  let δ : X.singularCohomology A ℤ (ModuleCat.of ℤ (ZMod m)) i ⟶ Coh X (i + 1) :=
    X.singularCohomologyBockstein A ℤ (modSeq_exact hm) i (i + 1)
  have he : δ ≫ F.map (m • 𝟙 A) = 0 :=
    X.singularCohomologyBockstein_comp A ℤ (modSeq_exact hm) i (i + 1)
  have hf : F.map (m • 𝟙 A) = m • 𝟙 (F.obj A) := by rw [F.map_nsmul, F.map_id]
  rw [hf] at he
  ext x
  apply ht
  exact ConcreteCategory.congr_hom he x

/-- Every character with values in a finite cyclic group lifts to an integral
character when multiplication by the group order on the next cohomology
group is injective. -/
theorem lift_character (X : TopCat.{0}) (i : ℕ) {m : ℕ} (hm : 0 < m)
    (ht : ∀ x : Coh X (i + 1), m • x = 0 → x = 0)
    (f : H X i ⟶ ModuleCat.of ℤ (ZMod m)) :
    ∃ g : H X i ⟶ A, ∀ x, (g x : ZMod m) = f x := by
  obtain ⟨a, ha⟩ := X.singularKronecker_surjective A (ModuleCat.of ℤ (ZMod m)) i f
  have hs := (X.singularCohomology_exact_coefficient₃ A ℤ (modSeq_exact hm) i (i + 1)).epi_f
    (bockstein_zero hm X i ht)
  obtain ⟨b, hb⟩ := (ModuleCat.epi_iff_surjective _).mp hs a
  let g : H X i ⟶ A := X.singularKronecker ℤ i b
  have he : g ≫ reduction m = f :=
    (X.singularKronecker_coefficient_naturality ℤ (reduction m) i b).symm.trans
      ((congrArg (X.singularKronecker ℤ i) hb).trans ha)
  exact ⟨g, fun x => ConcreteCategory.congr_hom he x⟩

private def asLinear {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module ℤ M]
    [Module ℤ N] (f : M →+ N) : M →ₗ[ℤ] N where
  toFun := f
  map_add' := f.map_add
  map_smul' a x := by
    simpa only [Int.cast_id, RingHom.id_apply] using
      (congrArg f (Int.cast_smul_eq_zsmul ℤ a x)).trans
        ((f.map_zsmul a x).trans (Int.cast_smul_eq_zsmul ℤ a (f x)).symm)

private theorem group_fg (M : Type) [AddCommGroup M] [s : Module ℤ M] [h : Module.Finite ℤ M] :
    AddGroup.FG M := by
  have he : s = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  subst s
  exact Module.Finite.iff_addGroup_fg.mp h

/-- Finitely generated homology is free if the next cohomology group has
no integer torsion. -/
theorem free_homology (X : TopCat.{0}) (i : ℕ) [Module.Finite ℤ (H X i)]
    (ht : ∀ m : ℕ, 0 < m → ∀ x : Coh X (i + 1), m • x = 0 → x = 0) :
    Module.Free ℤ (H X i) := by
  classical
  have := group_fg (H X i)
  obtain ⟨r, ι, _, p, hp, e, ⟨u⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (H X i)
  let D (j : ι) := ZMod (p j ^ e j)
  have hz (j : ι) (a : D j) : a = 0 := by
    let m := p j ^ e j
    have hm : 0 < m := pow_pos (hp j).pos _
    let φ := (DirectSum.component ℤ ι D j).toAddMonoidHom.comp
      ((AddMonoidHom.snd _ _).comp u.toAddMonoidHom)
    obtain ⟨g, hg⟩ := lift_character X i hm (ht m hm) (ModuleCat.ofHom (asLinear φ))
    let z := u.symm (0, DirectSum.of D j a)
    have hx : m • z = 0 := by
      have ha : m • a = 0 := by
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      unfold z
      rw [← map_nsmul, Prod.smul_mk, smul_zero, ← map_nsmul, ha, map_zero, Prod.mk_zero_zero,
        map_zero]
    have he : m • g z = 0 := (map_nsmul g.hom m z).symm.trans (by rw [hx, map_zero])
    have hg₀ : (g z : ℤ) = 0 := by
      rw [nsmul_eq_mul] at he
      exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hm.ne')
    have heq : (g z : ZMod m) = (u z).2 j := hg z
    simp only [z, AddEquiv.apply_symm_apply, DirectSum.of_eq_same] at heq
    exact heq.symm.trans (by change ((g z : ℤ) : ZMod m) = 0; rw [hg₀, Int.cast_zero])
  let v := asLinear ((AddMonoidHom.fst _ _).comp u.toAddMonoidHom)
  apply Module.Free.of_injective_of_projective_of_isPrincipalIdealRing v
  intro x y h
  exact u.injective (Prod.ext h (DirectSum.ext fun j => (hz j _).trans (hz j _).symm))

end TopComb.SpherePeriod
