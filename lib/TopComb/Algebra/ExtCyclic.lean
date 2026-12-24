module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.RingTheory.ZMod
public import TauCeti.Algebra.Homology.Ext.Presentation

/-!
# The first extension group of a finite cyclic group by the integers

For `m ≠ 0`, the group `Ext¹(ℤ/m, ℤ)` is cyclic of order `m`. It is computed from the presentation
of `ℤ/m` as the cokernel of the multiplication by `m` on `ℤ`.
-/

@[expose] public section

open CategoryTheory Abelian

namespace TopComb

/-- The short exact sequence `0 → ℤ → ℤ → ℤ/m → 0` whose first map is the multiplication by `m`. -/
noncomputable def cyclicPresentation (m : ℕ) : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.moduleCatMk (LinearMap.toSpanSingleton ℤ ℤ (m : ℤ))
    (LinearMap.toSpanSingleton ℤ (ZMod m) 1) (by ext; simp)

/-- For `m ≠ 0` the sequence `0 → ℤ → ℤ → ℤ/m → 0` is short exact. -/
theorem cyclicPresentation_shortExact (m : ℕ) [NeZero m] : (cyclicPresentation m).ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro (x : ℤ) (hx : x • (1 : ZMod m) = 0)
    rw [zsmul_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨y, Int.mul_comm y m⟩
  mono_f := by
    rw [ModuleCat.mono_iff_injective]
    change Function.Injective fun x : ℤ => x • (m : ℤ)
    intro x y h
    exact mul_right_cancel₀ (Int.natCast_ne_zero.2 (NeZero.ne m)) h
  epi_g := by
    rw [ModuleCat.epi_iff_surjective]
    change Function.Surjective fun x : ℤ => x • (1 : ZMod m)
    intro x
    obtain ⟨y, hy⟩ := ZMod.intCast_surjective x
    exact ⟨y, (zsmul_one y).trans hy⟩

private noncomputable def homCokernelAddEquivExt {R : Type} [CommRing R]
    {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact) (Y : ModuleCat.{0} R)
    [Projective S.X₂] : TauCeti.HomCokernel R S.f Y ≃+ Ext.{0} S.X₃ Y 1 :=
  (TauCeti.homCokernelEquivExt R hS Y).toAddEquiv

private noncomputable def valueModulo (m : ℕ) :
    (ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) →ₗ[ℤ] ZMod m where
  toFun f := ((f.hom (1 : ℤ) : ℤ) : ZMod m)
  map_add' _ _ := Int.cast_add _ _
  map_smul' _ _ := (Int.cast_mul _ _).trans (zsmul_eq_mul _ _).symm

private theorem range_leftComp_eq_ker (m : ℕ) :
    (Linear.leftComp ℤ (ModuleCat.of ℤ ℤ) (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℤ (m : ℤ)) :
      ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ)).range = LinearMap.ker (valueModulo m) := by
  ext f
  refine Iff.trans ?_ (ZMod.intCast_zmod_eq_zero_iff_dvd (f.hom (1 : ℤ)) m).symm
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨h.hom (1 : ℤ), ?_⟩
    have h1 : (1 : ℤ) • (m : ℤ) = (m : ℤ) • (1 : ℤ) := by simp
    exact (congrArg h.hom h1).trans (h.hom.map_smul (m : ℤ) (1 : ℤ))
  · rintro ⟨y, hy⟩
    refine ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℤ y),
      ModuleCat.hom_ext (LinearMap.ext_ring (Eq.trans ?_ hy.symm))⟩
    change ((1 : ℤ) • (m : ℤ)) • y = _
    rw [one_smul, smul_eq_mul]

/-- For `m ≠ 0`, the first extension group of `ℤ/m` by `ℤ` is cyclic of order `m`. -/
theorem nonempty_ext_zmod_int (m : ℕ) [NeZero m] :
    Nonempty (Ext.{0} (ModuleCat.of ℤ (ZMod m)) (ModuleCat.of ℤ ℤ) 1 ≃+ ZMod m) := by
  have : Projective (cyclicPresentation m).X₂ :=
    inferInstanceAs (Projective (ModuleCat.of ℤ ℤ))
  have hφ : Function.Surjective (valueModulo m) := fun x => by
    obtain ⟨y, hy⟩ := ZMod.intCast_surjective x
    exact ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℤ y),
      (congrArg Int.cast (one_smul ℤ y)).trans hy⟩
  let F : ((ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) ⧸ (Linear.leftComp ℤ (ModuleCat.of ℤ ℤ)
      (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℤ (m : ℤ)) :
        ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ)).range) ≃+ ZMod m :=
    ((Submodule.quotEquivOfEq _ _ (range_leftComp_eq_ker m)).trans
      ((valueModulo m).quotKerEquivOfSurjective hφ)).toAddEquiv
  exact ⟨(homCokernelAddEquivExt (cyclicPresentation_shortExact m) (ModuleCat.of ℤ ℤ)).symm.trans F⟩

end TopComb
