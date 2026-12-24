module

public import TauCeti.Topology.Homotopy.MappingCylinder
import TauCeti.Topology.Homotopy.Extension.DeformationRetract
import TauCeti.Topology.Homotopy.Extension.MappingCylinder

@[expose] public section

/-!
# Homotopy equivalences and deformation retracts of the mapping cylinder

`TopComb.exists_homotopyEquiv_iff_mappingCylinder`: a continuous map `f : X ⟶ Y` is a homotopy
equivalence if and only if the copy of `X` at the free end of the mapping cylinder `M(f)` is a
strong deformation retract of `M(f)`. The two spaces are arbitrary. See A. Hatcher, *Algebraic
Topology*, Corollary 0.21.
-/

noncomputable section

open Set Topology TauCeti ContinuousMap
open scoped unitInterval ContinuousMap

universe u v

namespace TopComb

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Retraction of the mapping cylinder.** A continuous map `f : X ⟶ Y` is a homotopy equivalence
if and only if `X`, embedded at the free end of the mapping cylinder `M(f)`, is a strong deformation
retract of `M(f)`: there are a retraction `r` of `M(f)` onto `X` and a homotopy from the identity of
`M(f)` to `r` that is constant on `X`. -/
theorem exists_homotopyEquiv_iff_mappingCylinder (f : C(X, Y)) :
    (∃ e : X ≃ₕ Y, e.toFun = f) ↔
      ∃ r : C(MappingCylinder f, range (MappingCylinder.incl f)),
        (∀ a : range (MappingCylinder.incl f), r a = a) ∧
        (ContinuousMap.id (MappingCylinder f)).HomotopicRel
          ((subtypeVal (range (MappingCylinder.incl f))).comp r)
          (range (MappingCylinder.incl f)) := by
  have hA : HasHomotopyExtensionProperty (range (MappingCylinder.incl f)) :=
    MappingCylinder.hasHomotopyExtensionProperty_range_incl
  let h : C(X, range (MappingCylinder.incl f)) := MappingCylinder.inclHomeomorph f
  let h' : C(range (MappingCylinder.incl f), X) := (MappingCylinder.inclHomeomorph f).symm
  have hh' : h.comp h' = ContinuousMap.id _ :=
    ContinuousMap.ext (MappingCylinder.inclHomeomorph f).apply_symm_apply
  have hh : h'.comp h = ContinuousMap.id _ :=
    ContinuousMap.ext (MappingCylinder.inclHomeomorph f).symm_apply_apply
  have hv : (subtypeVal (range (MappingCylinder.incl f))).comp h = MappingCylinder.incl f :=
    ContinuousMap.ext (MappingCylinder.inclHomeomorph_apply_coe (f := f))
  have hp : (MappingCylinder.proj f).comp ((subtypeVal _).comp h) = f := by
    rw [hv, MappingCylinder.proj_comp_incl]
  rw [hA.exists_strong_deformation_retraction_iff]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨h.comp (e.invFun.comp (MappingCylinder.proj f)), ?_, ?_⟩
    · have h₁ : (h.comp (e.invFun.comp (MappingCylinder.proj f))).comp (subtypeVal _) =
          h.comp ((e.invFun.comp e.toFun).comp h') := by
        ext z
        obtain ⟨x, rfl⟩ := (MappingCylinder.inclHomeomorph f).surjective z
        have hx := DFunLike.congr_fun hp x
        have hx' := DFunLike.congr_fun hh x
        simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply] at hx hx' ⊢
        exact congrArg (fun y => ((h (e.invFun y) : _) : MappingCylinder f))
          (hx.trans ((DFunLike.congr_fun he.symm x).trans (congrArg e.toFun hx'.symm)))
      rw [h₁]
      have h₂ := (ContinuousMap.Homotopic.refl h).comp
        (e.left_inv.comp (ContinuousMap.Homotopic.refl h'))
      rwa [ContinuousMap.id_comp, hh'] at h₂
    · have h₁ : (subtypeVal _).comp (h.comp (e.invFun.comp (MappingCylinder.proj f))) =
          (MappingCylinder.incl f).comp (e.invFun.comp (MappingCylinder.proj f)) :=
        congrArg (fun g : C(X, MappingCylinder f) =>
          g.comp (e.invFun.comp (MappingCylinder.proj f))) hv
      rw [h₁]
      have h₂ : ((MappingCylinder.incl f).comp
          (e.invFun.comp (MappingCylinder.proj f))).Homotopic
          (((MappingCylinder.mkBase f).comp f).comp (e.invFun.comp (MappingCylinder.proj f))) :=
        MappingCylinder.incl_homotopic_mkBase_comp.comp (ContinuousMap.Homotopic.refl _)
      have h₃ : (((MappingCylinder.mkBase f).comp f).comp
          (e.invFun.comp (MappingCylinder.proj f))).Homotopic
          ((MappingCylinder.mkBase f).comp (MappingCylinder.proj f)) := by
        have := (ContinuousMap.Homotopic.refl (MappingCylinder.mkBase f)).comp
          (e.right_inv.comp (ContinuousMap.Homotopic.refl (MappingCylinder.proj f)))
        rw [ContinuousMap.id_comp, he] at this
        exact this
      exact (h₂.trans h₃).trans
        ⟨(MappingCylinder.deformation f).toHomotopy.symm⟩
  · rintro ⟨g, hg₁, hg₂⟩
    let e₁ : range (MappingCylinder.incl f) ≃ₕ MappingCylinder f := ⟨subtypeVal _, g, hg₁, hg₂⟩
    refine ⟨((MappingCylinder.inclHomeomorph f).toHomotopyEquiv.trans e₁).trans
      (MappingCylinder.homotopyEquiv f), ?_⟩
    ext x
    refine Eq.trans ?_ (DFunLike.congr_fun hp x)
    exact MappingCylinder.homotopyEquiv_apply _

end TopComb
