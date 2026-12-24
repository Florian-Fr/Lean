module

public import TopComb.EquivariantHomotopy.StableTheoryLie.Theories
public import TopComb.EquivariantHomotopy.StableLocalization.RepresentationClasses
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RingTheory.KrullSchmidt.Cancellation

/-!
# Cancellation for finite dimensional complex representations

Finite dimensional complex representations of an arbitrary group `G` cancel from direct sums: if
`U ⊕ W ≅ V ⊕ W`, then `U ≅ V` (`TopComb.ComplexRep.isIsomorphic_of_prod_right`). This is the
theorem of Krull and Schmidt for modules of finite length over the group algebra `ℂ[G]`; no
complete reducibility is needed. So the monoid `TopComb.ComplexRepClass G` of the isomorphism
classes is cancellative for each group `G`, for instance for the compact Lie groups. For finite
groups this is also a consequence of the character theory
(`TopComb.ComplexRepClass.toRepRing_injective`).

The cancellation is used for the description of localizations as direct limits (T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, p. 195).
-/

@[expose] public section

noncomputable section

universe v

namespace TopComb

variable {G : Type v} [Group G]

namespace ComplexRep

/-- An isomorphism of representations gives an isomorphism of the modules over the group
algebra. -/
theorem IsIsomorphic.nonempty_asModule_equiv {U V : ComplexRep G} (h : IsIsomorphic U V) :
    Nonempty ((Representation.ofDistribMulAction ℂ G U).asModule ≃ₗ[MonoidAlgebra ℂ G]
      (Representation.ofDistribMulAction ℂ G V).asModule) := by
  obtain ⟨e, he⟩ := h
  exact TauCeti.Representation.nonempty_equiv_iff.1
    ⟨.mk e fun g ↦ LinearMap.ext fun u ↦ he g u⟩

/-- An isomorphism of the modules over the group algebra gives an isomorphism of
representations. -/
theorem isIsomorphic_of_asModule_equiv {U V : ComplexRep G}
    (h : Nonempty ((Representation.ofDistribMulAction ℂ G U).asModule ≃ₗ[MonoidAlgebra ℂ G]
      (Representation.ofDistribMulAction ℂ G V).asModule)) : IsIsomorphic U V := by
  obtain ⟨φ⟩ := TauCeti.Representation.nonempty_equiv_iff.2 h
  exact ⟨φ.toLinearEquiv, fun g u ↦ LinearMap.congr_fun (φ.isIntertwining' g) u⟩

/-- **Cancellation for complex representations** (theorem of Krull and Schmidt): if `U ⊕ W` and
`V ⊕ W` are isomorphic, then `U` and `V` are isomorphic. The group `G` is arbitrary. -/
theorem isIsomorphic_of_prod_right {U V W : ComplexRep G}
    (h : IsIsomorphic (U.prod W) (V.prod W)) : IsIsomorphic U V := by
  let ρ (V : ComplexRep G) : Representation ℂ G V := Representation.ofDistribMulAction ℂ G V
  have hW : IsFiniteLength (MonoidAlgebra ℂ G) (ρ W).asModule :=
    isFiniteLength_iff_isNoetherian_isArtinian.2
      ⟨isNoetherian_of_tower ℂ inferInstance, isArtinian_of_tower ℂ inferInstance⟩
  obtain ⟨e⟩ := h.nonempty_asModule_equiv
  let e' : ((ρ U).prod (ρ W)).asModule ≃ₗ[MonoidAlgebra ℂ G] ((ρ V).prod (ρ W)).asModule := e
  exact isIsomorphic_of_asModule_equiv
    (TauCeti.nonempty_linearEquiv_of_prod_linearEquiv_of_isFiniteLength hW
      ⟨(((ρ U).prodAsModuleEquiv (ρ W)).symm.trans e').trans ((ρ V).prodAsModuleEquiv (ρ W))⟩)

end ComplexRep

/-- **The monoid of the isomorphism classes of complex representations is cancellative**, for each
group `G`. -/
instance ComplexRepClass.isCancelAdd : IsCancelAdd (ComplexRepClass G) :=
  have h : IsRightCancelAdd (ComplexRepClass G) := ⟨fun a b c h ↦ by
    induction a using induction with | _ W
    induction b using induction with | _ U
    induction c using induction with | _ V
    exact mk_eq_mk_iff.2 (ComplexRep.isIsomorphic_of_prod_right (mk_eq_mk_iff.1 h))⟩
  AddCommMagma.IsRightCancelAdd.toIsCancelAdd _

/-- The monoid of the isomorphism classes of the representations in an admissible class is
cancellative. -/
instance AdmissibleReps.isCancelAdd_toAddSubmonoid (𝒜 : AdmissibleReps G) :
    IsCancelAdd 𝒜.toAddSubmonoid :=
  Subtype.val_injective.isCancelAdd _ fun _ _ ↦ rfl

end TopComb
