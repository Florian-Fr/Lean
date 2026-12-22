module

public import TopComb.TransformationGroups.LashofComparison
public import TopComb.TransformationGroups.OneTypeExtension

/-!
# The comparison on all bundle classes

When the Borel construction is paracompact Hausdorff, ordinary bundles over
it admit classifying maps. This removes the numerability restriction on both
sides, even when the compact acting group is not Lie.
-/

@[expose] public section

noncomputable section

open TopologicalSpace MulAction

namespace TopComb.Lashof

open AbelianBundle

variable {G A X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y]
  [CompactSpace G] [CompactSpace A] (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)

/-- On a paracompact Hausdorff base every ordinary class is numerable. -/
theorem ordinary_numerable [ParacompactSpace Y] [T2Space Y] (b : Classes Unit Y A) :
    b ∈ numerableClasses Y unitLie hA := by
  let : ContinuousSMul Unit Y := ⟨continuous_snd⟩
  obtain ⟨d, hd⟩ := exists_bundleClass b
  let := Data.Total.action d
  let h := (Data.Total.bundle d).principal
  obtain ⟨f, hf⟩ := MilnorJoin.exists_map h
  let u := MilnorJoin.onOrbits f hf
  let v := u.comp (h.orbitHomeomorph.symm : C(Y, _))
  refine (mem_ordinary_iff hA _).mpr ⟨v, hd.symm.trans ?_⟩
  refine bundleClass_eq_pull (Data.Total.bundle d) (milnorBundle A)
    (⟨v, fun _ _ => rfl⟩ : EquivariantMap Unit Y _) f (fun z => ?_) hf ?_
  · change u (Quotient.mk _ z) = u (h.orbitHomeomorph.symm (Data.Total.base z))
    rw [← h.orbitHomeomorph_mk z, h.orbitHomeomorph.symm_apply_apply]
  · intro g z
    rw [Subsingleton.elim g 1, one_smul, one_smul]

variable (G X)

include hA in
/-- Bijectivity on all bundle classes for a paracompact Hausdorff Borel space. -/
theorem alpha_bijective [ParacompactSpace (Borel G X)] [T2Space (Borel G X)] :
    Function.Bijective (alpha G X A) :=
  ⟨alpha_injective G X hA, fun b => (unique_preimage hA b (ordinary_numerable hA b)).exists⟩

include hA in
/-- A sufficient condition on the product before passage to the orbit space. -/
theorem alpha_bijective_of_product [ParacompactSpace (MilnorJoin G × X)]
    [T2Space (MilnorJoin G × X)] : Function.Bijective (alpha G X A) := by
  have : ParacompactSpace (Borel G X) :=
    paracompactSpace_orbitRel_quotient (G := G) (X := MilnorJoin G × X)
  have : T2Space (Borel G X) := t2Space_orbitRel_quotient (G := G) (X := MilnorJoin G × X)
  exact alpha_bijective G X hA

end TopComb.Lashof
