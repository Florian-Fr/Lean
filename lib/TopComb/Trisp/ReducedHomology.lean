module

public import TopComb.Trisp.Homology

/-!
# Reduced homology of trisps

The reduced homology of a trisp is the homology of the augmented chain complex. In degree `0` it is
the kernel of the augmentation of the homology (`TopComb.GluingData.reducedHomologyZeroIso`), and it
is isomorphic to the reduced singular homology of the space
(`TopComb.GluingData.reducedHomologyIso`).
-/

@[expose] public noncomputable section

universe v u u'

open CategoryTheory Limits Opposite SSet TauCeti

open scoped Simplicial

namespace TopComb.GluingData

variable {S : GluingData.{u}}

section Augmentation

variable {A : Type u'} [Category.{v} A] [HasCoproducts.{u} A] [Abelian A] (R : A)

variable (S) in
/-- The quotient of the vertices by the boundaries of the edges is the same in the chain complex and
in the augmented chain complex. -/
def augmentedOpcyclesIso :
    (S.augmentedChainComplex R).opcycles 1 ≅ (S.chainComplex R).opcycles 0 :=
  ((S.augmentedChainComplex R).opcyclesIsCokernel 2 1
    (ChainComplex.prev _ _)).coconePointUniqueUpToIso
      ((S.chainComplex R).opcyclesIsCokernel 1 0 (ChainComplex.prev _ _))

/-- The isomorphism `TopComb.GluingData.augmentedOpcyclesIso` is compatible with the quotient maps.
-/
theorem pOpcycles_augmentedOpcyclesIso_hom :
    (S.augmentedChainComplex R).pOpcycles 1 ≫ (S.augmentedOpcyclesIso R).hom =
      (S.chainComplex R).pOpcycles 0 :=
  IsColimit.comp_coconePointUniqueUpToIso_hom ((S.augmentedChainComplex R).opcyclesIsCokernel 2 1
    (ChainComplex.prev _ _)) ((S.chainComplex R).opcyclesIsCokernel 1 0 (ChainComplex.prev _ _))
    WalkingParallelPair.one

/-- The boundary of the augmented complex on the quotient of the vertices is the augmentation. -/
theorem fromOpcycles_augmentedChainComplex :
    (S.augmentedChainComplex R).fromOpcycles 1 0 = (S.augmentedOpcyclesIso R).hom ≫
      (S.chainComplex R).descOpcycles (S.chainAugmentation R) 1 (ChainComplex.prev _ _)
        (S.d_chainAugmentation R) := by
  refine (cancel_epi ((S.augmentedChainComplex R).pOpcycles 1)).mp ?_
  refine (HomologicalComplex.p_fromOpcycles _ _ _).trans (Eq.symm ?_)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (pOpcycles_augmentedOpcyclesIso_hom R)).trans ?_)
  exact HomologicalComplex.p_descOpcycles _ _ _ _ _

variable (S) in
/-- **Reduced homology in degree `0`** is the kernel of the augmentation of the homology. -/
def reducedHomologyZeroIso : S.reducedHomology R 0 ≅ kernel (S.homologyAugmentation R) :=
  ((S.augmentedChainComplex R).homologyIsKernel 1 0
    (ChainComplex.next_nat_succ 0)).conePointUniqueUpToIso (kernelIsKernel _) ≪≫
  kernel.mapIso _ _ (S.augmentedOpcyclesIso R ≪≫
    (ChainComplex.isoHomologyι₀ (S.chainComplex R)).symm) (Iso.refl R) (by
      refine (Category.comp_id _).trans ((fromOpcycles_augmentedChainComplex R).trans ?_)
      refine Eq.symm ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
      exact Iso.inv_hom_id_assoc _ _)

omit [HasCoproducts.{u} A] in
/-- The class of a vertex, mapped by a chain map and evaluated by an augmentation. -/
theorem liftCycles_homologyπ_homologyMap_augmentation {K L : ChainComplex A ℕ} (φ : K ⟶ L)
    {R : A} (z : R ⟶ K.X 0) (hz : z ≫ K.d 0 0 = 0) (ε : L.X 0 ⟶ R) (hε : L.d 1 0 ≫ ε = 0) :
    (K.liftCycles z 0 (by simp) hz ≫ K.homologyπ 0) ≫ HomologicalComplex.homologyMap φ 0 ≫
      (ChainComplex.isoHomologyι₀ L).hom ≫ L.descOpcycles ε 1 (ChainComplex.prev _ _) hε =
        z ≫ φ.f 0 ≫ ε := by
  simp

/-- The augmentation of the homology of a trisp is the one of the homology of its simplicial set. -/
theorem homologyMap_toNormalized_homologyAugmentation :
    HomologicalComplex.homologyMap (S.toSSet.toNormalizedChainComplex R) 0 ≫
      S.homologyAugmentation R = S.toSSet.homology₀ε R := by
  refine SSet.homology₀_hom_ext R fun x => ?_
  obtain ⟨t, rfl⟩ := (mem_nonDegenerate_iff x).mp (by simp)
  have h : (S.toSSet.ιChainComplex (ofSimplex t) ≫ (S.toSSet.toNormalizedChainComplex R).f 0) ≫
      S.chainAugmentation R = 𝟙 R := by
    rw [ιChainComplex_toNormalizedChainComplex_f]
    exact ιChain_chainAugmentation R t
  rw [ιHomology₀_homology₀ε, ιHomology₀_def]
  exact (liftCycles_homologyπ_homologyMap_augmentation (S.toSSet.toNormalizedChainComplex R)
    _ _ (S.chainAugmentation R) (S.d_chainAugmentation R)).trans
      ((Category.assoc _ _ _).symm.trans h)

end Augmentation

section Singular

variable {A : Type u'} [Category.{v} A] [HasCoproducts.{u} A] [Abelian A] [AB4OfSize.{u} A]
  [HasColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ A] (R : A)

/-- The isomorphism with singular homology is compatible with the augmentations. -/
theorem homologyIso_hom_singularHomology₀ε :
    (S.homologyIso R 0).hom ≫ S.Space.singularHomology₀ε R = S.homologyAugmentation R := by
  have h₁ : (S.homologyIso R 0).hom ≫ S.Space.singularHomology₀ε R =
      (homologyIsoSingular R S.toSSet 0).hom ≫ |S.toSSet|.singularHomology₀ε R :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (singularHomologyMap_singularHomology₀ε R _))
  have : IsIso (HomologicalComplex.homologyMap (S.toSSet.toNormalizedChainComplex R) 0) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp
      ((S.toSSet.homotopyEquivNormalizedChainComplex R).quasiIso_hom.quasiIsoAt 0)
  refine h₁.trans ((cancel_epi
    (HomologicalComplex.homologyMap (S.toSSet.toNormalizedChainComplex R) 0)).mp ?_)
  refine Eq.trans ?_ (homologyMap_toNormalized_homologyAugmentation R).symm
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (homologyMap_toNormalized_comp R S.toSSet 0)).trans ?_)
  exact homologyMap_homology₀ε R (sSetTopAdj.unit.app S.toSSet)

variable (S) in
/-- **The reduced simplicial homology of a trisp is isomorphic to the reduced singular homology of
its space.** -/
def reducedHomologyIso (n : ℕ) :
    S.reducedHomology R n ≅ (reducedSingularHomologyFunctor R n).obj S.Space :=
  match n with
  | 0 => S.reducedHomologyZeroIso R ≪≫
      kernel.mapIso _ _ (S.homologyIso R 0) (Iso.refl R)
        ((Category.comp_id _).trans (homologyIso_hom_singularHomology₀ε R).symm) ≪≫
      eqToIso (reducedSingularHomologyFunctor_zero_obj R S.Space).symm
  | n + 1 => S.reducedHomologySuccIso R n ≪≫ S.homologyIso R (n + 1) ≪≫
      ((reducedSingularHomologySuccIso R n).app S.Space).symm

end Singular

end TopComb.GluingData
