module

public import MetricReconstruction.RotationQuotientIntegralTateShift

import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
import TauCeti.RepresentationTheory.Homological.TateCohomology.HomologySequence

public section

/-!
# Low-degree integral homology of coinvariant chains

For a chain complex of projective integral representations with vanishing homology in
degrees one, two, and four, dimension shifting compares its fourth homology after
taking coinvariants with the fourth homology of the acting group.
-/

noncomputable section

open CategoryTheory Limits TauCeti
namespace MetricReconstruction

variable {G : Type} [Group G] [Fintype G]

/-- Dimension shifting across degrees zero through three of a projective chain complex. -/
def tateOpcyclesZeroIsoTateCyclesThree (C : ChainComplex (Rep.{0} ℤ G) ℕ)
    (hproj : ∀ i, Module.Projective (MonoidAlgebra ℤ G) (C.X i).ρ.asModule)
    (h₁ : C.ExactAt 1) (h₂ : C.ExactAt 2) (r : ℤ) :
    tateCohomology (C.opcycles 0) r ≅
      tateCohomology (C.cycles 3) (r + 1 + 1 + 1 + 1) := by
  let z := (shortExact_fromOpcycles_pOpcycles C 0 h₁).choose
  have h₀ := (shortExact_fromOpcycles_pOpcycles C 0 h₁).choose_spec
  have h₁' := shortExact_cycles_opcycles (C.sc 1) h₁
  have h₂' := C.shortExact_mk_iCycles_toCycles 2 1 rfl h₁
  have h₃ := C.shortExact_mk_iCycles_toCycles 3 2 rfl h₂
  exact @tateShiftIso ℤ G _ _ _ (ShortComplex.mk _ _ z) h₀ r (hproj 0) ≪≫
    @tateShiftIso ℤ G _ _ _ _ h₁' (r + 1) (hproj 1) ≪≫
    @tateShiftIso ℤ G _ _ _ _ h₂' (r + 1 + 1) (hproj 2) ≪≫
    @tateShiftIso ℤ G _ _ _ _ h₃ (r + 1 + 1 + 1) (hproj 3)

private def opcyclesZeroIsoHomologyZero {k : Type} [CommRing k]
    (C : ChainComplex (Rep.{0} k G) ℕ) : C.opcycles 0 ≅ C.homology 0 :=
  C.isoHomologyι₀.symm

omit [Fintype G] in
private theorem isZero_groupHomologyOne_trivial_int [Subsingleton (Group.Abelianization G)] :
    IsZero (groupHomology (Rep.trivial ℤ G ℤ) 1) := by
  let e := (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)).trans
    (TensorProduct.rid ℤ (Additive (Group.Abelianization G))).toAddEquiv
  exact ModuleCat.isZero_iff_subsingleton.mpr e.injective.subsingleton

private def tateNegOneOpcyclesFourIsoCyclesThree (C : ChainComplex (Rep.{0} ℤ G) ℕ)
    (h₄ : C.ExactAt 4) [Subsingleton (Group.Abelianization G)]
    (e₃ : C.homology 3 ≅ Rep.trivial ℤ G ℤ) :
    tateCohomology (C.opcycles 4) (-1) ≅ tateCohomology (C.cycles 3) (-1) := by
  let f := (shortExact_topCycles C 3 h₄).choose
  let hf := (shortExact_topCycles C 3 h₄).choose_spec.choose
  have hS := (shortExact_topCycles C 3 h₄).choose_spec.choose_spec
  let S := ShortComplex.mk f (C.homologyπ 3) hf
  have hz₂ : IsZero (tateCohomology (C.homology 3) (-2)) :=
    isZero_groupHomologyOne_trivial_int.of_iso
      ((tateCohomologyFunctor (-2)).mapIso e₃ ≪≫
        (_root_.TateCohomology.isoGroupHomology (-2) 1 rfl).app _)
  have hz₁ : IsZero (tateCohomology (C.homology 3) (-1)) :=
    (ModuleCat.isZero_iff_subsingleton.mpr inferInstance :
      IsZero (tateCohomology (Rep.trivial ℤ G ℤ) (-1))).of_iso
        ((tateCohomologyFunctor (-1)).mapIso e₃)
  let u := (tateCohomologyFunctor (-1)).map S.f
  have hm : Mono u := (_root_.TateCohomology.exact₁ hS (-2)).mono_g (hz₂.eq_of_src _ _)
  have he : Epi u := (_root_.TateCohomology.exact₂ hS (-1)).epi_f (hz₁.eq_of_tgt _ _)
  exact @asIso _ _ _ _ u (isIso_of_mono_of_epi u)

/-- For a perfect group, if a projective chain complex has homology the trivial
representation on `ℤ` in degrees zero and three and vanishing homology in degrees one,
two, and four,
its coinvariant fourth homology is fourth group homology. -/
def coinvariantFourthHomologyIsoGroupHomology (C : ChainComplex (Rep.{0} ℤ G) ℕ)
    [Subsingleton (Group.Abelianization G)]
    (hproj : ∀ i, Module.Projective (MonoidAlgebra ℤ G) (C.X i).ρ.asModule)
    (h₁ : C.ExactAt 1) (h₂ : C.ExactAt 2) (h₄ : C.ExactAt 4)
    (e₀ : C.homology 0 ≅ Rep.trivial ℤ G ℤ) (e₃ : C.homology 3 ≅ Rep.trivial ℤ G ℤ) :
    (((Rep.coinvariantsFunctor ℤ G).mapHomologicalComplex _).obj C).homology 4 ≅
      groupHomology (Rep.trivial ℤ G ℤ) 4 := by
  let : Module.Projective (MonoidAlgebra ℤ G) ((C.sc 4).X₃).ρ.asModule := by
    change Module.Projective (MonoidAlgebra ℤ G) (C.X ((ComplexShape.down ℕ).next 4)).ρ.asModule
    rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 4 3 from rfl)]
    exact hproj 3
  have hr : (-5 : ℤ) + 1 + 1 + 1 + 1 = -1 := by decide
  let eshift := tateOpcyclesZeroIsoTateCyclesThree C hproj h₁ h₂ (-5)
  have eshift' : tateCohomology (C.opcycles 0) (-5) ≅ tateCohomology (C.cycles 3) (-1) :=
    hr ▸ eshift
  exact coinvariantHomologyIsoTateNegOne (C.sc 4) h₄ ≪≫
    tateNegOneOpcyclesFourIsoCyclesThree C h₄ e₃ ≪≫
    eshift'.symm ≪≫
    (tateCohomologyFunctor (-5)).mapIso (opcyclesZeroIsoHomologyZero C ≪≫ e₀) ≪≫
    (_root_.TateCohomology.isoGroupHomology (-5) 4 rfl).app _

end MetricReconstruction
