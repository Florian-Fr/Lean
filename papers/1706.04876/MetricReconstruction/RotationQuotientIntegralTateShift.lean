module

public import MetricReconstruction.RotationQuotientIntegralTate
public import MetricReconstruction.RotationQuotientCodimensionThree
import TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

public section

/-!
# Integral dimension shifting in codimension three
-/

noncomputable section

open CategoryTheory Limits TauCeti

namespace MetricReconstruction

variable {G : Type} [Group G] [Fintype G]

/-- Four successive connecting maps identify degree-minus-one Tate cohomology of the
opcycles in degree `j` with degree-three Tate cohomology of the top homology in degree
`j + 3`. -/
def tateNegOneOpcyclesIsoTateThreeTopHomology
    (C : ChainComplex (Rep.{0} ℤ G) ℕ) (j : ℕ)
    (hproj : ∀ i, Module.Projective (MonoidAlgebra ℤ G) (C.X i).ρ.asModule)
    (hupper : C.ExactAt (j + 4)) (hmiddle : C.ExactAt (j + 2)) (hlower : C.ExactAt (j + 1))
    [Module.Projective (MonoidAlgebra ℤ G) (C.opcycles (j + 4)).ρ.asModule] :
    tateCohomology (C.opcycles j) (-1) ≅ tateCohomology (C.homology (j + 3)) 3 := by
  let z := (shortExact_fromOpcycles_pOpcycles C j hlower).choose
  have h₀ := (shortExact_fromOpcycles_pOpcycles C j hlower).choose_spec
  have h₁ := shortExact_cycles_opcycles (C.sc (j + 1)) hlower
  have h₂ := C.shortExact_mk_iCycles_toCycles (j + 2) (j + 1) rfl hlower
  have h₃ := C.shortExact_mk_iCycles_toCycles (j + 3) (j + 2) rfl hmiddle
  let f := (shortExact_topCycles C (j + 3) hupper).choose
  let hf := (shortExact_topCycles C (j + 3) hupper).choose_spec.choose
  have h₄ := (shortExact_topCycles C (j + 3) hupper).choose_spec.choose_spec
  exact @tateShiftIso ℤ G _ _ _ (ShortComplex.mk _ _ z) h₀ (-1) (hproj j) ≪≫
    @tateShiftIso ℤ G _ _ _ _ h₁ 0 (hproj (j + 1)) ≪≫
    @tateShiftIso ℤ G _ _ _ _ h₂ 1 (hproj (j + 2)) ≪≫
    @tateShiftIso ℤ G _ _ _ _ h₃ 2 (hproj (j + 3)) ≪≫
    tateOfProjectiveKernelIso (ShortComplex.mk f (C.homologyπ (j + 3)) hf) h₄ 3

/-- For a torsion-free integral representation, any annihilator of degree-minus-one Tate
cohomology also annihilates the torsion in its coinvariants. -/
theorem nsmul_eq_zero_of_isOfFinAddOrder_coinvariants_of_tateNegOne
    (A : Rep.{0} ℤ G)
    (hregular : ∀ r : ℕ, r ≠ 0 → Function.Injective fun x : A.V => r • x)
    (m : ℕ) (hm : ∀ x : tateCohomology A (-1), m • x = 0)
    (y : (Rep.coinvariantsFunctor ℤ G).obj A) (hy : IsOfFinAddOrder y) : m • y = 0 := by
  obtain ⟨x, rfl⟩ := Representation.Coinvariants.mk_surjective A.ρ y
  obtain ⟨r, hr, hx⟩ := hy.exists_nsmul_eq_zero
  have hnorm : A.ρ.norm x = 0 := by
    apply hregular r hr.ne'
    change r • A.ρ.norm x = r • 0
    rw [← map_nsmul, nsmul_zero]
    apply coinvariantKer_le_normKer_int
    apply (Representation.Coinvariants.mk_eq_zero A.ρ).mp
    exact (map_nsmul _ r x).trans hx
  let u : LinearMap.ker A.ρ.norm := ⟨x, hnorm⟩
  have hT : TauCeti.TateCohomology.HNegOneπ A (m • u) = 0 :=
    (map_nsmul (TauCeti.TateCohomology.HNegOneπ A).hom m u).trans (hm _)
  have hmem := (TauCeti.TateCohomology.HNegOneπ_eq_zero_iff (m • u)).mp hT
  exact (map_nsmul _ m x).symm.trans ((Representation.Coinvariants.mk_eq_zero A.ρ).mpr hmem)

/-- Homology of the coinvariant complex embeds in the coinvariants of the opcycles. -/
def coinvariantHomologyToCoinvariantOpcycles (C : ChainComplex (Rep.{0} ℤ G) ℕ) (j : ℕ) :
    (((Rep.coinvariantsFunctor ℤ G).mapHomologicalComplex _).obj C).homology j ⟶
      (Rep.coinvariantsFunctor ℤ G).obj (C.opcycles j) := by
  let F := Rep.coinvariantsFunctor.{0, 0, 0} ℤ G
  let e := ((C.sc j).map F).isoOpcyclesOfIsColimit
    (CokernelCofork.mapIsColimit _ (C.sc j).opcyclesIsCokernel F)
  exact (((F.mapHomologicalComplex _).obj C).homologyι j) ≫ e.inv

instance (C : ChainComplex (Rep.{0} ℤ G) ℕ) (j : ℕ) :
    Mono (coinvariantHomologyToCoinvariantOpcycles C j) := by
  unfold coinvariantHomologyToCoinvariantOpcycles
  dsimp only
  infer_instance

/-- If the opcycles in degree `j` are torsion-free, the torsion in degree-`j` coinvariant
homology is annihilated by every annihilator of their degree-minus-one Tate cohomology. -/
theorem nsmul_eq_zero_of_isOfFinAddOrder_coinvariantHomology_of_tateNegOne
    (C : ChainComplex (Rep.{0} ℤ G) ℕ) (j m : ℕ)
    (hregular : ∀ r : ℕ, r ≠ 0 → Function.Injective fun x : (C.opcycles j).V => r • x)
    (hm : ∀ x : tateCohomology (C.opcycles j) (-1), m • x = 0)
    (y : (((Rep.coinvariantsFunctor ℤ G).mapHomologicalComplex _).obj C).homology j)
    (hy : IsOfFinAddOrder y) : m • y = 0 := by
  let f := coinvariantHomologyToCoinvariantOpcycles C j
  have hf := (ModuleCat.mono_iff_injective f).mp inferInstance
  apply hf
  rw [map_nsmul, map_zero]
  obtain ⟨r, hr, hry⟩ := hy.exists_nsmul_eq_zero
  exact nsmul_eq_zero_of_isOfFinAddOrder_coinvariants_of_tateNegOne _ hregular m hm
    (f y) (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨r, hr, (map_nsmul f.hom r y).symm.trans ((congrArg f.hom hry).trans (map_zero _))⟩)

end MetricReconstruction
