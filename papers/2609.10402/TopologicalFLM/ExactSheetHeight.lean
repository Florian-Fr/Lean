module

public import TopologicalFLM.SmallSheetPrimitive
public import TopologicalFLM.SheetDegreeOne

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.Sheets

open CategoryTheory TauCeti Height Height.DoubleCover Rounding
open scoped Simplicial
variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V} (t : Involution K)

/-- A finite solution on orbit faces forces the corresponding positive singular cup power to vanish. -/
theorem power_zero_of_exact [Finite V] (n : ℕ) (h : Exact t.s K (n+1)) :
    power (sheetClass t) n = 0 := by
  obtain ⟨g,hg⟩ := h
  let X := TopCat.of (QuotientSpace t)
  let S : SSet := small t
  let z := cupCycles (roundedCycle t) n
  let f := mapC (small t).ι
  let u := localPrimitive t g n
  have prim : (Cx S).toCycles n (n+1) u = HomologicalComplex.cyclesMap f (n+1) z := by
    apply (ModuleCat.mono_iff_injective ((Cx S).iCycles (n+1))).mp inferInstance
    apply (valC S (n+1)).injective
    funext σ
    rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,← ModuleCat.comp_apply,HomologicalComplex.cyclesMap_i,
      ModuleCat.comp_apply]
    refine (localPrimitive_delta t g n hg σ).trans ?_
    change cycleValue z σ.val = valC S (n+1) ((mapC (small t).ι).f (n+1) _) σ
    rw [SSet.cochainComplexMap_f_apply]
    exact (cochainValuesEquiv_chainComplexMap F R S (small t).ι (n+1) _ σ).symm
  have zero := ((Cx S).moduleCat_homologyπ_eq_zero_iff (m := n) (by simp)
    (HomologicalComplex.cyclesMap f (n+1) z)).2 ⟨u,prim⟩
  let e := smallSingularCohomologyIso (X := X) R F R (chart t) (chart_open t) (chart_cover t) (n+1)
  apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  rw [map_zero,←roundedCycle_class t,←cupCycles_class]
  change e.hom ((Cx (Sing (QuotientSpace t))).homologyπ (n+1) z) = 0
  rw [show e.hom = HomologicalComplex.homologyMap f (n+1) from smallSingularCohomologyIso_hom ..]
  exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f (n+1)) z).trans zero

/-- The face equations detect vanishing of the actual singular sheet class in every positive degree. -/
theorem sheet_formula [Finite V] : FormulaInput t (sheetClass t) :=
  fun n => ⟨exact_of_power_zero t n,power_zero_of_exact t n⟩

/-- The executable on a facet presentation computes the largest nonzero power of the cover class. -/
theorem exact_height [Fintype V] (fs : Facets V) (hp : Presents K fs) (L : ℕ)
    (hn : 2 ≤ Fintype.card V) (hl : Fintype.card V ≤ L) (hf : fs.length ≤ L) :
    Maximum (PowerNonzero t (sheetClass t)) (compute t.s gaussian fs L) :=
  height t (sheetClass t) (sheet_formula t) (sheet_index t) gaussian gaussian_correct fs hp L hn hl hf

theorem exact_height_work [Fintype V] (fs : Facets V) (hp : Presents K fs) (L : ℕ)
    (hn : 2 ≤ Fintype.card V) (hl : Fintype.card V ≤ L) (hf : Fits fs L) :
    Maximum (PowerNonzero t (sheetClass t)) (compute t.s gaussian fs L) ∧
      ∀ k, (heightWork t.s fs L k : ℝ) ≤ Real.exp ((296*(4*k+2))*Real.log (L:ℝ)^3) :=
  height_quasipolynomial t (sheetClass t) (sheet_formula t) (sheet_index t) gaussian gaussian_correct
    fs hp L hn hl hf

end TopologicalFLM.Algorithms.Sheets
