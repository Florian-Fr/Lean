module

public import TopComb.AlgebraicHelly.ShatterFractionalHelly
public import TopComb.AlgebraicHelly.ShatterTopSurvivor
public import TopComb.SpectralSequence.Convergence

/-! # Total vanishing implies the required bottom-column page vanishing

In internal degree N=d+1 the leftmost column has coefficient degree zero,
so it has only empty supports. It therefore vanishes for the open
coefficient complex; there is no remaining incoming differential after
page d+1, which consequently equals the stable graded piece. -/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicTopology HomologicalComplex Module

namespace TopComb.AlgebraicHelly

open ShatterRestrictionCochains
open TopComb.Leray.ShatterKoszul

universe u

variable {E ι J : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
variable (K : Type u) [Field K] [CharP K 2]

omit [NormedSpace ℝ E] in
/-- The leftmost first page in internal degree N is zero for any
singular support diagram: its exponent is zero. -/
theorem openSource_leftmost_zero (U : ι → Set E) (b : J → ι → K)
    (N : ℕ) (q : ℤ) :
    Subsingleton ((((OpenSource K U).koszulSpectralOne b N).page 1).X (-(N:ℤ),q)) := by
  let C := OpenSource K U
  let D := singularIntersectionDiagram (TopCat.of E) K U
  let hdd := singularBoundary_comp (TopCat.of E) K
  let e := C.firstPageSupportEquiv b N N 0 (Nat.add_zero N) q
  have h (a : KoszulCoefficientIndex J ι N 0) : a.2.1.support = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hp : 0 < a.2.1 i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hle : a.2.1 i ≤ a.2.1.degree := Finsupp.le_degree _ _
    rw [a.2.2] at hle
    omega
  have hh : ∀ a : KoszulCoefficientIndex J ι N 0,
      Subsingleton ((C.supportComplex a.2.1.support).homology q) := by
    intro a
    rw [h a]
    exact D.subsingleton_supportDualHomology_empty hdd q
  let : Subsingleton (∀ a : KoszulCoefficientIndex J ι N 0,
      (C.supportComplex a.2.1.support).homology q) := ⟨fun x y => funext fun a => (hh a).elim _ _⟩
  exact e.injective.subsingleton

/-- Reindexing a verified page by an equal page number preserves zero. -/
theorem shatter_pageZero_congr {F : Type*} [Field F] {I : Type*}
    {c : ℤ → ComplexShape I} {r₀ : ℤ}
    (A : SpectralSequence (ModuleCat F) c r₀) {r s : ℤ} (hr : r₀ ≤ r) (hs : r₀ ≤ s)
    (he : r=s) (i : I) (h : Subsingleton ((A.page r hr).X i)) :
    Subsingleton ((A.page s hs).X i) := by
  subst s
  exact h

omit [NormedSpace ℝ E] in
/-- Total cohomology vanishing in total degree zero implies the
open-source page assertion used by the geometric rank-transfer theorem. -/
theorem openSourcePageZero_of_totalZero (U : ι → Set E) (b : J → ι → K) (d : ℕ)
    (hz : Subsingleton (((OpenSource K U).linearKoszulBicomplex b (d+1)).total.homology 0)) :
    OpenSourcePageZero K d b U := by
  let C := OpenSource K U
  let N := d+1
  let B := C.linearKoszulBicomplex b N
  let G := B.filtration
  let E := C.koszulSpectralOne b N
  have hfin := C.linearKoszulBicomplex_filtration_finite b N
  let r : ℤ := N
  have hr : 1 ≤ r := by dsimp [r,N]; omega
  have hp : (ComplexShape.up' ((r,1-r) : ℤ × ℤ)).prev (0,0) = (-r,r-1) := by
    apply ComplexShape.prev_eq'
    change (-r,r-1)+(r,1-r) = (0,0)
    exact Prod.ext (by change -r+r=0; omega) (by change r-1+(1-r)=0; omega)
  have hprev : Subsingleton ((E.page r hr).X ((ComplexShape.up' ((r,1-r) : ℤ × ℤ)).prev (0,0))) := by
    rw [hp]
    let : Subsingleton ((E.page 1).X (-r,r-1)) :=
      openSource_leftmost_zero K U b N (r-1)
    exact shatter_subsingleton_spectral_from_start E r hr (-r,r-1)
  have hin : (E.page r hr).d ((ComplexShape.up' ((r,1-r) : ℤ × ℤ)).prev (0,0)) (0,0) = 0 := by
    apply ModuleCat.hom_ext
    ext x
    rw [show x = 0 from hprev.elim _ _,map_zero]
    rfl
  let H := G.homologySub 0 0
  let H' := G.homologySub 1 0
  let : Subsingleton H := by
    exact Subtype.val_injective.subsingleton
  let : Subsingleton (H ⧸ H'.submoduleOf H) := inferInstance
  let e := hfin.gradedEquiv (r+1) (by omega) 0 0 0 rfl
    (by dsimp [r,N]; omega) (by dsimp [r,N]; omega)
  let : Subsingleton ((E.page (r+1) (by omega)).X (0,0)) := e.injective.subsingleton
  have h := (shatterPageQuotient_injective E r hr (0,0)
      (C.koszulSpectralOne_noOutgoing b N r hr) hin).subsingleton
  change Subsingleton ((E.page (shatterPageNumber 1 d) _).X (0,0))
  exact shatter_pageZero_congr E hr _ (by
    rw [shatterPageNumber_eq]
    dsimp [r,N]
    omega) (0,0) h

end TopComb.AlgebraicHelly
