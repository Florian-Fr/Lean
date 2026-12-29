module

public import TopComb.AlgebraicHelly.ShatterKoszulPageRanks
public import TopComb.AlgebraicHelly.ShatterSpectralTransfer

/-! # The persistent-rank argument starting on E₁

Starting the natural filtration one page earlier absorbs the final
degree-zero multiplication term into the ordinary incoming differential
of E₁. This is the same rank argument, applied directly to the
page sequence of fixed-total-degree Koszul bicomplexes.
-/

@[expose] public section
noncomputable section
open CategoryTheory Module HomologicalComplex
open TopComb.Leray.ShatterKoszul
universe v w

namespace TopComb.AlgebraicHelly

variable {F : Type v} [Field F]
    {c : ℤ → ComplexShape (ℤ × ℤ)}

/-- Forget the zeroth page of a spectral sequence. -/
def shatterStartOne (E : SpectralSequence (ModuleCat.{w} F) c 0) :
    SpectralSequence (ModuleCat.{w} F) c 1 where
  page r hr := E.page r (by omega)
  iso r r' i hrr' hr := E.iso r r' i hrr' (by omega)

/-- A morphism after forgetting the zeroth page. -/
def shatterStartOneMap {E E' : SpectralSequence (ModuleCat.{w} F) c 0} (f : E ⟶ E') :
    shatterStartOne E ⟶ shatterStartOne E' where
  hom r hr := f.hom r (by omega)
  comm r r' i hrr' hr := f.comm r r' i hrr' (by omega)

/-- Finite-dimensionality of a page entry passes to the next page. -/
theorem shatter_finite_page_succ {r₀ : ℤ}
    (E : SpectralSequence (ModuleCat.{w} F) c r₀) (r : ℤ) (hr : r₀ ≤ r) (i : ℤ × ℤ)
    [Module.Finite F ((E.page r hr).X i)] :
    Module.Finite F ((E.page (r+1) (by omega)).X i) := by
  let K := E.page r hr
  have hinj : Function.Injective (K.iCycles i).hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  let : Module.Finite F (K.cycles i) := Module.Finite.of_injective _ hinj
  let : Module.Finite F (K.homology i) := Module.Finite.of_surjective (K.homologyπ i).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  exact Module.Finite.of_surjective (E.iso r (r+1) i rfl hr).hom.hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

/-- Finite-dimensionality of an initial entry passes to all later pages. -/
theorem shatter_finite_page_from_start {r₀ : ℤ}
    (E : SpectralSequence (ModuleCat.{w} F) c r₀) (r : ℤ) (hr : r₀ ≤ r) (i : ℤ × ℤ)
    [Module.Finite F ((E.page r₀ le_rfl).X i)] : Module.Finite F ((E.page r hr).X i) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, r = shatterPageNumber r₀ n :=
    ⟨(r-r₀).toNat,by rw [shatterPageNumber_eq]; omega⟩
  induction n with
  | zero =>
    change Module.Finite F ((E.page r₀ le_rfl).X i)
    infer_instance
  | succ n ih =>
    let : Module.Finite F ((E.page (shatterPageNumber r₀ n) (shatterPageNumber_ge _ _)).X i) :=
      ih (shatterPageNumber_ge _ _)
    exact shatter_finite_page_succ E _ _ i

namespace ShatterRestrictionCochains

variable {ι : Type w} [DecidableEq ι] [Fintype ι] {J : Type w} [DecidableEq J] [Fintype J]
    [CharP F 2] (C : ShatterRestrictionCochains.{w,v,w} ι F)

/-- The first-page-start Koszul spectral sequence. -/
abbrev koszulSpectralOne (b : J → ι → F) (N : ℕ) :=
  shatterStartOne (C.linearKoszulBicomplex b N).filtration.spectralSequence

/-- The outgoing differential at the final Koszul column is zero on
every page, since the filtration has no positive columns. -/
theorem koszulSpectralOne_noOutgoing (b : J → ι → F) (N : ℕ) :
    ShatterNoOutgoing (C.koszulSpectralOne b N) (0,0) := by
  intro r hr
  let B := C.linearKoszulBicomplex b N
  have hp : (ComplexShape.up' (⟨r,1-r⟩ : ℤ × ℤ)).next (0,0) = (r,1-r) := by
    apply ComplexShape.next_eq'
    change (0,0) + (r,1-r) = (r,1-r)
    exact Prod.ext (by change 0+r=r; omega) (by change 0+(1-r)=1-r; omega)
  have hs : Subsingleton (((C.koszulSpectralOne b N).page r hr).X
      ((ComplexShape.up' (⟨r,1-r⟩ : ℤ × ℤ)).next (0,0))) := by
    rw [hp]
    exact (C.linearKoszulBicomplex_filtration_finite b N).subsingleton_page r (by omega)
      (Or.inr (by omega)) (1-r)
  let := hs
  apply ModuleCat.hom_ext
  ext x
  exact Subsingleton.elim _ _

/-- First-page finiteness follows from finite-dimensional support
cohomology, via the support product comparison. -/
theorem firstPage_finite_of_support (b : J → ι → F) (N : ℕ) (p q : ℤ)
    (hfin : ∀ S : Finset ι, Module.Finite F ((C.supportComplex S).homology q)) :
    Module.Finite F (((C.koszulSpectralOne b N).page 1).X (p,q)) := by
  classical
  by_cases hout : p < -(N : ℤ) ∨ 0 < p
  · let : Subsingleton (((C.koszulSpectralOne b N).page 1).X (p,q)) :=
      (C.linearKoszulBicomplex_filtration_finite b N).subsingleton_page 1 zero_le_one hout q
    exact Module.Finite.of_surjective (0 : F →ₗ[F] ((C.koszulSpectralOne b N).page 1).X (p,q))
      (fun x => ⟨0,Subsingleton.elim _ _⟩)
  · obtain ⟨e,k,he,hN⟩ : ∃ e k : ℕ, p = -(e : ℤ) ∧ e+k=N := by
      refine ⟨(-p).toNat,N-(-p).toNat,?_⟩
      push Not at hout
      constructor <;> omega
    subst p
    let : Fintype (RestrictionDiagram.DegreeExponent (ι := ι) k) := Fintype.ofFinite _
    let : Fintype (KoszulCoefficientIndex J ι e k) := Fintype.ofFinite _
    let : ∀ s : KoszulCoefficientIndex J ι e k,
        Module.Finite F ((C.supportComplex s.2.1.support).homology q) := fun s => hfin s.2.1.support
    exact Module.Finite.of_surjective (C.firstPageSupportEquiv b N e k hN q).symm.toLinearMap
      (C.firstPageSupportEquiv b N e k hN q).symm.surjective

/-- Finiteness of all pages from finite-dimensional support cohomology. -/
theorem koszulSpectralOne_finite_of_support (b : J → ι → F) (N : ℕ)
    (hfin : ∀ S q, Module.Finite F ((C.supportComplex S).homology q)) (r : ℤ) (hr : 1 ≤ r) (i : ℤ × ℤ) :
    Module.Finite F (((C.koszulSpectralOne b N).page r hr).X i) := by
  let := C.firstPage_finite_of_support b N i.1 i.2 (fun S => hfin S i.2)
  exact shatter_finite_page_from_start _ r hr i

variable {C C' : ShatterRestrictionCochains.{w,v,w} ι F}

/-- Stage morphism of the first-page-start Koszul spectral sequences. -/
def Hom.koszulSpectralOneMap (f : Hom C C') (b : J → ι → F) (N : ℕ) :
    C.koszulSpectralOne b N ⟶ C'.koszulSpectralOne b N :=
  shatterStartOneMap (f.linearKoszulSpectralMap b N)

end ShatterRestrictionCochains

end TopComb.AlgebraicHelly
