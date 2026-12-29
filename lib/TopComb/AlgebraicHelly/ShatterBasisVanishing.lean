module

public import TopComb.AlgebraicHelly.ShatterTotalBasisChange

/-!
# Transfer of full coordinate Koszul vanishing to any basis of forms

The full transformed-coordinate comparison applies to any basis, including
a basis whose complementary forms were adjusted to have prescribed zero
coordinates. Thus vanishing of the coordinate-form total transfers to that total.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module HomologicalComplex
open TopComb.Leray.ShatterKoszul

namespace TopComb.AlgebraicHelly.ShatterRestrictionCochains

universe u w

variable {ι F J : Type u} [Fintype ι] [LinearOrder ι] [Field F] [CharP F 2]
    [Fintype J] [LinearOrder J]
    (C : ShatterRestrictionCochains.{u,u,w} ι F)

/-- Transfer on cohomology objects along equality of form families, without
unfolding either total cochain complex. -/
theorem totalHomologySubsingleton_of_eqForms (forms forms' : J → ι → F)
    (h : forms=forms') (N : ℕ) (q : ℤ)
    (h' : Subsingleton ((C.linearKoszulBicomplex forms' N).total.homology q)) :
    Subsingleton ((C.linearKoszulBicomplex forms N).total.homology q) := by
  subst forms'
  exact h'

/-- If the full coordinate-form total vanishes in a bidegree, the Koszul total
for any basis of linear forms vanishes there as well. -/
theorem totalHomologySubsingleton_of_basis (B : Basis J F (ι → F))
    (forms : J → ι → F) (hB : ∀ j, B j = forms j) (N : ℕ) (q : ℤ)
    (h : Subsingleton ((C.linearKoszulBicomplex
      (RestrictionDiagram.coordinateForms (ι:=ι) (K:=F)) N).total.homology q)) :
    Subsingleton ((C.linearKoszulBicomplex forms N).total.homology q) := by
  let coord : ι → ι → F := RestrictionDiagram.coordinateForms
  let CB := Pi.basisFun F ι
  let f := LinearEquiv.refl F (ι → F)
  let transformed : J → ι → F := RestrictionDiagram.transformedForms B CB f.toLinearMap coord
  have he : transformed = forms := by
    funext j
    exact (transformedForms_coordinateBasis B j).trans (hB j)
  let e := C.basisChangeTotalHomologyIso B CB f coord N q
  have : Subsingleton ((C.linearKoszulBicomplex coord N).total.homology q) := h
  have ht : Subsingleton ((C.linearKoszulBicomplex transformed N).total.homology q) :=
    e.toLinearEquiv.injective.subsingleton
  exact C.totalHomologySubsingleton_of_eqForms forms transformed he.symm N q ht

/-- The same vanishing transfer with the basis directly used as the family of forms. -/
theorem basisForms_totalHomology_subsingleton (B : Basis J F (ι → F)) (N : ℕ) (q : ℤ)
    (h : Subsingleton ((C.linearKoszulBicomplex
      (RestrictionDiagram.coordinateForms (ι:=ι) (K:=F)) N).total.homology q)) :
    Subsingleton ((C.linearKoszulBicomplex (fun j => B j) N).total.homology q) :=
  C.totalHomologySubsingleton_of_basis B (fun j => B j) (fun _ => rfl) N q h

end TopComb.AlgebraicHelly.ShatterRestrictionCochains
