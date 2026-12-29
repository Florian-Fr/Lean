module

public import TopComb.TopologicalPach.PullbackFaceChain
public import TopComb.TopologicalPach.PullbackJoin

/-! # The top-class criterion for actual singular representatives

The previous lemmas identify cellular evaluations of a zero pullback of singular cohomology
with an exact original-face cochain. This module expresses the result using the actual
cohomology pullback, and specializes it to maps from the colorful join to sphere products.
-/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open CategoryTheory TauCeti AbstractSimplicialComplex Expansion
open MonoidalCategory
open TopComb.Postnikov (H pull)

variable {ι : Type} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
variable {Y : Type} [TopologicalSpace Y]

/-- The zero class of a singular pullback suffices to produce an exact cochain on original faces. -/
theorem orderedFaceValue_isCoboundary_of_class_pullback_zero (f : C(K.Realization,Y))
    {n : ℕ} (z : (CochainComplex (R := ZMod 2) (sing Y)).cycles (n+1))
    (hz : pull f faceCoeff (n+1)
      ((CochainComplex (R := ZMod 2) (sing Y)).homologyπ (n+1) z) = 0) :
    IsCoboundary {s | s = ∅ ∨ s ∈ K} (n+2)
      (orderedFaceValue f (n+1) ((CochainComplex (R := ZMod 2) (sing Y)).iCycles (n+1) z)) := by
  apply orderedFaceValue_isCoboundary_of_pullback_zero f z
  let F := SSet.cochainComplexMap (R := faceCoeff) (k := ZMod 2) (M := faceCoeff)
    (TopCat.toSSet.map (TopCat.ofHom f))
  have hn := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality F (n+1)) z
  change _ = (CochainComplex (R := ZMod 2) (sing K.Realization)).homologyπ (n+1)
    (HomologicalComplex.cyclesMap F (n+1) z) at hn
  rw [← hn]
  exact hz

/-- Every top-degree singular cocycle on a product of two positive-dimensional spheres gives
a coboundary when evaluated on actual ordered colorful faces under a continuous map. -/
theorem sphereProduct_originalFace_coboundary {d a b n : ℕ} [NeZero n]
    [LinearOrder (Vert (d+1) n)] (h : d+1 = (a+1)+(b+1))
    (f : C((complex (d+1) n).Realization,
      (TopCat.sphere (a+1) ⊗ TopCat.sphere (b+1) : TopCat)))
    (z : (CochainComplex (R := ZMod 2)
      (sing (TopCat.sphere (a+1) ⊗ TopCat.sphere (b+1) : TopCat))).cycles (d+1)) :
    IsCoboundary (multipartite (Fin (d+2)) (Fin n)) (d+2)
      (orderedFaceValue f (d+1) ((CochainComplex (R := ZMod 2) _).iCycles (d+1) z)) := by
  have hconn : TopologicalSpace.IsConnBelow ((a+1)+(b+1)) (complex (d+1) n).Realization :=
    (isConnBelow_complex (d+1) n).mono (by omega)
  have he : d+1 = (b+1)+(a+1) := by omega
  have hall (j : ℕ) (hj : j = (b+1)+(a+1))
      (u : H (TopCat.sphere (a+1) ⊗ TopCat.sphere (b+1) : TopCat) faceCoeff j) :
      pull f faceCoeff j u = 0 := by
    subst j
    exact pull_sphereProduct_top_eq_zero hconn f u
  have hz := hall (d+1) he ((CochainComplex (R := ZMod 2) _).homologyπ (d+1) z)
  have hc := orderedFaceValue_isCoboundary_of_class_pullback_zero f z hz
  rw [← aug_eq (d+1) n]
  convert hc using 1
  rfl

end TopComb.TopologicalPach
