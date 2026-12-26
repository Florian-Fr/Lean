module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TopComb.Arrangement.Salvetti.Sphere
public import TopComb.OrientedMatroid.FacePoset

/-!
# The faces of a central arrangement as covectors

The linear forms `l i` of a central arrangement in a finite-dimensional vector space `V` over an
ordered field are vectors of the dual space, so they have an oriented matroid
`OrientedMatroid.ofVectors K l`. Its covectors are the sign vectors of the points of `V`: they are
the faces of the arrangement.

* `AffineArrangement.faceOrderIsoCovector`: **the poset of the faces of a central arrangement is the
  poset of the covectors of the oriented matroid of its forms.**

## References

* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, Cambridge
  University Press, 1999.
-/

@[expose] public section

open Module

namespace TopComb.AffineArrangement

variable {ι K V : Type*} [Finite ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The sign vectors of the points of `V` are the covectors of the oriented matroid of the forms. -/
theorem mem_faces_centralForms_iff {l : ι → Dual K V} {σ : ι → SignType} :
    σ ∈ faces (centralForms l) ↔ σ ∈ (OrientedMatroid.ofVectors K l).covectors := by
  rw [OrientedMatroid.mem_covectors_ofVectors]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Dual.eval K V x, fun _ => rfl⟩
  · rintro ⟨φ, hφ⟩
    obtain ⟨x, rfl⟩ := (Module.evalEquiv K V).surjective φ
    exact ⟨x, funext hφ⟩

/-- **The faces of a central arrangement are the covectors** of the oriented matroid of `l`. -/
def faceOrderIsoCovector (l : ι → Dual K V) :
    Face (centralForms l) ≃o (OrientedMatroid.ofVectors K l).Covector where
  toFun σ := ⟨σ.signs, mem_faces_centralForms_iff.1 σ.mem⟩
  invFun X := ⟨X.val, mem_faces_centralForms_iff.2 X.mem⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end TopComb.AffineArrangement
