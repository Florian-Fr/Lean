module

public import TopComb.KTheory.Pull
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section

/-!
# External products in complex topological K-theory

Pullback along the two projections and multiplication define the external product
`K X ⊗[ℤ] K Y → K (X × Y)`. It is natural in both variables and sends a tensor of
projection classes to the class of the external tensor product of their range bundles.
This is the product used in Atiyah, *K-Theory*, §2.2, and Hatcher, *Vector Bundles and
K-Theory*, §2.1.
-/

noncomputable section

namespace TopComb.KTheory

open scoped TensorProduct

variable {X Y X' Y' : Type*}
  [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace X'] [TopologicalSpace Y']

/-- The external product of K-classes, induced by tensor product of bundles
(Atiyah, *K-Theory*, §2.2). -/
def externalProduct (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    K X ⊗[ℤ] K Y →ₐ[ℤ] K (X × Y) :=
  Algebra.TensorProduct.lift (pull (ContinuousMap.fst : C(X × Y, X))).toIntAlgHom
    (pull (ContinuousMap.snd : C(X × Y, Y))).toIntAlgHom (fun _ _ => Commute.all _ _)

@[simp]
theorem externalProduct_tmul (a : K X) (b : K Y) :
    externalProduct X Y (a ⊗ₜ[ℤ] b) =
      pull (ContinuousMap.fst : C(X × Y, X)) a * pull (ContinuousMap.snd : C(X × Y, Y)) b := rfl

/-- The external product agrees with the Kronecker product of pulled-back projections. -/
theorem externalProduct_toK {N M : ℕ} (P : Proj X N) (Q : Proj Y M) :
    externalProduct X Y (P.toK ⊗ₜ[ℤ] Q.toK) =
      ((P.comp (ContinuousMap.fst : C(X × Y, X))).kron
        (Q.comp (ContinuousMap.snd : C(X × Y, Y)))).toK := by
  rw [externalProduct_tmul, pull_toK, pull_toK, Proj.toK_kron]

@[simp]
theorem externalProduct_tmul_one (a : K X) :
    externalProduct X Y (a ⊗ₜ[ℤ] (1 : K Y)) = pull (ContinuousMap.fst : C(X × Y, X)) a := by
  simp

@[simp]
theorem externalProduct_one_tmul (b : K Y) :
    externalProduct X Y ((1 : K X) ⊗ₜ[ℤ] b) = pull (ContinuousMap.snd : C(X × Y, Y)) b := by
  simp

/-- Naturality of external products under continuous maps in both variables
(Atiyah, *K-Theory*, §2.2). -/
theorem externalProduct_natural (f : C(X', X)) (g : C(Y', Y))
    (t : K X ⊗[ℤ] K Y) :
    pull (f.prodMap g) (externalProduct X Y t) =
      externalProduct X' Y'
        (Algebra.TensorProduct.map (pull f).toIntAlgHom (pull g).toIntAlgHom t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
      simp only [externalProduct_tmul, map_mul, Algebra.TensorProduct.map_tmul,
        RingHom.toIntAlgHom_apply]
      congr 1
      · change ((pull (f.prodMap g)).comp (pull (ContinuousMap.fst : C(X × Y, X)))) a =
          ((pull (ContinuousMap.fst : C(X' × Y', X'))).comp (pull f)) a
        rw [← pull_comp, ← pull_comp]
        rfl
      · change ((pull (f.prodMap g)).comp (pull (ContinuousMap.snd : C(X × Y, Y)))) b =
          ((pull (ContinuousMap.snd : C(X' × Y', Y'))).comp (pull g)) b
        rw [← pull_comp, ← pull_comp]
        rfl
  | add a b ha hb => simp only [map_add, ha, hb]

end TopComb.KTheory
