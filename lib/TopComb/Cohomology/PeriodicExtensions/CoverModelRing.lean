module

public import TopComb.Cohomology.PeriodicExtensions.CoverModel
public import TopComb.ClassifyingSpaces.Circle.CohomologyRing

/-!
# Invariant classes for a finite covering: cohomology rings

The maps of `TopComb.PeriodicExtensions.CoverModel` on the cohomology rings: the restriction
`resRing` and the action `actRing` are homomorphisms of algebras, `averageRing` is a left inverse
of the restriction which is linear over the cohomology ring of the base, and the composite of the
two is the mean of the action.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace TopComb.PeriodicExtensions.CoverModel

variable {p : ℕ} {Q : Type} [Group Q] {C B : Type} [TopologicalSpace C] [TopologicalSpace B]
  (D : CoverModel p Q C B)

/-- The restriction as a homomorphism of cohomology rings. -/
def resRing : CohomologyRing (ZMod p) (TopCat.of B) →ₐ[ZMod p]
    CohomologyRing (ZMod p) (TopCat.of C) := cohomologyRingMap (TopCat.ofHom D.map)

theorem resRing_of (n : ℕ) (x : CohomologyGroup (ZMod p) (TopCat.of B) n) :
    D.resRing (cohomologyOf n x) = cohomologyOf n (D.res n x) := cohomologyRingMap_of _ _ _

theorem act_unit (g : Q) :
    D.act g 0 (cohomologyOne (K := ZMod p) (X := TopCat.of C)) = cohomologyOne := by
  have h : D.res 0 (cohomologyOne (K := ZMod p) (X := TopCat.of B)) = cohomologyOne :=
    cohomologyMap_one (K := ZMod p) (TopCat.ofHom D.map)
  rw [← h]
  exact D.act_res g 0 _

/-- The action of `Q` on the cohomology ring. -/
def actRing (g : Q) : CohomologyRing (ZMod p) (TopCat.of C) →ₐ[ZMod p]
    CohomologyRing (ZMod p) (TopCat.of C) :=
  DirectSum.toAlgebra (ZMod p) (CohomologyGroup (ZMod p) (TopCat.of C))
    (fun n => cohomologyOf n ∘ₗ D.act g n)
    ((congrArg (cohomologyOf 0) (D.act_unit g)).trans cohomologyOf_one)
    fun {i j} a b => (congrArg (cohomologyOf (i + j)) (D.act_cup g i j (i + j) rfl a b)).trans
      (cohomologyOf_mul rfl _ _).symm

theorem actRing_of (g : Q) (n : ℕ) (x : CohomologyGroup (ZMod p) (TopCat.of C) n) :
    D.actRing g (cohomologyOf n x) = cohomologyOf n (D.act g n x) :=
  DirectSum.toModule_lof (ZMod p) (φ := fun n => cohomologyOf n ∘ₗ D.act g n) n x

theorem actRing_one (y : CohomologyRing (ZMod p) (TopCat.of C)) : D.actRing 1 y = y := by
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero]
  | of n y => exact (D.actRing_of 1 n y).trans (congrArg _ (D.act_one n y))
  | add x y hx hy => rw [map_add, hx, hy]

theorem actRing_res (g : Q) (x : CohomologyRing (ZMod p) (TopCat.of B)) :
    D.actRing g (D.resRing x) = D.resRing x := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of n x =>
    change D.actRing g (D.resRing (cohomologyOf n x)) = D.resRing (cohomologyOf n x)
    rw [resRing_of, actRing_of, act_res]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable [Fintype Q] [Invertible (Fintype.card Q : ZMod p)]

/-- The averaging map on the cohomology ring. -/
def averageRing : CohomologyRing (ZMod p) (TopCat.of C) →ₗ[ZMod p]
    CohomologyRing (ZMod p) (TopCat.of B) :=
  DirectSum.toModule (ZMod p) ℕ _ fun n => cohomologyOf n ∘ₗ D.average n

theorem averageRing_of (n : ℕ) (x : CohomologyGroup (ZMod p) (TopCat.of C) n) :
    D.averageRing (cohomologyOf n x) = cohomologyOf n (D.average n x) :=
  DirectSum.toModule_lof (ZMod p) n x

theorem averageRing_res (x : CohomologyRing (ZMod p) (TopCat.of B)) :
    D.averageRing (D.resRing x) = x := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of n x =>
    change D.averageRing (D.resRing (cohomologyOf n x)) = cohomologyOf n x
    rw [resRing_of, averageRing_of, average_res]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem res_averageRing (y : CohomologyRing (ZMod p) (TopCat.of C)) :
    D.resRing (D.averageRing y) = (Fintype.card Q : ZMod p)⁻¹ • ∑ g, D.actRing g y := by
  induction y using DirectSum.induction_on with
  | zero => simp only [map_zero, Finset.sum_const_zero, smul_zero]
  | of n y =>
    change D.resRing (D.averageRing (cohomologyOf n y)) = _ • ∑ g, D.actRing g (cohomologyOf n y)
    rw [averageRing_of, resRing_of, res_average, map_smul, map_sum]
    have hi : ⅟(Fintype.card Q : ZMod p) = (Fintype.card Q : ZMod p)⁻¹ :=
      (ZMod.inv_eq_of_mul_eq_one p _ _ (mul_invOf_self _)).symm
    rw [hi]
    exact congrArg _ (Finset.sum_congr rfl fun g _ => (D.actRing_of g n y).symm)
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, ← smul_add, ← Finset.sum_add_distrib]
    simp only [map_add]

theorem averageRing_mul (x : CohomologyRing (ZMod p) (TopCat.of B))
    (y : CohomologyRing (ZMod p) (TopCat.of C)) :
    D.averageRing (D.resRing x * y) = x * D.averageRing y := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero, zero_mul]
  | add x x' hx hx' => rw [map_add, add_mul, map_add, hx, hx', add_mul]
  | of n x =>
    change D.averageRing (D.resRing (cohomologyOf n x) * y) = cohomologyOf n x * D.averageRing y
    induction y using DirectSum.induction_on with
    | zero => simp only [map_zero, mul_zero]
    | add y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add]
    | of m y =>
      change D.averageRing (D.resRing (cohomologyOf n x) * cohomologyOf m y) =
        cohomologyOf n x * D.averageRing (cohomologyOf m y)
      rw [resRing_of, cohomologyOf_mul rfl, averageRing_of, averageRing_of, cohomologyOf_mul rfl]
      exact congrArg _ (D.average_cup n m (n + m) rfl x y)

end TopComb.PeriodicExtensions.CoverModel
