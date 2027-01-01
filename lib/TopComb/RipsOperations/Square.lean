module

public import TopComb.OperationStability.Modules
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Cohomology
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic

/-!
# The Steenrod square on degree one

The witness for the second assertion of Theorem D of arXiv:2503.17130 is
`Sq¹` acting on `H¹`, i.e. the mod-two cup square.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open TopComb.OperationStability
open scoped Classical

namespace TopComb.RipsOperations

/-- Mod-two coefficients. -/
abbrev F₂ := ZMod 2

/-- Product of two degree-one classes. -/
abbrev cup (X : TopCat.{0}) : H F₂ 1 X →ₗ[F₂] H F₂ 1 X →ₗ[F₂] H F₂ 2 X :=
  X.singularCup F₂ (λ_ (𝟙_ (ModuleCat F₂))).inv (λ_ (𝟙_ (ModuleCat F₂))).hom 1 1 2 rfl

/-- The mod-two cup square is linear. -/
def square (X : TopCat.{0}) : H F₂ 1 X →ₗ[F₂] H F₂ 2 X where
  toFun a := cup X a a
  map_add' a b := by
    have h : cup X b a = -cup X a b := by
      have he := X.singularCup_gradedComm_tensorUnit F₂
        (μ := (λ_ (𝟙_ (ModuleCat F₂))).hom) (by
          rw [braiding_tensorUnit_left, ← unitors_inv_equal, Category.assoc,
            Iso.inv_hom_id, Category.comp_id]) (p := 1)
        (q := 1) (n := 2) rfl a b
      simpa only [Nat.one_mul, pow_one, neg_one_smul] using he
    simp only [map_add, LinearMap.add_apply, h]
    abel
  map_smul' c a := by
    have hc : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
    rcases hc c with rfl | rfl <;> simp

/-- `Sq¹` in the bidegree `(1,2)` used in Theorem D. -/
def sqOne : Operation F₂ 1 2 where
  app X _ := ModuleCat.ofHom (square X)
  naturality _ _ f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact TopCat.singularCup_naturality f F₂ (λ_ (𝟙_ (ModuleCat F₂))).inv
      (λ_ (𝟙_ (ModuleCat F₂))).hom 1 1 2 rfl a a

theorem square_pull {X Y : TopCat.{0}} (f : X ⟶ Y) (a : H F₂ 1 Y) :
    square X (pull F₂ 1 f a) = pull F₂ 2 f (square Y a) :=
  TopCat.singularCup_naturality f F₂ (λ_ (𝟙_ (ModuleCat F₂))).inv
    (λ_ (𝟙_ (ModuleCat F₂))).hom 1 1 2 rfl a a

theorem square_sphere (n : ℕ) (a : H F₂ 1 (TopCat.sphere n)) :
    square (TopCat.sphere n) a = 0 := by
  by_cases h : 1 = n
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (isZero_singularCohomology_topCatSphere_of_ne F₂ (ModuleCat.of F₂ F₂) n 1 (by omega))
    exact Subsingleton.elim _ _
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (isZero_singularCohomology_topCatSphere_of_ne F₂ (ModuleCat.of F₂ F₂) n 0 h)
    rw [Subsingleton.elim a 0, map_zero]

theorem square_projective {n : ℕ} (hn : 2 ≤ n) :
    ∃ a : H F₂ 1 (TopCat.of (RealProjectiveSpace n)), square _ a ≠ 0 := by
  have hp : 0 < Module.finrank F₂ (H F₂ 1 (TopCat.of (RealProjectiveSpace n))) := by
    rw [RealProjectiveSpace.finrank_singularCohomology_of_two_eq_zero (by decide) 1,
      ite_eq_left (by omega)]
    exact Nat.one_pos
  have : Nontrivial (H F₂ 1 (TopCat.of (RealProjectiveSpace n))) :=
    Module.nontrivial_of_finrank_pos hp
  obtain ⟨a, ha⟩ := exists_ne (0 : H F₂ 1 (TopCat.of (RealProjectiveSpace n)))
  exact ⟨a, fun h => ha ((RealProjectiveSpace.singularCup_self_eq_zero_iff hn).mp h)⟩

end TopComb.RipsOperations
