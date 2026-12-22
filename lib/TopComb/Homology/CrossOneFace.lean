module

public import TopComb.Homology.CrossAbsolute

/-!
# Absolute boundary formulas

For two arbitrary pairs the boundary of their product lands in the
homology of the union of the faces. When one class comes from the ambient
space this is the inclusion of a single absolute cross product.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex
open TauCeti TauCeti.TopTriple

universe w v u

namespace TopComb.RelativeProduct

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {X Y : TopCat.{w}} (A : Set X) (B : Set Y)
  {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{w} C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  (R S : C)

variable [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight T)]
  [∀ T : C, (tensorLeft T).PreservesEpimorphisms]
  [∀ T : C, (tensorRight T).PreservesEpimorphisms]

/-- For the second class coming from `H_q(Y)`, only the left face contributes. -/
theorem cross_boundary_first (p q : ℕ) :
    (𝟙 ((TopPair.ofSubset A).singularHomology R (p + 1)) ⊗ₘ (TopPair.ofSubset B).singularHomologyπ S q)
      ≫ cross A B R S (p + 1) q (p + q + 1) (by omega) ≫
        (pair A B).singularHomologyδ (R ⊗ S) (p + q + 1) (p + q) rfl =
    ((TopPair.ofSubset A).singularHomologyδ R (p + 1) p rfl ⊗ₘ 𝟙 ((chains Y S).homology q)) ≫
      TopCat.singularHomologyCross (TopCat.of A) Y R S p q (p + q) rfl ≫
        homologyMap (push (leftFace A B) (R ⊗ S)) (p + q) := by
  obtain ⟨U, a, a', ha, h₁⟩ := exists_epi_relativeClass A R (ChainComplex.next_nat_succ p)
  let u := relativeClass A R (ChainComplex.next_nat_succ p) a a' ha
  let v := (chains Y S).homologyπ q
  have he : Epi (u ⊗ₘ v) := by
    rw [tensorHom_def]
    exact epi_comp ((tensorRight _).map u) ((tensorLeft _).map v)
  have hb : (0 : (chains Y S).cycles q ⟶ (chains (TopCat.of B) S).X
      ((ComplexShape.down ℕ).next q)) ≫ (push (TopPair.ofSubset B).map S).f _ =
      (chains Y S).iCycles q ≫ (chains Y S).d q _ := by
    erw [zero_comp, iCycles_d]
    rfl
  have hl := boundary_represents A B R S (ChainComplex.next_nat_succ p) rfl
    (show p + 1 + q = p + q + 1 by omega) a a' _ 0 ha hb
  erw [boundaryChain, productChain_zero_right, zero_comp, smul_zero, add_zero] at hl
  have hx := connecting_represents A R (ChainComplex.next_nat_succ p) a a' ha
  erw [connecting, dite_eq_left (rfl : p + 1 = p + 1)] at hx
  have hy : Represents (chains Y S) ((chains Y S).iCycles q) v :=
    ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩
  have hr := (absolute_represents R S rfl hx hy).map (push (leftFace A B) (R ⊗ S))
  apply (cancel_epi (u ⊗ₘ v)).mp
  erw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, Category.comp_id, ← Category.assoc _ _ (homologyMap _ _)]
  have hv := projected_class B S q _ rfl hb
  exact (congrArg (fun w ↦ (u ⊗ₘ w) ≫ _) hv).trans (hl.unique hr)

/-- For the first class coming from `H_p(X)`, only the signed right face contributes. -/
theorem cross_boundary_second (p q : ℕ) :
    ((TopPair.ofSubset A).singularHomologyπ R p ⊗ₘ 𝟙 ((TopPair.ofSubset B).singularHomology S (q + 1)))
      ≫ cross A B R S p (q + 1) (p + q + 1) rfl ≫
        (pair A B).singularHomologyδ (R ⊗ S) (p + q + 1) (p + q) rfl =
    (-1 : ℤ)^p • ((𝟙 ((chains X R).homology p) ⊗ₘ
      (TopPair.ofSubset B).singularHomologyδ S (q + 1) q rfl) ≫
        TopCat.singularHomologyCross X (TopCat.of B) R S p q (p + q) rfl ≫
          homologyMap (push (rightFace A B) (R ⊗ S)) (p + q)) := by
  obtain ⟨V, b, b', hb, h₂⟩ := exists_epi_relativeClass B S (ChainComplex.next_nat_succ q)
  let u := (chains X R).homologyπ p
  let v := relativeClass B S (ChainComplex.next_nat_succ q) b b' hb
  have he : Epi (u ⊗ₘ v) := by
    rw [tensorHom_def]
    exact epi_comp ((tensorRight _).map u) ((tensorLeft _).map v)
  have ha : (0 : (chains X R).cycles p ⟶ (chains (TopCat.of A) R).X
      ((ComplexShape.down ℕ).next p)) ≫ (push (TopPair.ofSubset A).map R).f _ =
      (chains X R).iCycles p ≫ (chains X R).d p _ := by
    erw [zero_comp, iCycles_d]
    rfl
  have hl := boundary_represents A B R S rfl (ChainComplex.next_nat_succ q)
    (show p + (q + 1) = p + q + 1 from rfl) _ 0 b b' ha hb
  erw [boundaryChain, productChain_zero_left, zero_comp, zero_add] at hl
  have hy := connecting_represents B S (ChainComplex.next_nat_succ q) b b' hb
  erw [connecting, dite_eq_left (rfl : q + 1 = q + 1)] at hy
  have hx : Represents (chains X R) ((chains X R).iCycles p) u :=
    ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩
  have hr := (absolute_represents R S rfl hx hy).map (push (rightFace A B) (R ⊗ S))
  apply (cancel_epi (u ⊗ₘ v)).mp
  erw [tensorHom_comp_tensorHom_assoc, Preadditive.comp_zsmul, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, Category.comp_id, ← Category.assoc _ _ (homologyMap _ _)]
  have hu := projected_class A R p _ rfl ha
  exact (congrArg (fun w ↦ (w ⊗ₘ v) ≫ _) hu).trans (hl.unique (hr.zsmul _))

end TopComb.RelativeProduct
