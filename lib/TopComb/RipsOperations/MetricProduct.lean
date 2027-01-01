module

public import TopComb.RipsOperations.Marginal
public import TauCeti.AlgebraicTopology.Cohomology.Kunneth

/-!
# Rips complexes of products in the sup metric

The metric comparison of §3.5.4 of arXiv:2503.17130 uses the two projections.
Both the cohomology isomorphism and its naturality hold without a local
finiteness or finite type hypothesis.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex CategoryTheory MonoidalCategory
open TopComb.OperationStability TopComb.Persistence
open scoped Classical

universe u

namespace TopComb.RipsOperations

variable (X Y : Type u) [MetricSpace X] [MetricSpace Y]

theorem short_fst : Short (Prod.fst : X × Y → X) := fun _ _ => le_max_left _ _

theorem short_snd : Short (Prod.snd : X × Y → Y) := fun _ _ => le_max_right _ _

/-- Pairing vertices also works at a nonpositive scale, with empty sets on both sides. -/
def vertexPair (r : ℝ) :
    vertexSet (strictRips X r) × vertexSet (strictRips Y r) ≃
      vertexSet (strictRips (X × Y) r) where
  toFun z := ⟨(z.1.val, z.2.val), Finset.singleton_nonempty _, by
    have h := z.1.property.2 z.1.val (Finset.mem_singleton_self _) z.1.val
      (Finset.mem_singleton_self _)
    rw [dist_self] at h
    simp [h]⟩
  invFun z :=
    (onVerticesMap _ ((short_fst X Y).faces (le_refl r)) z,
      onVerticesMap _ ((short_snd X Y).faces (le_refl r)) z)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every box of faces spans a simplex, by the max formula for the distance. -/
def ripsBox (r : ℝ) :
    Box (onVertices (strictRips X r)) (onVertices (strictRips Y r))
      (onVertices (strictRips (X × Y) r)) where
  pair := vertexPair X Y r
  left := onVerticesMap _ ((short_fst X Y).faces (le_refl r))
  right := onVerticesMap _ ((short_snd X Y).faces (le_refl r))
  fst _ := rfl
  snd _ := rfl
  face := by
    let : DecidableEq (X × Y) := fun _ _ => Classical.propDecidable _
    let : DecidableEq (vertexSet (strictRips (X × Y) r)) := fun _ _ =>
      Classical.propDecidable _
    intro s hs t ht
    have h := mem_onVertices.mp hs
    have h' := mem_onVertices.mp ht
    apply mem_onVertices.mpr
    rw [Finset.image_image]
    refine ⟨(Finset.Nonempty.product (Finset.image_nonempty.mp h.1)
      (Finset.image_nonempty.mp h'.1)).image _, ?_⟩
    intro p hp q hq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨ha, ha'⟩ := Finset.mem_product.mp ha
    obtain ⟨hb, hb'⟩ := Finset.mem_product.mp hb
    exact max_lt (h.2 _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb))
      (h'.2 _ (Finset.mem_image_of_mem _ ha') _ (Finset.mem_image_of_mem _ hb'))

/-- Projection of the product Rips realization to the product of Rips realizations. -/
def projections (r : ℝ) :
    (openRips (X × Y)).obj r ⟶ (openRips X).obj r ⊗ (openRips Y).obj r :=
  TopCat.ofHom (ripsBox X Y r).marginal

theorem projections_iso (k : Type u) [Field k] (r : ℝ) (n : ℕ) :
    IsIso (pull k n (projections X Y r)) :=
  (ripsBox X Y r).marginal_iso k n

theorem projections_natural {r s : ℝ} (h : r ≤ s) :
    (openRips (X × Y)).map (homOfLE h) ≫ projections X Y s =
      projections X Y r ≫ ((openRips X).map (homOfLE h) ⊗ₘ (openRips Y).map (homOfLE h)) := by
  have he {Z : Type u} [MetricSpace Z] (f : X × Y → Z) (hf : Short f) :
      (openRips (X × Y)).map (homOfLE h) ≫ lift f hf (le_refl s) =
        lift f hf (le_refl r) ≫ (openRips Z).map (homOfLE h) :=
    (lift_comp short_id hf hf rfl h (le_refl s)).trans
      (lift_comp hf short_id hf rfl (le_refl r) h).symm
  apply TopCat.ext
  intro z
  apply Prod.ext
  · exact ConcreteCategory.congr_hom (he _ (short_fst X Y)) z
  · exact ConcreteCategory.congr_hom (he _ (short_snd X Y)) z

end TopComb.RipsOperations
