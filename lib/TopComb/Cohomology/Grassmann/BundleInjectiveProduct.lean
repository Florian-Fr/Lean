module

public import TopComb.Cohomology.Grassmann.BundleInjectiveBasic
public import TopComb.Cohomology.Projective.Detection
import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.FiberwiseBasis

public section

/-!
# Projective bundles over a trivializing open set

On a product with real projective space, a class restricting to the antipodal
class on each fibre provides a Leray–Hirsch basis by taking its cup powers.
-/

noncomputable section

open CategoryTheory AlgebraicTopology TauCeti
open TopComb.Height TopComb.Examples
open TopComb.Postnikov (pull)

namespace TopComb.Geometry.Bundle

private theorem finite_homology (d p : ℕ) :
    Module.Finite F (((singularHomologyFunctor (ModuleCat.{0} F) p).obj R).obj
      (TopCat.of (RP d))) := by
  rcases le_or_gt p d with hp | hp
  · have hd := RealProjectiveSpace.finrank_singularHomology_of_two_eq_zero
      (N := d) (R := F) (by decide) p
    rw [ite_eq_left hp] at hd
    exact Module.finite_of_finrank_eq_succ hd
  · have := ModuleCat.subsingleton_of_isZero
      (RealProjectiveSpace.isZero_singularHomology_of_lt F hp)
    infer_instance

private theorem powers_basis (d p : ℕ) :
    LinearIndependent F (fun _ : Index d p => mono (antipodalClass d) p) ∧
      ⊤ ≤ Submodule.span F (Set.range fun _ : Index d p => mono (antipodalClass d) p) := by
  have hne (hp : p ≤ d) : mono (antipodalClass d) p ≠ 0 := by
    cases p with
    | zero => exact Height.one_ne_zero
    | succ j => exact (antipodal_power_iff d j).2 hp
  refine ⟨(linearIndependent_subsingleton_index_iff _).2 fun i => hne i.property, ?_⟩
  intro x _
  rcases le_or_gt p d with hp | hp
  · have hd : Module.finrank F (H (RP d) p) = 1 := by
      simpa only [ite_eq_left hp] using RealProjectiveSpace.finrank_singularCohomology_of_two_eq_zero
        (N := d) (k := F) (by decide) p
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' (K := F) _ (hne hp)).1 hd x
    rw [← ha]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(), hp⟩, rfl⟩)
  · have := RealProjectiveSpace.subsingleton_singularCohomology_of_lt (N := d) (k := F)
      (.inl (by decide)) R hp
    rw [Subsingleton.elim x 0]
    exact Submodule.zero_mem _

/-- The Leray–Hirsch map of a product is bijective when the degree-one class
restricts to the antipodal class on every fibre. -/
theorem lh_product {B : Type} [TopologicalSpace B] (d : ℕ) (w : H (B × RP d) 1)
    (hw : ∀ x : B, pull (⟨fun y : RP d => (x,y), by fun_prop⟩ : C(RP d, B × RP d))
      R 1 w = antipodalClass d) (n : ℕ) :
    Function.Bijective (lh (ContinuousMap.fst : C(B × RP d, B)) d w n) := by
  have heq : lh (ContinuousMap.fst : C(B × RP d, B)) d w n =
      TopCat.lerayHirschProdOfClasses (k := F) (TopCat.of B) (TopCat.of (RP d))
        (ι := Index d) n (fun p _ => mono w p) := by
    refine DirectSum.linearMap_ext F fun ⟨⟨⟨p, q⟩, h⟩, i⟩ => LinearMap.ext fun a => ?_
    exact (lh_single (B := B) (d := d) ContinuousMap.fst w (p := p) (q := q) h i a).trans
      (TopCat.lerayHirschProdOfClasses_lof (k := F) (TopCat.of B) (TopCat.of (RP d))
        (ι := Index d) n (fun s _ => mono w s) p q h i a).symm
  rw [heq]
  refine TopCat.lerayHirschProdOfClasses_bijective (k := F) (TopCat.of B)
    (F := TopCat.of (RP d)) (ι := Index d) n (fun p _ => mono w p)
    (fun _ _ => inferInstance) (fun p _ => finite_homology d p) ?_
  intro x p
  let f : C(RP d, B × RP d) := ⟨fun y => (x,y), by fun_prop⟩
  have hf : TopCat.prodFiberInclusion (TopCat.of B) (TopCat.of (RP d)) x =
      TopCat.ofHom f := by
    apply TopCat.ext
    intro y
    exact TopCat.prodFiberInclusion_apply _ _ _ _
  erw [hf]
  change LinearIndependent F (fun _ : Index d p => pull f R p (mono w p)) ∧
    ⊤ ≤ Submodule.span F (Set.range fun _ : Index d p => pull f R p (mono w p))
  have hx : pull f R 1 w = antipodalClass d := hw x
  rw [pull_mono, hx]
  exact powers_basis d p

end TopComb.Geometry.Bundle
