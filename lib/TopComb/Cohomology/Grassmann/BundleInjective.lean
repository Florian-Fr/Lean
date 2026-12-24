module

public import TopComb.Cohomology.Grassmann.BundleInjectiveProduct
public import TopComb.Cohomology.Grassmann.BundleInjectiveSource
import TopComb.Cohomology.LerayHirschProduct

public section

/-!
# Leray–Hirsch and injective pullback for projective bundles

Let `f : E → B` be a real projective bundle and let `w ∈ H¹(E; 𝔽₂)` restrict on every fibre to the
antipodal class. The powers of `w` form a basis over the cohomology of the base, by the
Leray–Hirsch theorem for local products (`TopComb.bijective_absLerayHirsch_of_localProduct`):
over an open subset of a chart the bundle is a product, on whose fibres the powers of `w` restrict
to those of the antipodal class. Pullback is the inclusion of the summand of fibre degree zero.

See Hatcher, *Algebraic Topology*, §4.D, Theorem 4D.1.
-/

noncomputable section
open CategoryTheory Set
open TopComb.Height TopComb.Examples
open TopComb.Postnikov (pull)
namespace TopComb.Geometry
open TopComb.Geometry.Bundle

namespace Bundle

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

private theorem lh_eq (f : C(E,B)) (d : ℕ) (w : H E 1) (n : ℕ) :
    ⇑(lh f d w n) = absLerayHirsch R (TopCat.of E) (TopCat.ofHom f)
        (fun p (_ : Index d p) => mono w p) n ∘
      DirectSum.linearEquivFunOnFintype F (J d n) (fun j => graded B j.1.1.2) := by
  classical
  funext a
  induction a using source_induction with
  | zero => simp only [map_zero, Function.comp_apply]
  | add x y hx hy => simp only [map_add, Function.comp_apply, hx, hy]
  | of_single p q h i a =>
    rw [lh_single, Function.comp_apply, DirectSum.linearEquivFunOnFintype_lof]
    exact ((absLerayHirsch_single R (TopCat.of E) (TopCat.ofHom f)
      (fun p (_ : Index d p) => mono w p) ⟨⟨(p, q), h⟩, i⟩ a).trans (singularCup_rho _ _ _)).symm

/-- A product chart restricts to a subset of the base. -/
private theorem exists_restrict_chart {f : C(E,B)} {d : ℕ} {U V : Set B} (hVU : V ⊆ U)
    (e : (↥U × RP d) ≃ₜ ↥(f ⁻¹' U)) (he : ∀ z, f (e z).val = z.1.val) :
    ∃ a : (↥V × RP d) ≃ₜ ↥(f ⁻¹' V),
      ∀ z, (a z).val = (e (ContinuousMap.inclusion hVU z.1, z.2)).val := by
  let i : C(V,U) := ContinuousMap.inclusion hVU
  let j : C(f ⁻¹' V, f ⁻¹' U) := ContinuousMap.inclusion (preimage_mono hVU)
  refine ⟨
    { toFun := fun z => ⟨(e (i z.1, z.2)).val, by
        change f _ ∈ V
        rw [he]
        exact z.1.property⟩
      invFun := fun z => (f.restrictPreimage V z, (e.symm (j z)).2)
      left_inv := fun z => Prod.ext (Subtype.ext (he (i z.1, z.2)))
        (congrArg (@Prod.snd ↥U (RP d)) (e.symm_apply_apply (i z.1, z.2)))
      right_inv := by
        intro z
        have hf : i (f.restrictPreimage V z) = (e.symm (j z)).1 := by
          apply Subtype.ext
          rw [← he, e.apply_symm_apply]
          rfl
        apply Subtype.ext
        change (e (i (f.restrictPreimage V z), (e.symm (j z)).2)).val = z.val
        rw [hf, Prod.mk.eta, e.apply_symm_apply]
        rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun _ => rfl⟩

/-- **Powers of the fibre generator give the Leray–Hirsch isomorphism** of a real projective
bundle, over an arbitrary base. -/
theorem bijective_lh (f : C(E,B)) (d : ℕ) (w : H E 1)
    (h : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ e : (↥U × RP d) ≃ₜ ↥(f ⁻¹' U), (∀ z, f (e z).val = z.1.val) ∧
        ∀ x : U, pull (⟨fun y : RP d => (e (x,y)).val, by fun_prop⟩ : C(RP d,E))
          R 1 w = antipodalClass d) (n : ℕ) : Function.Bijective (lh f d w n) := by
  rw [lh_eq]
  refine Function.Bijective.comp ?_ (LinearEquiv.bijective _)
  choose U ho hb e he hw using h
  refine bijective_absLerayHirsch_of_localProduct (TopCat.ofHom f) (TopCat.of (RP d)) _
    (finite_cohomology d) ho (iUnion_eq_univ_iff.2 fun b => ⟨b, hb b⟩) ?_ n
  rintro S - ⟨b, hS⟩
  obtain ⟨a, ha⟩ := exists_restrict_chart hS (e b) (he b)
  refine ⟨TopCat.of S, (TopCat.isoOfHomeo a).hom, 𝟙 _, inferInstance, inferInstance,
    TopCat.ext fun z => Subtype.ext ?_, fun x p => ?_⟩
  · exact (congrArg (⇑f) (ha z)).trans (he b _)
  let g : C(RP d, E) := ⟨fun y => (e b (ContinuousMap.inclusion hS x, y)).val, by fun_prop⟩
  have hg : TopCat.prodFiberInclusion (TopCat.of S) (TopCat.of (RP d)) x ≫
      (TopCat.isoOfHomeo a).hom ≫ TopCat.ofHom (ContinuousMap.subtypeVal _) = TopCat.ofHom g :=
    TopCat.ext fun y => by
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
        TopCat.prodFiberInclusion_apply]
      exact ha (x, y)
  rw [hg]
  change LinearIndependent F (fun _ : Index d p => pull g R p (mono w p)) ∧
    ⊤ ≤ Submodule.span F (Set.range fun _ : Index d p => pull g R p (mono w p))
  rw [pull_mono, show pull g R 1 w = antipodalClass d from hw b _]
  exact powers_basis d p

end Bundle

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
  (f : C(E,B)) (d : ℕ) (w : H E 1)

/-- Powers of the fibre generator give the Leray–Hirsch isomorphism over a compact base. -/
theorem projective_leray_hirsch [CompactSpace B]
    (h : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ e : (↥U × RP d) ≃ₜ ↥(f ⁻¹' U), (∀ z, f (e z).val = z.1.val) ∧
        ∀ x : U, pull (⟨fun y : RP d => (e (x,y)).val, by fun_prop⟩ : C(RP d,E))
          R 1 w = antipodalClass d) (n : ℕ) : Function.Bijective (lh f d w n) :=
  bijective_lh f d w h n

/-- Pullback along a real projective bundle is injective if the antipodal class
of the fibres extends to the total space. -/
theorem projective_pull_injective [CompactSpace B]
    (h : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ e : (↥U × RP d) ≃ₜ ↥(f ⁻¹' U), (∀ z, f (e z).val = z.1.val) ∧
        ∀ x : U, pull (⟨fun y : RP d => (e (x,y)).val, by fun_prop⟩ : C(RP d,E))
          R 1 w = antipodalClass d) (n : ℕ) : Function.Injective (pull f R n) := by
  let i : Index d 0 := ⟨(), Nat.zero_le d⟩
  have hh (x : H B n) : lh f d w n (single (zero_add n) i x) = pull f R n x := by
    rw [lh_single]
    exact cup_one_right _ _
  intro x y hxy
  have he := (projective_leray_hirsch f d w h n).1
    ((hh x).trans (hxy.trans (hh y).symm))
  rw [← single_self (zero_add n) i x, he, single_self]

end TopComb.Geometry
