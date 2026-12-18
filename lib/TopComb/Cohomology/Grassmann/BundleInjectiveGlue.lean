module

public import TopComb.Cohomology.Grassmann.BundleInjectiveSource

@[expose] public section

/-!
# Gluing the Leray–Hirsch isomorphism

Compare Mayer–Vietoris on the base, summed over the fibre degrees, to
Mayer–Vietoris on the total space. Naturality and compatibility with the cup
product give a morphism of exact sequences. The five lemma then glues the
isomorphism across two open sets and their intersection.
-/

noncomputable section
open CategoryTheory Set
open TopComb.Height
open TopComb.Postnikov (pull pull_comp)
namespace TopComb.Geometry.Bundle

variable {B E : Type} [TopologicalSpace B] [TopologicalSpace E]
  (f : C(E,B)) (d : ℕ) (w : H E 1) {U V : Set B} {n : ℕ}

/-- Leray–Hirsch for the restriction to a subset of the base. -/
abbrev lhOn (U : Set B) (m : ℕ) :=
  lh (f.restrictPreimage U) d (pull (ContinuousMap.subtypeVal (f ⁻¹' U)) R 1 w) m

theorem pull_lhOn (U : Set B) (x : Source B d n) :
    pull (ContinuousMap.subtypeVal (f ⁻¹' U)) R n (lh f d w n x) =
      lhOn f d w U n (res (ContinuousMap.subtypeVal U) d n x) :=
  pull_lh f (f.restrictPreimage U) (ContinuousMap.subtypeVal U)
    (ContinuousMap.subtypeVal (f ⁻¹' U)) rfl w x

theorem lhOn_restrict (h : U ⊆ V) (x : Source V d n) :
    pull (ContinuousMap.inclusion (preimage_mono (f := f) h)) R n (lhOn f d w V n x) =
      lhOn f d w U n (res (ContinuousMap.inclusion h) d n x) := by
  unfold lhOn
  rw [pull_lh (f.restrictPreimage V) (f.restrictPreimage U) (ContinuousMap.inclusion h)
    (ContinuousMap.inclusion (preimage_mono (f := f) h)) rfl, ← pull_comp]
  rfl

variable (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = univ)

include hc in
theorem preimage_cover : f ⁻¹' U ∪ f ⁻¹' V = univ := by
  rw [← preimage_union, hc, preimage_univ]

theorem pull_delta (x : H ↥(U ∩ V) n) :
    pull f R (n+1) (delta hU hV hc n x) =
      delta (hU.preimage f.continuous) (hV.preimage f.continuous) (preimage_cover f hc) n
        (pull (f.restrictPreimage (U ∩ V)) R n x) :=
  ConcreteCategory.congr_hom
    (TopCat.singularCohomologyMayerVietorisδ_naturality R F R
      (X := TopCat.of E) (Y := TopCat.of B) (hU.preimage f.continuous)
      (hV.preimage f.continuous) (preimage_cover f hc) hU hV hc (TopCat.ofHom f)
      (fun _ h => h) (fun _ h => h) n (n+1) rfl) x

theorem delta_lhOn (x : Source ↥(U ∩ V) d n) :
    delta (hU.preimage f.continuous) (hV.preimage f.continuous) (preimage_cover f hc) n
      (lhOn f d w (U ∩ V) n x) = lh f d w (n+1) (deltaS hU hV hc d n x) := by
  induction x using source_induction with
  | zero => erw [map_zero, map_zero]
  | add a b ha hb => erw [map_add, map_add, map_add, map_add, ha, hb]
  | of_single p q h i a =>
    unfold lhOn
    rw [lh_single, deltaS_single, lh_single, pull_delta, ← pull_mono]
    exact delta_cup (hU.preimage f.continuous) (hV.preimage f.continuous)
      (preimage_cover f hc) (by omega) (by omega) _ (mono w p)

variable (hu : ∀ m, Function.Bijective (lhOn f d w U m))
  (hv : ∀ m, Function.Bijective (lhOn f d w V m))
  (hi : ∀ m, Function.Bijective (lhOn f d w (U ∩ V) m))

include hu hv hi hU hV hc

private theorem lh_injective (m : ℕ) : Function.Injective (lh f d w m) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have ha : res (ContinuousMap.subtypeVal U) d m x = 0 := by
    apply (hu m).1
    rw [← pull_lhOn, hx, map_zero, map_zero]
  have hb : res (ContinuousMap.subtypeVal V) d m x = 0 := by
    apply (hv m).1
    rw [← pull_lhOn, hx, map_zero, map_zero]
  cases m with
  | zero => exact zero_of_res_zero hU hV hc x ha hb
  | succ m =>
    obtain ⟨y, rfl⟩ := exists_deltaS hU hV hc x ha hb
    rw [← delta_lhOn] at hx
    obtain ⟨a, b, hab⟩ := of_delta_zero (hU.preimage f.continuous)
      (hV.preimage f.continuous) (preimage_cover f hc) _ hx
    obtain ⟨a', rfl⟩ := (hu m).2 a
    obtain ⟨b', rfl⟩ := (hv m).2 b
    have hy : res (ContinuousMap.inclusion inter_subset_left) d m a' -
        res (ContinuousMap.inclusion inter_subset_right) d m b' = y := by
      apply (hi m).1
      rw [map_sub, ← lhOn_restrict, ← lhOn_restrict]
      exact hab
    rw [← hy, deltaS_sub]

private theorem lh_surjective (m : ℕ) : Function.Surjective (lh f d w m) := by
  intro x
  obtain ⟨a, ha⟩ := (hu m).2 (pull (ContinuousMap.subtypeVal (f ⁻¹' U)) R m x)
  obtain ⟨b, hb⟩ := (hv m).2 (pull (ContinuousMap.subtypeVal (f ⁻¹' V)) R m x)
  have hab : res (ContinuousMap.inclusion inter_subset_left) d m a =
      res (ContinuousMap.inclusion inter_subset_right) d m b := by
    apply (hi m).1
    rw [← lhOn_restrict, ← lhOn_restrict, ha, hb, ← pull_comp, ← pull_comp]
    rfl
  obtain ⟨z, hza, hzb⟩ := extendS hU hV hc a b hab
  have h₁ : pull (ContinuousMap.subtypeVal (f ⁻¹' U)) R m (x - lh f d w m z) = 0 := by
    rw [map_sub, pull_lhOn, hza, ha, sub_self]
  have h₂ : pull (ContinuousMap.subtypeVal (f ⁻¹' V)) R m (x - lh f d w m z) = 0 := by
    rw [map_sub, pull_lhOn, hzb, hb, sub_self]
  cases m with
  | zero =>
    exact ⟨z, (sub_eq_zero.mp (zero_of_restrict_zero (hU.preimage f.continuous)
      (hV.preimage f.continuous) (preimage_cover f hc) _ h₁ h₂)).symm⟩
  | succ m =>
    obtain ⟨y, hy⟩ := exists_delta (hU.preimage f.continuous)
      (hV.preimage f.continuous) (preimage_cover f hc) _ h₁ h₂
    obtain ⟨c, rfl⟩ := (hi m).2 y
    refine ⟨deltaS hU hV hc d m c + z, ?_⟩
    rw [map_add, ← delta_lhOn, hy, sub_add_cancel]

theorem lh_glue (m : ℕ) : Function.Bijective (lh f d w m) :=
  ⟨lh_injective f d w hU hV hc hu hv hi m, lh_surjective f d w hU hV hc hu hv hi m⟩

end TopComb.Geometry.Bundle
