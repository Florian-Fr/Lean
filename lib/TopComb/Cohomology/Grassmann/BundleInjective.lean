module

public import TopComb.Cohomology.Grassmann.BundleInjectiveGlue
public import TopComb.Cohomology.Grassmann.BundleInjectiveCover

public section

/-!
# Leray–Hirsch and injective pullback for projective bundles

Let `f : E → B` be a real projective bundle over a compact base and let
`w ∈ H¹(E; 𝔽₂)` restrict on every fibre to the antipodal class. The powers of
`w` form a basis over the cohomology of the base by the Leray–Hirsch theorem,
proved by Mayer–Vietoris induction over a finite trivializing cover. Pullback
is the inclusion of the summand of fibre degree zero.

See Hatcher, *Algebraic Topology*, §4.D, Theorem 4D.1.
-/

noncomputable section
open CategoryTheory
open TopComb.Height TopComb.Examples
open TopComb.Postnikov (pull pull_comp pull_id)
namespace TopComb.Geometry
open TopComb.Geometry.Bundle

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
  (f : C(E,B)) (d : ℕ) (w : H E 1)

private theorem lh_local (h : Local f d w) (n : ℕ) :
    Function.Bijective (lh f d w n) := by
  obtain ⟨e, he, hw⟩ := h
  let k : C(B × RP d, E) := ⟨e, e.continuous⟩
  let s : C(E, B × RP d) := ⟨e.symm, e.symm.continuous⟩
  have hk : Function.Injective (pull k R n) := by
    refine Function.LeftInverse.injective (g := pull s R n) ?_
    intro a
    have hk' : k.comp s = ContinuousMap.id E :=
      ContinuousMap.ext fun x => e.apply_symm_apply x
    rw [← pull_comp, hk', pull_id]
  have hfk : f.comp k = (ContinuousMap.id B).comp ContinuousMap.fst :=
    ContinuousMap.ext he
  have hprod := lh_product (B := B) d (pull k R 1 w)
    (by intro x; rw [← pull_comp]; exact hw x) n
  have hmap (a : Source B d n) : pull k R n (lh f d w n a) =
      lh ContinuousMap.fst d (pull k R 1 w) n a := by
    have ha : res (ContinuousMap.id B) d n a = a :=
      DirectSum.ext fun i => (res_apply _ _ _).trans (pull_id _)
    rw [pull_lh f _ _ _ hfk, ha]
  constructor
  · intro a b hab
    apply hprod.1
    rw [← hmap, ← hmap, hab]
  · intro b
    obtain ⟨a, ha⟩ := hprod.2 (pull k R n b)
    exact ⟨a, hk ((hmap a).trans ha)⟩

variable [CompactSpace B]
  (h : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
    ∃ e : (↥U × RP d) ≃ₜ ↥(f ⁻¹' U), (∀ z, f (e z).val = z.1.val) ∧
      ∀ x : U, pull (⟨fun y : RP d => (e (x,y)).val, by fun_prop⟩ : C(RP d,E))
        R 1 w = antipodalClass d)

include h

/-- Powers of the fibre generator give the Leray–Hirsch isomorphism over a compact base. -/
theorem projective_leray_hirsch (n : ℕ) : Function.Bijective (lh f d w n) := by
  refine cover_induction (fun f d w => ∀ m, Function.Bijective (lh f d w m))
    (fun f d w => lh_local f d w) ?_ f d w h n
  exact fun f d w _ _ hU hV hc => lh_glue f d w hU hV hc

/-- Pullback along a real projective bundle is injective if the antipodal class
of the fibres extends to the total space. -/
theorem projective_pull_injective (n : ℕ) : Function.Injective (pull f R n) := by
  let i : Index d 0 := ⟨(), Nat.zero_le d⟩
  have hh (x : H B n) : lh f d w n (single (zero_add n) i x) = pull f R n x := by
    rw [lh_single]
    exact cup_one_right _ _
  intro x y hxy
  have he := (projective_leray_hirsch f d w h n).1
    ((hh x).trans (hxy.trans (hh y).symm))
  rw [← single_self (zero_add n) i x, he, single_self]

end TopComb.Geometry
