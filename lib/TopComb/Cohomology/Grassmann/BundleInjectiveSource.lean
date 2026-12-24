module

public import TopComb.Cohomology.Grassmann.BundleInjectiveBasic

@[expose] public section

/-!
# The source of the Leray–Hirsch map of a real projective bundle

Induction on the generators, pullback of the coefficients, and naturality of the Leray–Hirsch map
under maps of bundles.
-/

noncomputable section
open CategoryTheory MonoidalCategory
open scoped DirectSum
open TopComb.Height
open TopComb.Postnikov (pull pull_comp)
namespace TopComb.Geometry.Bundle

variable {B B' E E' : Type} [TopologicalSpace B] [TopologicalSpace B']
  [TopologicalSpace E] [TopologicalSpace E'] {d n : ℕ}

theorem pull_cup (f : C(E,B)) {p q n : ℕ} (h : p + q = n) (a : H B p) (b : H B q) :
    pull f R n (cup h a b) = cup h (pull f R p a) (pull f R q b) :=
  (TopCat.singularCup_naturality (TopCat.ofHom f) F (λ_ R).inv (λ_ R).hom p q n h a b).symm

theorem source_induction {motive : Source B d n → Prop} (x : Source B d n)
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x+y))
    (of_single : ∀ p q (h : p+q=n) (i : Index d p) a, motive (single h i a)) :
    motive x := by
  induction x using DirectSum.induction_on with
  | zero => exact zero
  | add a b ha hb => exact add a b ha hb
  | of i a =>
    obtain ⟨⟨⟨p,q⟩, h⟩, j⟩ := i
    exact of_single p q h j a

/-- Componentwise pullback. -/
def res (g : C(B',B)) (d n : ℕ) : Source B d n →ₗ[F] Source B' d n :=
  DirectSum.lmap (fun j : J d n => (pull g R j.1.1.2).hom)

theorem res_apply (g : C(B',B)) (x : Source B d n) (i : J d n) :
    res g d n x i = pull g R i.1.1.2 (x i) :=
  DirectSum.lmap_apply _ _ _

theorem res_single (g : C(B',B)) {p q : ℕ} (h : p+q=n) (i : Index d p) (a : H B q) :
    res g d n (single h i a) = single h i (pull g R q a) :=
  DirectSum.lmap_lof _ _ _

theorem pull_lh (f : C(E,B)) (f' : C(E',B')) (g : C(B',B)) (k : C(E',E))
    (hfg : f.comp k = g.comp f') (w : H E 1) (x : Source B d n) :
    pull k R n (lh f d w n x) = lh f' d (pull k R 1 w) n (res g d n x) := by
  induction x using source_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | of_single p q h i a =>
    rw [lh_single, pull_cup, ← pull_comp, hfg, pull_comp, pull_mono, res_single, lh_single]

theorem single_self {p q : ℕ} (h : p+q=n) (i : Index d p) (a : H B q) :
    single h i a ⟨⟨(p,q), h⟩, i⟩ = a :=
  DirectSum.of_eq_same _ _

end TopComb.Geometry.Bundle
