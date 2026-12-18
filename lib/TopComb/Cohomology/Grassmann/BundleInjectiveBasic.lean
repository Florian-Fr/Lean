module

public import TopComb.Cohomology.ModTwo.CupProducts
public import Mathlib.Algebra.DirectSum.Module

@[expose] public section

/-!
# The Leray–Hirsch map for a real projective bundle

For a map and a degree-one class, send a family of base classes to the sum
of their pullbacks multiplied by powers of the given class. The indexing of
the direct sum agrees with TauCeti's product Leray–Hirsch theorem.
-/

noncomputable section
open CategoryTheory
open scoped DirectSum
open TopComb.Height
open TopComb.Postnikov (pull)
namespace TopComb.Geometry.Bundle

variable {B E : Type} [TopologicalSpace B] [TopologicalSpace E]

/-- A single basis element in degrees zero through `d`, and none above. -/
abbrev Index (d p : ℕ) := { _u : Unit // p ≤ d }

/-- Index the summands of total degree `n` by fibre and base degrees. -/
abbrev J (d n : ℕ) := Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, Index d pq.1.1

abbrev Source (B : Type) [TopologicalSpace B] (d n : ℕ) :=
  ⨁ j : J d n, graded B j.1.1.2

/-- The Leray–Hirsch map in total degree `n`. -/
def lh (f : C(E,B)) (d : ℕ) (w : H E 1) (n : ℕ) : Source B d n →ₗ[F] H E n :=
  DirectSum.toModule F _ _ fun j =>
    (cup (X := E) (p := j.1.1.2) (q := j.1.1.1) (n := n)
      (by rw [add_comm]; exact j.1.2)).flip (mono w j.1.1.1) ∘ₗ (pull f R j.1.1.2).hom

abbrev single {d n p q : ℕ} (h : p + q = n) (i : Index d p) :
    H B q →ₗ[F] Source B d n :=
  DirectSum.lof F _ (fun j : J d n => graded B j.1.1.2) ⟨⟨(p,q), h⟩, i⟩

theorem lh_single (f : C(E,B)) (w : H E 1) {d n p q : ℕ} (h : p + q = n)
    (i : Index d p) (a : H B q) :
    lh f d w n (single h i a) = cup (show q + p = n by omega) (pull f R q a) (mono w p) := by
  simp [lh, single]

end TopComb.Geometry.Bundle
