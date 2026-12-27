module

public import TopComb.AbstractConvexity.HereditaryHelly
public import TopComb.AbstractConvexity.Euclidean
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Chapter 1: Helly's theorem for infinite families, and Helly numbers

J. Matoušek, *Lectures on Discrete Geometry*, Section 1.3, pp. 11–12.

Families of subsets of `X` are sets `𝓑` of subsets, and finite subfamilies are finite sets `F ⊆ 𝓑`.
The definitions `TopComb.AbstractConvexity.IsHereditary` (a property of finite families that passes
to subfamilies), `TopComb.AbstractConvexity.HellyBoundFor` and
`TopComb.AbstractConvexity.hellyNumberFor` are in the library.
-/

public section

open Finset TopComb.AbstractConvexity

namespace LecturesOnDiscreteGeometry

/-- **Helly's theorem does not hold for infinite families of convex sets in general** (p. 11), first
example: any finitely many of the bounded intervals `(0, 1/n)`, `n ≥ 1`, have a common point, but
there is no point in all of them. -/
theorem page_11_open_intervals :
    (∀ n : ℕ+, Convex ℝ (Set.Ioo (0 : ℝ) (1 / n))) ∧
      (∀ s : Finset ℕ+, (⋂ n ∈ s, Set.Ioo (0 : ℝ) (1 / n)).Nonempty) ∧
      ⋂ n : ℕ+, Set.Ioo (0 : ℝ) (1 / n) = ∅ := by
  refine ⟨fun n => convex_Ioo _ _, fun s => ?_, Set.eq_empty_of_forall_notMem fun x hx => ?_⟩
  · refine ⟨1 / ((s.sup id : ℕ+) + 1 : ℝ), Set.mem_iInter₂.2 fun n hn => ⟨by positivity, ?_⟩⟩
    have h1 : n ≤ s.sup id := le_sup (f := id) hn
    have h2 : (n : ℝ) ≤ ((s.sup id : ℕ+) : ℝ) := by exact_mod_cast h1
    have h3 : (0 : ℝ) < n := by exact_mod_cast n.pos
    gcongr
    linarith
  · rw [Set.mem_iInter] at hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hx 1).1
    have h1 := (hx n.succPNat).2
    rw [Nat.succPNat_coe] at h1
    push_cast at h1
    linarith

/-- **Helly's theorem does not hold for infinite families of convex sets in general** (p. 11),
second example: any finitely many of the closed intervals `[n, ∞)`, `n ≥ 1`, have a common point,
but there is no point in all of them. -/
theorem page_11_rays :
    (∀ n : ℕ+, Convex ℝ (Set.Ici (n : ℝ)) ∧ IsClosed (Set.Ici (n : ℝ))) ∧
      (∀ s : Finset ℕ+, (⋂ n ∈ s, Set.Ici (n : ℝ)).Nonempty) ∧
      ⋂ n : ℕ+, Set.Ici (n : ℝ) = ∅ := by
  refine ⟨fun n => ⟨convex_Ici _, isClosed_Ici⟩, fun s => ?_,
    Set.eq_empty_of_forall_notMem fun x hx => ?_⟩
  · refine ⟨((s.sup id : ℕ+) : ℝ), Set.mem_iInter₂.2 fun n hn => ?_⟩
    have h1 : n ≤ s.sup id := le_sup (f := id) hn
    have h2 : (n : ℝ) ≤ ((s.sup id : ℕ+) : ℝ) := by exact_mod_cast h1
    exact h2
  · rw [Set.mem_iInter] at hx
    obtain ⟨n, hn⟩ := exists_nat_gt x
    have h1 : ((n.succPNat : ℕ+) : ℝ) ≤ x := hx n.succPNat
    rw [Nat.succPNat_coe] at h1
    push_cast at h1
    linarith

/-- **Helly numbers with respect to a property** (p. 12). Let `P` be a property of finite families
of sets. The family `𝓑` has Helly number at most `h` with respect to `P` if a finite subfamily of
`𝓑` has property `P` as soon as all its subfamilies of at most `h` sets have it; equivalently, the
absence of `P` is always witnessed by some at most `h` sets. -/
theorem page_12_helly_number {X : Type*} (P : Finset (Set X) → Prop) (𝓑 : Set (Set X)) (h : ℕ) :
    (hellyNumberFor P 𝓑 ≤ h ↔ ∀ F : Finset (Set X), (F : Set (Set X)) ⊆ 𝓑 →
      (∀ G ⊆ F, #G ≤ h → P G) → P F) ∧
      (hellyNumberFor P 𝓑 ≤ h ↔ ∀ F : Finset (Set X), (F : Set (Set X)) ⊆ 𝓑 →
        ¬ P F → ∃ G ⊆ F, #G ≤ h ∧ ¬ P G) :=
  ⟨hellyNumberFor_le_iff, hellyNumberFor_le_iff.trans hellyBoundFor_iff_exists⟩

/-- **The property of having a common point** (p. 12) is hereditary, and the family of all convex
sets in `ℝ^d` has Helly number at most `d + 1` with respect to it: this is Helly's theorem. -/
theorem page_12_common_point (d : ℕ) :
    IsHereditary (fun F : Finset (Set (EuclideanSpace ℝ (Fin d))) =>
        (⋂₀ (F : Set (Set (EuclideanSpace ℝ (Fin d))))).Nonempty) ∧
      hellyNumberFor (fun F : Finset (Set (EuclideanSpace ℝ (Fin d))) =>
        (⋂₀ (F : Set (Set (EuclideanSpace ℝ (Fin d))))).Nonempty) {A | Convex ℝ A} ≤
          (d + 1 : ℕ) := by
  refine ⟨isHereditary_nonempty_sInter, hellyNumberFor_le_iff.2 fun F hF h => ?_⟩
  have h1 := hellyBound_ofModule (E := EuclideanSpace ℝ (Fin d))
  rw [finrank_euclideanSpace_fin] at h1
  exact h1 F (fun A hA => hF hA) h

end LecturesOnDiscreteGeometry
