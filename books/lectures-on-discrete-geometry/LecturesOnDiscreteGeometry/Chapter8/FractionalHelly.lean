module

public import TopComb.Leray.FractionalHelly
public import TopComb.Leray.Wegner
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Chapter 8: The fractional Helly theorem and nerves of convex sets

J. Matoušek, *Lectures on Discrete Geometry*, Section 8.1, pp. 195–197.

A simplicial complex is given by the family of its faces, where the empty face is allowed. The nerve
`nerveFaces U` of a family of sets `U i` consists of the finite sets `s` of indices such that the
sets `U i` with `i ∈ s` have a common point.
-/

public section

open Finset TopComb.Leray TopComb.SetChain

namespace LecturesOnDiscreteGeometry

variable {d n : ℕ}

/-- **Theorem 8.1.1** (p. 195), the fractional Helly theorem. For `d ≥ 1` and `α > 0` there is `β >
0` such that the following holds: if `F_1, …, F_n` are `n ≥ d + 1` convex sets in `ℝ^d` and at least
`α C(n, d + 1)` of the sets of `d + 1` indices have intersecting sets, then some point lies in at
least `β n` of the sets. The number `β = α / (d + 1)` has this property, and so has the larger
number `1 - (1 - α)^(1 / (d + 1))` for `α ≤ 1`. -/
theorem theorem_8_1_1 (d : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ β = α / (d + 1) ∧ ∀ (n : ℕ), d + 1 ≤ n →
      ∀ F : Fin n → Set (EuclideanSpace ℝ (Fin d)), (∀ i, Convex ℝ (F i)) →
        α * n.choose (d + 1) ≤
          {I : Finset (Fin n) | #I = d + 1 ∧ (⋂ i ∈ I, F i).Nonempty}.ncard →
        (∃ x, β * n ≤ {i | x ∈ F i}.ncard) ∧
          ∃ x, (1 - (1 - α) ^ (1 / (d + 1 : ℝ))) * n ≤ {i | x ∈ F i}.ncard := by
  refine ⟨α / (d + 1), by positivity, rfl, fun n hn F hF h => ?_⟩
  have h1 := exists_div_mul_le_ncard_of_convex hF (a := α)
  have h2 := fractional_helly_of_convex hF (a := α)
  rw [finrank_euclideanSpace_fin, Fintype.card_fin] at h1 h2
  exact ⟨h1 hn hα h, h2 hn hα h⟩

/-- **Polytopes suffice** (p. 196). For finitely many convex sets in `ℝ^d` there are convex
polytopes contained in them that have the same intersecting subfamilies. -/
theorem page_196_polytopes (F : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (hF : ∀ i, Convex ℝ (F i)) :
    ∃ V : Fin n → Finset (EuclideanSpace ℝ (Fin d)),
      (∀ i, convexHull ℝ (V i : Set (EuclideanSpace ℝ (Fin d))) ⊆ F i) ∧
      ∀ I : Finset (Fin n), I.Nonempty →
        ((⋂ i ∈ I, convexHull ℝ (V i : Set (EuclideanSpace ℝ (Fin d)))).Nonempty ↔
          (⋂ i ∈ I, F i).Nonempty) := by
  classical
  let p : Finset (Fin n) → EuclideanSpace ℝ (Fin d) := fun I =>
    if h : (⋂ i ∈ I, F i).Nonempty then h.some else 0
  have hp : ∀ I, (⋂ i ∈ I, F i).Nonempty → ∀ i ∈ I, p I ∈ F i := fun I h i hi => by
    have := h.some_mem
    simp only [Set.mem_iInter] at this
    simpa only [p, dite_eq_left h] using this i hi
  let V : Fin n → Finset (EuclideanSpace ℝ (Fin d)) := fun i =>
    ({I | i ∈ I ∧ (⋂ i ∈ I, F i).Nonempty} : Finset (Finset (Fin n))).image p
  have hV : ∀ i, convexHull ℝ (V i : Set (EuclideanSpace ℝ (Fin d))) ⊆ F i := fun i => by
    refine convexHull_min ?_ (hF i)
    intro x hx
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hx
    have hI := (Finset.mem_filter.1 hI).2
    exact hp I hI.2 i hI.1
  refine ⟨V, hV, fun I hI => ⟨fun h => h.mono (Set.iInter₂_mono fun i _ => hV i), fun h =>
    ⟨p I, Set.mem_iInter₂.2 fun i hi => subset_convexHull ℝ _ ?_⟩⟩⟩
  exact Finset.mem_coe.2 (Finset.mem_image_of_mem p (mem_filter.2 ⟨mem_univ _, hi, h⟩))

/-- **Nerves, collapsibility and Leray complexes** (p. 197). The nerve of a family of sets is a
simplicial complex. A complex is `d`-collapsible if it can be reduced to the void complex by
elementary `d`-collapses; such a step removes all faces that contain a face `σ` with at most `d`
vertices that lies in a unique maximal face `τ`. A complex is `d`-Leray if the reduced homology of
all its induced subcomplexes vanishes in the degrees at least `d`. -/
theorem page_197_nerves :
    (∀ (F : Fin n → Set (EuclideanSpace ℝ (Fin d))),
      (∀ I, I ∈ nerveFaces F ↔ ∃ x, ∀ i ∈ I, x ∈ F i) ∧ IsLowerSet (nerveFaces F)) ∧
    (∀ S : Set (Finset (Fin n)), IsCollapsible d S ↔ Relation.ReflTransGen (fun S S' =>
      ∃ σ τ, σ ⊆ τ ∧ τ ∈ S ∧ #σ ≤ d ∧ (∀ ρ ∈ S, σ ⊆ ρ → ρ ⊆ τ) ∧ S' = {ρ | ρ ∈ S ∧ ¬ σ ⊆ ρ}) S ∅) ∧
    ∀ S : Set (Finset (Fin n)), IsLeray ℤ d S ↔
      ∀ (W : Finset (Fin n)) (i : ℕ), d ≤ i → HZero ℤ {s | s ∈ S ∧ s ⊆ W} i := by
  refine ⟨fun F => ⟨fun I => ?_, isLowerSet_nerveFaces F⟩, fun S => Iff.rfl, fun S => Iff.rfl⟩
  exact exists_congr fun x => Set.mem_iInter₂

/-- **Wegner's theorem** (p. 197). The nerve of finitely many convex sets in `ℝ^d` is
`d`-collapsible, and every `d`-collapsible complex is `d`-Leray, over every commutative ring. -/
theorem page_197_wegner :
    (∀ F : Fin n → Set (EuclideanSpace ℝ (Fin d)), (∀ i, Convex ℝ (F i)) →
      IsCollapsible d (nerveFaces F)) ∧
    ∀ (R : Type*) [CommRing R] (S : Set (Finset (Fin n))), IsLowerSet S → IsCollapsible d S →
      IsLeray R d S := by
  refine ⟨fun F hF => ?_, fun R _ S hS h => h.isLeray hS⟩
  have h := isCollapsible_nerveFaces_of_convex hF
  rwa [finrank_euclideanSpace_fin] at h

end LecturesOnDiscreteGeometry
