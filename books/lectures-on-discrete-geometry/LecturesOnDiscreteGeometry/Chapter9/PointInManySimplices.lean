module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Extreme
public import TopComb.AbstractConvexity.SelectionLemma
public import TopComb.Prescribable.Exact
public import TopComb.TverbergNumbers.SelectionLemma

/-!
# Chapter 9: A point in many simplices

J. Matoušek, *Lectures on Discrete Geometry*, Section 9.1, pp. 208–209.

For a finite set `X ⊆ ℝ^d` the `X`-simplices are in bijection with the subsets of `d + 1` points of
`X`. They are given here by these subsets, which are the elements of `X.powersetCard (d + 1)`. -/

public section

open Finset TopComb

namespace LecturesOnDiscreteGeometry

variable {d : ℕ}

/-- **The `X`-simplices** (p. 208) of a set of `n` points are the convex hulls of its subsets with
`d + 1` points, counted by these subsets. Their number is `C(n, d + 1)`. If any `d + 1` points of
`X` are affinely independent, then different subsets have different convex hulls. -/
theorem page_208_simplices (X : Finset (EuclideanSpace ℝ (Fin d))) :
    (∀ S, S ∈ X.powersetCard (d + 1) ↔ S ⊆ X ∧ #S = d + 1) ∧
      #(X.powersetCard (d + 1)) = (#X).choose (d + 1) ∧
      ((∀ S ∈ X.powersetCard (d + 1), AffineIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin d))) →
        Set.InjOn (fun S : Finset (EuclideanSpace ℝ (Fin d)) =>
          convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) (X.powersetCard (d + 1))) := by
  classical
  refine ⟨fun S => mem_powersetCard, card_powersetCard _ _, fun h => ?_⟩
  have key : ∀ S ∈ X.powersetCard (d + 1), ∀ T : Finset (EuclideanSpace ℝ (Fin d)),
      convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) =
        convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin d))) → S ⊆ T := by
    intro S hS T hST x hx
    have h1 := (h S hS).isExtreme_convexHull {⟨x, hx⟩}
    have h3 : x ∈ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))).extremePoints ℝ := by
      simpa using h1
    rw [hST] at h3
    exact extremePoints_convexHull_subset h3
  intro S hS T hT hST
  exact (key S hS T hST).antisymm (key T hT S hST.symm)

/-- **Theorem 9.1.1** (p. 208), the first selection lemma. For every set `X` of `n ≥ d + 1` points
in `ℝ^d` some point lies in at least `c_d C(n, d + 1)` of the `X`-simplices, where `c_d > 0` depends
on `d` only: `c_d = (d + 1)! / (4 (d + 1))^(d + 1)`. -/
theorem theorem_9_1_1 (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c = ((d + 1).factorial : ℝ) / (4 * (d + 1)) ^ (d + 1) ∧
      ∀ X : Finset (EuclideanSpace ℝ (Fin d)), d + 1 ≤ #X → ∃ a : EuclideanSpace ℝ (Fin d),
        c * (#X).choose (d + 1) ≤ {S | S ∈ X.powersetCard (d + 1) ∧
          a ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))}.ncard := by
  classical
  refine ⟨_, by positivity, rfl, fun X hX => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, #X = m + 1 := ⟨#X - 1, by omega⟩
  let e : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] (Fin d → ℝ) := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  let v : Fin (m + 1) ↪ EuclideanSpace ℝ (Fin d) :=
    (X.equivFinOfCardEq hm).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hv : ∀ i, v i ∈ X := fun i => ((X.equivFinOfCardEq hm).symm i).2
  obtain ⟨w, hw⟩ := TverbergNumbers.exists_div_four_mul_choose_le (d := d) (by omega)
    (continuous_affMap fun i => e (v i)).continuousOn
  refine ⟨e.symm w, ?_⟩
  rw [hm, mul_pow]
  refine hw.trans (Nat.cast_le.2 ?_)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun S => S.map v) (fun S hS => ?_)
    (map_injective v).injOn ((X.powersetCard (d + 1)).finite_toSet.subset fun S hS => hS.1)
  obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hS)
  refine ⟨mem_powersetCard.2 ⟨fun x hx => ?_, by simpa using (mem_powersetCard.1 h1).2⟩, ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_map.1 hx
    exact hv i
  · rw [affMap_image_face, show (fun i => e (v i)) = ⇑e.toLinearMap ∘ v from rfl, Set.image_comp,
      ← LinearMap.image_convexHull] at h2
    obtain ⟨y, hy, rfl⟩ := h2
    simpa using hy

/-- **The argument of the second proof of the first selection lemma** (p. 209), from the theorem of
Tverberg and a fractional Helly theorem, for a general notion of convexity. Let `C` be a closure
operator. The two theorems are hypotheses here, as they do not hold for every closure operator:
suppose that any `a` points can be divided into `m ≥ 1` parts whose hulls have a common point, as in
Tverberg's theorem, and that a fractional Helly theorem holds: if at least the fraction
`(m a)^(-m a)` of the `m`-tuples of `n ≥ m` closed sets have a common point, then some point lies in
at least `β n` of the sets. Then for any `n ≥ a` points some point lies in the hulls of at least
`min β (1 / C(m a, a)) C(n, a)` of the sets of `a` points. In `ℝ^d` the hypotheses hold for
`m = d + 1` and `a = d (d + 1) + 1`; the passage from sets of `a` points to simplices, by
Carathéodory's theorem, is not part of the statement. Theorem 9.1.1 is `theorem_9_1_1`. -/
theorem page_209_second_proof {X : Type*} {C : Convex.ClosureSpace X} {m a : ℕ} (hm : 0 < m)
    {β : ℝ}
    (hT : ∀ x : Fin a → X, ∃ π : Fin a → Fin m, (⋂ j, C.hull (x '' (π ⁻¹' {j}))).Nonempty)
    (hF : ∀ (n : ℕ) (U : Fin n → Set X), (∀ i, U i ∈ C.sets) → m ≤ n →
      1 / ((m * a : ℕ) : ℝ) ^ (m * a) * n.choose m ≤
        {s : Finset (Fin n) | #s = m ∧ (⋂ i ∈ s, U i).Nonempty}.ncard →
      ∃ x, β * n ≤ {i | x ∈ U i}.ncard) {n : ℕ} (hn : a ≤ n) (v : Fin n → X) :
    ∃ x, min β (1 / (m * a).choose a) * n.choose a ≤
      {S : Finset (Fin n) | #S = a ∧ x ∈ C.hull (v '' S)}.ncard := by
  obtain ⟨x, hx⟩ := AbstractConvexity.PartitionBound.hasSelection (C := C) hT hm hF v hn
  refine ⟨x, hx.trans (Nat.cast_le.2 (Set.ncard_le_ncard (fun S hS => ⟨hS.1, ?_⟩)
    (Set.toFinite _)))⟩
  exact hS.2 _ (C.hull_mem _) fun i hi => C.subset_hull _ ⟨i, hi, rfl⟩

end LecturesOnDiscreteGeometry
