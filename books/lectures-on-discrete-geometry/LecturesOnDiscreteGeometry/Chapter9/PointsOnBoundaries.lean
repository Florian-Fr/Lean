module

public import LecturesOnDiscreteGeometry.Chapter9.PointInManySimplices
public import TopComb.Convex.SpannedHyperplanes
import TopComb.Combinatorics.MultipartiteCopies

/-!
# Chapter 9: Points in the interior of many simplices

J. Matoušek, *Lectures on Discrete Geometry*, Section 9.1, pp. 209–210.
-/

public section

open Finset TopComb

namespace LecturesOnDiscreteGeometry

variable {d : ℕ}

/-- Points in general position: any at most `d + 1` of them are affinely independent. -/
private theorem affineIndependent_of_card_le {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hn : d + 1 ≤ #X) (hX : ∀ S ⊆ X, #S = d + 1 →
      AffineIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin d))) (s : Finset X)
    (hs : #s ≤ d + 1) : AffineIndependent ℝ fun i : s => ((i : X) : EuclideanSpace ℝ (Fin d)) := by
  classical
  obtain ⟨t, hst, -, ht⟩ := exists_subsuperset_card_eq (subset_univ s) hs (by simpa using hn)
  let T := t.map (Function.Embedding.subtype _)
  have hT : T ⊆ X := fun x hx => by
    obtain ⟨y, -, rfl⟩ := mem_map.1 hx
    exact y.2
  let e : s ↪ T := ⟨fun i => ⟨i.1, mem_map_of_mem _ (hst i.2)⟩, fun i j h => by
    have h' : ((i : X) : EuclideanSpace ℝ (Fin d)) = j :=
      congrArg (fun y : T => (y : EuclideanSpace ℝ (Fin d))) h
    exact Subtype.ext (Subtype.ext h')⟩
  exact (hX T hT (by rw [card_map, ht])).comp_embedding e

/-- Subsets of `X` correspond to sets of elements of the type `X`. -/
private theorem ncard_subsets_eq (X : Finset (EuclideanSpace ℝ (Fin d)))
    (P : Set (EuclideanSpace ℝ (Fin d)) → Prop) (k : ℕ) :
    {S | S ∈ X.powersetCard k ∧ P S}.ncard =
      {s : Finset X | #s = k ∧ P ((↑) '' (s : Set X))}.ncard := by
  classical
  refine (Set.ncard_congr (fun s _ => s.map (Function.Embedding.subtype _)) (fun s hs => ?_)
    (fun s t _ _ h => map_injective _ h) fun S hS => ?_).symm
  · refine ⟨mem_powersetCard.2 ⟨fun x hx => ?_, by rw [card_map, hs.1]⟩, ?_⟩
    · obtain ⟨y, -, rfl⟩ := mem_map.1 hx
      exact y.2
    · simpa using hs.2
  · obtain ⟨h1, h2⟩ := mem_powersetCard.1 hS.1
    have h3 : (S.subtype (· ∈ X)).map (Function.Embedding.subtype _) = S :=
      subtype_map_of_mem fun x hx => h1 hx
    refine ⟨S.subtype (· ∈ X), ⟨?_, ?_⟩, h3⟩
    · rw [← h2]
      conv_rhs => rw [← h3, card_map]
    · have h4 : ((↑) '' ((S.subtype (· ∈ X) : Finset X) : Set X) :
          Set (EuclideanSpace ℝ (Fin d))) = S := by
        conv_rhs => rw [← h3, coe_map]
        rfl
      rw [h4]
      exact hS.2

/-- **Lemma 9.1.2** (pp. 209–210). Let `X` be a set of `n ≥ d + 1` points in `ℝ^d` in general
position, that is, any `d + 1` points of `X` are affinely independent. Then every point `a` lies on
at most `d n^(d - 1)` of the hyperplanes spanned by `d` points of `X`, and consequently on the
boundary of at most `d n^d` of the `X`-simplices. The hyperplanes are counted by the sets of `d`
points that span them. -/
theorem lemma_9_1_2 (X : Finset (EuclideanSpace ℝ (Fin d))) (hn : d + 1 ≤ #X)
    (hX : ∀ S ⊆ X, #S = d + 1 → AffineIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d)) :
    {S | S ∈ X.powersetCard d ∧
        a ∈ affineSpan ℝ (S : Set (EuclideanSpace ℝ (Fin d)))}.ncard ≤ d * #X ^ (d - 1) ∧
      {S | S ∈ X.powersetCard (d + 1) ∧
        a ∈ frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))}.ncard ≤ d * #X ^ d := by
  classical
  have h := affineIndependent_of_card_le hn hX
  constructor
  · rw [ncard_subsets_eq X (fun S => a ∈ affineSpan ℝ S) d]
    have h1 := card_filter_mem_affineSpan_le h a
    rw [← Set.ncard_coe_finset, Fintype.card_coe] at h1
    simpa using h1
  · rw [ncard_subsets_eq X (fun S => a ∈ frontier (convexHull ℝ S)) (d + 1)]
    have h1 := ncard_mem_frontier_le (by simp) h a
    rwa [Fintype.card_coe] at h1

/-- **A point in the interior of many simplices** (p. 209). For every `d` there are `c > 0` and `n₀`
such that for every set `X` of `n ≥ n₀` points in `ℝ^d` in general position some point lies in the
interior of at least `c C(n, d + 1)` of the `X`-simplices. -/
theorem page_209_interior (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ X : Finset (EuclideanSpace ℝ (Fin d)), n₀ ≤ #X →
      (∀ S ⊆ X, #S = d + 1 → AffineIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin d))) →
      ∃ a : EuclideanSpace ℝ (Fin d), c * (#X).choose (d + 1) ≤
        {S | S ∈ X.powersetCard (d + 1) ∧
          a ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))}.ncard := by
  classical
  obtain ⟨c, hc, -, h⟩ := theorem_9_1_1 d
  set K : ℝ := (d + 1 : ℝ) ^ (d + 1) * (d + 1).factorial with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * d * K / c)
  refine ⟨c / 2, by positivity, max m (d + 1), fun X hX hgp => ?_⟩
  have hn : d + 1 ≤ #X := (le_max_right _ _).trans hX
  obtain ⟨a, ha⟩ := h X hn
  refine ⟨a, ?_⟩
  have h1 := (lemma_9_1_2 X hn hgp a).2
  have h2 : {S | S ∈ X.powersetCard (d + 1) ∧
      a ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))}.ncard ≤
      {S | S ∈ X.powersetCard (d + 1) ∧
        a ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))}.ncard + d * #X ^ d := by
    have hfin : ∀ P : Finset (EuclideanSpace ℝ (Fin d)) → Prop,
        {S | S ∈ X.powersetCard (d + 1) ∧ P S}.Finite := fun P =>
      (X.powersetCard (d + 1)).finite_toSet.subset fun S hS => hS.1
    refine (Set.ncard_le_ncard (fun S hS => ?_) ((hfin _).union (hfin _))).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left h1 _))
    by_cases hi : a ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))
    · exact .inl ⟨hS.1, hi⟩
    · exact .inr ⟨hS.1, subset_closure hS.2, hi⟩
  have h2' : (_ : ℝ) ≤ _ := Nat.cast_le (α := ℝ).2 h2
  push_cast at h2'
  have h3 : (#X : ℝ) ^ (d + 1) ≤ K * (#X).choose (d + 1) := by
    have h4 := pow_le_pow_mul_descFactorial hn
    rw [Nat.descFactorial_eq_factorial_mul_choose, ← mul_assoc] at h4
    rw [hK]
    exact_mod_cast h4
  have h5 : 2 * d * K ≤ c * #X := by
    rw [div_le_iff₀ hc] at hm
    refine hm.trans ?_
    rw [mul_comm]
    have : (m : ℝ) ≤ #X := by exact_mod_cast (le_max_left _ _).trans hX
    gcongr
  have h6 : (d : ℝ) * (#X : ℝ) ^ d ≤ c / 2 * (#X).choose (d + 1) := by
    refine le_of_mul_le_mul_right (a := K) ?_ hK0
    calc (d : ℝ) * (#X : ℝ) ^ d * K = 2 * d * K / 2 * (#X : ℝ) ^ d := by ring
      _ ≤ c * #X / 2 * (#X : ℝ) ^ d := by gcongr
      _ = c / 2 * (#X : ℝ) ^ (d + 1) := by ring
      _ ≤ c / 2 * (K * (#X).choose (d + 1)) := by gcongr
      _ = _ := by ring
  linarith

end LecturesOnDiscreteGeometry
