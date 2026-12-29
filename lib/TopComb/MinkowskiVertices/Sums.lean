module

public import TopComb.MinkowskiVertices.Obstruction
public import TopComb.MinkowskiVertices.Boxes
public import TopComb.Polytopes.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

@[expose] public section

/-!
# Vertex numbers of Minkowski sums

Every vertex of a sum is a sum of vertices at which one linear functional
attains a strict maximum in every summand. Counting the tuples that fail this
test gives Theorem 1.3 of arXiv:math/0702717.
-/

noncomputable section

namespace TopComb.MinkowskiVertices

open Convex Module
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {r : ℕ} {P : Fin r → Set E}

/-- Number of vertices. -/
def f₀ (Q : Set E) := (Q.extremePoints ℝ).ncard

/-- A tuple of vertices that maximize the same functional strictly. -/
def Supported (P : Fin r → Set E) (x : ∀ i, (P i).extremePoints ℝ) : Prop :=
  ∃ ℓ : E →ₗ[ℝ] ℝ, ∀ i (y : (P i).extremePoints ℝ), y ≠ x i → ℓ y < ℓ (x i)

/-- The sum of finitely many polytopes is a polytope. -/
lemma polytope_sum (hP : ∀ i, IsPolytope (P i)) : IsPolytope (∑ i, P i) := by
  have h (s : Finset (Fin r)) : IsPolytope (∑ i ∈ s, P i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact isPolytope_singleton (0 : E)
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hP i).add ih
  exact h Finset.univ

lemma vertex_sum (hP : ∀ i, IsPolytope (P i)) {x : E}
    (hx : x ∈ (∑ i, P i).extremePoints ℝ) :
    ∃ f : ∀ i, (P i).extremePoints ℝ, ∑ i, (f i : E) = x := by
  have h : convexHull ℝ (∑ i, (P i).extremePoints ℝ) = ∑ i, P i := by
    rw [convexHull_sum]
    exact Finset.sum_congr rfl fun i _ => (hP i).convexHull_extremePoints.symm
  rw [← h] at hx
  obtain ⟨f, hf, e⟩ := (Set.mem_fintype_sum _ _).mp (extremePoints_convexHull_subset hx)
  exact ⟨fun i => ⟨f i, hf i⟩, e⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma count_range {Y : Type*} [Fintype Y] {S : Set E} (g : Y → E)
    (h : S ⊆ Set.range g) : S.ncard ≤ Fintype.card Y := by
  have hi : (Set.range g).ncard ≤ (Set.univ : Set Y).ncard := by
    rw [← Set.image_univ]
    exact Set.ncard_image_le
  simpa [Nat.card_eq_fintype_card] using (Set.ncard_le_ncard h).trans hi

lemma vertex_card {Q : Set E} [Fintype (Q.extremePoints ℝ)] :
    Fintype.card (Q.extremePoints ℝ) = f₀ Q := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rfl

/-- Proposition 1.1. -/
theorem product_bound (hP : ∀ i, IsPolytope (P i)) :
    f₀ (∑ i, P i) ≤ ∏ i, f₀ (P i) := by
  classical
  let _ : ∀ i, Fintype ((P i).extremePoints ℝ) := fun i => (hP i).extremePoints_finite.fintype
  have h := count_range (fun f : ∀ i, (P i).extremePoints ℝ => ∑ i, (f i : E))
    (S := (∑ i, P i).extremePoints ℝ) (fun _ => vertex_sum hP)
  simpa only [Fintype.card_pi, vertex_card, f₀] using h

variable [FiniteDimensional ℝ E]

lemma vertex_supported (hP : ∀ i, IsPolytope (P i)) {x : E}
    (hx : x ∈ (∑ i, P i).extremePoints ℝ) :
    ∃ f : ∀ i, (P i).extremePoints ℝ, Supported P f ∧ ∑ i, (f i : E) = x := by
  obtain ⟨f, rfl⟩ := vertex_sum hP hx
  obtain ⟨ℓ, hℓ⟩ := Polytopes.exists_strict_max (polytope_sum hP) hx
  refine ⟨f, ⟨ℓ.toLinearMap, ?_⟩, rfl⟩
  intro i y hy
  let g := fun j => (f j : E)
  let z := Function.update g i (y : E)
  have mem : ∑ j, z j ∈ ∑ j, P j := by
    refine (Set.mem_fintype_sum _ _).mpr ⟨z, ?_, rfl⟩
    intro j
    by_cases e : j = i
    · subst j
      simpa [z] using y.property.1
    · rw [show z j = g j from Function.update_of_ne e _ _]
      exact (f j).property.1
  have e : ∑ j, z j = (y : E) + ∑ j ∈ Finset.univ \ {i}, g j :=
    Finset.sum_update_of_mem (Finset.mem_univ i) g _
  have e' : ∑ j, g j = g i + ∑ j ∈ Finset.univ \ {i}, g j := by
    simp
  have ne : ∑ j, z j ≠ ∑ j, g j := by
    rw [e, e', ne_eq, add_left_inj]
    exact Subtype.coe_injective.ne hy
  have lt : ℓ (∑ j, z j) < ℓ (∑ j, g j) := hℓ _ mem ne
  rw [e, e', map_add, map_add, add_lt_add_iff_right] at lt
  exact lt

/-- A uniform estimate with any number `k ≥ 3` of choices per summand. Two choices
suffice if the number of summands exceeds the dimension. -/
theorem sum_bound {k : ℕ} (hr : 0 < r) (hd : finrank ℝ E ≤ r)
    (hk : 2 ≤ k) (hb : k = 2 → finrank ℝ E < r)
    (hP : ∀ i, IsPolytope (P i)) (hc : ∀ i, k ≤ f₀ (P i)) :
    (f₀ (∑ i, P i) : ℝ) ≤ (1 - 1 / (k : ℝ) ^ r) * ∏ i, (f₀ (P i) : ℝ) := by
  classical
  let _ : ∀ i, Fintype ((P i).extremePoints ℝ) := fun i => (hP i).extremePoints_finite.fintype
  have h : ∀ i, k ≤ Fintype.card ((P i).extremePoints ℝ) := by simpa only [vertex_card] using hc
  have miss : ∀ s : ∀ i, Fin k ↪ (P i).extremePoints ℝ,
      ∃ p : Fin r → Fin k, ¬Supported P (fun i => s i (p i)) := by
    intro s
    obtain ⟨p, np⟩ := missed_choice hr hd hk hb (fun i j => (s i j : E))
    refine ⟨p, ?_⟩
    rintro ⟨ℓ, hℓ⟩
    exact np ⟨ℓ, fun i j ne => hℓ i _ ((s i).injective.ne ne)⟩
  have bound := box_bound (by omega : 0 < k) h (Supported P) miss
  simp only [vertex_card] at bound
  apply le_trans _ bound
  apply Nat.cast_le.mpr
  apply count_range (fun f : {f // Supported P f} => ∑ i, (f.val i : E))
  intro x hx
  obtain ⟨f, hf, e⟩ := vertex_supported hP hx
  exact ⟨⟨f, hf⟩, e⟩

/-- Theorem 1.3. In dimension one the interval itself excludes a single summand. -/
theorem minkowski_vertices {d : ℕ} (dim : finrank ℝ E = d) (hd : 1 ≤ d)
    (hr : d ≤ r) (hr' : 2 ≤ r) (hP : ∀ i, IsPolytope (P i))
    (hc : ∀ i, d + 1 ≤ f₀ (P i)) :
    (f₀ (∑ i, P i) : ℝ) ≤ (1 - 1 / ((d : ℝ) + 1) ^ r) * ∏ i, (f₀ (P i) : ℝ) := by
  simpa using sum_bound (by omega : 0 < r) (dim.le.trans hr) (by omega : 2 ≤ d + 1)
    (by omega) hP hc

/-- The trivial product bound cannot be attained. -/
theorem minkowski_lt {d : ℕ} (dim : finrank ℝ E = d) (hd : 1 ≤ d)
    (hr : d ≤ r) (hr' : 2 ≤ r) (hP : ∀ i, IsPolytope (P i))
    (hc : ∀ i, d + 1 ≤ f₀ (P i)) :
    f₀ (∑ i, P i) < ∏ i, f₀ (P i) := by
  apply (Nat.cast_lt (α := ℝ)).mp
  rw [Nat.cast_prod]
  apply (minkowski_vertices dim hd hr hr' hP hc).trans_lt
  have hp : 0 < ∏ i, (f₀ (P i) : ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr ((Nat.succ_pos d).trans_le (hc i))
  exact mul_lt_of_lt_one_left hp (sub_lt_self _ (by positivity))

end TopComb.MinkowskiVertices
