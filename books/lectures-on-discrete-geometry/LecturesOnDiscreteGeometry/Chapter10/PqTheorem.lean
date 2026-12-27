module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Leray.LargeFaces
public import TopComb.Leray.Wegner
public import TopComb.Piercing.PQFractionalHelly

/-!
# Chapter 10: The (p,q)-theorem

J. Matoušek, *Lectures on Discrete Geometry*, Sections 10.5 and 10.6, pp. 256–262.

A family of sets satisfies the `(p, q)`-condition if among any `p` members there are `q` members
with a common point. -/

public section

open Finset TopComb TopComb.Piercing

namespace LecturesOnDiscreteGeometry

/-- **Theorem 10.5.1** (p. 256), the `(p, q)`-theorem. For `p ≥ q ≥ d + 1` there is a number `HD`,
namely `(2 (d + 1))^d ((d + 1) C(d (p - 1) + 1, d + 1))^(d + 1)`, such that every finite family of
nonempty convex sets in `ℝ^d` with the `(p, q)`-condition has a transversal of at most `HD` points.
For compact sets the same holds for infinite families. -/
theorem theorem_10_5_1 {d p q : ℕ} (hpq : q ≤ p) (hq : d + 1 ≤ q) :
    ∃ HD : ℕ, HD = (2 * (d + 1)) ^ d * ((d + 1) * (d * (p - 1) + 1).choose (d + 1)) ^ (d + 1) ∧
      ∀ (ι : Type) (F : ι → Set (EuclideanSpace ℝ (Fin d))), (∀ i, Convex ℝ (F i)) →
        (∀ i, (F i).Nonempty) → (Finite ι ∨ ∀ i, IsCompact (F i)) →
        (∀ s : Finset ι, #s = p → ∃ t ⊆ s, #t = q ∧ (⋂ i ∈ t, F i).Nonempty) →
          ∃ N : Finset (EuclideanSpace ℝ (Fin d)), #N ≤ HD ∧ ∀ i, ∃ x ∈ N, x ∈ F i := by
  refine ⟨_, rfl, fun ι F hF hne hfin h => ?_⟩
  have hb : pqBound (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) p =
      (2 * (d + 1)) ^ d * ((d + 1) * (d * (p - 1) + 1).choose (d + 1)) ^ (d + 1) := by
    rw [finrank_euclideanSpace_fin, pqBound]
  rw [← hb]
  rcases hfin with hfin | hc
  · exact exists_piercing_of_hasPQProperty hF hne (by simpa using hq) hpq h
  · exact exists_piercing_of_hasPQProperty_of_isCompact hF hne hc (by simpa using hq) hpq h

/-- **The general scheme** (p. 259). Let `𝓕` be a class of sets and `p ≥ q ≥ m ≥ 1`. Suppose that a
fractional Helly theorem holds for `𝓕`: if at least the fraction `1 / C((m - 1) (p - 1) + 1, m)` of
the `m`-tuples of a family of `n ≥ m` members have a common point, then some point lies in at least
`β n` of the members, where `β > 0`. Suppose also that `τ` is bounded in terms of `τ*`: every finite
family of nonempty members with `τ* ≤ 1 / β` has a transversal of at most `G` points. Then every
finite family of nonempty members of `𝓕` with the `(p, q)`-condition has a transversal of at most
`G` points. -/
theorem page_259_scheme {X : Type*} {𝓕 : Set (Set X)} {m p q G : ℕ} {β : ℝ} (hβ : 0 < β)
    (hm : 1 ≤ m) (hmq : m ≤ q) (hqp : q ≤ p)
    (hF : ∀ (n : ℕ) (U : Fin n → Set X), (∀ i, U i ∈ 𝓕) → m ≤ n →
      1 / (((m - 1) * (p - 1) + 1).choose m : ℝ) * n.choose m ≤
        {s : Finset (Fin n) | #s = m ∧ (⋂ i ∈ s, U i).Nonempty}.ncard →
      ∃ x, β * n ≤ {i | x ∈ U i}.ncard)
    (hG : ∀ (n : ℕ) (U : Fin n → Set X), (∀ i, U i ∈ 𝓕) → (∀ i, (U i).Nonempty) →
      fractionalTransversalNumber U ≤ 1 / β → ∃ N : Finset X, #N ≤ G ∧ ∀ i, ∃ x ∈ N, x ∈ U i)
    {n : ℕ} {U : Fin n → Set X} (hU : ∀ i, U i ∈ 𝓕) (hne : ∀ i, (U i).Nonempty)
    (h : ∀ s : Finset (Fin n), #s = p → ∃ t ⊆ s, #t = q ∧ (⋂ i ∈ t, U i).Nonempty) :
    ∃ N : Finset X, #N ≤ G ∧ ∀ i, ∃ x ∈ N, x ∈ U i := by
  refine hG n U hU hne ?_
  obtain ⟨w, y, hw, hy, hwy⟩ := exists_isFractionalTransversal_isFractionalMatching hne
  rw [fractionalTransversalNumber_eq hne]
  refine csSup_le ⟨_, y, hy, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  rcases (sum_nonneg fun i _ => hz.1 i : 0 ≤ ∑ i, z i).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  have h1 : (fun i => z i / ∑ i, z i) ∈ probVectors (Fin n) := by
    refine ⟨fun i => div_nonneg (hz.1 i) h0.le, ?_⟩
    rw [← sum_div, div_self h0.ne']
  obtain ⟨x, hx⟩ := HasFractionalHelly.exists_forall_le_load hm (hmq.trans hqp) hβ.le
    (fun n U hU => hF n U hU) hU hne (HasPQProperty.mono h hmq) h1
  have h2 := hz.2 x
  have h3 : load U (fun i => z i / ∑ i, z i) x = load U z x / ∑ i, z i := by
    simp only [load, sum_div]
  rw [h3, le_div_iff₀ h0] at hx
  rw [le_div_iff₀ hβ, mul_comm]
  exact hx.trans h2

/-- **Transversal numbers and fractional Helly theorems** (p. 262), in part. Alon, Kalai, Matoušek
and Meshulam proved that a fractional Helly property for `(d + 1)`-tuples of intersections of
members is enough for `(p, d + 1)`-theorems, and that sets with a `d`-Leray nerve have this
property. The second part of the statement is their theorem on `d`-Leray nerves. The first part is a
weaker form of their first theorem: it gives the `(p, q)`-theorem for a class `𝓕` of sets with a
fractional Helly property for `m`-tuples under the additional hypothesis of a selection property,
that is, among any `n ≥ a` points there are always at least `c C(n, a)` sets of `a` points such that
one point lies in all members of `𝓕` that contain the set. The quoted theorem has no selection
property, but it assumes the fractional Helly property for all intersections of members. -/
theorem page_262_leray :
    (∀ (X : Type) (𝓕 : Set (Set X)) (m p q a : ℕ) (β c : ℝ), 0 < β → 0 < c → 0 < a → 0 < m →
      m ≤ q → q ≤ p → HasFractionalHelly 𝓕 m (1 / (((m - 1) * (p - 1) + 1).choose m : ℝ)) β →
      HasSelection 𝓕 a c → ∀ (n : ℕ) (U : Fin n → Set X), (∀ i, U i ∈ 𝓕) →
        (∀ i, (U i).Nonempty) → HasPQProperty p q U →
          ∃ N : Finset X, (#N : ℝ) ≤ (a / β) ^ a / c ∧ ∀ i, ∃ x ∈ N, x ∈ U i) ∧
    ∀ (d : ℕ) (α : ℝ), 0 < α → ∃ β : ℝ, 0 < β ∧ ∀ (X : Type) (n : ℕ) (U : Fin n → Set X),
      Leray.IsLeray ℚ d (Leray.nerveFaces U) → d + 1 ≤ n →
        α * n.choose (d + 1) ≤
          {s : Finset (Fin n) | #s = d + 1 ∧ (⋂ i ∈ s, U i).Nonempty}.ncard →
        ∃ x, β * n ≤ {i | x ∈ U i}.ncard := by
  refine ⟨fun X 𝓕 m p q a β c hβ hc ha hm hmq hqp hF hS n U hU hne h =>
    hF.exists_piercing_of_hasPQProperty hβ hS ha hc hm hmq hqp hU hne h, fun d α hα => ?_⟩
  obtain ⟨β, hβ, h⟩ := Leray.exists_large_face_of_isLeray d hα
  refine ⟨β, hβ, fun X n U hU hn hcard => ?_⟩
  obtain ⟨s, ⟨x, hx⟩, hs⟩ := h ℚ (Leray.isLowerSet_nerveFaces U) hU (by simpa using hn) (by
    rw [Fintype.card_fin]
    refine hcard.trans (le_of_eq ?_)
    congr 2
    ext s
    exact and_comm)
  rw [Fintype.card_fin] at hs
  refine ⟨x, hs.trans (Nat.cast_le.2 ?_)⟩
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun i hi => Set.mem_iInter₂.1 hx i hi) (Set.toFinite _)

end LecturesOnDiscreteGeometry
