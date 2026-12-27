module

public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Separation of finitely many compact convex sets

`exists_affine_sum_eq_zero`: finitely many nonempty compact convex sets `K j` without a common point
have affine functions `x ↦ g j x + c j` with sum `0` such that the `j`-th function is positive on
`K j`. For two sets this is the separation by a hyperplane. The proof separates the product of the
sets `K j` from the diagonal.

The statement has the role of Sarkaria's criterion (Observation 2.2 of arXiv:2403.14909).
-/

@[expose] public section

open Set

namespace TopComb.ColorfulIntersections

/-- **Separation of finitely many compact convex sets**: if the nonempty compact convex sets `K j`
have no common point, then there are continuous linear functionals `g j` and numbers `c j`, both
with sum `0`, such that `g j + c j` is positive on `K j` for all `j`. -/
theorem exists_affine_sum_eq_zero {κ E : Type*} [Fintype κ] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] {K : κ → Set E} (hne : ∀ j, (K j).Nonempty)
    (hc : ∀ j, IsCompact (K j)) (hconv : ∀ j, Convex ℝ (K j)) (h : ⋂ j, K j = ∅) :
    ∃ (g : κ → StrongDual ℝ E) (c : κ → ℝ), ∑ j, g j = 0 ∧ ∑ j, c j = 0 ∧
      ∀ j, ∀ x ∈ K j, 0 < g j x + c j := by
  classical
  have hκ : Nonempty κ := by
    by_contra hκ
    rw [not_nonempty_iff] at hκ
    rw [iInter_of_empty] at h
    exact univ_nonempty.ne_empty h
  obtain ⟨j₀⟩ := id hκ
  let D : Set (κ → E) := {y | ∀ i j, y i = y j}
  have hDconv : Convex ℝ D := fun y hy z hz a b _ _ _ i j => by
    simp only [Pi.add_apply, Pi.smul_apply, hy i j, hz i j]
  have hDclosed : IsClosed D := by
    simp only [D, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (continuous_apply i) (continuous_apply j)
  have hdisj : Disjoint (univ.pi K) D := by
    rw [Set.disjoint_left]
    intro y hy hyD
    have : y j₀ ∈ ⋂ j, K j := mem_iInter.2 fun j => hyD j j₀ ▸ hy j (mem_univ j)
    rw [h] at this
    exact this
  obtain ⟨f, u, v, hfu, huv, hvf⟩ := geometric_hahn_banach_compact_closed
    (convex_pi fun j _ => hconv j) (isCompact_univ_pi hc) hDconv hDclosed hdisj
  have hv : v < 0 := by simpa using hvf 0 fun _ _ => rfl
  have hfD (x : E) : f (fun _ => x) = 0 := by
    by_contra hx
    have h := hvf ((v / f fun _ => x) • fun _ => x) fun _ _ => rfl
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx] at h
    exact lt_irrefl _ h
  let g (j : κ) : StrongDual ℝ E := -(f.comp (ContinuousLinearMap.single ℝ (fun _ : κ => E) j))
  have hg (y : κ → E) : ∑ j, g j (y j) = -f y := by
    have : f y = ∑ j, f (Pi.single j (y j)) := by
      rw [← map_sum, Finset.univ_sum_single]
    simp [g, this]
  choose x hxK hxmin using fun j => (hc j).exists_isMinOn (hne j) (g j).continuous.continuousOn
  have hS : 0 < ∑ j, g j (x j) := by
    rw [hg]
    linarith [hfu x fun j _ => hxK j]
  have hcard : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  refine ⟨g, fun j => (∑ i, g i (x i)) / Fintype.card κ - g j (x j), ?_, ?_, fun j y hy => ?_⟩
  · ext y
    simpa [hfD y] using hg fun _ => y
  · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hcard.ne', sub_self]
  · have h1 : g j (x j) ≤ g j y := hxmin j hy
    have h2 := div_pos hS hcard
    linarith

end TopComb.ColorfulIntersections
