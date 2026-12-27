module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Chapter 13: Nets on the sphere

J. Matoušek, *Lectures on Discrete Geometry*, Section 13.1, p. 314.
-/

public section

open Metric

namespace LecturesOnDiscreteGeometry

private theorem card_le_of_separated {n : ℕ} {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (N : Finset (EuclideanSpace ℝ (Fin n)))
    (hN : ∀ x ∈ N, x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hsep : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → η < dist x y) : (N.card : ℝ) ≤ (4 / η) ^ n := by
  lift η to NNReal using hη.le
  have h := TauCeti.card_le_of_isSeparated_of_subset_closedBall (s := N) (ε := η) (r := 1)
    (x := 0) (by exact_mod_cast hη.ne') (fun x hx y hy hxy => by
      change (η : ENNReal) < edist x y
      rw [edist_nndist, ENNReal.coe_lt_coe]
      exact_mod_cast hsep x hx y hy hxy) (fun x hx => sphere_subset_closedBall (hN x hx))
  rw [finrank_euclideanSpace_fin] at h
  refine h.trans (pow_le_pow_left₀ (by positivity) ?_ n)
  rw [← sub_nonneg]
  have : (4 / η - (1 + 2 * 1 / η) : ℝ) = (2 - η) / η := by
    field_simp
    ring
  rw [NNReal.coe_one, this]
  exact div_nonneg (by linarith) hη.le

/-- **Lemma 13.1.1** (p. 314). A set `N ⊆ S^(n-1)` is an `η`-net if the distances of its points are
greater than `η` and `N` is maximal by inclusion with this property. For `0 < η ≤ 1` every subset of
`S^(n-1)` with distances greater than `η` has at most `(4 / η)^n` points, so this holds for every
`η`-net. Every point of the sphere is at distance at most `η` from every `η`-net, and `η`-nets
exist. -/
theorem lemma_13_1_1 {n : ℕ} {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    (∀ N ⊆ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, N.Pairwise (η < dist · ·) →
      N.Finite ∧ (N.ncard : ℝ) ≤ (4 / η) ^ n) ∧
    (∀ N, Maximal (fun N => N ⊆ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      N.Pairwise (η < dist · ·)) N → ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∃ y ∈ N, dist x y ≤ η) ∧
    ∃ N, Maximal (fun N => N ⊆ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      N.Pairwise (η < dist · ·)) N := by
  have h1 : ∀ N ⊆ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, N.Pairwise (η < dist · ·) →
      N.Finite ∧ (N.ncard : ℝ) ≤ (4 / η) ^ n := by
    intro N hN hsep
    have hfin : N.Finite := by
      by_contra hinf
      obtain ⟨k, hk⟩ := exists_nat_gt ((4 / η) ^ n)
      obtain ⟨M, hM, hMk⟩ := Set.Infinite.exists_subset_card_eq hinf k
      have := card_le_of_separated hη hη1 M (fun x hx => hN (hM hx))
        fun x hx y hy hxy => hsep (hM hx) (hM hy) hxy
      rw [hMk] at this
      exact absurd this (not_le.2 hk)
    refine ⟨hfin, ?_⟩
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact card_le_of_separated hη hη1 _ (fun x hx => hN (hfin.mem_toFinset.1 hx))
      fun x hx y hy hxy => hsep (hfin.mem_toFinset.1 hx) (hfin.mem_toFinset.1 hy) hxy
  refine ⟨h1, fun N hN x hx => ?_, ?_⟩
  · by_contra! h
    have h2 : x ∈ N := by
      refine hN.2 (y := insert x N) ⟨Set.insert_subset hx hN.1.1, ?_⟩ (Set.subset_insert _ _)
        (Set.mem_insert _ _)
      exact hN.1.2.insert fun y hy _ => ⟨h y hy, by rw [dist_comm]; exact h y hy⟩
    exact absurd (h x h2) (by simpa using hη.le)
  · refine zorn_subset {N | N ⊆ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      N.Pairwise (η < dist · ·)} fun c hc hchain =>
        ⟨⋃₀ c, ⟨Set.sUnion_subset fun N hN => (hc hN).1, ?_⟩, fun N => Set.subset_sUnion_of_mem⟩
    exact (Set.pairwise_sUnion hchain.directedOn).2 fun N hN => (hc hN).2

end LecturesOnDiscreteGeometry
