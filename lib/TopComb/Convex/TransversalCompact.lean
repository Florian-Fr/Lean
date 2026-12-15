module

public import TopComb.Convex.HyperplaneTransversal

/-!
# Common hyperplane transversals of intersecting families of compact convex sets

Proposition 3.4.2 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext, 2003): if
`C₁, …, C_d` are families of nonempty compact convex sets in `ℝ^d` (`d ≥ 1`), each family
intersecting (any two members meet), some hyperplane meets every member of every family
(`exists_common_transversal_compact`). The families may be infinite.

For finite families, pick a point in each pairwise intersection; the convex hulls of the points
picked in each member are polytopes inside it that still meet pairwise, and Dol'nikov's theorem
for polytopes (`exists_common_transversal_polytopes`) applies (`exists_common_transversal_finite`).
For arbitrary families, the hyperplanes `⟪u, x⟫ = c` with unit normal meeting a compact set form a
compact set of pairs `(u, c)`; the finite case gives the finite intersection property, and
compactness of the pairs meeting one fixed member gives a common one.
-/

@[expose] public section

noncomputable section

open Finset Set Metric
open scoped RealInnerProductSpace

namespace TopComb.Transversal

variable {d : ℕ}

/-- Proposition 3.4.2 for finite families of convex sets. -/
theorem exists_common_transversal_finite (hd : 1 ≤ d) (F : Fin d → Finset (Set (Pt d)))
    (hconv : ∀ i, ∀ K ∈ F i, Convex ℝ K) (hint : ∀ i, ∀ K ∈ F i, ∀ K' ∈ F i, (K ∩ K').Nonempty) :
    ∃ (u : Pt d) (c : ℝ), u ≠ 0 ∧ ∀ i, ∀ K ∈ F i, ∃ z ∈ K, ⟪u, z⟫ = c := by
  classical
  choose! z hz using hint
  let Q : Fin d → Set (Pt d) → Finset (Pt d) := fun i K =>
    (F i).image (fun K' => z i K K') ∪ (F i).image (fun K' => z i K' K)
  have hQK : ∀ i, ∀ K ∈ F i, (Q i K : Set (Pt d)) ⊆ K := by
    intro i K hK x hx
    simp only [Q, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
      Finset.mem_coe] at hx
    rcases hx with ⟨K', hK', rfl⟩ | ⟨K', hK', rfl⟩
    · exact (hz i K hK K' hK').1
    · exact (hz i K' hK' K hK).2
  let P : Fin d → Finset (Finset (Pt d)) := fun i => (F i).image (Q i)
  obtain ⟨u, c, hu, hall⟩ := exists_common_transversal_polytopes hd P (by
    intro i A hA B hB
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨K', hK', rfl⟩ := Finset.mem_image.mp hB
    refine ⟨z i K K', subset_convexHull ℝ _ ?_, subset_convexHull ℝ _ ?_⟩
    · simp [Q]
      exact Or.inl ⟨K', hK', rfl⟩
    · simp [Q]
      exact Or.inr ⟨K, hK, rfl⟩)
  refine ⟨u, c, hu, fun i K hK => ?_⟩
  obtain ⟨y, hy, hyc⟩ := hall i (Q i K) (Finset.mem_image_of_mem _ hK)
  exact ⟨y, convexHull_min (hQK i K hK) (hconv i K hK) hy, hyc⟩

/-- The unit normals and offsets of the hyperplanes meeting a set. -/
def transversalPairs (K : Set (Pt d)) : Set (Pt d × ℝ) :=
  (fun p : Pt d × Pt d => (p.1, ⟪p.1, p.2⟫)) '' (sphere (0 : Pt d) 1 ×ˢ K)

theorem isCompact_transversalPairs {K : Set (Pt d)} (hK : IsCompact K) :
    IsCompact (transversalPairs K) :=
  ((isCompact_sphere 0 1).prod hK).image (by fun_prop)

theorem mem_transversalPairs_of {K : Set (Pt d)} {u : Pt d} (hu : u ≠ 0) {c : ℝ}
    {z : Pt d} (hz : z ∈ K) (hzc : ⟪u, z⟫ = c) : (‖u‖⁻¹ • u, ‖u‖⁻¹ * c) ∈ transversalPairs K :=
  ⟨(‖u‖⁻¹ • u, z), ⟨by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)], hz⟩, by
    show (_, _) = _
    rw [inner_smul_left, hzc]
    simp⟩

/-- **Proposition 3.4.2** of J. Matoušek, *Using the Borsuk–Ulam Theorem*: if `C₁, …, C_d` are
intersecting families of nonempty compact convex sets in `ℝ^d` (`d ≥ 1`), some hyperplane
`⟪u, x⟫ = c` (`u ≠ 0`) meets every member of every family. -/
theorem exists_common_transversal_compact (hd : 1 ≤ d) (C : Fin d → Set (Set (Pt d)))
    (hcpt : ∀ i, ∀ K ∈ C i, IsCompact K) (hconv : ∀ i, ∀ K ∈ C i, Convex ℝ K)
    (hint : ∀ i, ∀ K ∈ C i, ∀ K' ∈ C i, (K ∩ K').Nonempty) :
    ∃ (u : Pt d) (c : ℝ), u ≠ 0 ∧ ∀ i, ∀ K ∈ C i, ∃ z ∈ K, ⟪u, z⟫ = c := by
  classical
  by_cases hempty : ∀ i, C i = ∅
  · refine ⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, ?_, fun i K hK => ?_⟩
    · intro h
      have := congrArg (fun v : Pt d => v ⟨0, hd⟩) h
      simp at this
    · rw [hempty i] at hK
      exact absurd hK (Set.notMem_empty K)
  push Not at hempty
  obtain ⟨i₀, K₀, hK₀⟩ := hempty
  let ι := Σ i : Fin d, C i
  let t : ι → Set (Pt d × ℝ) := fun m => transversalPairs m.2.1
  obtain ⟨⟨u, c⟩, hs, hmem⟩ := (isCompact_transversalPairs (hcpt i₀ K₀ hK₀)).inter_iInter_nonempty
    t (fun m => (isCompact_transversalPairs (hcpt m.1 m.2.1 m.2.2)).isClosed) (fun J => by
      let F : Fin d → Finset (Set (Pt d)) := fun i =>
        (J.filter fun m => m.1 = i).image (fun m => m.2.1) ∪ if i = i₀ then {K₀} else ∅
      have hF : ∀ i, ∀ K ∈ F i, K ∈ C i := by
        intro i K hK
        simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hK
        rcases hK with ⟨m, ⟨-, rfl⟩, rfl⟩ | hK
        · exact m.2.2
        · split_ifs at hK with h
          · rw [Finset.mem_singleton.mp hK, h]
            exact hK₀
          · exact absurd hK (Finset.notMem_empty _)
      obtain ⟨u, c, hu, hall⟩ := exists_common_transversal_finite hd F
        (fun i K hK => hconv i K (hF i K hK))
        (fun i K hK K' hK' => hint i K (hF i K hK) K' (hF i K' hK'))
      have hpair : ∀ i, ∀ K ∈ F i, (‖u‖⁻¹ • u, ‖u‖⁻¹ * c) ∈ transversalPairs K := by
        intro i K hK
        obtain ⟨z, hz, hzc⟩ := hall i K hK
        exact mem_transversalPairs_of hu hz hzc
      refine ⟨(‖u‖⁻¹ • u, ‖u‖⁻¹ * c), hpair i₀ K₀ (by simp [F]), ?_⟩
      simp only [Set.mem_iInter]
      intro m hm
      exact hpair m.1 m.2.1 (by
        simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
        exact Or.inl ⟨m, ⟨hm, rfl⟩, rfl⟩))
  obtain ⟨⟨u', z₀⟩, ⟨hu', -⟩, hu'c⟩ := hs
  simp only [Prod.mk.injEq] at hu'c
  obtain ⟨rfl, -⟩ := hu'c
  refine ⟨u', c, ne_zero_of_mem_unit_sphere ⟨u', hu'⟩, fun i K hK => ?_⟩
  obtain ⟨⟨v, z⟩, ⟨-, hz⟩, hvz⟩ := Set.mem_iInter.mp hmem ⟨i, K, hK⟩
  simp only [Prod.mk.injEq] at hvz
  obtain ⟨rfl, hzc⟩ := hvz
  exact ⟨z, hz, hzc⟩

end TopComb.Transversal
