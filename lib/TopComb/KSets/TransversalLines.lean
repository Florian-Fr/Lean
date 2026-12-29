module

public import TopComb.KSets.LovaszLemma
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Topology.Algebra.Order.Field
import TopComb.KSets.RayCrossings

/-!
# The Lovász lemma for transversal lines

Let `n` points of `ℝ^d` be in general position, `d ≥ 2`. By the Lovász lemma a line that is not
parallel to any halving facet meets the relative interiors of at most `C(n, d - 1) / 2` halving
facets. For an arbitrary line the bound holds for the number of the halving facets that the line
meets in one point of the relative interior: these facets are also met after a small change of the
direction of the line, and almost all directions are not parallel to any halving facet. For example,
the line can pass through two of the given points.

## Main results

* `TopComb.KSets.two_mul_ncard_halvingFacets_transversal_line_le`: **the Lovász lemma for the facets
  that are not parallel to the line**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Corollary 11.3.2.
-/

public section

open Module Finset EuclideanSpace Filter Topology

namespace TopComb.KSets

variable {ι : Type*} [Finite ι] {d : ℕ} {p : ι → EuclideanSpace ℝ (Fin d)}

/-- **The Lovász lemma for transversal lines.** Let `n` points of `ℝ^d`, `d ≥ 2`, be in general
position. A line `a + t v` meets the relative interiors of at most `C(n, d - 1) / 2` of the halving
facets that are not parallel to the line. -/
theorem two_mul_ncard_halvingFacets_transversal_line_le (hd : 2 ≤ d) (hp : InGeneralPosition p)
    (a v : EuclideanSpace ℝ (Fin d)) :
    2 * {T ∈ halvingFacets p | v ∉ vectorSpan ℝ (p '' T) ∧ ∃ (t : ℝ) (c : ι → ℝ),
      (∀ i ∈ T, 0 < c i) ∧ ∑ i ∈ T, c i = 1 ∧ a + t • v = ∑ i ∈ T, c i • p i}.ncard ≤
        (Nat.card ι).choose (d - 1) := by
  classical
  have := Fintype.ofFinite ι
  have hcard : ∀ T ∈ halvingFacets p, #T = d := fun T hT => hT.1.trans finrank_euclideanSpace_fin
  choose! f κ hf hf0 hκ1 hκ0 hspan hκ using fun (T : Finset ι) (hT : #T = d) =>
    exists_simplexForms (by omega : 0 < d) hp hT
  -- a direction that is not parallel to any halving facet
  obtain ⟨w, hw⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun T : halvingFacets p => (f T).linear) fun T => by
      by_contra! h
      exact hf T (hcard T T.2) (LinearMap.ext h)
  have hmap : ∀ (g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
      (u : EuclideanSpace ℝ (Fin d)), g (x + t • u) = g x + t * g.linear u := fun g x t u => by
    rw [add_comm, ← vadd_eq_add, g.map_vadd, map_smul, vadd_eq_add, smul_eq_mul, add_comm]
  have hlim : ∀ g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, Tendsto (fun ε : ℝ => g.linear (v + ε • w))
      (𝓝[≠] 0) (𝓝 (g.linear v)) := fun g => by
    simp only [map_add, map_smul, smul_eq_mul]
    exact tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have h1 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ T : halvingFacets p, (f T).linear (v + ε • w) ≠ 0 := by
    refine eventually_all.2 fun T => ?_
    by_cases h0 : (f T).linear v = 0
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [map_add, map_smul, h0, zero_add]
      exact smul_ne_zero hε (hw T)
    · exact (hlim _).eventually_ne h0
  -- the facets that the line meets are met by the lines near by
  have h2 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ T : halvingFacets p,
      (v ∉ vectorSpan ℝ (p '' (T : Finset ι)) ∧ ∃ (t : ℝ) (c : ι → ℝ), (∀ i ∈ T.1, 0 < c i) ∧
        ∑ i ∈ T.1, c i = 1 ∧ a + t • v = ∑ i ∈ T.1, c i • p i) →
      ∀ i ∈ T.1, 0 < κ T i (a + (-f T a / (f T).linear (v + ε • w)) • (v + ε • w)) := by
    refine eventually_all.2 fun T => ?_
    by_cases h : v ∉ vectorSpan ℝ (p '' (T : Finset ι)) ∧ ∃ (t : ℝ) (c : ι → ℝ),
      (∀ i ∈ T.1, 0 < c i) ∧ ∑ i ∈ T.1, c i = 1 ∧ a + t • v = ∑ i ∈ T.1, c i • p i
    swap
    · exact Eventually.of_forall fun ε h' => absurd h' h
    obtain ⟨hv, t, c, hc, hc1, ht⟩ := h
    have hT := hcard T T.2
    have h3 : f T (a + t • v) = 0 := by
      rw [ht, apply_sum_smul _ hc1]
      exact sum_eq_zero fun i hi => by rw [hf0 T hT i hi, mul_zero]
    have h4 : (f T).linear v ≠ 0 := fun h4 => by
      obtain ⟨i, hi⟩ := card_pos.1 (hT.symm ▸ (by omega : 0 < d))
      have h5 : f T (p i + (1 : ℝ) • v) = 0 := by rw [hmap, h4, hf0 T hT i hi, mul_zero, add_zero]
      have h6 := AffineSubspace.vsub_mem_direction (hspan T hT _ h5)
        (subset_affineSpan ℝ _ (Set.mem_image_of_mem p (mem_coe.2 hi)))
      rw [direction_affineSpan, one_smul, vsub_eq_sub, add_sub_cancel_left] at h6
      exact hv h6
    have h5 : ∀ i ∈ T.1, κ T i (a + t • v) = c i := fun i hi => by
      rw [ht, apply_sum_smul _ hc1, sum_eq_single i, hκ1 T hT i hi, mul_one]
      · exact fun j hj hji => by rw [hκ0 T hT i hi j hj hji.symm, mul_zero]
      · exact fun h' => absurd hi h'
    have h6 : -f T a / (f T).linear v = t := by
      rw [hmap] at h3
      rw [div_eq_iff h4]
      linarith
    have h7 : ∀ i ∈ T.1, ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
        0 < κ T i (a + (-f T a / (f T).linear (v + ε • w)) • (v + ε • w)) := fun i hi => by
      simp only [hmap]
      refine Tendsto.eventually_const_lt (v := c i) (hc i hi) ?_
      rw [← h5 i hi, hmap, ← h6]
      exact tendsto_const_nhds.add ((tendsto_const_nhds.div (hlim _) h4).mul (hlim _))
    filter_upwards [(eventually_all_finset T.1).2 h7] with ε h8 _
    exact h8
  obtain ⟨ε, h3, h4⟩ := (h1.and h2).exists
  have h5 : ∀ T ∈ halvingFacets p, v + ε • w ∉ vectorSpan ℝ (p '' T) := fun T hT h5 => by
    refine h3 ⟨T, hT⟩ ?_
    have h6 : vectorSpan ℝ (p '' T) ≤ LinearMap.ker (f T).linear := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
      change (f T).linear (p i -ᵥ p j) = 0
      rw [AffineMap.linear_apply_vsub, hf0 T (hcard T hT) i hi, hf0 T (hcard T hT) j hj, vsub_self]
    exact h6 h5
  refine (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard ?_ (Set.toFinite _))).trans
    (two_mul_ncard_halvingFacets_line_le hd hp a h5)
  rintro T ⟨hT, h6⟩
  have h7 : f T (a + (-f T a / (f T).linear (v + ε • w)) • (v + ε • w)) = 0 := by
    rw [hmap, div_mul_cancel₀ _ (h3 ⟨T, hT⟩)]
    exact add_neg_cancel _
  obtain ⟨h8, h9⟩ := hκ T (hcard T hT) _ h7
  exact ⟨hT, _, _, h4 ⟨T, hT⟩ h6, h8, h9.symm⟩

end TopComb.KSets
