module

public import TopComb.DivisibleSets.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Small divisible subsets in the plane

A set of `4 (r - 1) + 2` points in the plane contains a subset of at most `3 r - 1` points that is
`(r, 1)`-divisible: it can be partitioned into `r` parts whose convex hulls have two different
common points.

By `TopComb.DivisibleSets.exists_subset_isDivisible_one_of_convex` there are `r` disjoint subsets
with at most three points each. If all of them have three points, let `K` be the intersection of the
triangles. Infinitely many points of `K` lie in the boundary of one of the triangles, hence on one
of its edges, and two of them lie on the same edge. So the third vertex of this triangle is not
needed.

## References

* J. R. Reay, *Several generalizations of Tverberg's theorem*, Israel J. Math. 34 (1979), 238–244.
-/

@[expose] public section

open Finset Module Set.Notation

namespace TopComb.DivisibleSets

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A point of a triangle in the plane lies on one of the edges or in the interior. -/
theorem mem_interior_or_exists_mem_convexHull_erase [DecidableEq V] (hV : finrank ℝ V = 2)
    {A : Finset V} (hA : #A = 3) {z : V} (hz : z ∈ convexHull ℝ (A : Set V)) :
    z ∈ interior (convexHull ℝ (A : Set V)) ∨
      ∃ v ∈ A, z ∈ convexHull ℝ (A.erase v : Set V) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by lia)
  by_cases hind : AffineIndependent ℝ ((↑) : A → V)
  swap
  · obtain ⟨v, hv⟩ := Caratheodory.mem_convexHull_erase hind hz
    exact .inr ⟨v, v.2, hv⟩
  let b : AffineBasis A ℝ V := ⟨(↑), hind,
    hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by rw [Fintype.card_coe, hA, hV])⟩
  have hrange : Set.range b = (A : Set V) := Subtype.range_coe
  by_cases hpos : ∀ v, 0 < b.coord v z
  · left
    rw [← hrange, b.interior_convexHull]
    exact hpos
  · right
    push Not at hpos
    obtain ⟨v, hv⟩ := hpos
    rw [← hrange, b.convexHull_eq_nonneg_coord] at hz
    have h0 : b.coord v z = 0 := le_antisymm hv (hz v)
    refine ⟨v, v.2, ?_⟩
    have h1 := b.linear_combination_coord_eq_self z
    have h2 := b.sum_coord_apply_eq_one z
    rw [← add_sum_erase univ _ (mem_univ v), h0] at h1 h2
    rw [zero_smul, zero_add] at h1
    rw [zero_add] at h2
    rw [← h1]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hz i) h2 fun i hi ↦
      subset_convexHull ℝ _ (mem_coe.2 (mem_erase.2 ⟨fun h ↦ ?_, i.2⟩))
    exact (mem_erase.1 hi).1 (Subtype.ext h)

/-- **A small divisible subset in the plane** (J. R. Reay, *Several generalizations of Tverberg's
theorem*, Corollary 7.3): a set of at least `4 (r - 1) + 2` points in the plane has a subset of at
most `3 r - 1` points that is `(r, 1)`-divisible. -/
theorem exists_subset_isDivisible_one_of_finrank_eq_two (hV : finrank ℝ V = 2) {r : ℕ} (hr : 1 ≤ r)
    {X : Finset V} (hX : 4 * (r - 1) + 2 ≤ #X) :
    ∃ Y ⊆ X, #Y ≤ 3 * r - 1 ∧ IsDivisible r 1 Y := by
  classical
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by lia)
  obtain rfl | hr2 := hr.eq_or_lt
  · obtain ⟨Y, hY, hYc⟩ := exists_subset_card_eq hX
    exact ⟨Y, hY, by lia, isDivisible_one_of_finrank_eq_two hV le_rfl hYc.ge⟩
  -- Triangles with two different common points.
  obtain ⟨x, y, hxy, hx, hy⟩ := exists_ne_isDivisiblePoint (X := X) hr (by rw [hV]; lia)
  have hinf : (segment ℝ x y).Infinite := by
    rw [segment_eq_image_lineMap]
    exact (Set.Icc_infinite zero_lt_one).image (AffineMap.lineMap_injective ℝ hxy).injOn
  obtain ⟨A, hA, hdisj, a, -, b, -, hab, hmem⟩ := exists_common_of_infinite hinf fun z hz ↦
    (convex_isDivisiblePoint hV (X := X) (r := r) (by lia)).segment_subset hx hy hz
  clear hinf hxy hx hy x y
  rw [hV] at hA
  -- It suffices that one of the triangles can be replaced by a segment.
  suffices h : ∃ B : Fin r → Finset V, (∀ k, B k ⊆ A k) ∧ (∃ k, #(B k) ≤ 2) ∧
      ∃ x y, x ≠ y ∧ ∀ k, x ∈ convexHull ℝ (B k : Set V) ∧ y ∈ convexHull ℝ (B k : Set V) by
    obtain ⟨B, hBA, ⟨k, hk⟩, x, y, hxy, hB⟩ := h
    refine ⟨univ.biUnion B, biUnion_subset.2 fun k _ ↦ (hBA k).trans (hA k).1, ?_,
      isDivisible_one_of_ne hr (fun k ↦ subset_biUnion_of_mem B (mem_univ k))
        (fun k l hkl ↦ (hdisj k l hkl).mono (hBA k) (hBA l)) hxy (fun k ↦ (hB k).1)
        fun k ↦ (hB k).2⟩
    calc #(univ.biUnion B) ≤ ∑ i, #(B i) := card_biUnion_le
      _ = #(B k) + ∑ i ∈ univ.erase k, #(B i) := (add_sum_erase _ _ (mem_univ k)).symm
      _ ≤ 2 + ∑ i ∈ univ.erase k, 3 := by
        refine add_le_add hk (sum_le_sum fun i _ ↦ ?_)
        exact (card_le_card (hBA i)).trans (hA i).2
      _ = 3 * r - 1 := by
        rw [sum_const, card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin, smul_eq_mul]
        lia
  by_cases hall : ∃ k, #(A k) ≤ 2
  · exact ⟨A, fun _ ↦ Subset.rfl, hall, a, b, hab, hmem⟩
  push Not at hall
  have hA3 : ∀ k, #(A k) = 3 := fun k ↦ le_antisymm (hA k).2 (hall k)
  set K : Set V := ⋂ k, convexHull ℝ (A k : Set V) with hK
  have hKconv : Convex ℝ K := convex_iInter fun k ↦ convex_convexHull ℝ _
  have hKc : IsCompact K := by
    refine IsCompact.of_isClosed_subset ((A ⟨0, hr⟩).finite_toSet.isCompact_convexHull ℝ) ?_
      (Set.iInter_subset _ _)
    exact isClosed_iInter fun k ↦ ((A k).finite_toSet.isCompact_convexHull ℝ).isClosed
  have haK : a ∈ K := Set.mem_iInter.2 fun k ↦ (hmem k).1
  have hbK : b ∈ K := Set.mem_iInter.2 fun k ↦ (hmem k).2
  -- Coordinates such that `φ a ≠ φ b`, and a direction `u` in the kernel of `φ`.
  obtain ⟨φ, hφ⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun _ : Unit ↦ a - b) fun _ ↦ sub_ne_zero.2 hab
  replace hφ : φ a ≠ φ b := by simpa [sub_ne_zero] using hφ ()
  obtain ⟨u, hu, hu0⟩ : ∃ u ∈ φ.ker, u ≠ 0 := by
    refine (Submodule.ne_bot_iff _).1 fun h ↦ ?_
    have h1 := φ.finrank_range_add_finrank_ker
    have h2 := Submodule.finrank_le φ.range
    rw [h, finrank_bot, hV] at h1
    rw [finrank_self] at h2
    lia
  obtain ⟨ψ, hψ⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun _ : Unit ↦ u) fun _ ↦ hu0
  replace hψ : ψ u ≠ 0 := hψ ()
  wlog hψ' : 0 < ψ u generalizing ψ
  · exact this (-ψ) (by simpa using hψ) (by
      rw [LinearMap.neg_apply, neg_pos]
      exact lt_of_le_of_ne (not_lt.1 hψ') hψ)
  -- On each line `φ = t`, a highest point of `K` lies on an edge of one of the triangles.
  have hedge : ∀ t ∈ φ '' segment ℝ a b, ∃ z ∈ K, φ z = t ∧
      ∃ k, ∃ v ∈ A k, z ∈ convexHull ℝ ((A k).erase v : Set V) := by
    rintro _ ⟨p, hp, rfl⟩
    have hφc : Continuous φ := φ.continuous_of_finiteDimensional
    have hψc : Continuous ψ := ψ.continuous_of_finiteDimensional
    obtain ⟨z, ⟨hzK, hz⟩, hmax⟩ := (hKc.inter_right
      ((isClosed_singleton (x := φ p)).preimage hφc)).exists_isMaxOn
      ⟨p, hKconv.segment_subset haK hbK hp, rfl⟩ hψc.continuousOn
    refine ⟨z, hzK, hz, ?_⟩
    by_contra! hnot
    have hint : z ∈ interior K := by
      rw [hK, interior_iInter_of_finite]
      exact Set.mem_iInter.2 fun k ↦ (mem_interior_or_exists_mem_convexHull_erase hV (hA3 k)
        (Set.mem_iInter.1 hzK k)).resolve_right fun ⟨v, hv, h⟩ ↦ hnot k v hv h
    have hlim : Filter.Tendsto (fun ε : ℝ ↦ z + ε • u) (nhdsWithin 0 (Set.Ioi 0)) (nhds z) := by
      have : Continuous fun ε : ℝ ↦ z + ε • u := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨ε, hεK, hε⟩ := ((hlim.eventually (mem_interior_iff_mem_nhds.1 hint)).and
      self_mem_nhdsWithin).exists
    have h1 : ψ (z + ε • u) ≤ ψ z := hmax ⟨hεK, by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hz ⊢
      rw [map_add, map_smul, LinearMap.mem_ker.1 hu, smul_zero, add_zero, hz]⟩
    rw [map_add, map_smul, smul_eq_mul] at h1
    have h2 : 0 < ε * ψ u := mul_pos hε hψ'
    linarith
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  choose! z hzK hzφ k v hv hzv using hedge
  have hinf : (φ '' segment ℝ a b).Infinite := by
    rw [segment_eq_image_lineMap, Set.image_image]
    refine (Set.Icc_infinite zero_lt_one).image fun s _ t _ hst ↦ ?_
    simp only [AffineMap.lineMap_apply_module, map_add, map_smul, smul_eq_mul] at hst
    have : (s - t) * (φ b - φ a) = 0 := by linear_combination hst
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd (sub_eq_zero.1 h).symm hφ
  -- Two of these points lie on the same edge.
  obtain ⟨s, hs, t, ht, hst, hkv⟩ := hinf.exists_ne_map_eq_of_mapsTo
    (f := fun t ↦ (k t, v t)) (t := (Set.univ : Set (Fin r)) ×ˢ (univ.biUnion A : Set V))
    (fun t ht ↦ ⟨Set.mem_univ _, mem_coe.2 (mem_biUnion.2 ⟨k t, mem_univ _, hv t ht⟩)⟩)
    (Set.finite_univ.prod (finite_toSet _))
  obtain ⟨hk, hv'⟩ := Prod.mk.inj hkv
  have hmemB : ∀ s' ∈ φ '' segment ℝ a b, k s' = k t → v s' = v t →
      ∀ l, z s' ∈ convexHull ℝ (Function.update A (k t) ((A (k t)).erase (v t)) l : Set V) := by
    intro s' hs' h1 h2 l
    by_cases hl : l = k t
    · subst hl
      rw [Function.update_self, ← h2, ← h1]
      exact hzv s' hs'
    · rw [Function.update_of_ne hl]
      exact Set.mem_iInter.1 (hzK s' hs') l
  refine ⟨Function.update A (k t) ((A (k t)).erase (v t)), fun l ↦ ?_, ⟨k t, ?_⟩, z s, z t, ?_,
    fun l ↦ ⟨hmemB s hs hk hv' l, hmemB t ht rfl rfl l⟩⟩
  · by_cases hl : l = k t
    · subst hl
      rw [Function.update_self]
      exact erase_subset _ _
    · rw [Function.update_of_ne hl]
  · rw [Function.update_self, card_erase_of_mem (hv t ht), hA3]
  · intro h
    exact hst (by rw [← hzφ s hs, ← hzφ t ht, h])

end TopComb.DivisibleSets
