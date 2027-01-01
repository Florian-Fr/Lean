module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Separation of finitely many convex sets by affine functions

Let `C_i` be finitely many nonempty convex sets in a finite-dimensional real vector space whose
relative interiors have no common point. Then there are affine functions `ℓ_i`, not all zero, with
sum zero and `ℓ_i ≤ 0` on `C_i`. For two sets this is the separation by a hyperplane, with
`ℓ_2 = -ℓ_1`. For three or more sets the relative interiors may intersect pairwise.

* `TopComb.TverbergGraphs.exists_ne_zero_forall_nonpos_of_zero_notMem`: a nonempty convex set that
  does not contain zero lies in a closed half-space;
* `TopComb.TverbergGraphs.convex_intrinsicInterior`: relative interiors of convex sets are convex;
* `TopComb.TverbergGraphs.exists_affineMap_nonpos_of_iInter_eq_empty`:
  **Lemma 2.5 of arXiv:2611.41670**.

The functions are found from a linear function on the product of the spaces that is not positive on
the convex set of the families `(z_i - x)_i` with `z_i` in the relative interior of `C_i`; this set
does not contain zero.
-/

@[expose] public section

open Set Module

namespace TopComb.TverbergGraphs

section Halfspace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A nonempty convex set in a finite-dimensional space that does not contain zero lies in a closed
half-space with zero on its boundary. The set need not be closed, and its interior may be empty. -/
theorem exists_ne_zero_forall_nonpos_of_zero_notMem {S : Set F} (hS : Convex ℝ S)
    (hne : S.Nonempty) (h0 : (0 : F) ∉ S) : ∃ u : F →ₗ[ℝ] ℝ, u ≠ 0 ∧ ∀ s ∈ S, u s ≤ 0 := by
  by_cases hint : (interior S).Nonempty
  · obtain ⟨f, hf, h⟩ := geometric_hahn_banach_of_nonempty_interior_point hS
      (fun h => h0 (interior_subset h)) hint
    refine ⟨f.toLinearMap, fun h => hf (ContinuousLinearMap.coe_injective h), fun s hs => ?_⟩
    simpa using h s hs
  · obtain ⟨s₀, hs₀⟩ := hne
    have hdir : vectorSpan ℝ S < ⊤ := lt_top_iff_ne_top.2 fun h => hint <|
      hS.interior_nonempty_iff_affineSpan_eq_top.2 <|
        (AffineSubspace.direction_eq_top_iff_of_nonempty
          ⟨s₀, subset_affineSpan ℝ S hs₀⟩).1 (by rwa [direction_affineSpan])
    obtain ⟨f, hf, h⟩ := Submodule.exists_le_ker_of_lt_top _ hdir
    have hconst : ∀ s ∈ S, f s = f s₀ := fun s hs => by
      have := h (vsub_mem_vectorSpan ℝ hs hs₀)
      rwa [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at this
    rcases le_total (f s₀) 0 with hs | hs
    · exact ⟨f, hf, fun s hs' => (hconst s hs').trans_le hs⟩
    · exact ⟨-f, neg_ne_zero.2 hf, fun s hs' => by
        rw [LinearMap.neg_apply, hconst s hs']; exact neg_nonpos.2 hs⟩

end Halfspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The relative interior of a convex set is convex. -/
theorem convex_intrinsicInterior {C : Set E} (hC : Convex ℝ C) :
    Convex ℝ (intrinsicInterior ℝ C) :=
  convex_iff_openSegment_subset.2 fun _ hx _ hy =>
    hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
      (subset_intrinsicClosure (intrinsicInterior_subset hy))

variable [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]

/-- If the relative interiors of the nonempty convex sets `C_i` have no common point, there are
linear functions `u_i`, not all zero, with sum zero such that `∑_i u_i(z_i) ≤ 0` for all families of
points `z_i ∈ C_i`. -/
theorem exists_linearMap_sum_nonpos {C : ι → Set E} (hC : ∀ i, Convex ℝ (C i))
    (hne : ∀ i, (C i).Nonempty) (h : ⋂ i, intrinsicInterior ℝ (C i) = ∅) :
    ∃ u : ι → E →ₗ[ℝ] ℝ, u ≠ 0 ∧ ∑ i, u i = 0 ∧
      ∀ z : ι → E, (∀ i, z i ∈ C i) → ∑ i, u i (z i) ≤ 0 := by
  classical
  let S : Set (ι → E) := {w | ∃ x : E, ∀ i, w i + x ∈ intrinsicInterior ℝ (C i)}
  choose p hp using fun i => (hne i).intrinsicInterior (hC i)
  have hS : Convex ℝ S := by
    rintro w ⟨x, hx⟩ w' ⟨x', hx'⟩ s t hs ht hst
    refine ⟨s • x + t • x', fun i => ?_⟩
    have := convex_intrinsicInterior (hC i) (hx i) (hx' i) hs ht hst
    rwa [smul_add, smul_add, add_add_add_comm] at this
  obtain ⟨u, hu, huS⟩ := exists_ne_zero_forall_nonpos_of_zero_notMem hS
    ⟨p, 0, fun i => by simpa using hp i⟩ fun ⟨x, hx⟩ => by
      have : x ∈ ⋂ i, intrinsicInterior ℝ (C i) := mem_iInter.2 fun i => by simpa using hx i
      rwa [h] at this
  have hsum (w : ι → E) : u w = ∑ i, u (Pi.single i (w i)) := by
    rw [← map_sum, Finset.univ_sum_single]
  -- `u` vanishes on the diagonal
  have hdiag (x : E) : u (fun _ => x) = 0 := by
    have key (x : E) : u (fun _ => x) ≤ 0 := by
      by_contra! hx
      have h1 := huS (p + (((1 - u p) / u fun _ => x) • fun _ => x))
        ⟨-(((1 - u p) / u fun _ => x) • x), fun i => by simpa using hp i⟩
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hx.ne'] at h1
      linarith
    have h2 := key (-x)
    have h3 : u (fun _ => -x) = -u fun _ => x := by rw [← map_neg]; rfl
    exact le_antisymm (key x) (by linarith)
  refine ⟨fun i => u ∘ₗ LinearMap.single ℝ (fun _ => E) i, fun h0 => hu ?_, ?_, fun z hz => ?_⟩
  · refine LinearMap.ext fun w => ?_
    rw [hsum]
    exact Finset.sum_eq_zero fun i _ => LinearMap.congr_fun (congrFun h0 i) (w i)
  · refine LinearMap.ext fun x => ?_
    rw [LinearMap.sum_apply]
    exact (hsum fun _ => x).symm.trans (hdiag x)
  · change ∑ i, u (Pi.single i (z i)) ≤ 0
    rw [← hsum]
    by_contra! hpos
    have hp0 : u p ≤ 0 := huS p ⟨0, fun i => by simpa using hp i⟩
    -- a point of the segment from `p` to `z` close to `z`
    let t := (u z / 2 - u p) / (u z - u p)
    have hd : 0 < u z - u p := by linarith
    have ht0 : 0 < t := div_pos (by linarith) hd
    have ht1 : t < 1 := (div_lt_one hd).2 (by linarith)
    have h1 := huS ((1 - t) • p + t • z) ⟨0, fun i => by
      rw [add_zero]
      exact (hC i).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior (hp i)
        (subset_intrinsicClosure (hz i)) ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩⟩
    have h2 : t * (u z - u p) = u z / 2 - u p := div_mul_cancel₀ _ hd.ne'
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
    linarith

/-- **Separation of finitely many convex sets**, Lemma 2.5 of arXiv:2611.41670. If the relative
interiors of the nonempty convex sets `C_i` have no common point, there are affine functions `ℓ_i`,
not all zero, with sum zero and `ℓ_i ≤ 0` on `C_i`. For fewer than two sets the hypothesis on the
relative interiors is not satisfied. -/
theorem exists_affineMap_nonpos_of_iInter_eq_empty {C : ι → Set E}
    (hC : ∀ i, Convex ℝ (C i)) (hne : ∀ i, (C i).Nonempty)
    (h : ⋂ i, intrinsicInterior ℝ (C i) = ∅) :
    ∃ l : ι → E →ᵃ[ℝ] ℝ, l ≠ 0 ∧ (∀ z, ∑ i, l i z = 0) ∧ ∀ i, ∀ z ∈ C i, l i z ≤ 0 := by
  classical
  obtain ⟨u, hu, hu0, huC⟩ := exists_linearMap_sum_nonpos hC hne h
  choose p hp using hne
  have hbdd (i : ι) : BddAbove (u i '' C i) := by
    refine ⟨u i (p i) - ∑ j, u j (p j), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have h1 := huC (Function.update p i z) fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simpa using hz
      · simpa [hj] using hp j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1 ⊢
    rw [Function.update_self, Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]] at h1
    linarith
  let μ (i : ι) : ℝ := sSup (u i '' C i)
  have hμ (i : ι) {z : E} (hz : z ∈ C i) : u i z ≤ μ i := le_csSup (hbdd i) ⟨z, hz, rfl⟩
  have hι : Nonempty ι := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    exact hu (Subsingleton.elim _ _)
  have hm : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hμ0 : ∑ i, μ i ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 (i : ι) : ∃ z ∈ C i, μ i - ε / Fintype.card ι < u i z := by
      obtain ⟨_, ⟨z, hz, rfl⟩, h2⟩ := exists_lt_of_lt_csSup (Set.Nonempty.image (u i) ⟨p i, hp i⟩)
        (sub_lt_self (μ i) (div_pos hε hm))
      exact ⟨z, hz, h2⟩
    choose z hz hz' using h1
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hz' i).le
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hm.ne'] at h2
    linarith [huC z hz]
  let c (i : ι) : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ j, μ j - μ i
  refine ⟨fun i => (u i).toAffineMap + AffineMap.const ℝ E (c i), fun h0 => hu ?_, fun z => ?_,
    fun i z hz => ?_⟩
  · funext i
    have := congrArg AffineMap.linear (congrFun h0 i)
    simpa using this
  · have h1 : ∑ i, u i z = 0 := by rw [← LinearMap.sum_apply, hu0, LinearMap.zero_apply]
    change ∑ i, (u i z + c i) = 0
    rw [Finset.sum_add_distrib, h1, zero_add, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_inv_cancel_left₀ hm.ne', sub_self]
  · change u i z + ((Fintype.card ι : ℝ)⁻¹ * ∑ j, μ j - μ i) ≤ 0
    have h1 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hm.le) hμ0
    linarith [hμ i hz]

end TopComb.TverbergGraphs
