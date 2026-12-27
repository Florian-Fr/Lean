module

public import TopComb.ColorfulCaratheodory.OrientedMatroidLeray
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Convex hulls and cones of vectors in terms of the oriented matroid

Let `v e`, `e ∈ E`, be a finite family of vectors over an ordered field, and let `M` be its oriented
matroid `OrientedMatroid.ofVectors K v`. This module translates statements on convex hulls and
convex cones of the vectors into statements on `M`.

* `OrientedMatroid.exists_sum_eq_zero_of_mem_circuits`: every circuit consists of the signs of the
  coefficients of a linear dependency.
* `OrientedMatroid.sign_mem_vectors_ofVectors`: the signs of the coefficients of a linear dependency
  are a vector of `M`.
* `OrientedMatroid.containsPosCircuit_ofVectors_iff`: `U` contains a positive circuit of `M` if and
  only if `0` is in the convex hull of the vectors of `U`.
* `OrientedMatroid.mem_hull_ofVectors_iff`: `e` is in the hull of `U` in `M` if and only if `v e` is
  in the convex cone of the vectors of `U`.
* `OrientedMatroid.rank_ofVectors_le`: the rank of `M` is at most the dimension of the space.

## References

* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, Cambridge
  University Press, 1999.
* P. V. M. Blagojević, R. N. Karasev, B. Zsigri, *Cone and constrained colorful Carathéodory
  theorems*, arXiv:2607.06172.
-/

@[expose] public section

namespace TopComb.OrientedMatroid

open SignVector

variable {E K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] {v : E → V} {U : Set E} {e : E} {C : E → SignType}

/-- The signs of the coefficients of a linear dependency are a vector of the oriented matroid. -/
theorem sign_mem_vectors_ofVectors [Fintype E] {c : E → K} (hc : ∑ e, c e • v e = 0) :
    (fun e => SignType.sign (c e)) ∈ (ofVectors K v).vectors := by
  rintro X ⟨f, hf⟩
  have h0 : ∑ e, f (v e) * c e = 0 := by
    rw [← map_zero f, ← hc, map_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have h1 : ∀ e, X e * SignType.sign (c e) = SignType.sign (f (v e) * c e) := fun e => by
    rw [sign_mul, hf]
  simp only [Orth, h1, sign_eq_one_iff, sign_eq_neg_one_iff]
  constructor
  · rintro ⟨e, he⟩
    by_contra! h
    exact absurd h0 (Finset.sum_pos' (fun e _ => h e) ⟨e, Finset.mem_univ e, he⟩).ne'
  · rintro ⟨e, he⟩
    by_contra! h
    exact absurd h0 (Finset.sum_neg' (fun e _ => h e) ⟨e, Finset.mem_univ e, he⟩).ne

/-- Every circuit of the oriented matroid of a family of vectors consists of the signs of the
coefficients of a linear dependency. -/
theorem exists_sum_eq_zero_of_mem_circuits [Fintype E] (hC : C ∈ (ofVectors K v).circuits) :
    ∃ c : E → K, (∀ e, SignType.sign (c e) = C e) ∧ ∑ e, c e • v e = 0 := by
  classical
  have h1 := (isCircuit_toMatroid_iff.mpr ⟨C, hC, rfl⟩).not_indep
  rw [indep_toMatroid_ofVectors, linearIndepOn_iff''] at h1
  push Not at h1
  obtain ⟨t, c, ht, hct, h0, e, -, he⟩ := h1
  have h2 : ∑ e, c e • v e = 0 := by
    rw [← h0]
    exact (Finset.sum_subset (Finset.subset_univ t) fun f _ hf => by rw [hct f hf, zero_smul]).symm
  rw [← cocircuits_dual] at hC
  rcases eq_or_eq_neg_of_mem_cocircuits hC (sign_mem_vectors_ofVectors h2)
    (fun h => he (sign_eq_zero_iff.1 (congrFun h e))) (fun f hf => by
      by_cases hft : f ∈ t
      · exact absurd hf (ht hft)
      · exact sign_eq_zero_iff.2 (hct f hft)) with h | h
  · exact ⟨c, congrFun h, h2⟩
  · refine ⟨-c, fun f => ?_, by simp [h2]⟩
    rw [Pi.neg_apply, Left.sign_neg, congrFun h f, Pi.neg_apply, neg_neg]

/-- **Zero in a convex hull** (Lemma 4.2 (1) of arXiv:2607.06172): a set `U` contains a positive
circuit of the oriented matroid of the vectors `v e` if and only if `0` is in the convex hull of the
vectors `v u`, `u ∈ U`. -/
theorem containsPosCircuit_ofVectors_iff [Finite E] :
    (ofVectors K v).ContainsPosCircuit U ↔ (0 : V) ∈ convexHull K (v '' U) := by
  classical
  have := Fintype.ofFinite E
  constructor
  · rintro ⟨C, hC, h0, h1⟩
    obtain ⟨c, hc, h2⟩ := exists_sum_eq_zero_of_mem_circuits hC
    have hc0 : ∀ e, 0 ≤ c e := fun e => sign_nonneg_iff.1 (hc e ▸ h0 e)
    have hcU : ∀ e, c e ≠ 0 → e ∈ U := fun e he =>
      h1 e (hc e ▸ fun h => he (sign_eq_zero_iff.1 h))
    obtain ⟨e, he⟩ := Function.ne_iff.mp hC.2.1
    have hpos : 0 < ∑ e, c e := Finset.sum_pos' (fun e _ => hc0 e) ⟨e, Finset.mem_univ e,
      (hc0 e).lt_of_ne fun h => he (by rw [← hc e, ← h, sign_zero]; rfl)⟩
    have h3 : (Finset.univ.filter fun e => c e ≠ 0).centerMass c v = 0 := by
      have h4 : ∑ e with c e ≠ 0, c e • v e = ∑ e, c e • v e :=
        Finset.sum_filter_of_ne fun e _ h hce => h (by rw [hce, zero_smul])
      rw [Finset.centerMass, h4, h2, smul_zero]
    rw [← h3]
    refine Finset.centerMass_mem_convexHull _ (fun e _ => hc0 e) ?_ fun e he =>
      Set.mem_image_of_mem v (hcU e (Finset.mem_filter.1 he).2)
    rwa [Finset.sum_filter_ne_zero]
  · intro h
    rw [containsPosCircuit_iff]
    rintro ⟨X, ⟨f, hf⟩, hX⟩
    have h1 : convexHull K (v '' U) ⊆ {x | 0 < f x} :=
      convexHull_min (by
        rintro _ ⟨e, he, rfl⟩
        exact sign_eq_one_iff.1 ((hf e).trans (hX e he))) (convex_halfSpace_gt f.isLinear 0)
    exact absurd (h1 h) (by simp)

/-- **Vectors in a convex cone** (Lemma 4.2 (3) of arXiv:2607.06172): an element `e` is in the hull
of `U` in the oriented matroid of the vectors `v e` if and only if `v e` is in the convex cone
generated by the vectors `v u`, `u ∈ U`. The cone of the empty set is `{0}`. -/
theorem mem_hull_ofVectors_iff [Finite E] :
    e ∈ (ofVectors K v).hull U ↔ v e ∈ PointedCone.hull K (v '' U) := by
  classical
  have := Fintype.ofFinite E
  constructor
  · intro h
    by_cases heU : e ∈ U
    · exact Submodule.subset_span ⟨e, heU, rfl⟩
    obtain ⟨C, hC, h1, h2⟩ := (mem_hull_iff heU).mp h
    obtain ⟨c, hc, h3⟩ := exists_sum_eq_zero_of_mem_circuits hC
    have hce : c e < 0 := sign_eq_neg_one_iff.1 ((hc e).trans h1)
    have h4 : v e = ∑ f ∈ Finset.univ.erase e, ((-c e)⁻¹ * c f) • v f := by
      have h5 := Finset.add_sum_erase Finset.univ (fun f => c f • v f) (Finset.mem_univ e)
      rw [h3] at h5
      simp only [mul_smul, ← Finset.smul_sum]
      rw [eq_neg_of_add_eq_zero_right h5, ← neg_smul, smul_smul,
        inv_mul_cancel₀ (neg_ne_zero.2 hce.ne), one_smul]
    rw [h4]
    refine Submodule.sum_mem _ fun f hf => ?_
    have hfe := Finset.ne_of_mem_erase hf
    by_cases hcf : c f = 0
    · rw [hcf, mul_zero, zero_smul]
      exact Submodule.zero_mem _
    · have hfU : f ∈ U := (h2 f hfe).2 (hc f ▸ fun h => hcf (sign_eq_zero_iff.1 h))
      have hcf' : 0 ≤ c f := sign_nonneg_iff.1 (hc f ▸ (h2 f hfe).1)
      exact Submodule.smul_mem _ (⟨(-c e)⁻¹ * c f,
        mul_nonneg (inv_nonneg.2 (neg_nonneg.2 hce.le)) hcf'⟩ : {c : K // 0 ≤ c})
        (Submodule.subset_span ⟨f, hfU, rfl⟩)
  · rintro h X ⟨f, hf⟩ hX
    rw [← hf, sign_nonneg_iff]
    generalize v e = y at h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      exact sign_nonneg_iff.1 (hf u ▸ hX u hu)
    | zero => rw [map_zero]
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_nonneg hx hy
    | smul c x _ hx =>
      rw [show c • x = (c : K) • x from rfl, map_smul, smul_eq_mul]
      exact mul_nonneg c.2 hx

/-- The rank of the oriented matroid of a family of vectors is at most the dimension. -/
theorem rank_ofVectors_le [Finite E] [FiniteDimensional K V] :
    (ofVectors K v).rank ≤ Module.finrank K V := by
  obtain ⟨I, hI⟩ := (ofVectors K v).toMatroid.exists_isBase
  have h1 : LinearIndepOn K v I := indep_toMatroid_ofVectors.1 hI.indep
  have := Fintype.ofFinite I
  have h2 := h1.fintype_card_le_finrank
  have h3 := hI.encard_eq_eRank
  rw [← coe_rank, Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at h3
  have h4 : Fintype.card I = (ofVectors K v).rank := by exact_mod_cast h3
  rwa [← h4]

end TopComb.OrientedMatroid
