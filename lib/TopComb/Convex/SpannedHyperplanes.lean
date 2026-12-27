module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Points on many spanned hyperplanes

Let `n` points in `ℝ^d` be in general position, that is, any at most `d + 1` of them are affinely
independent. Every `d` of them span a hyperplane. A point of the space lies on at most
`d n ^ (d - 1)` of these hyperplanes, and hence on the boundary of at most `d n ^ d` of the
simplices spanned by `d + 1` of the points.

* `TopComb.card_filter_mem_affineSpan_le`: the bound for affine subspaces spanned by `k` points
  if any `k + 1` of the points are affinely independent.
* `TopComb.exists_mem_affineSpan_erase_of_mem_frontier`: a point on the boundary of a simplex lies
  in the affine hull of a facet.
* `TopComb.ncard_mem_frontier_le`: the bound for the boundaries of simplices.
* `TopComb.ncard_mem_convexHull_le_add`: all but `d n ^ d` of the simplices that contain a point
  contain it in the interior.

For every set `S` of points whose affine hull contains `a` let `K ⊆ S` be a minimal subset whose
affine hull contains `a`. By general position two different minimal sets with `j` elements have at
most `j - 2` common elements. So there are at most `n ^ (j - 1)` such sets, and each of them is
contained in at most `n ^ (k - j)` sets with `k` elements.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Lemma 9.1.2.
-/

@[expose] public section

open Finset

namespace TopComb

section AffineSpan

variable {𝕜 E P V : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddTorsor E P]

/-- Two sets `K₁`, `K₂` with affinely independent union whose affine hulls contain a point `a`, and
such that no proper subset of `K₁` has this property: then `K₁ ⊆ K₂`. -/
private theorem subset_of_minimal [DecidableEq V] {p : V → P} {a : P} {K₁ K₂ : Finset V}
    (hind : AffineIndependent 𝕜 fun i : (K₁ ∪ K₂ : Finset V) => p i)
    (h1 : a ∈ affineSpan 𝕜 (p '' (K₁ : Set V))) (h2 : a ∈ affineSpan 𝕜 (p '' (K₂ : Set V)))
    (hmin : ∀ L ⊂ K₁, a ∉ affineSpan 𝕜 (p '' (L : Set V))) : K₁ ⊆ K₂ := by
  have himg : ∀ K ⊆ K₁ ∪ K₂, (fun i : (K₁ ∪ K₂ : Finset V) => p i) '' {i | i.1 ∈ K} =
      p '' (K : Set V) := by
    intro K hK
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hK hi⟩, hi, rfl⟩
  have h3 := hind.inf_affineSpan_eq_affineSpan_inter {i | i.1 ∈ K₁} {i | i.1 ∈ K₂}
  have h4 : ({i | i.1 ∈ K₁} ∩ {i | i.1 ∈ K₂} : Set (K₁ ∪ K₂ : Finset V)) =
      {i | i.1 ∈ K₁ ∩ K₂} := by
    ext i
    simp
  rw [h4, himg _ subset_union_left, himg _ subset_union_right,
    himg _ (inter_subset_left.trans subset_union_left)] at h3
  have h5 : a ∈ affineSpan 𝕜 (p '' ((K₁ ∩ K₂ : Finset V) : Set V)) := h3 ▸ ⟨h1, h2⟩
  by_contra h
  exact hmin _ (inter_subset_left.ssubset_of_ne fun h' => h (inter_eq_left.1 h')) h5

open Classical in
/-- If any at most `k + 1` of `n` points are affinely independent, then every point `a` lies in the
affine hulls of at most `k n ^ (k - 1)` of the sets of `k` points. -/
theorem card_filter_mem_affineSpan_le [Fintype V] {k : ℕ} {p : V → P}
    (hp : ∀ s : Finset V, #s ≤ k + 1 → AffineIndependent 𝕜 fun i : s => p i) (a : P) :
    #{S : Finset V | #S = k ∧ a ∈ affineSpan 𝕜 (p '' (S : Set V))} ≤
      k * Fintype.card V ^ (k - 1) := by
  let M : ℕ → Finset (Finset V) := fun j => {K | #K = j ∧ a ∈ affineSpan 𝕜 (p '' (K : Set V)) ∧
    ∀ L ⊂ K, a ∉ affineSpan 𝕜 (p '' (L : Set V))}
  have hne : ∀ K : Finset V, a ∈ affineSpan 𝕜 (p '' (K : Set V)) → K.Nonempty := by
    intro K hK
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [coe_empty, Set.image_empty, AffineSubspace.span_empty] at hK
    exact AffineSubspace.notMem_bot 𝕜 _ a hK
  -- the minimal sets
  have hM : ∀ j ∈ Icc 1 k, #(M j) ≤ Fintype.card V ^ (j - 1) := by
    intro j hj
    obtain ⟨hj1, hjk⟩ := mem_Icc.1 hj
    have hK : ∀ K ∈ M j, K.Nonempty := fun K hK => hne K (mem_filter.1 hK).2.2.1
    rcases (M j).eq_empty_or_nonempty with h0 | ⟨K₀, hK₀⟩
    · rw [h0]
      exact Nat.zero_le _
    have : Nonempty V := (hK K₀ hK₀).to_type
    choose! x hx using hK
    refine (card_le_card_of_injOn (t := powersetCard (j - 1) (univ : Finset V))
      (fun K => K.erase (x K)) (fun K hK => ?_) fun K hK K' hK' h => ?_).trans ?_
    · refine mem_coe.2 (mem_powersetCard.2 ⟨subset_univ _, ?_⟩)
      rw [card_erase_of_mem (hx K hK), (mem_filter.1 hK).2.1]
    · obtain ⟨h1, h2, h3⟩ := (mem_filter.1 (mem_coe.1 hK)).2
      obtain ⟨h1', h2', -⟩ := (mem_filter.1 (mem_coe.1 hK')).2
      have h : K.erase (x K) = K'.erase (x K') := h
      refine eq_of_subset_of_card_le (subset_of_minimal (hp _ ?_) h2 h2' h3) (by rw [h1, h1'])
      have h4 : K ∪ K' ⊆ insert (x K) K' := by
        refine union_subset (fun y hy => ?_) (subset_insert _ _)
        by_cases hxy : y = x K
        · exact mem_insert.2 (.inl hxy)
        · exact mem_insert.2 (.inr (mem_of_mem_erase (h ▸ mem_erase.2 ⟨hxy, hy⟩)))
      exact (card_le_card h4).trans ((card_insert_le _ _).trans (by omega))
    · rw [card_powersetCard, card_univ]
      exact Nat.choose_le_pow _ _
  have hsub : ({S : Finset V | #S = k ∧ a ∈ affineSpan 𝕜 (p '' (S : Set V))} : Finset _) ⊆
      (Icc 1 k).biUnion fun j => (M j).biUnion fun K => {S | #S = k ∧ K ⊆ S} := by
    intro S hS
    obtain ⟨hS1, hS2⟩ := (mem_filter.1 hS).2
    obtain ⟨K, hK, hmin⟩ := exists_minimal_le_of_wellFoundedLT
      (fun K : Finset V => a ∈ affineSpan 𝕜 (p '' (K : Set V))) S hS2
    refine mem_biUnion.2 ⟨#K, mem_Icc.2 ⟨(hne K hmin.1).card_pos, hS1 ▸ card_le_card hK⟩,
      mem_biUnion.2 ⟨K, mem_filter.2 ⟨mem_univ _, rfl, hmin.1, fun L hL h => ?_⟩,
        mem_filter.2 ⟨mem_univ _, hS1, hK⟩⟩⟩
    exact hL.not_subset (hmin.2 h hL.subset)
  have hsup : ∀ K : Finset V, #K ≤ k → #{S : Finset V | #S = k ∧ K ⊆ S} ≤
      Fintype.card V ^ (k - #K) := by
    intro K hK
    refine (card_le_card_of_injOn (t := powersetCard (k - #K) (univ : Finset V))
      (fun S => S \ K) (fun S hS => ?_) fun S hS S' hS' h => ?_).trans ?_
    · obtain ⟨h1, h2⟩ := (mem_filter.1 (mem_coe.1 hS)).2
      exact mem_coe.2 (mem_powersetCard.2 ⟨subset_univ _, by rw [card_sdiff_of_subset h2, h1]⟩)
    · have h1 := (mem_filter.1 (mem_coe.1 hS)).2.2
      have h2 := (mem_filter.1 (mem_coe.1 hS')).2.2
      have h : S \ K = S' \ K := h
      rw [← sdiff_union_of_subset h1, h, sdiff_union_of_subset h2]
    · rw [card_powersetCard, card_univ]
      exact Nat.choose_le_pow _ _
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ (Fintype.card V ^ (k - 1)) fun j hj => ?_).trans_eq (by simp)
  obtain ⟨hj1, hjk⟩ := mem_Icc.1 hj
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (Fintype.card V ^ (k - j))
    fun K hK => ?_).trans ?_)
  · have h1 : #K = j := (mem_filter.1 hK).2.1
    rw [← h1]
    exact hsup K (h1 ▸ hjk)
  · rw [smul_eq_mul]
    refine (Nat.mul_le_mul_right _ (hM j hj)).trans_eq ?_
    rw [← pow_add]
    congr 1
    omega

end AffineSpan

section Boundary

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}

/-- A point on the boundary of a simplex with `d + 1` affinely independent vertices in a space of
dimension `d` lies in the affine hull of a facet. -/
theorem exists_mem_affineSpan_erase_of_mem_frontier [DecidableEq V]
    (hd : Module.finrank ℝ E = d) {p : V → E} {S : Finset V} (hS : #S = d + 1)
    (hind : AffineIndependent ℝ fun i : S => p i) {a : E}
    (ha : a ∈ frontier (convexHull ℝ (p '' (S : Set V)))) :
    ∃ i ∈ S, a ∈ affineSpan ℝ (p '' ((S.erase i : Finset V) : Set V)) := by
  have hr : Set.range (fun i : S => p i) = p '' (S : Set V) := by
    ext x
    simp
  let b : AffineBasis S ℝ E := ⟨fun i => p i, hind,
    (hind.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 (by rw [Fintype.card_coe, hS, hd])⟩
  have hb : ⇑b = fun i : S => p i := rfl
  rw [← hr, ← hb] at ha
  have hcl : IsClosed (convexHull ℝ (Set.range b)) :=
    ((Set.finite_range b).isCompact_convexHull ℝ).isClosed
  rw [frontier, hcl.closure_eq, b.interior_convexHull] at ha
  obtain ⟨h1, h2⟩ := ha
  rw [b.convexHull_eq_nonneg_coord] at h1
  simp only [Set.mem_ofPred_eq, not_forall, not_lt] at h1 h2
  obtain ⟨i, hi⟩ := h2
  have hi0 : b.coord i a = 0 := le_antisymm hi (h1 i)
  refine ⟨i, i.2, ?_⟩
  have h3 : ∑ j ∈ univ.erase i, b.coord j a = 1 := by
    rw [← b.sum_coord_apply_eq_one a, ← add_sum_erase univ _ (mem_univ i), hi0, zero_add]
  have h4 : a = (univ.erase i).affineCombination ℝ b fun j => b.coord j a := by
    rw [affineCombination_eq_linear_combination _ _ _ h3]
    conv_lhs => rw [← b.linear_combination_coord_eq_self a,
      ← add_sum_erase univ _ (mem_univ i), hi0, zero_smul, zero_add]
  rw [h4]
  refine affineSpan_mono ℝ ?_ (affineCombination_mem_affineSpan_image h3
    (fun j hj hj' => absurd hj hj') b (s' := ((univ.erase i : Finset S) : Set S)))
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨j, mem_coe.2 (mem_erase.2 ⟨fun h => ne_of_mem_erase (mem_coe.1 hj) (Subtype.ext h), j.2⟩),
    rfl⟩

/-- **Points on the boundary of many simplices**: if `n` points in a space of dimension `d` are in
general position, then every point `a` lies on the boundary of at most `d n ^ d` of the simplices
with vertices at `d + 1` of the points. -/
theorem ncard_mem_frontier_le [Fintype V] (hd : Module.finrank ℝ E = d) {p : V → E}
    (hp : ∀ s : Finset V, #s ≤ d + 1 → AffineIndependent ℝ fun i : s => p i) (a : E) :
    {S : Finset V | #S = d + 1 ∧ a ∈ frontier (convexHull ℝ (p '' (S : Set V)))}.ncard ≤
      d * Fintype.card V ^ d := by
  classical
  let T : Finset (Finset V) := {S | #S = d ∧ a ∈ affineSpan ℝ (p '' (S : Set V))}
  have hT : #T ≤ d * Fintype.card V ^ (d - 1) := card_filter_mem_affineSpan_le (𝕜 := ℝ) hp a
  have hsub : {S : Finset V | #S = d + 1 ∧ a ∈ frontier (convexHull ℝ (p '' (S : Set V)))} ⊆
      ((T ×ˢ (univ : Finset V)).image fun x => insert x.2 x.1 : Finset (Finset V)) := by
    rintro S ⟨hS, ha⟩
    obtain ⟨i, hi, hai⟩ := exists_mem_affineSpan_erase_of_mem_frontier hd hS (hp S hS.le) ha
    refine mem_coe.2 (mem_image.2 ⟨(S.erase i, i), mem_product.2
      ⟨mem_filter.2 ⟨mem_univ _, ?_, hai⟩, mem_univ _⟩, insert_erase hi⟩)
    rw [card_erase_of_mem hi, hS, Nat.add_sub_cancel]
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine card_image_le.trans ?_
  rw [card_product, card_univ]
  refine (Nat.mul_le_mul_right _ hT).trans ?_
  rcases d with _ | d
  · simp
  · rw [Nat.add_sub_cancel, mul_assoc, ← pow_succ]

/-- For points in general position all but `d n ^ d` of the simplices in a family `F` that contain a
point `a` contain it in the interior. -/
theorem ncard_mem_convexHull_le_add [Fintype V] (hd : Module.finrank ℝ E = d) {p : V → E}
    (hp : ∀ s : Finset V, #s ≤ d + 1 → AffineIndependent ℝ fun i : s => p i)
    {F : Finset (Finset V)} (hF : ∀ S ∈ F, #S = d + 1) (a : E) :
    {S | S ∈ F ∧ a ∈ convexHull ℝ (p '' (S : Set V))}.ncard ≤
      {S | S ∈ F ∧ a ∈ interior (convexHull ℝ (p '' (S : Set V)))}.ncard +
        d * Fintype.card V ^ d := by
  classical
  refine le_trans (Set.ncard_le_ncard (t := {S | S ∈ F ∧
    a ∈ interior (convexHull ℝ (p '' (S : Set V)))} ∪ {S : Finset V | #S = d + 1 ∧
      a ∈ frontier (convexHull ℝ (p '' (S : Set V)))}) (fun S hS => ?_) (Set.toFinite _))
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left (ncard_mem_frontier_le hd hp a) _))
  by_cases h : a ∈ interior (convexHull ℝ (p '' (S : Set V)))
  · exact .inl ⟨hS.1, h⟩
  · exact .inr ⟨hF S hS.1, subset_closure hS.2, h⟩

end Boundary

end TopComb
