module

public import TopComb.Combinatorics.AlonFuredi
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Basic.Real.Basic

/-!
# Nondegenerate hyperplane covers of the cube

A finite set `𝓗` of hyperplanes in `ℝ^n` is a nondegenerate cover of the vertices `{0, 1}^n` of the
cube if for every vertex `v` and every coordinate `i` some hyperplane in `𝓗` contains `v` and has a
normal vector with nonzero `i`-th coordinate. Such a set has at least `n / 2` elements. Skew covers,
that is, covers by hyperplanes all of whose normal coordinates are nonzero, are nondegenerate, and
for `n ≥ 2` there is a skew cover with `n` elements.

For the lower bound let `w` be a vertex in the smallest number of hyperplanes, and let `𝓗_w` be the
set of hyperplanes through `w`. There is a set `S` of at least `n / 2` coordinates such that every
vertex `v ≠ w` that differs from `w` only in coordinates in `S` is missed by a hyperplane of `𝓗_w`.
By the choice of `w` such a `v` is in a hyperplane of `𝓗 \ 𝓗_w`. So `𝓗 \ 𝓗_w` covers all vertices of
a face of dimension `|S|` except `w`, and it has at least `|S|` elements by the Alon–Füredi theorem.

## Main results

* `TopComb.IsNondegenerateCover`, `TopComb.IsSkewCover`: the definitions.
* `TopComb.isNondegenerateCover_iff_edges`: nondegeneracy in terms of the edges of the cube.
* `TopComb.IsNondegenerateCover.half_le_card`: the bound `n / 2 ≤ |𝓗|`.
* `TopComb.IsNondegenerateCover.half_add_one_le_card`: the bound `n / 2 + 1 ≤ |𝓗|` for `n ≥ 1`.
* `TopComb.IsSkewCover.half_le_card`: the bound for skew covers.
* `TopComb.isSkewCover_layerCover`, `TopComb.card_layerCover`,
  `TopComb.exists_isNondegenerateCover_card_eq`: the covers with `n` elements for `n ≥ 2`.

## References

* L. Sauermann, Z. Xu, *Nondegenerate hyperplane covers of the hypercube*, arXiv:2507.00773
* N. Linial, J. Radhakrishnan, *Essential covers of the cube by hyperplanes*, J. Combin. Theory
  Ser. A 109 (2005), 331–338
-/

@[expose] public section

open Finset

namespace TopComb

variable {ι : Type*}

/-! ### Coordinates in which a family of vectors has equal signs -/

/-- Let `U` be the union of the supports of a finite family of vectors. There is a set `S` of at
least half of the elements of `U` such that for every nonempty `A ⊆ S` some vector of the family has
a nonzero sum of its coordinates in `A`. -/
theorem exists_card_le_two_mul_forall_sum_ne_zero [Fintype ι] {κ M : Type*} [AddCommGroup M]
    [LinearOrder M] [IsOrderedAddMonoid M] (J : Finset κ) (a : κ → ι → M) :
    ∃ S : Finset ι, #{i | ∃ j ∈ J, a j i ≠ 0} ≤ 2 * #S ∧ (∀ i ∈ S, ∃ j ∈ J, a j i ≠ 0) ∧
      ∀ A ⊆ S, A.Nonempty → ∃ j ∈ J, ∑ i ∈ A, a j i ≠ 0 := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, fun A hA h => absurd (subset_empty.1 hA) h.ne_empty⟩
  | insert k J hk ih =>
    obtain ⟨S, hcard, hSU, hS⟩ := ih
    let U : Finset ι := {i | ∃ j ∈ J, a j i ≠ 0}
    have hU (i : ι) : i ∉ U → ∀ j ∈ J, a j i = 0 := by simp [U]
    let P : Finset ι := {i | i ∉ U ∧ 0 < a k i}
    let N : Finset ι := {i | i ∉ U ∧ a k i < 0}
    -- the larger one of the sets of coordinates with positive and with negative sign
    obtain ⟨T, hTU, hTcard, hT⟩ : ∃ T : Finset ι, (∀ i ∈ T, i ∉ U ∧ a k i ≠ 0) ∧
        #P + #N ≤ 2 * #T ∧ ∀ A ⊆ T, A.Nonempty → ∑ i ∈ A, a k i ≠ 0 := by
      rcases le_total #N #P with h | h
      · refine ⟨P, fun i hi => ?_, by omega, fun A hA hne => (sum_pos (fun i hi => ?_) hne).ne'⟩
        · have := (mem_filter.1 hi).2
          exact ⟨this.1, this.2.ne'⟩
        · exact (mem_filter.1 (hA hi)).2.2
      · refine ⟨N, fun i hi => ?_, by omega, fun A hA hne => (sum_neg (fun i hi => ?_) hne).ne⟩
        · have := (mem_filter.1 hi).2
          exact ⟨this.1, this.2.ne⟩
        · exact (mem_filter.1 (hA hi)).2.2
    have hST : Disjoint S T := disjoint_left.2 fun i hiS hiT =>
      (hTU i hiT).1 (by simpa [U] using hSU i hiS)
    refine ⟨S ∪ T, ?_, fun i hi => ?_, fun A hA hne => ?_⟩
    · have hsub : ({i | ∃ j ∈ insert k J, a j i ≠ 0} : Finset ι) ⊆ U ∪ (P ∪ N) := by
        intro i hi
        by_cases hiU : i ∈ U
        · exact mem_union_left _ hiU
        · obtain ⟨j, hj, hji⟩ := (mem_filter.1 hi).2
          obtain rfl | hj := mem_insert.1 hj
          · rcases hji.lt_or_gt with h | h
            · simp [N, hiU, h]
            · simp [P, hiU, h]
          · exact absurd (hU i hiU j hj) hji
      have h1 := card_le_card hsub
      have h2 := card_union_le U (P ∪ N)
      have h3 := card_union_le P N
      have h4 : #U ≤ 2 * #S := hcard
      rw [card_union_of_disjoint hST]
      omega
    · rcases mem_union.1 hi with h | h
      · obtain ⟨j, hj, hji⟩ := hSU i h
        exact ⟨j, mem_insert_of_mem hj, hji⟩
      · exact ⟨k, mem_insert_self _ _, (hTU i h).2⟩
    · by_cases h : (A ∩ S).Nonempty
      · obtain ⟨j, hj, hsum⟩ := hS (A ∩ S) inter_subset_right h
        refine ⟨j, mem_insert_of_mem hj, ?_⟩
        rwa [← sum_subset (inter_subset_left : A ∩ S ⊆ A) fun i hiA hi => ?_]
        have hiT : i ∈ T := (mem_union.1 (hA hiA)).resolve_left fun h => hi (mem_inter.2 ⟨hiA, h⟩)
        exact hU i (hTU i hiT).1 j hj
      · refine ⟨k, mem_insert_self _ _, hT A (fun i hi => ?_) hne⟩
        exact (mem_union.1 (hA hi)).resolve_left fun hiS => h ⟨i, mem_inter.2 ⟨hi, hiS⟩⟩

/-! ### Edges of the cube -/

/-- `v` and `v'` are the endpoints of an edge of the cube: two vertices that differ in exactly one
coordinate. -/
def IsCubeEdge (v v' : ι → ℝ) : Prop :=
  v ∈ cubeVertices ι ℝ ∧ v' ∈ cubeVertices ι ℝ ∧ ∃! i, v i ≠ v' i

/-- The edge at the vertex `v` in the direction of the `i`-th coordinate. -/
theorem isCubeEdge_add_single [DecidableEq ι] {v : ι → ℝ} (hv : v ∈ cubeVertices ι ℝ) (i : ι) :
    IsCubeEdge v (v + Pi.single i (1 - 2 * v i)) := by
  have hne : (1 : ℝ) - 2 * v i ≠ 0 := by
    rcases hv i with h | h <;> rw [h] <;> norm_num
  refine ⟨hv, fun j => ?_, i, by simpa using hne, fun j hj => ?_⟩
  · by_cases h : j = i
    · subst h
      rcases hv j with h | h <;> simp [h]
      norm_num
    · simpa [Pi.single_apply, h] using hv j
  · by_contra h
    simp [h] at hj

/-- Every edge of the cube at `v` is parallel to a coordinate direction. -/
theorem IsCubeEdge.exists_eq_add_single [DecidableEq ι] {v v' : ι → ℝ} (h : IsCubeEdge v v') :
    ∃ i, v' = v + Pi.single i (1 - 2 * v i) := by
  obtain ⟨hv, hv', i, hi, huniq⟩ := h
  refine ⟨i, funext fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    rcases hv j with h | h <;> rcases hv' j with h' | h' <;> simp [h, h'] at hi ⊢
    norm_num
  · simpa [Pi.single_apply, hj] using (not_not.1 fun h => hj (huniq j h)).symm

/-! ### Nondegenerate covers -/

variable [Fintype ι] {𝓗 : Finset (Set (ι → ℝ))}

/-- A finite set of hyperplanes in `ℝ^ι` is a nondegenerate cover of the vertices of the cube if for
every vertex `v` and every coordinate `i` it contains a hyperplane through `v` whose normal vector
has a nonzero `i`-th coordinate. The condition in Theorem 1.1 of arXiv:2507.00773. By
`HasNormal.apply_ne_zero_iff` it does not depend on the choice of the normal vector. -/
structure IsNondegenerateCover (𝓗 : Finset (Set (ι → ℝ))) : Prop where
  isHyperplane : ∀ H ∈ 𝓗, IsHyperplane H
  exists_mem : ∀ v ∈ cubeVertices ι ℝ, ∀ i, ∃ H ∈ 𝓗, v ∈ H ∧ ∃ a, HasNormal H a ∧ a i ≠ 0

/-- A finite set of hyperplanes in `ℝ^ι` is a skew cover of the vertices of the cube if it covers
all vertices and all coordinates of the normal vectors of its hyperplanes are nonzero. -/
structure IsSkewCover (𝓗 : Finset (Set (ι → ℝ))) : Prop where
  exists_normal : ∀ H ∈ 𝓗, ∃ a, HasNormal H a ∧ ∀ i, a i ≠ 0
  exists_mem : ∀ v ∈ cubeVertices ι ℝ, ∃ H ∈ 𝓗, v ∈ H

/-- Every skew cover is nondegenerate. -/
theorem IsSkewCover.isNondegenerateCover (h : IsSkewCover 𝓗) : IsNondegenerateCover 𝓗 where
  isHyperplane H hH := let ⟨a, ha, _⟩ := h.exists_normal H hH; ⟨a, ha⟩
  exists_mem v hv i := by
    obtain ⟨H, hH, hvH⟩ := h.exists_mem v hv
    obtain ⟨a, ha, hai⟩ := h.exists_normal H hH
    exact ⟨H, hH, hvH, a, ha, hai i⟩

/-- The segment between two points, the first of which is in the hyperplane `H`, is contained in `H`
exactly if the second point is. -/
theorem IsHyperplane.segment_subset_iff {H : Set (ι → ℝ)} (hH : IsHyperplane H) {x y : ι → ℝ}
    (hx : x ∈ H) : segment ℝ x y ⊆ H ↔ y ∈ H := by
  refine ⟨fun h => h (right_mem_segment ℝ x y), fun hy => ?_⟩
  obtain ⟨a, -, b, rfl⟩ := hH
  rintro z ⟨s, t, -, -, hst, rfl⟩
  rw [Set.mem_ofPred_eq] at hx hy ⊢
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hx, hy, ← add_smul, hst, one_smul]

/-- **Nondegeneracy in terms of edges:** for every vertex `v` of the cube and every edge at `v` some
hyperplane of the set contains `v` but not the entire edge. -/
theorem isNondegenerateCover_iff_edges :
    IsNondegenerateCover 𝓗 ↔ (∀ H ∈ 𝓗, IsHyperplane H) ∧
      ∀ v v', IsCubeEdge v v' → ∃ H ∈ 𝓗, v ∈ H ∧ ¬ segment ℝ v v' ⊆ H := by
  classical
  have hne {v : ι → ℝ} (hv : v ∈ cubeVertices ι ℝ) (i : ι) : (1 : ℝ) - 2 * v i ≠ 0 := by
    rcases hv i with h | h <;> rw [h] <;> norm_num
  constructor
  · refine fun h => ⟨h.isHyperplane, fun v v' he => ?_⟩
    obtain ⟨i, rfl⟩ := he.exists_eq_add_single
    obtain ⟨H, hH, hvH, a, ha, hai⟩ := h.exists_mem v he.1 i
    refine ⟨H, hH, hvH, ?_⟩
    rw [ha.isHyperplane.segment_subset_iff hvH]
    exact (ha.apply_ne_zero_iff_of_mem hvH i (hne he.1 i)).1 hai
  · refine fun ⟨h1, h2⟩ => ⟨h1, fun v hv i => ?_⟩
    obtain ⟨H, hH, hvH, hseg⟩ := h2 v _ (isCubeEdge_add_single hv i)
    obtain ⟨a, ha⟩ := h1 H hH
    rw [ha.isHyperplane.segment_subset_iff hvH] at hseg
    exact ⟨H, hH, hvH, a, ha, (ha.apply_ne_zero_iff_of_mem hvH i (hne hv i)).2 hseg⟩

/-! ### The lower bound -/

/-- For a nondegenerate cover there is a vertex `w` of the cube such that at least `n / 2` of the
hyperplanes do not contain `w`. -/
theorem IsNondegenerateCover.exists_card_le (h : IsNondegenerateCover 𝓗) :
    ∃ w ∈ cubeVertices ι ℝ, Fintype.card ι ≤
      2 * #(open scoped Classical in {H ∈ 𝓗 | w ∉ H}) := by
  classical
  have h0 : (cubeVertices ι ℝ).Nonempty := ⟨0, fun i => Or.inl rfl⟩
  -- a vertex in the smallest number of hyperplanes
  let f (v : ι → ℝ) : ℕ := #{H ∈ 𝓗 | v ∈ H}
  let w := Function.argminOn f (cubeVertices ι ℝ) h0
  have hw : w ∈ cubeVertices ι ℝ := Function.argminOn_mem f _ h0
  have hmin (v : ι → ℝ) (hv : v ∈ cubeVertices ι ℝ) : f w ≤ f v := Function.argminOn_le f _ hv
  have hab := h.isHyperplane
  choose! a ha using hab
  have hb (H : Set (ι → ℝ)) (hH : H ∈ 𝓗) : ∃ b, H = {x | a H ⬝ᵥ x = b} := (ha H hH).2
  choose! b hb using hb
  have hmem {H : Set (ι → ℝ)} (hH : H ∈ 𝓗) (x : ι → ℝ) : x ∈ H ↔ a H ⬝ᵥ x = b H :=
    Set.ext_iff.1 (hb H hH) x
  have hσ (i : ι) : (1 : ℝ) - 2 * w i ≠ 0 := by
    rcases hw i with h | h <;> rw [h] <;> norm_num
  obtain ⟨S, hcard, -, hS⟩ := exists_card_le_two_mul_forall_sum_ne_zero {H ∈ 𝓗 | w ∈ H}
    fun H i => a H i * (1 - 2 * w i)
  -- the supports of the normal vectors of the hyperplanes through `w` cover all coordinates
  rw [filter_true_of_mem, card_univ] at hcard
  swap
  · intro i _
    obtain ⟨H, hH, hwH, a', ha', hi⟩ := h.exists_mem w hw i
    exact ⟨H, mem_filter.2 ⟨hH, hwH⟩, mul_ne_zero (((ha H hH).apply_ne_zero_iff ha' i).2 hi) (hσ i)⟩
  refine ⟨w, hw, hcard.trans (Nat.mul_le_mul_left 2 ?_)⟩
  -- the vertices of the face through `w` in the directions of `S`
  let T (i : ι) : Finset ℝ := if i ∈ S then {0, 1} else {w i}
  have hT (i : ι) : #(T i) - 1 = if i ∈ S then 1 else 0 := by
    by_cases hi : i ∈ S <;> simp [T, hi]
  have hTS : ∑ i, (#(T i) - 1) = #S := by simp [hT]
  rw [← hTS]
  refine sum_card_sub_one_le_card_equations T _ a b (p := w) (fun i => ?_) (fun H hH => ?_)
    fun x hx hxw => ?_
  · by_cases hi : i ∈ S
    · simpa [T, hi] using hw i
    · simp [T, hi]
  · obtain ⟨hH, hwH⟩ := mem_filter.1 hH
    exact (hmem hH w).not.1 hwH
  have hxcube : x ∈ cubeVertices ι ℝ := fun i => by
    by_cases hi : i ∈ S
    · simpa [T, hi] using hx i
    · have : x i = w i := by simpa [T, hi] using hx i
      rw [this]
      exact hw i
  by_contra! hcon
  -- a hyperplane through `w` that does not contain `x`
  let A : Finset ι := {i | x i ≠ w i}
  have hAS : A ⊆ S := fun i hi => by
    by_contra hiS
    exact (mem_filter.1 hi).2 (by simpa [T, hiS] using hx i)
  have hA : A.Nonempty :=
    let ⟨i, hi⟩ := Function.ne_iff.1 hxw
    ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩
  obtain ⟨H, hH, hsum⟩ := hS A hAS hA
  obtain ⟨hH, hwH⟩ := mem_filter.1 hH
  have hxH : x ∉ H := by
    intro hxH
    apply hsum
    have h1 : a H ⬝ᵥ (x - w) = 0 := by
      rw [dotProduct_sub, (hmem hH x).1 hxH, (hmem hH w).1 hwH, sub_self]
    rw [← h1, dotProduct, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : x i = w i
    · simp [hi]
    · rw [ite_eq_left hi, Pi.sub_apply]
      rcases hw i with h | h <;> rcases hxcube i with h' | h' <;> simp [h, h'] at hi ⊢
      norm_num
  refine (hmin x hxcube).not_gt (card_lt_card ((ssubset_iff_of_subset fun G hG => ?_).2
    ⟨H, mem_filter.2 ⟨hH, hwH⟩, fun h => hxH (mem_filter.1 h).2⟩))
  obtain ⟨hG, hxG⟩ := mem_filter.1 hG
  by_contra hwG
  exact hcon G (mem_filter.2 ⟨hG, fun h => hwG (mem_filter.2 ⟨hG, h⟩)⟩) ((hmem hG x).1 hxG)

/-- The bound `n / 2 + 1 ≤ |𝓗|` for nondegenerate covers in dimension `n ≥ 1`, in integers. -/
theorem IsNondegenerateCover.card_add_two_le [Nonempty ι] (h : IsNondegenerateCover 𝓗) :
    Fintype.card ι + 2 ≤ 2 * #𝓗 := by
  classical
  obtain ⟨w, hw, hcard⟩ := h.exists_card_le
  obtain ⟨H, hH, hwH, -⟩ := h.exists_mem w hw (Classical.arbitrary ι)
  have h1 := card_filter_add_card_filter_not (s := 𝓗) (w ∈ ·)
  have h2 : 0 < #{H ∈ 𝓗 | w ∈ H} := card_pos.2 ⟨H, mem_filter.2 ⟨hH, hwH⟩⟩
  omega

/-- **The bound `n / 2 + 1` for nondegenerate covers** in dimension `n ≥ 1`. The remark after the
proof of Theorem 1.1 of arXiv:2507.00773. -/
theorem IsNondegenerateCover.half_add_one_le_card [Nonempty ι] (h : IsNondegenerateCover 𝓗) :
    (Fintype.card ι : ℝ) / 2 + 1 ≤ #𝓗 := by
  have := h.card_add_two_le
  have : (Fintype.card ι : ℝ) + 2 ≤ 2 * #𝓗 := by exact_mod_cast this
  linarith

/-- **Nondegenerate hyperplane covers of the cube.** Let `𝓗` be a finite set of hyperplanes in `ℝ^n`
such that for every `v ∈ {0, 1}^n` and every coordinate `i` some `H ∈ 𝓗` contains `v` and has a
normal vector with nonzero `i`-th coordinate. Then `|𝓗| ≥ n / 2`. Theorem 1.1 of
arXiv:2507.00773. -/
theorem IsNondegenerateCover.half_le_card (h : IsNondegenerateCover 𝓗) :
    (Fintype.card ι : ℝ) / 2 ≤ #𝓗 := by
  cases isEmpty_or_nonempty ι
  · simp
  · linarith [h.half_add_one_le_card]

/-- A skew cover of the vertices of the cube `{0, 1}^n` has at least `n / 2` hyperplanes. The
special case of Theorem 1.1 of arXiv:2507.00773 named in its introduction. -/
theorem IsSkewCover.half_le_card (h : IsSkewCover 𝓗) : (Fintype.card ι : ℝ) / 2 ≤ #𝓗 :=
  h.isNondegenerateCover.half_le_card

/-! ### Covers with `n` hyperplanes -/

/-- The hyperplanes `x_1 + ⋯ + x_{n-1} - (n - 1) x_n = 0` and `x_1 + ⋯ + x_n = t` for
`t = 1, …, n - 1`. -/
noncomputable def layerCover (n : ℕ) : Finset (Set (Fin n → ℝ)) :=
  open scoped Classical in
  insert {x | ∑ i : Fin n, (if (i : ℕ) + 1 = n then -((n : ℝ) - 1) else 1) * x i = 0}
    ((Icc 1 (n - 1)).image fun t : ℕ => {x | ∑ i, x i = t})

/-- For `n ≥ 2` the hyperplanes `x_1 + ⋯ + x_{n-1} - (n - 1) x_n = 0` and `x_1 + ⋯ + x_n = t` for
`t = 1, …, n - 1` form a skew cover of the vertices of the cube. The example in the introduction of
arXiv:2507.00773. -/
theorem isSkewCover_layerCover {n : ℕ} (hn : 2 ≤ n) : IsSkewCover (layerCover n) := by
  classical
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let i₀ : Fin n := ⟨n - 1, by omega⟩
  constructor
  · intro H hH
    rw [layerCover] at hH
    rcases mem_insert.1 hH with rfl | hH
    · have ha (i : Fin n) : (if (i : ℕ) + 1 = n then -((n : ℝ) - 1) else 1) ≠ 0 := by
        split_ifs
        exacts [neg_ne_zero.2 hn1, one_ne_zero]
      exact ⟨_, hasNormal_setOf (Function.ne_iff.2 ⟨i₀, ha i₀⟩) 0, ha⟩
    · obtain ⟨t, -, rfl⟩ := mem_image.1 hH
      refine ⟨1, ⟨Function.ne_iff.2 ⟨i₀, one_ne_zero⟩, t, ?_⟩, fun i => one_ne_zero⟩
      simp_rw [one_dotProduct]
  · intro v hv
    rw [layerCover]
    -- the number of coordinates equal to one
    let k : ℕ := #{i | v i = 1}
    have hk : ∑ i, v i = k := by
      simp only [k, card_filter, Nat.cast_sum]
      refine sum_congr rfl fun i _ => ?_
      rcases hv i with h | h <;> simp [h]
    have hkn : k ≤ n := (card_filter_le _ _).trans (by simp)
    by_cases h : 1 ≤ k ∧ k ≤ n - 1
    · exact ⟨_, mem_insert_of_mem (mem_image.2 ⟨k, mem_Icc.2 h, rfl⟩), hk⟩
    refine ⟨_, mem_insert_self _ _, ?_⟩
    -- all coordinates are equal
    obtain ⟨c, hc⟩ : ∃ c, ∀ i, v i = c := by
      obtain h0 | h1 : k = 0 ∨ k = n := by omega
      · refine ⟨0, fun i => (hv i).resolve_right fun h => ?_⟩
        exact notMem_empty i (card_eq_zero.1 h0 ▸ mem_filter.2 ⟨mem_univ i, h⟩)
      · refine ⟨1, fun i => ?_⟩
        have : ({i | v i = 1} : Finset (Fin n)) = univ :=
          (card_eq_iff_eq_univ _).1 (by rw [Fintype.card_fin]; exact h1)
        have hi : i ∈ ({i | v i = 1} : Finset (Fin n)) := by
          rw [this]
          exact mem_univ i
        exact (mem_filter.1 hi).2
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hlast (i : Fin m) : ¬ (i : ℕ) = m := i.2.ne
    simp [hc, Fin.sum_univ_castSucc, hlast]

/-- For `n ≥ 1` the set `layerCover n` has exactly `n` elements. -/
theorem card_layerCover {n : ℕ} (hn : 1 ≤ n) : #(layerCover n) = n := by
  classical
  let i₀ : Fin n := ⟨n - 1, by omega⟩
  rw [layerCover, card_insert_of_notMem, card_image_of_injective, Nat.card_Icc]
  · omega
  · intro s t hst
    have h : Pi.single i₀ (s : ℝ) ∈ {x : Fin n → ℝ | ∑ i, x i = s} := by simp
    rw [show {x : Fin n → ℝ | ∑ i, x i = (s : ℝ)} = {x | ∑ i, x i = (t : ℝ)} from hst] at h
    simpa using h
  · intro h
    obtain ⟨t, ht, h⟩ := mem_image.1 h
    have h0 : (0 : Fin n → ℝ) ∈ {x : Fin n → ℝ | ∑ i, x i = t} := by
      rw [h]
      simp
    have : (t : ℝ) = 0 := by simpa [eq_comm] using h0
    have := (mem_Icc.1 ht).1
    simp_all

/-- For every `n ≥ 2` there is a skew cover of the vertices of `{0, 1}^n` with `n` hyperplanes. -/
theorem exists_isSkewCover_card_eq {n : ℕ} (hn : 2 ≤ n) :
    ∃ 𝓗 : Finset (Set (Fin n → ℝ)), IsSkewCover 𝓗 ∧ #𝓗 = n :=
  ⟨layerCover n, isSkewCover_layerCover hn, card_layerCover (by omega)⟩

/-- **The bound `n / 2` is tight up to a constant factor:** for every `n ≥ 2` there is a
nondegenerate cover of the vertices of `{0, 1}^n` with `n` hyperplanes. The introduction of
arXiv:2507.00773. -/
theorem exists_isNondegenerateCover_card_eq {n : ℕ} (hn : 2 ≤ n) :
    ∃ 𝓗 : Finset (Set (Fin n → ℝ)), IsNondegenerateCover 𝓗 ∧ #𝓗 = n :=
  ⟨layerCover n, (isSkewCover_layerCover hn).isNondegenerateCover, card_layerCover (by omega)⟩

end TopComb
