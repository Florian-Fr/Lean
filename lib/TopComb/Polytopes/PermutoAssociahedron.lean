module

public import TopComb.Polytopes.BracketedPermutations
public import TopComb.Polytopes.AssociahedronCoordinates
public import TopComb.Polytopes.TightFaces
public import Mathlib.Algebra.Order.Rearrangement

/-!
# The permuto-associahedron: vertices and inequalities

The vertices of the associahedron `sphericalAssociahedron n` in `ℝ ^ n` are the vectors of the
binary trees with `n - 1` nodes. The permuto-associahedron is the convex hull of all points that
arise from them by permutations of the coordinates.

* `TopComb.Polytopes.permutedTreeVector σ t`: the point of the permutation `σ` and the tree `t`.
* `TopComb.Polytopes.permutoAssociahedron n`: the polytope.
* `TopComb.Polytopes.letterWeight φ`: the functional of an ordered partition `φ`. If the block of
  `k` consists of the elements with the numbers `i, …, j`, its value at the unit vector `e_k` is
  `i + j`.
* `TopComb.Polytopes.partitionBound_le_partitionForm`,
  `TopComb.Polytopes.partitionForm_eq_partitionBound_iff`: **the minimum of this functional is
  `partitionBound φ`, and it is attained exactly at the completely bracketed permutations below
  `φ`.** The proof uses the rearrangement inequality and the inequalities of the associahedron.
* `TopComb.Polytopes.exists_chain_letterWeight`: **every vector is a constant plus a positive
  combination of the vectors `letterWeight φ` for the members `φ` of a chain of ordered
  partitions.**

## References

* V. Reiner, G. M. Ziegler, *Coxeter-associahedra*, Mathematika 41 (1994).
* G. M. Ziegler, *Lectures on Polytopes*, Theorem 9.15.
-/

@[expose] public section

namespace TopComb.Polytopes

open Finset Convex OrderedPartition BracketedPartition

variable {n : ℕ}

/-- The point of the completely bracketed permutation `(σ, t)`: the vector of the tree `t` with the
coordinates permuted by `σ`. -/
noncomputable def permutedTreeVector (σ : Equiv.Perm (Fin n)) (t : BinaryTree Unit) : Fin n → ℝ :=
  fun k => treeVector (staircasePoint n) t 0 (σ.symm k)

/-- **The permuto-associahedron** in `ℝ ^ n`. -/
noncomputable def permutoAssociahedron (n : ℕ) : Set (Fin n → ℝ) :=
  convexHull ℝ {v | ∃ (σ : Equiv.Perm (Fin n)) (t : BinaryTree Unit), t.numNodes + 1 = n ∧
    permutedTreeVector σ t = v}

theorem permutedTreeVector_mem (σ : Equiv.Perm (Fin n)) {t : BinaryTree Unit}
    (ht : t.numNodes + 1 = n) : permutedTreeVector σ t ∈ permutoAssociahedron n :=
  subset_convexHull ℝ _ ⟨σ, t, ht, rfl⟩

theorem isPolytope_permutoAssociahedron (n : ℕ) : IsPolytope (permutoAssociahedron n) := by
  have hfin : {v | ∃ (σ : Equiv.Perm (Fin n)) (t : BinaryTree Unit), t.numNodes + 1 = n ∧
      permutedTreeVector σ t = v}.Finite := by
    refine ((Set.finite_univ (α := Equiv.Perm (Fin n))).prod
      (BinaryTree.treesOfNumNodesEq (n - 1)).finite_toSet).image
      (fun x => permutedTreeVector x.1 x.2) |>.subset ?_
    rintro _ ⟨σ, t, ht, rfl⟩
    exact ⟨(σ, t), ⟨Set.mem_univ _,
      mem_coe.2 (BinaryTree.mem_treesOfNumNodesEq.2 (by simp only; omega))⟩,
      rfl⟩
  have h := isPolytope_convexHull_finset hfin.toFinset
  rwa [Set.Finite.coe_toFinset] at h

/-! ### The functional of an ordered partition -/

/-- The functional of an ordered partition: if the block of `k` consists of the elements with the
numbers `i, …, j` in the order of the partition, the value at `k` is `i + j`. Here `i - 1` elements
are before the block. -/
noncomputable def letterWeight (φ : OrderedPartition n) (k : Fin n) : ℝ :=
  φ.before k + φ.upTo k + 1

/-- The functional `x ↦ ∑ k, letterWeight φ k * x k`. -/
noncomputable def partitionForm (φ : OrderedPartition n) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ k, letterWeight φ k • LinearMap.proj k

theorem partitionForm_apply (φ : OrderedPartition n) (x : Fin n → ℝ) :
    partitionForm φ x = ∑ k, letterWeight φ k * x k := by simp [partitionForm]

/-- The set of the blocks. -/
noncomputable def OrderedPartition.blocks (φ : OrderedPartition n) : Finset (Finset (Fin n)) :=
  univ.image φ.block

/-- The minimum of the functional of `φ`. -/
noncomputable def partitionBound (φ : OrderedPartition n) : ℝ :=
  ((n : ℝ) ^ 4 - n ^ 2) / 4 + (6 * (n : ℝ) ^ 5 - 5 * n ^ 3 - n) / 30 +
    ∑ S ∈ φ.blocks, diagonalMinimum S.card

/-- The weights increase from block to block. -/
theorem letterWeight_le_iff {φ : OrderedPartition n} {i j : Fin n} :
    letterWeight φ i ≤ letterWeight φ j ↔ φ.1 i j := by
  constructor
  · intro h
    by_contra hij
    have h1 : φ.before j < φ.before i := not_le.1 fun h => hij (before_le_iff.1 h)
    have h2 : φ.upTo j < φ.upTo i := not_le.1 fun h => hij (upTo_le_iff.1 h)
    have h1' : (φ.before j : ℝ) < φ.before i := by exact_mod_cast h1
    have h2' : (φ.upTo j : ℝ) < φ.upTo i := by exact_mod_cast h2
    rw [letterWeight, letterWeight] at h
    linarith
  · intro h
    have h1 : (φ.before i : ℝ) ≤ φ.before j := by exact_mod_cast before_le_iff.2 h
    have h2 : (φ.upTo i : ℝ) ≤ φ.upTo j := by exact_mod_cast upTo_le_iff.2 h
    rw [letterWeight, letterWeight]
    linarith

theorem partitionForm_permutedTreeVector (φ : OrderedPartition n) (σ : Equiv.Perm (Fin n))
    (t : BinaryTree Unit) : partitionForm φ (permutedTreeVector σ t) =
      ∑ q, treeVector (staircasePoint n) t 0 q * letterWeight φ (σ q) := by
  rw [partitionForm_apply, ← Equiv.sum_comp σ]
  exact sum_congr rfl fun q _ => by rw [permutedTreeVector, σ.symm_apply_apply, mul_comm]

/-- The coordinates of the vector of a tree decrease. -/
theorem strictAnti_treeVector_staircasePoint (hn : 2 ≤ n) {t : BinaryTree Unit}
    (ht : t.numNodes + 1 = n) : StrictAnti (treeVector (staircasePoint n) t 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine Fin.strictAnti_iff_succ_lt.2 fun i => ?_
  have := add_one_le_of_mem_sphericalAssociahedron
    (treeVector_mem_parabolaImage hn (staircasePoint (m + 1)) ht) (k := i.castSucc) (l := i.succ)
    (by simp)
  linarith

theorem sum_treeVector_staircasePoint (hn : 2 ≤ n) {t : BinaryTree Unit} (ht : t.numNodes + 1 = n) :
    ∑ k, treeVector (staircasePoint n) t 0 k = ((n : ℝ) ^ 4 - n ^ 2) / 4 :=
  ((mem_sphericalAssociahedron_iff hn).1
    (treeVector_mem_parabolaImage hn (staircasePoint n) ht)).1

/-- The part of the functional that belongs to one block. -/
private theorem diagonalMinimum_le_block_sum {φ : OrderedPartition n} {σ : Equiv.Perm (Fin n)}
    (hσ : ofPerm σ ≤ φ) {t : BinaryTree Unit} (ht : t.numNodes + 1 = n) (i : Fin n) :
    diagonalMinimum (φ.block i).card ≤ ∑ k ∈ φ.block i, ((φ.before k : ℝ) + φ.upTo k -
        2 * (σ.symm k : ℕ) - 1) * permutedTreeVector σ t k ∧
      (∑ k ∈ φ.block i, ((φ.before k : ℝ) + φ.upTo k -
        2 * (σ.symm k : ℕ) - 1) * permutedTreeVector σ t k = diagonalMinimum (φ.block i).card ↔
          φ.upTo i = φ.before i + 1 ∨ (φ.before i, φ.upTo i) ∈ chords t 0) := by
  have hc := φ.before_add_card_block i
  have hpos : 0 < (φ.block i).card := card_pos.2 ⟨i, φ.self_mem_block i⟩
  have h1 : ∑ k ∈ φ.block i, ((φ.before k : ℝ) + φ.upTo k - 2 * (σ.symm k : ℕ) - 1) *
      permutedTreeVector σ t k = ∑ q ∈ {q : Fin n | φ.before i ≤ (q : ℕ) ∧ (q : ℕ) < φ.upTo i},
        ((φ.before i : ℝ) + φ.upTo i - 2 * q - 1) * treeVector (staircasePoint n) t 0 q := by
    refine sum_nbij' σ.symm σ (fun k hk => ?_) (fun q hq => ?_) (fun k _ => σ.apply_symm_apply k)
      (fun q _ => σ.symm_apply_apply q) fun k hk => ?_
    · rw [← letterSegment_block hσ, mem_letterSegment] at hk
      exact mem_filter.2 ⟨mem_univ _, hk⟩
    · rw [← letterSegment_block hσ, apply_mem_letterSegment]
      exact (mem_filter.1 hq).2
    · have h2 := rel_of_mem_block hk (φ.self_mem_block i)
      have h3 := rel_of_mem_block (φ.self_mem_block i) hk
      rw [le_antisymm (before_le_iff.2 h2) (before_le_iff.2 h3),
        le_antisymm (upTo_le_iff.2 h2) (upTo_le_iff.2 h3)]
      rfl
  rw [h1]
  by_cases h2 : φ.upTo i = φ.before i + 1
  · have h3 : (φ.block i).card = 1 := by omega
    have h4 : ∑ q ∈ {q : Fin n | φ.before i ≤ (q : ℕ) ∧ (q : ℕ) < φ.upTo i},
        ((φ.before i : ℝ) + φ.upTo i - 2 * q - 1) * treeVector (staircasePoint n) t 0 q = 0 := by
      refine sum_eq_zero fun q hq => ?_
      have h5 : (q : ℕ) = φ.before i := by
        have := (mem_filter.1 hq).2
        omega
      rw [h2, h5]
      push_cast
      ring
    have h5 : diagonalMinimum 1 = 0 := by norm_num [diagonalMinimum, Nat.choose]
    rw [h4, h3, h5]
    exact ⟨le_rfl, iff_of_true rfl (.inl h2)⟩
  · have h3 := sum_mul_treeVector_staircasePoint_eq_iff (i := φ.before i) (j := φ.upTo i)
      (by omega) (φ.upTo_le i) ht
    rw [show φ.upTo i - φ.before i = (φ.block i).card by omega] at h3
    exact ⟨h3.1, h3.2.trans (or_iff_right h2).symm⟩

/-- The inequality for permutations that refine the ordered partition. -/
private theorem partitionBound_le_of_ofPerm_le (hn : 2 ≤ n) {φ : OrderedPartition n}
    {σ : Equiv.Perm (Fin n)} (hσ : ofPerm σ ≤ φ) {t : BinaryTree Unit} (ht : t.numNodes + 1 = n) :
    partitionBound φ ≤ partitionForm φ (permutedTreeVector σ t) ∧
      (partitionForm φ (permutedTreeVector σ t) = partitionBound φ ↔
        ∀ i, φ.upTo i = φ.before i + 1 ∨ (φ.before i, φ.upTo i) ∈ chords t 0) := by
  classical
  have hmem := (mem_sphericalAssociahedron_iff hn).1
    (treeVector_mem_parabolaImage hn (staircasePoint n) ht)
  set c : Fin n → ℝ := fun k => ((φ.before k : ℝ) + φ.upTo k - 2 * (σ.symm k : ℕ) - 1) *
    permutedTreeVector σ t k with hcdef
  have h1 : partitionForm φ (permutedTreeVector σ t) =
      ((n : ℝ) ^ 4 - n ^ 2) / 4 + (6 * (n : ℝ) ^ 5 - 5 * n ^ 3 - n) / 30 +
        ∑ S ∈ φ.blocks, ∑ k ∈ S, c k := by
    have h2 : ∑ S ∈ φ.blocks, ∑ k ∈ S, c k = ∑ k, c k := by
      rw [← sum_fiberwise_of_maps_to (s := univ) (t := φ.blocks) (g := φ.block)
        fun i _ => mem_image_of_mem _ (mem_univ i)]
      refine sum_congr rfl fun S hS => sum_congr ?_ fun _ _ => rfl
      obtain ⟨i, -, rfl⟩ := mem_image.1 hS
      ext k
      rw [mem_filter, and_iff_right (mem_univ k)]
      exact ⟨fun h => block_eq_of_mem h, fun h => h ▸ φ.self_mem_block k⟩
    have h3 : ∑ k, permutedTreeVector σ t k = ((n : ℝ) ^ 4 - n ^ 2) / 4 := by
      rw [← hmem.1]
      exact Equiv.sum_comp σ.symm (treeVector (staircasePoint n) t 0)
    have h4 : ∑ k, (2 * ((σ.symm k : ℕ) : ℝ) + 1) * permutedTreeVector σ t k =
        (6 * (n : ℝ) ^ 5 - 5 * n ^ 3 - n) / 30 := by
      rw [← hmem.2.1]
      exact Equiv.sum_comp σ.symm fun q : Fin n =>
        (2 * (q : ℝ) + 1) * treeVector (staircasePoint n) t 0 q
    rw [h2, ← h3, ← h4, partitionForm_apply, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [hcdef, letterWeight]
    ring
  have h2 : ∀ S ∈ φ.blocks, diagonalMinimum S.card ≤ ∑ k ∈ S, c k := by
    intro S hS
    obtain ⟨i, -, rfl⟩ := mem_image.1 hS
    exact (diagonalMinimum_le_block_sum hσ ht i).1
  refine ⟨?_, ?_⟩
  · rw [h1, partitionBound]
    exact add_le_add le_rfl (sum_le_sum h2)
  · rw [h1, partitionBound, add_right_inj, eq_comm, sum_eq_sum_iff_of_le h2]
    constructor
    · intro h i
      exact (diagonalMinimum_le_block_sum hσ ht i).2.1 (h _ (mem_image_of_mem _ (mem_univ i))).symm
    · intro h S hS
      obtain ⟨i, -, rfl⟩ := mem_image.1 hS
      exact ((diagonalMinimum_le_block_sum hσ ht i).2.2 (h i)).symm

private theorem bracketedPermutation_le_ofPartition_iff {φ : OrderedPartition n}
    {σ : Equiv.Perm (Fin n)} (hσ : ofPerm σ ≤ φ) {t : BinaryTree Unit} (ht : t.numNodes + 1 = n) :
    bracketedPermutation σ t ht ≤ ofPartition φ ↔
      ∀ i, φ.upTo i = φ.before i + 1 ∨ (φ.before i, φ.upTo i) ∈ chords t 0 := by
  rw [bracketedPermutation_le_iff, partition_ofPartition, and_iff_right hσ]
  have hc (i : Fin n) := φ.before_add_card_block i
  have hpos (i : Fin n) : 0 < (φ.block i).card := card_pos.2 ⟨i, φ.self_mem_block i⟩
  constructor
  · intro h i
    by_cases h1 : φ.upTo i = φ.before i + 1
    · exact .inl h1
    · refine .inr (h (mem_factorChords.2 ⟨?_, φ.upTo_le i, .inr ⟨i, letterSegment_block hσ i⟩⟩))
      have := hc i
      have := hpos i
      simp only
      omega
  · intro h p hp
    obtain ⟨h1, h2, h3⟩ := mem_factorChords.1 hp
    obtain ⟨i, h4⟩ := h3.resolve_left (notMem_empty _)
    have h5 := hc i
    have h6 := hpos i
    have h7 := letterSegment_injective (by omega) h2 (by simp only; omega) (φ.upTo_le i)
      (h4.trans (letterSegment_block hσ i).symm)
    rcases h i with h8 | h8
    · rw [h7] at h1
      simp only at h1
      omega
    · rwa [h7]

private theorem partitionBound_aux (hn : 2 ≤ n) (φ : OrderedPartition n) (σ : Equiv.Perm (Fin n))
    {t : BinaryTree Unit} (ht : t.numNodes + 1 = n) :
    partitionBound φ ≤ partitionForm φ (permutedTreeVector σ t) ∧
      (partitionForm φ (permutedTreeVector σ t) = partitionBound φ → ofPerm σ ≤ φ) := by
  obtain ⟨τ, hτ⟩ := φ.exists_ofPerm_le
  set w := treeVector (staircasePoint n) t 0 with hw
  have hanti := strictAnti_treeVector_staircasePoint hn ht
  have h1 : Antivary w fun q => letterWeight φ (τ q) := by
    intro p q hpq
    refine hanti.antitone (le_of_not_ge fun hqp => hpq.not_ge ?_)
    exact letterWeight_le_iff.2 (ofPerm_le_iff.1 hτ q p hqp)
  have h2 (q : Fin n) : letterWeight φ (σ q) = letterWeight φ (τ ((σ.trans τ.symm) q)) := by simp
  have h3 := h1.sum_smul_le_sum_smul_comp_perm (σ := σ.trans τ.symm)
  have h4 := h1.sum_smul_comp_perm_eq_sum_smul_iff (σ := σ.trans τ.symm)
  have h5 := (partitionBound_le_of_ofPerm_le hn hτ ht).1
  rw [partitionForm_permutedTreeVector] at h5 ⊢
  simp only [smul_eq_mul, ← h2] at h3 h4
  refine ⟨h5.trans h3, fun h => ofPerm_le_iff.2 fun p q hpq => ?_⟩
  have h6 := h4.1 (le_antisymm (h.le.trans h5) h3)
  rcases hpq.eq_or_lt with rfl | hpq
  · exact φ.refl _
  · refine letterWeight_le_iff.1 (le_of_not_gt fun h7 => (hanti hpq).not_ge (h6 ?_))
    simpa using h7

/-- **The inequality of an ordered partition** holds at the points of all completely bracketed
permutations. -/
theorem partitionBound_le_partitionForm (hn : 2 ≤ n) (φ : OrderedPartition n)
    (σ : Equiv.Perm (Fin n)) {t : BinaryTree Unit} (ht : t.numNodes + 1 = n) :
    partitionBound φ ≤ partitionForm φ (permutedTreeVector σ t) :=
  (partitionBound_aux hn φ σ ht).1

/-- **The functional of an ordered partition `φ` is minimal exactly at the points of the completely
bracketed permutations below `φ`.** -/
theorem partitionForm_eq_partitionBound_iff (hn : 2 ≤ n) (φ : OrderedPartition n)
    (σ : Equiv.Perm (Fin n)) {t : BinaryTree Unit} (ht : t.numNodes + 1 = n) :
    partitionForm φ (permutedTreeVector σ t) = partitionBound φ ↔
      bracketedPermutation σ t ht ≤ ofPartition φ := by
  constructor
  · intro h
    have hσ := (partitionBound_aux hn φ σ ht).2 h
    exact (bracketedPermutation_le_ofPartition_iff hσ ht).2
      ((partitionBound_le_of_ofPerm_le hn hσ ht).2.1 h)
  · intro h
    exact (partitionBound_le_of_ofPerm_le hn h.1 ht).2.2
      ((bracketedPermutation_le_ofPartition_iff h.1 ht).1 h)

/-- The inequality holds on the polytope. -/
theorem partitionBound_le_of_mem (hn : 2 ≤ n) (φ : OrderedPartition n) {x : Fin n → ℝ}
    (hx : x ∈ permutoAssociahedron n) : partitionBound φ ≤ partitionForm φ x := by
  refine convexHull_min (t := {x | partitionBound φ ≤ partitionForm φ x}) ?_
    (convex_halfSpace_ge (partitionForm φ).isLinear _) hx
  rintro _ ⟨σ, t, ht, rfl⟩
  exact partitionBound_le_partitionForm hn φ σ ht

/-- The sum of the coordinates is constant on the polytope. -/
theorem sum_eq_of_mem_permutoAssociahedron (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : x ∈ permutoAssociahedron n) : ∑ k, x k = ((n : ℝ) ^ 4 - n ^ 2) / 4 := by
  have h1 : IsLinearMap ℝ fun x : Fin n → ℝ => ∑ k, x k :=
    ⟨fun x y => by simp [sum_add_distrib], fun c x => by simp [mul_sum]⟩
  refine convexHull_min (t := {x | ∑ k, x k = ((n : ℝ) ^ 4 - n ^ 2) / 4}) ?_
    (convex_hyperplane h1 _) hx
  rintro _ ⟨σ, t, ht, rfl⟩
  rw [Set.mem_ofPred_eq, ← sum_treeVector_staircasePoint hn ht]
  exact Equiv.sum_comp σ.symm (treeVector (staircasePoint n) t 0)

/-! ### Decomposition of functionals -/

/-- The ordered partition into the level sets of a function, by increasing values. -/
def levelPartition (c : Fin n → ℝ) : OrderedPartition n :=
  ⟨fun i j => c i ≤ c j, fun _ _ => le_total _ _, fun _ _ _ h h' => h.trans h'⟩

/-- **Every vector is a constant plus a positive combination of the vectors of a chain of ordered
partitions.** The chain starts with the partition into the level sets, if there are at least two of
them. -/
theorem exists_chain_letterWeight (c : Fin n → ℝ) :
    ∃ (Φ : Finset (OrderedPartition n)) (μ : OrderedPartition n → ℝ) (a : ℝ),
      (∀ φ ∈ Φ, φ.IsProper ∧ levelPartition c ≤ φ ∧ 0 < μ φ) ∧
      (∀ φ ∈ Φ, ∀ ψ ∈ Φ, φ ≤ ψ ∨ ψ ≤ φ) ∧
      ((levelPartition c).IsProper → levelPartition c ∈ Φ) ∧
      ∀ k, c k = a + ∑ φ ∈ Φ, μ φ * letterWeight φ k := by
  classical
  induction hm : (univ.image c).card using Nat.strong_induction_on generalizing c with
  | _ m ih =>
    by_cases hp : (levelPartition c).IsProper
    · set r := levelPartition c with hr
      -- the largest multiple of the vector of `r` that can be subtracted
      let D : Finset (Fin n × Fin n) := univ.filter fun p => c p.1 < c p.2
      have hD : D.Nonempty := by
        obtain ⟨i, j, hij⟩ := hp
        exact ⟨(j, i), mem_filter.2 ⟨mem_univ _, not_le.1 hij⟩⟩
      have hw (p : Fin n × Fin n) (hp : p ∈ D) : 0 < letterWeight r p.2 - letterWeight r p.1 := by
        rw [sub_pos, ← not_le, letterWeight_le_iff]
        exact not_le.2 (mem_filter.1 hp).2
      obtain ⟨p, hpD, hmin⟩ := D.exists_min_image
        (fun p => (c p.2 - c p.1) / (letterWeight r p.2 - letterWeight r p.1)) hD
      set ε := (c p.2 - c p.1) / (letterWeight r p.2 - letterWeight r p.1) with hε
      have hε0 : 0 < ε := div_pos (sub_pos.2 (mem_filter.1 hpD).2) (hw p hpD)
      set c' : Fin n → ℝ := fun k => c k - ε * letterWeight r k with hc'
      have hmono {i j : Fin n} (hij : c i ≤ c j) : c' i ≤ c' j := by
        rcases hij.eq_or_lt with h | h
        · have h1 : letterWeight r i = letterWeight r j :=
            le_antisymm (letterWeight_le_iff.2 h.le) (letterWeight_le_iff.2 h.ge)
          simp only [hc', h, h1, le_refl]
        · have h1 : (i, j) ∈ D := mem_filter.2 ⟨mem_univ _, h⟩
          have h2 := (le_div_iff₀ (hw _ h1)).1 (hmin _ h1)
          simp only [hc'] at h2 ⊢
          linarith
      have hpe : c' p.1 = c' p.2 := by
        have := div_mul_cancel₀ (c p.2 - c p.1) (hw p hpD).ne'
        rw [← hε] at this
        simp only [hc']
        linarith
      have hle : r ≤ levelPartition c' := fun i j hij => hmono hij
      have hnot : ¬levelPartition c' ≤ r := fun h =>
        (mem_filter.1 hpD).2.not_ge (h p.2 p.1 hpe.ge)
      -- the number of the values becomes smaller
      have hcard : (univ.image c').card < m := by
        have hex (y : ℝ) (hy : y ∈ univ.image c) : ∃ i, c i = y := by
          obtain ⟨i, -, h⟩ := mem_image.1 hy
          exact ⟨i, h⟩
        have : Nonempty (Fin n) := ⟨p.1⟩
        choose! f hf using hex
        have hf' (i : Fin n) : c' (f (c i)) = c' i := by
          have h1 := hf (c i) (mem_image_of_mem _ (mem_univ i))
          exact le_antisymm (hmono h1.le) (hmono h1.ge)
        have h1 : univ.image c' ⊆ ((univ.image c).erase (c p.2)).image fun y => c' (f y) := by
          intro y hy
          obtain ⟨i, -, rfl⟩ := mem_image.1 hy
          by_cases hi : c i = c p.2
          · refine mem_image.2 ⟨c p.1, mem_erase.2 ⟨(mem_filter.1 hpD).2.ne,
              mem_image_of_mem _ (mem_univ _)⟩, ?_⟩
            rw [hf', hpe]
            exact le_antisymm (hmono hi.ge) (hmono hi.le)
          · exact mem_image.2 ⟨c i, mem_erase.2 ⟨hi, mem_image_of_mem _ (mem_univ _)⟩, hf' i⟩
        calc (univ.image c').card ≤ _ := card_le_card h1
          _ ≤ ((univ.image c).erase (c p.2)).card := card_image_le
          _ < (univ.image c).card := card_erase_lt_of_mem (mem_image_of_mem _ (mem_univ _))
          _ = m := hm
      obtain ⟨Φ, μ, a, h1, h2, -, h4⟩ := ih _ hcard c' rfl
      have hrΦ : r ∉ Φ := fun h => hnot (h1 r h).2.1
      refine ⟨insert r Φ, fun φ => if φ = r then ε else μ φ, a, fun φ hφ => ?_,
        fun φ hφ ψ hψ => ?_, fun _ => mem_insert_self _ _, fun k => ?_⟩
      · rcases mem_insert.1 hφ with rfl | hφ
        · exact ⟨hp, le_rfl, by simpa using hε0⟩
        · have h5 : φ ≠ r := fun h => hrΦ (h ▸ hφ)
          obtain ⟨h6, h7, h8⟩ := h1 φ hφ
          exact ⟨h6, hle.trans h7, by simpa [h5] using h8⟩
      · rcases mem_insert.1 hφ with rfl | hφ <;> rcases mem_insert.1 hψ with rfl | hψ
        · exact .inl le_rfl
        · exact .inl (hle.trans (h1 ψ hψ).2.1)
        · exact .inr (hle.trans (h1 φ hφ).2.1)
        · exact h2 φ hφ ψ hψ
      · have h5 : ∑ φ ∈ Φ, (if φ = r then ε else μ φ) * letterWeight φ k =
            ∑ φ ∈ Φ, μ φ * letterWeight φ k :=
          sum_congr rfl fun φ hφ => by
            have h6 : φ ≠ r := fun h => hrΦ (h ▸ hφ)
            simp only [h6, ite_false]
        rw [sum_insert hrΦ, h5]
        have h6 := h4 k
        simp only [hc'] at h6
        simp only [ite_true]
        linarith
    · -- a constant vector
      have hconst (i j : Fin n) : c i = c j := by
        simp only [IsProper, not_exists, not_not] at hp
        exact le_antisymm (hp i j) (hp j i)
      rcases isEmpty_or_nonempty (Fin n) with h | ⟨⟨i⟩⟩
      · exact ⟨∅, 0, 0, by simp, by simp, fun h => (hp h).elim, fun k => h.elim k⟩
      · exact ⟨∅, 0, c i, by simp, by simp, fun h => (hp h).elim, fun k => by simp [hconst k i]⟩

end TopComb.Polytopes
