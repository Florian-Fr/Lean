module

public import TopComb.FacetTransversals.Blocks

/-!
# Divided differences for blocks at different scales

With `m` blocks, space their origins by `t^m` and multiply the heights in
block `j` by `t^j`. In a divided difference, the block with most nodes
dominates as `t` tends to infinity. If two blocks have equally many nodes
the later block dominates. The construction is used for the odd-dimensional
lower bound in Theorem 4.12 of arXiv:2407.19693.
-/

@[expose] public section

open Finset Filter Topology

namespace TopComb.FacetTransversals

noncomputable section

variable {m b : ℕ} {x y : Fin m × Fin b} {U : Finset (Fin m × Fin b)}

/-- The height pattern in the different blocks. -/
def height (c : Fin b → ℝ) (t : ℕ) (x : Fin m × Fin b) : ℝ :=
  (t : ℝ) ^ x.1.val * c x.2

private def step (t : ℕ) (x y : Fin m × Fin b) : ℝ :=
  if y.1 ≠ x.1 then
    x.1.val - (y.1.val : ℝ) + ((x.2.val : ℝ) - y.2.val) / (t : ℝ) ^ m
  else (x.2.val : ℝ) - y.2.val

private def gap (x y : Fin m × Fin b) : ℝ :=
  if y.1 ≠ x.1 then (x.1.val : ℝ) - y.1.val else (x.2.val : ℝ) - y.2.val

private theorem gap_ne (h : y ≠ x) : gap x y ≠ 0 := by
  rw [gap]
  split
  · exact sub_ne_zero.2 (by exact_mod_cast (by omega : x.1.val ≠ y.1.val))
  rename_i h₀
  have h₁ : y.2 ≠ x.2 := fun he => h (Prod.ext (not_ne_iff.1 h₀) he)
  exact sub_ne_zero.2 (by exact_mod_cast (by omega : x.2.val ≠ y.2.val))

private theorem step_limit (x y : Fin m × Fin b) :
    Tendsto (fun t => step t x y) atTop (𝓝 (gap x y)) := by
  have hm : m ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt x.1.isLt)
  by_cases h : y.1 ≠ x.1
  · have hz : Tendsto (fun t : ℕ => ((x.2.val : ℝ) - y.2.val) / (t : ℝ) ^ m)
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop hm).comp tendsto_natCast_atTop_atTop)
    simpa [step, gap, h] using hz.const_add ((x.1.val : ℝ) - y.1.val)
  simp only [step, gap, ite_eq_right h]
  exact tendsto_const_nhds

private theorem factor_node {t : ℕ} (ht : 0 < t) (x y : Fin m × Fin b) :
    node (t ^ m) x - node (t ^ m) y =
      (if y.1 ≠ x.1 then (t : ℝ) ^ m else 1) * step t x y := by
  simp only [node, step, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  split
  · field_simp
    ring
  rename_i h
  rw [not_ne_iff.1 h]
  ring

private theorem factor_row {t : ℕ} (ht : 0 < t) (U : Finset (Fin m × Fin b))
    (x : Fin m × Fin b) :
    ∏ y ∈ U.erase x, (node (t ^ m) x - node (t ^ m) y) =
      (t : ℝ) ^ (m * #{y ∈ U | y.1 ≠ x.1}) * ∏ y ∈ U.erase x, step t x y := by
  have he : {y ∈ U.erase x | y.1 ≠ x.1} = {y ∈ U | y.1 ≠ x.1} := by
    ext y
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h =>
      ⟨⟨fun e => h.2 (congrArg Prod.fst e), h.1⟩, h.2⟩⟩
  simp_rw [factor_node ht, prod_mul_distrib, ← prod_filter, prod_const, he, pow_mul]

private theorem quotient_limit {a b : ℕ} (h : a ≤ b) :
    Tendsto (fun t : ℕ => (t : ℝ) ^ a / t ^ b) atTop
      (𝓝 (if a = b then 1 else 0)) := by
  rcases h.eq_or_lt with rfl | h
  · rw [ite_eq_left rfl]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (div_self (by positivity : (t : ℝ) ^ a ≠ 0)).symm
  rw [ite_eq_right h.ne]
  have hz : Tendsto (fun t : ℕ => 1 / (t : ℝ) ^ (b - a)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega : b - a ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  apply hz.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [pow_sub₀ (t : ℝ) (by positivity) h.le, ← div_eq_mul_inv, one_div, inv_div]

/-- The number of nodes outside block `j`. -/
def otherCount (U : Finset (Fin m × Fin b)) (j : Fin m) : ℕ :=
  #{y ∈ U | y.1 ≠ j}

/-- A largest block, chosen last in case of ties. -/
def Dominant (U : Finset (Fin m × Fin b)) (j : Fin m) : Prop :=
  ∀ x ∈ U, x.1 ≠ j → otherCount U j < otherCount U x.1 ∨
    (otherCount U j = otherCount U x.1 ∧ x.1 < j)

private theorem term_limit {j : Fin m} (h : Dominant U j) (c : Fin b → ℝ)
    (hx : x ∈ U) :
    Tendsto (fun t : ℕ => (t : ℝ) ^ (m * otherCount U j) / t ^ j.val *
      (height c t x / ∏ y ∈ U.erase x, (node (t ^ m) x - node (t ^ m) y))) atTop
      (𝓝 (if x.1 = j then c x.2 / ∏ y ∈ U.erase x, gap x y else 0)) := by
  let a := m * otherCount U j + x.1.val
  let b' := j.val + m * otherCount U x.1
  have hle : a ≤ b' ∧ (a = b' ↔ x.1 = j) := by
    by_cases he : x.1 = j
    · dsimp [a, b']
      simp [he, add_comm]
    have hlt : a < b' := by
      dsimp [a, b']
      rcases h x hx he with hlt | ⟨h₁, h₂⟩
      · have := Nat.mul_le_mul_left m hlt
        rw [Nat.mul_succ] at this
        omega
      rw [h₁]
      omega
    exact ⟨hlt.le, iff_of_false hlt.ne he⟩
  have hd : Tendsto (fun t => ∏ y ∈ U.erase x, step t x y) atTop
      (𝓝 (∏ y ∈ U.erase x, gap x y)) := tendsto_finsetProd _ fun y _ => step_limit x y
  have hne : ∏ y ∈ U.erase x, gap x y ≠ 0 :=
    prod_ne_zero_iff.2 fun y hy => gap_ne (mem_erase.1 hy).1
  have ht := (quotient_limit hle.1).mul ((tendsto_const_nhds (x := c x.2)).div hd hne)
  simp only [hle.2, ite_mul, one_mul, zero_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  dsimp only [height, a, b', otherCount, Pi.div_apply]
  rw [factor_row ht, pow_add, pow_add]
  ring

/-- The embedding of a single block. -/
def row (j : Fin m) : Fin b ↪ Fin m × Fin b :=
  ⟨fun u => (j, u), fun _ _ h => congrArg Prod.snd h⟩

@[simp] theorem row_apply (j : Fin m) (u : Fin b) : row j u = (j, u) := rfl

private theorem sum_dominant {j : Fin m} {B : Finset (Fin b)}
    (ha : ∀ i ∈ U, i.1 ≠ j) (c : Fin b → ℝ) :
    (∑ x ∈ U ∪ B.map (row j),
      if x.1 = j then c x.2 / ∏ y ∈ (U ∪ B.map (row j)).erase x, gap x y else 0) =
      difference (fun i : Fin b => (i.val : ℝ)) c B /
        ∏ i ∈ U, ((j.val : ℝ) - i.1.val) := by
  have hd : Disjoint U (B.map (row j)) := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨u, _, rfl⟩ := mem_map.1 hx'
    exact ha _ hx rfl
  rw [sum_union hd, sum_eq_zero (s := U) (by intro i hi; rw [ite_eq_right (ha i hi)]),
    zero_add, sum_map, difference, sum_div]
  refine sum_congr rfl fun i hi => ?_
  have he : (U ∪ B.map (row j)).erase (row j i) = U ∪ (B.erase i).map (row j) := by
    have h : row j i ∉ U := fun hm => ha _ hm rfl
    rw [erase_union_distrib, erase_eq_of_notMem h, map_erase]
  have hd' := hd.mono_right (map_subset_map.2 (erase_subset i B))
  rw [he, prod_union hd', prod_map, ite_eq_left (show (row j i).1 = j from rfl)]
  have hp : ∏ x ∈ U, gap (row j i) x = ∏ x ∈ U, ((j.val : ℝ) - x.1.val) :=
    prod_congr rfl fun x hx => by simp [gap, ha _ hx]
  rw [hp]
  simp [gap, div_eq_mul_inv, mul_comm, mul_assoc]

/-- The normalized divided difference converges to that of the dominant
block, divided by the factors coming from the other block origins. -/
theorem difference_limit {j : Fin m} {B : Finset (Fin b)}
    (ha : ∀ i ∈ U, i.1 ≠ j) (hd : Dominant (U ∪ B.map (row j)) j) (c : Fin b → ℝ) :
    Tendsto (fun t : ℕ => (t : ℝ) ^ (m * otherCount (U ∪ B.map (row j)) j) / t ^ j.val *
      difference (node (t ^ m)) (height c t) (U ∪ B.map (row j))) atTop
      (𝓝 (difference (fun i : Fin b => (i.val : ℝ)) c B /
        ∏ i ∈ U, ((j.val : ℝ) - i.1.val))) := by
  rw [← sum_dominant ha c]
  simp only [difference, mul_sum]
  exact tendsto_finsetSum _ fun _ hx => term_limit hd c hx

theorem dominant_of_count {j : Fin m} {B : Finset (Fin b)}
    (ha : ∀ i ∈ U, i.1 ≠ j) (h : ∀ i : Fin m, i ≠ j →
      #{x ∈ U | x.1 = i} ≤ #B ∧ (#{x ∈ U | x.1 = i} = #B → i < j)) :
    Dominant (U ∪ B.map (row j)) j := by
  let V := U ∪ B.map (row j)
  have hc (i) : #{x ∈ V | x.1 = i} + otherCount V i = #V :=
    card_filter_add_card_filter_not (s := V) (fun x => x.1 = i)
  have he : {x ∈ V | x.1 = j} = B.map (row j) := by
    ext x
    rw [mem_filter, show V = _ from rfl, mem_union]
    refine ⟨fun h => h.1.resolve_left (fun hx => ha x hx h.2), fun hx => ⟨Or.inr hx, ?_⟩⟩
    obtain ⟨_, _, rfl⟩ := mem_map.1 hx
    rfl
  intro x _ hne
  have hi : {y ∈ V | y.1 = x.1} = {y ∈ U | y.1 = x.1} := by
    ext y
    rw [mem_filter, mem_filter]
    refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨mem_union_left _ h.1, h.2⟩⟩
    rcases mem_union.1 h.1 with h' | h'
    · exact h'
    obtain ⟨u, _, rfl⟩ := mem_map.1 h'
    exact (hne h.2.symm).elim
  have h₁ := hc j
  have h₂ := hc x.1
  rw [he, card_map] at h₁
  rw [hi] at h₂
  obtain ⟨h₃, h₄⟩ := h _ hne
  change otherCount V j < otherCount V x.1 ∨ _
  rcases h₃.eq_or_lt with h' | h'
  · exact Or.inr ⟨by change otherCount V j = otherCount V x.1; omega, h₄ h'⟩
  exact Or.inl (by omega)

private theorem pair_bound (A : Finset (Fin m)) (u v : Fin m → Fin b) (i : Fin m) :
    #{x ∈ pairBlocks A u v | x.1 = i} ≤ 2 := by
  refine le_trans (card_le_card (show {x ∈ pairBlocks A u v | x.1 = i} ⊆
    {(i, u i), (i, v i)} from ?_)) card_le_two
  intro x hx
  obtain ⟨h, rfl⟩ := mem_filter.1 hx
  obtain ⟨j, _, rfl | rfl⟩ := mem_pairBlocks.1 h <;> simp

theorem before_row {A : Finset (Fin m)} {j : Fin m} (hj : ∀ i ∈ A, i < j)
    {u v : Fin m → Fin b} {x : Fin m × Fin b} (hx : x ∈ pairBlocks A u v) : x.1 < j := by
  obtain ⟨i, hi, rfl | rfl⟩ := mem_pairBlocks.1 hx <;> exact hj i hi

theorem dominant_pairs {A : Finset (Fin m)} {j : Fin m} {B : Finset (Fin b)}
    (hj : ∀ i ∈ A, i < j) (u v : Fin m → Fin b) (hb : 3 ≤ #B) :
    Dominant (pairBlocks A u v ∪ B.map (row j)) j :=
  dominant_of_count (fun _ hx => (before_row hj hx).ne) (fun i _ => by
    have := pair_bound A u v i
    exact ⟨by omega, by omega⟩)

theorem dominant_insert_pairs {A : Finset (Fin m)} {j : Fin m} {B : Finset (Fin b)}
    (hj : ∀ i ∈ A, i < j) (u v : Fin m → Fin b) (hb : 3 ≤ #B) (hne : x.1 ≠ j) :
    Dominant (insert x (pairBlocks A u v) ∪ B.map (row j)) j := by
  refine dominant_of_count (fun y hy => ?_) (fun i _ => ?_)
  · rcases mem_insert.1 hy with rfl | hy
    · exact hne
    exact (before_row hj hy).ne
  have hle : #{y ∈ insert x (pairBlocks A u v) | y.1 = i} ≤
      #{y ∈ pairBlocks A u v | y.1 = i} + 1 := by
    rw [filter_insert]
    split
    · exact card_insert_le _ _
    omega
  have h' := pair_bound A u v i
  refine ⟨by omega, fun hc => ?_⟩
  obtain ⟨y, hy⟩ := card_pos.1 (show 0 < #{y ∈ pairBlocks A u v | y.1 = i} by omega)
  obtain ⟨hy', rfl⟩ := mem_filter.1 hy
  exact before_row hj hy'

end

end TopComb.FacetTransversals
