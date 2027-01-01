module

public import TopComb.FacetTransversals.Dominant

/-!
# Facets consisting of pairs and an odd set

In odd dimension one more vertex is needed than in a union of pairs. A suitable
set in the last block contributes three or five vertices. Divided differences show
that a union of pairs in earlier blocks and this set is a facet.
-/

@[expose] public section

open Finset Filter Topology

namespace TopComb.FacetTransversals

noncomputable section

variable {m b : ℕ} {U : Finset (Fin m × Fin b)} {j : Fin m} {B : Finset (Fin b)}
  {A : Finset (Fin m)} {u v : Fin m → Fin b} {c : Fin b → ℝ} {a : ℝ}

/-- An exposed set whose interpolating polynomial also has the required
sign at infinity. -/
def LocalPiece (c : Fin b → ℝ) (B : Finset (Fin b)) (a : ℝ) : Prop :=
  (#B = 3 ∨ #B = 5) ∧ a * difference (fun i : Fin b => (i.val : ℝ)) c B < 0 ∧
    ∀ i ∉ B, 0 < a * (difference (fun i : Fin b => (i.val : ℝ)) c (insert i B) *
      ∏ j ∈ B, ((i.val : ℝ) - j.val))

private theorem eventual_sign (ha : ∀ i ∈ U, i.1 ≠ j)
    (hd : Dominant (U ∪ B.map (row j)) j)
    (h : 0 < a * (difference (fun i : Fin b => (i.val : ℝ)) c B /
      ∏ i ∈ U, ((j.val : ℝ) - i.1.val))) :
    ∀ᶠ t : ℕ in atTop, 0 < a *
      difference (node (t ^ m)) (height c t) (U ∪ B.map (row j)) := by
  have h₁ := (difference_limit ha hd c).const_mul a
  filter_upwards [h₁.eventually (lt_mem_nhds h), eventually_gt_atTop 0] with t ht ht'
  rw [mul_left_comm] at ht
  exact pos_of_mul_pos_right ht (by positivity)

private theorem disjoint_row (hj : ∀ i ∈ A, i < j) :
    Disjoint (pairBlocks A u v) (B.map (row j)) := by
  refine disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨l, _, rfl⟩ := mem_map.1 hx'
  exact (before_row hj hx).ne rfl

private theorem outside_prod {x : Fin m × Fin b} {M : ℕ} (hM : b ≤ M)
    (hB : #B = 3 ∨ #B = 5) (hx : x.1 ≠ j) :
    (∏ y ∈ B.map (row j), (node M x - node M y)) * ((j.val : ℝ) - x.1.val) < 0 := by
  rcases hx.lt_or_gt with h | h
  · have hp : 0 < ∏ y ∈ B.map (row j), (node M y - node M x) := by
      apply prod_pos
      intro y hy
      obtain ⟨i, _, rfl⟩ := mem_map.1 hy
      exact lt_of_lt_of_le (by positivity) (node_gap hM h)
    simp_rw [← neg_sub (node M _) (node M x)]
    have ho : Odd #B := by rcases hB with h | h <;> rw [h] <;> decide
    rw [prod_neg, card_map, ho.neg_one_pow]
    apply mul_neg_of_neg_of_pos
    · simpa using hp
    exact sub_pos.2 (Nat.cast_lt.2 h)
  apply mul_neg_of_pos_of_neg _ (sub_neg.2 (Nat.cast_lt.2 h))
  apply prod_pos
  intro y hy
  obtain ⟨i, _, rfl⟩ := mem_map.1 hy
  exact lt_of_lt_of_le (by positivity) (node_gap hM h)

private theorem gap_prod (hj : ∀ i ∈ A, i < j) (u v : Fin m → Fin b) :
    0 < ∏ i ∈ pairBlocks A u v, ((j.val : ℝ) - i.1.val) :=
  prod_pos fun _ hi => sub_pos.2 (Nat.cast_lt.2 (before_row hj hi))

private theorem sign_outside (hj : ∀ i ∈ A, i < j) (h : LocalPiece c B a)
    (u v : Fin m → Fin b) {x : Fin m × Fin b} (hx : x.1 ≠ j)
    (hx' : x ∉ pairBlocks A u v) :
    ∀ᶠ t : ℕ in atTop, 0 < a * difference (node (t ^ m)) (height c t)
      (insert x (pairBlocks A u v ∪ B.map (row j))) *
      ∏ y ∈ B.map (row j), (node (t ^ m) x - node (t ^ m) y) := by
  let D := (j.val : ℝ) - x.1.val
  have hD : D ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (show j.val ≠ x.1.val by omega))
  have hn : ∀ i ∈ insert x (pairBlocks A u v), i.1 ≠ j := by
    intro i hi
    rcases mem_insert.1 hi with rfl | hi
    · exact hx
    exact (before_row hj hi).ne
  have hd := dominant_insert_pairs (B := B) hj u v (by have := h.1; omega) hx
  have hp : 0 < (-a * D) * (difference (fun i : Fin b => (i.val : ℝ)) c B /
      ∏ i ∈ insert x (pairBlocks A u v), ((j.val : ℝ) - i.1.val)) := by
    rw [prod_insert hx', ← mul_div_assoc]
    change 0 < -a * D * _ / (D * _)
    rw [mul_comm (-a), mul_assoc, mul_div_mul_left _ _ hD, neg_mul]
    exact div_pos (neg_pos.2 h.2.1) (gap_prod hj u v)
  filter_upwards [eventual_sign hn hd hp, eventually_ge_atTop b,
    eventually_gt_atTop 0] with t ht htb ht'
  have hm : m ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)
  have hq := outside_prod (htb.trans (Nat.le_self_pow hm t)) h.1 hx
  rw [← insert_union]
  apply pos_of_mul_pos_left _ (sq_nonneg D)
  convert mul_pos ht (neg_pos.2 hq) using 1
  dsimp only [D]
  ring

private theorem sign_inside (hj : ∀ i ∈ A, i < j) (h : LocalPiece c B a)
    (u v : Fin m → Fin b) {x : Fin b} (hx : x ∉ B) :
    ∀ᶠ t : ℕ in atTop, 0 < a * difference (node (t ^ m)) (height c t)
      (insert (j, x) (pairBlocks A u v ∪ B.map (row j))) *
      ∏ y ∈ B.map (row j), (node (t ^ m) (j, x) - node (t ^ m) y) := by
  let P := ∏ y ∈ B, ((x.val : ℝ) - y.val)
  have hd := dominant_pairs (B := insert x B) hj u v
    (by rw [card_insert_of_notMem hx]; have := h.1; omega)
  have hp : 0 < (a * P) * (difference (fun i : Fin b => (i.val : ℝ)) c (insert x B) /
      ∏ i ∈ pairBlocks A u v, ((j.val : ℝ) - i.1.val)) := by
    rw [← mul_div_assoc, mul_right_comm, mul_assoc]
    exact div_pos (h.2.2 x hx) (gap_prod hj u v)
  filter_upwards [eventual_sign (fun _ hi => (before_row hj hi).ne) hd hp] with t ht
  have he : ∏ y ∈ B.map (row j), (node (t ^ m) (j, x) - node (t ^ m) y) = P := by
    simp [P, node]
  rw [he, mul_right_comm]
  rwa [map_insert, row_apply, union_insert] at ht

/-- An odd set in one block and a pair in each of several earlier blocks. -/
def withPiece (A : Finset (Fin m)) (u v : Fin m → Fin b) (j : Fin m)
    (B : Finset (Fin b)) := pairBlocks A u v ∪ B.map (row j)

theorem card_withPiece (hj : ∀ i ∈ A, i < j)
    (hu : ∀ i ∈ A, (u i).val + 1 = (v i).val) (B : Finset (Fin b)) :
    #(withPiece A u v j B) = 2 * #A + #B := by
  rw [withPiece, card_union_of_disjoint (disjoint_row hj), card_pairBlocks A hu, card_map]

/-- **Facets in odd dimensions**, for the bound of Theorem 4.12 of arXiv:2407.19693.
Any union of consecutive pairs in earlier blocks and an exposed odd set of the
given type in the last block satisfies the strict sign test for large spacings. -/
theorem eventually_exposed_withPiece (hj : ∀ i ∈ A, i < j)
    (hu : ∀ i ∈ A, (u i).val + 1 = (v i).val) (h : LocalPiece c B a) :
    ∀ᶠ t : ℕ in atTop,
      ExposedIndices (node (t ^ m)) (height c t) (withPiece A u v j B) := by
  let F := withPiece A u v j B
  have hm : m ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)
  have hs : ∀ᶠ t : ℕ in atTop, ∀ x ∈ univ \ F, 0 < a * difference
      (node (t ^ m)) (height c t) (insert x F) *
      ∏ y ∈ B.map (row j), (node (t ^ m) x - node (t ^ m) y) := by
    refine (eventually_all_finset _).2 ?_
    rintro ⟨s, x⟩ hx
    have hx' := (mem_sdiff.1 hx).2
    rcases eq_or_ne s j with rfl | hne
    · exact sign_inside hj h u v (fun he => hx' (mem_union_right _ (mem_map_of_mem (row _) he)))
    exact sign_outside hj h u v (x := (s, x)) hne (fun he => hx' (mem_union_left _ he))
  filter_upwards [hs, eventually_ge_atTop b] with t ht htb
  refine ⟨a, fun x hx => ?_⟩
  have h₁ := ht x (mem_sdiff.2 ⟨mem_univ _, hx⟩)
  have h₂ := pairBlocks_prod_pos (htb.trans (Nat.le_self_pow hm t)) A hu x
    (fun h => hx (mem_union_left _ h))
  rw [withPiece, prod_union (disjoint_row hj), ← mul_assoc, ← mul_assoc, mul_right_comm]
  exact mul_pos h₁ h₂

end

end TopComb.FacetTransversals
