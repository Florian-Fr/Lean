module

public import TopComb.FacetTransversals.Realization

/-!
# Lifts of widely separated blocks on the moment curve

Use blocks of `b` consecutive integer parameters, with a gap between blocks.
Changing the last coordinates by at most `H` preserves the positive divided
difference on a set meeting two or more blocks, provided the gap exceeds
`(d + 1) H`. This allows independent changes within the blocks.
-/

@[expose] public section

open Finset Polynomial

namespace TopComb.FacetTransversals

noncomputable section

variable {m b M d H : ℕ} {u v : Fin m × Fin b} {U : Finset (Fin m × Fin b)}

/-- Parameter of a point in one of `m` blocks of length `b`. -/
def node (M : ℕ) (i : Fin m × Fin b) : ℝ := (↑(M * i.1.val + i.2.val) : ℝ)

theorem node_gap (hM : b ≤ M) (h : u.1 < v.1) :
    (↑(M - b) : ℝ) + 1 ≤ node M v - node M u := by
  rw [le_sub_iff_add_le]
  unfold node
  have h₁ := Nat.mul_le_mul_left M (show u.1.val + 1 ≤ v.1.val from h)
  rw [Nat.mul_succ] at h₁
  exact_mod_cast (by omega :
    M - b + 1 + (M * u.1.val + u.2.val) ≤ M * v.1.val + v.2.val)

theorem node_sep (hM : b ≤ M) (hne : u ≠ v) : 1 ≤ |node M u - node M v| := by
  rcases lt_trichotomy u.1 v.1 with h | h | h
  · rw [abs_sub_comm]
    exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans
      ((node_gap hM h).trans (le_abs_self _))
  · have hne' : u.2.val ≠ v.2.val := fun he => hne (Prod.ext h (Fin.ext he))
    unfold node
    rw [h, Nat.cast_add, Nat.cast_add, add_sub_add_left_eq_sub]
    rcases hne'.lt_or_gt with h' | h'
    · rw [abs_sub_comm]
      exact le_trans (by rw [le_sub_iff_add_le]; exact_mod_cast (by omega :
        1 + u.2.val ≤ v.2.val)) (le_abs_self _)
    exact le_trans (by rw [le_sub_iff_add_le]; exact_mod_cast (by omega :
      1 + v.2.val ≤ u.2.val)) (le_abs_self _)
  exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans
    ((node_gap hM h).trans (le_abs_self _))

theorem node_injective (hM : b ≤ M) : Function.Injective (node (m := m) (b := b) M) := by
  intro i j he
  by_contra hne
  have := node_sep hM hne
  norm_num [he] at this

/-- A set of indices meeting at least two blocks. -/
def MixedBlocks (U : Finset (Fin m × Fin b)) : Prop :=
  ∃ i ∈ U, ∃ j ∈ U, i.1 ≠ j.1

theorem MixedBlocks.mono {V : Finset (Fin m × Fin b)} (h : MixedBlocks U) (hu : U ⊆ V) :
    MixedBlocks V := by
  obtain ⟨i, hi, j, hj, h⟩ := h
  exact ⟨i, hu hi, j, hu hj, h⟩

private theorem large_denominator (hM : b ≤ M) (hm : MixedBlocks U) (i : Fin m × Fin b) :
    (↑(M - b) : ℝ) + 1 ≤ |∏ j ∈ U.erase i, (node M i - node M j)| := by
  obtain ⟨u, hu, v, hv, huv⟩ := hm
  obtain ⟨w, hw, hn⟩ : ∃ w ∈ U, i.1 ≠ w.1 := by
    rcases eq_or_ne i.1 u.1 with h | h
    · exact ⟨v, hv, h ▸ huv⟩
    exact ⟨u, hu, h⟩
  have hw' := mem_erase.2 ⟨fun h => hn (congrArg Prod.fst h.symm), hw⟩
  have hg : (↑(M - b) : ℝ) + 1 ≤ |node M i - node M w| := by
    rcases hn.lt_or_gt with h | h
    · rw [abs_sub_comm]
      exact (node_gap hM h).trans (le_abs_self _)
    exact (node_gap hM h).trans (le_abs_self _)
  rw [abs_prod, ← mul_prod_erase _ _ hw']
  apply hg.trans
  apply le_mul_of_one_le_right (abs_nonneg _)
  rw [← prod_const_one (s := (U.erase i).erase w) (M := ℝ)]
  exact prod_le_prod₀ (fun _ _ => zero_le_one) fun j hj =>
    node_sep hM (mem_erase.1 (mem_erase.1 hj).2).1.symm

/-- Positive mixed divided differences of the perturbed monomial. -/
theorem mixed_positive (hM : b + H * (d + 1) ≤ M) (hm : MixedBlocks U)
    (hc : #U = d + 1) (w : Fin m × Fin b → ℝ) (hw : ∀ i, |w i| ≤ H) :
    0 < difference (node M) (fun i => node M i ^ d + w i) U := by
  have hb : b ≤ M := by omega
  have hpos : (0 : ℝ) < ↑(d + 1 : ℕ) := by positivity
  have h : ∑ _ ∈ U, -1 / (↑(d + 1 : ℕ) : ℝ) < difference (node M) w U := by
    refine sum_lt_sum_of_nonempty (card_pos.1 (by omega)) fun i _ => ?_
    let D := ∏ j ∈ U.erase i, (node M i - node M j)
    have hD : |w i| * (↑(d + 1 : ℕ) : ℝ) < |D| := by
      calc
        _ ≤ (↑H : ℝ) * (↑(d + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (hw i) hpos.le
        _ ≤ (↑(M - b) : ℝ) := by exact_mod_cast (by omega : H * (d + 1) ≤ M - b)
        _ < _ := (lt_add_one _).trans_le (large_denominator hb hm i)
    have hp : 0 < |D| := lt_of_le_of_lt (by positivity) hD
    have h' : |w i / D| < 1 / (↑(d + 1 : ℕ) : ℝ) := by
      rwa [abs_div, div_lt_div_iff₀ hp hpos, one_mul]
    rw [neg_div]
    exact (abs_lt.1 h').1
  rw [sum_const, nsmul_eq_mul, hc, mul_div_cancel₀ _ hpos.ne'] at h
  rw [difference_add, difference_monomial (node_injective hb) hc]
  linarith

/-- A pair of consecutive indices from each selected block. -/
def pairBlocks (A : Finset (Fin m)) (u v : Fin m → Fin b) :=
  A.biUnion fun i => {(i, u i), (i, v i)}

theorem mem_pairBlocks {A : Finset (Fin m)} {u v : Fin m → Fin b} {i : Fin m × Fin b} :
    i ∈ pairBlocks A u v ↔ ∃ j ∈ A, i = (j, u j) ∨ i = (j, v j) := by
  simp [pairBlocks]

private theorem disjoint_pairs (A : Finset (Fin m)) (u v : Fin m → Fin b) :
    Set.PairwiseDisjoint (A : Set (Fin m)) (fun j => ({(j, u j), (j, v j)} : Finset _)) := by
  intro i _ j _ hij
  apply disjoint_left.2
  intro x hx hy
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with hy | hy <;> exact hij (congrArg Prod.fst hy)

theorem card_pairBlocks (A : Finset (Fin m)) {u v : Fin m → Fin b}
    (h : ∀ j ∈ A, (u j).val + 1 = (v j).val) :
    #(pairBlocks A u v) = 2 * #A := by
  have hp (i) (hi : i ∈ A) : ((i, u i) : Fin m × Fin b) ≠ (i, v i) := by
    intro he
    have h' : u i = v i := congrArg Prod.snd he
    have := h i hi
    omega
  rw [pairBlocks, card_biUnion (disjoint_pairs A u v),
    sum_congr rfl (fun j hj => card_pair (hp j hj)), sum_const, smul_eq_mul, mul_comm]

theorem pairBlocks_mixed {A : Finset (Fin m)} (ha : 2 ≤ #A) (u v : Fin m → Fin b) :
    MixedBlocks (pairBlocks A u v) := by
  obtain ⟨i, hi, j, hj, hn⟩ := one_lt_card.1 ha
  exact ⟨_, mem_pairBlocks.2 ⟨i, hi, Or.inl rfl⟩, _, mem_pairBlocks.2 ⟨j, hj, Or.inl rfl⟩, hn⟩

theorem pairBlocks_prod_pos (hM : b ≤ M) (A : Finset (Fin m)) {u v : Fin m → Fin b}
    (h : ∀ j ∈ A, (u j).val + 1 = (v j).val) (i : Fin m × Fin b) (hi : i ∉ pairBlocks A u v) :
    0 < ∏ j ∈ pairBlocks A u v, (node M i - node M j) := by
  rw [pairBlocks, prod_biUnion (disjoint_pairs A u v)]
  refine prod_pos fun j hj => ?_
  have hn (x) (hx : x = u j ∨ x = v j) : 1 ≤ |node M i - node M (j, x)| :=
    node_sep hM (fun he => hi (mem_pairBlocks.2 ⟨j, hj,
      hx.imp (fun h => he.trans (by rw [h])) (fun h => he.trans (by rw [h]))⟩))
  have he : node M (j, v j) = node M (j, u j) + 1 := by
    simp [node, ← h j hj, add_assoc]
  have hne : ((j, u j) : Fin m × Fin b) ≠ (j, v j) := fun h =>
    (lt_add_one (node M (j, u j))).ne ((congrArg (node M) h).trans he)
  rw [prod_pair hne]
  rcases le_abs.1 (hn _ (Or.inl rfl)) with h₁ | h₁ <;>
    rcases le_abs.1 (hn _ (Or.inr rfl)) with h₂ | h₂
  · exact mul_pos (by linarith) (by linarith)
  · linarith
  · linarith
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

end

end TopComb.FacetTransversals
