module

public import TopComb.FacetTransversals.Triangle
public import TopComb.FacetTransversals.Counting

/-!
# Large transversal ratios in odd dimensions

Take many copies of a block admitting a profile with many exposed odd sets.
With `k` blocks of small transversal size, the last one has an uncovered odd set
and some earlier ones supply disjoint consecutive pairs. This gives a missed
facet in dimension `2k+1`.
-/

@[expose] public section

open Finset Filter

namespace TopComb.FacetTransversals

noncomputable section

variable {m b k r : ℕ}

/-- A block whose local odd sets cannot be hit by fewer than `r` vertices. -/
def PieceProfile (c : Fin b → ℝ) (r : ℕ) : Prop :=
  ∀ S : Finset (Fin b), #S < r → ∃ B a, LocalPiece c B a ∧ Disjoint B S

private theorem uncovered_pair (hb : 2 * r ≤ b) {S : Finset (Fin b)} (h : #S < r) :
    ∃ u v : Fin b, u.val + 1 = v.val ∧ u ∉ S ∧ v ∉ S := by
  by_contra! hbad
  have hex (j : Fin r) : ∃ u ∈ S, u.val / 2 = j.val := by
    let u : Fin b := ⟨2 * j.val, by omega⟩
    let v : Fin b := ⟨2 * j.val + 1, by omega⟩
    by_cases hu : u ∈ S
    · exact ⟨u, hu, by dsimp [u]; omega⟩
    exact ⟨v, hbad u v rfl hu, by dsimp [v]; omega⟩
  choose f hf hq using hex
  have hinj : Function.Injective f := fun i j h => Fin.ext
    ((hq i).symm.trans (by rw [h, hq]))
  have hcard := card_le_card (show univ.image f ⊆ S from image_subset_iff.2 fun j _ => hf j)
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at hcard
  exact h.not_ge hcard

/-- Construction for a fixed profile, with the cost of at most `k-1` light blocks. -/
theorem odd_polytope_examples {c : Fin b → ℝ} (hk : 2 ≤ k) (hm : 2 * k + 1 < m)
    (hb : 0 < b) (hr : 2 * r ≤ b) (hc : PieceProfile c r) :
    PolytopeExample (2 * k + 1) (m * b) (m * r - (k - 1) * r) := by
  have hn : 2 * k + 1 < Fintype.card (Fin m × Fin b) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hm.trans_le (Nat.le_mul_of_pos_right _ hb)
  have h : ∀ᶠ t : ℕ in atTop, ∀ T : Finset (Fin m × Fin b),
      (∀ F, #F = 2 * k + 1 → ExposedIndices (node (t ^ m)) (height c t) F →
        ∃ i ∈ F, i ∈ T) → m * r - (k - 1) * r ≤ #T := by
    refine eventually_all.2 fun T => ?_
    by_cases h : #(light T r) ≤ k - 1
    · exact Eventually.of_forall fun _ _ => count_of_light h
    obtain ⟨I, hi, hcard⟩ := exists_subset_card_eq (show k ≤ #(light T r) by omega)
    have hi' : I.Nonempty := card_pos.1 (by omega)
    let j := I.max' hi'
    have hj : j ∈ I := I.max'_mem _
    let S := fun i : Fin m => univ.filter fun x => (i, x) ∈ T
    have hs (i) (h' : i ∈ I) : #(S i) < r := (mem_filter.1 (hi h')).2
    obtain ⟨B, a, ht, hd⟩ := hc (S j) (hs _ hj)
    have hB := ht.1
    obtain ⟨A, hA, hsizeA⟩ := exists_subset_card_eq
      (show k - #B / 2 ≤ #(I.erase j) by rw [card_erase_of_mem hj]; omega)
    have ha : ∀ i ∈ A, i < j := fun i h' =>
      lt_of_le_of_ne (le_max' I i (mem_erase.1 (hA h')).2) (mem_erase.1 (hA h')).1
    have : NeZero b := ⟨hb.ne'⟩
    choose! u v hadj hu hv using fun i (h' : i ∈ A) =>
      uncovered_pair hr (hs i (mem_erase.1 (hA h')).2)
    have hsize : #(withPiece A u v j B) = 2 * k + 1 := by
      rw [card_withPiece ha hadj B]
      omega
    filter_upwards [eventually_exposed_withPiece ha hadj ht] with t he hT
    obtain ⟨x, hx, hx'⟩ := hT _ hsize he
    exfalso
    rcases mem_union.1 hx with hp | hb'
    · obtain ⟨i, hi', rfl | rfl⟩ := mem_pairBlocks.1 hp
      · exact hu _ hi' (mem_filter.2 ⟨mem_univ _, hx'⟩)
      exact hv _ hi' (mem_filter.2 ⟨mem_univ _, hx'⟩)
    obtain ⟨x, hxx, rfl⟩ := mem_map.1 hb'
    exact disjoint_left.1 hd hxx (mem_filter.2 ⟨mem_univ _, hx'⟩)
  obtain ⟨t, ht, htb⟩ := (h.and (eventually_ge_atTop b)).exists
  have hx := node_injective (m := m) (htb.trans (Nat.le_self_pow (by omega : m ≠ 0) t))
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    polytopeExample_of_lift (by omega) hn hx (height c t) ht

/-- Realizing a fixed profile in arbitrarily many blocks. -/
theorem polytopeRatio_of_profile {c : Fin b → ℝ} (hk : 2 ≤ k)
    (hb : 0 < b) (hr : 2 * r ≤ b) (hc : PieceProfile c r) :
    PolytopeRatioAtLeast (2 * k + 1) ((r : ℝ) / b) :=
  polytopeRatio_of_blocks hb ((k - 1) * r) (2 * k + 2)
    fun _ hm => odd_polytope_examples hk hm hb hr hc

/-- The five-point profile used for the odd-dimensional bound. -/
def five (j : Fin 5) : ℝ := if j = 2 then 1 else if j = 4 then 7 else 0

private theorem five_left : LocalPiece five {0, 1, 4} (-1) := by
  constructor
  · decide
  constructor
  · norm_num [five, difference, erase_insert_of_ne]
  intro i hi
  fin_cases i <;> norm_num [five, difference, erase_insert_of_ne] at *

private theorem five_center : LocalPiece five {1, 2, 3} 1 := by
  constructor
  · decide
  constructor
  · norm_num [five, difference, erase_insert_of_ne]
  intro i hi
  fin_cases i <;> norm_num [five, difference, erase_insert_of_ne] at *

private theorem five_right : LocalPiece five {2, 3, 4} (-1) := by
  constructor
  · decide
  constructor
  · norm_num [five, difference, erase_insert_of_ne]
  intro i hi
  fin_cases i <;> norm_num [five, difference, erase_insert_of_ne] at *

/-- Three triangles with no common vertex. -/
theorem five_profile : PieceProfile five 2 := by
  intro S hs
  have hm : ∀ x ∈ S, ∀ y ∈ S, x = y := card_le_one.1 (Nat.le_of_lt_succ hs)
  by_cases hl : Disjoint ({0, 1, 4} : Finset (Fin 5)) S
  · exact ⟨_, _, five_left, hl⟩
  by_cases hc : Disjoint ({1, 2, 3} : Finset (Fin 5)) S
  · exact ⟨_, _, five_center, hc⟩
  obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 hl
  obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.1 hc
  have he := hm x hx' y hy'
  subst y
  refine ⟨_, _, five_right, disjoint_left.2 ?_⟩
  intro y hy' hy''
  have he := hm x hx' y hy''
  subst y
  exact (show ∀ i : Fin 5, i ∈ ({0, 1, 4} : Finset _) → i ∈ ({1, 2, 3} : Finset _) →
    i ∈ ({2, 3, 4} : Finset _) → False by decide) x hx hy hy'

/-- **Odd dimensions**, Theorem 4.12 of arXiv:2407.19693. -/
theorem polytopeRatio_odd (hk : 2 ≤ k) :
    PolytopeRatioAtLeast (2 * k + 1) (2 / 5) := by
  simpa using polytopeRatio_of_profile (k := k) (by omega) (by decide) (by decide) five_profile

end

end TopComb.FacetTransversals
