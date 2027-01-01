module

public import TopComb.FacetTransversals.Patches

/-!
# Facets after replacing the full blocks

Use the moment curve on all indices of the ground set, including the tail
of an incomplete block. Keep the facets that are not contained in a full
block. In each full block use the prescribed local list instead. The new
family is exactly the facet family of a convex polytope.
-/

@[expose] public section

open Finset TopComb.NearlyNeighborly TopComb.Polytope
open scoped Classical

namespace TopComb.FacetTransversals

noncomputable section

variable {m r b d M : ℕ} {z : Fin b → ℚ} {L : List (Finset (Fin b))}
  {F : Finset (Fin (m + 1) × Fin b)}

/-- The supporting-hyperplane test at nodes in a ground set. -/
def OnLift {ι : Type*} [DecidableEq ι] (V : Finset ι) (x w : ι → ℝ) (F : Finset ι) : Prop :=
  ∃ a : ℝ, ∀ i ∈ V, i ∉ F →
    0 < a * (difference x w (insert i F) * ∏ j ∈ F, (x i - x j))

/-- A common sign of the nodal polynomial outside the chosen vertices. -/
def CyclicTest (M r : ℕ) (F : Finset (Fin (m + 1) × Fin b)) : Prop :=
  ∃ a : ℝ, ∀ i ∈ ground m b r, i ∉ F → 0 < a * ∏ j ∈ F, (node M i - node M j)

/-- The family of facets after replacement in every full block. -/
def replacements (m r d M : ℕ) (L : List (Finset (Fin b))) :=
  ((ground m b r).powersetCard d).filter fun F =>
    (¬ LocalBlock F ∧ CyclicTest M r F) ∨
      ∃ i : Fin (m + 1), i.val < m ∧ ∃ B ∈ L, F = B.map (row i)

theorem mem_replacements :
    F ∈ replacements m r d M L ↔ (F ⊆ ground m b r ∧ #F = d) ∧
      ((¬ LocalBlock F ∧ CyclicTest M r F) ∨
        ∃ i : Fin (m + 1), i.val < m ∧ ∃ B ∈ L, F = B.map (row i)) := by
  rw [replacements, mem_filter, mem_powersetCard]

theorem nonlocal_test (hs : Spaced M d z) (hF : #F = d) (h : ¬ LocalBlock F) :
    OnLift (ground m b r) (node M) (patchedHeight M d z) F ↔ CyclicTest M r F := by
  have hp (i) (hi : i ∉ F) := difference_nonlocal (U := insert i F) hs
    (by rw [card_insert_of_notMem hi, hF]) (fun he => h (he.mono (subset_insert i _)))
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun i his hi => ?_⟩
    have hv := ha i his hi
    rw [mul_left_comm] at hv
    exact pos_of_mul_pos_right hv (hp i hi).le
  rintro ⟨a, ha⟩
  refine ⟨a, fun i his hi => ?_⟩
  rw [mul_left_comm]
  exact mul_pos (hp i hi) (ha i his hi)

private theorem inside_test (hs : Spaced M d z) {i : Fin (m + 1)} (hi : i.val < m)
    {B : Finset (Fin b)} (hb : #B = d) {x : Fin b} (hx : x ∉ B) :
    0 < difference (node M) (patchedHeight M d z) (insert (i, x) (B.map (row i))) *
      ∏ y ∈ B.map (row i), (node M (i, x) - node M y) ↔
    0 < rationalDiff z (insert x B) * ∏ j ∈ B, ((x.val : ℚ) - j.val) := by
  rw [show insert (i, x) (B.map (row i)) = (insert x B).map (row i) from
    (map_insert _ _ _).symm, difference_local hs hi (by rw [card_insert_of_notMem hx, hb]),
    prod_map]
  simp only [node, row_apply, Nat.cast_add, add_sub_add_left_eq_sub]
  norm_cast

private theorem outside_test (hs : Spaced M d z) (he : Even d) (hd : 0 < d)
    {i : Fin (m + 1)} {B : Finset (Fin b)} (hb : #B = d)
    {x : Fin (m + 1) × Fin b} (hx : x.1 ≠ i) :
    0 < difference (node M) (patchedHeight M d z) (insert x (B.map (row i))) *
      ∏ y ∈ B.map (row i), (node M x - node M y) := by
  have hi (y) (hy : y ∈ B.map (row i)) : y.1 = i := by
    obtain ⟨j, _, rfl⟩ := mem_map.1 hy
    rfl
  have ha : x ∉ B.map (row i) := fun h => hx (hi x h)
  have hm : MixedBlocks (insert x (B.map (row i))) := by
    obtain ⟨j, hj⟩ := card_pos.1 (hb.symm ▸ hd : 0 < #B)
    exact ⟨x, mem_insert_self _ _, row i j, mem_insert_of_mem (mem_map_of_mem _ hj), hx⟩
  obtain ⟨k, hk⟩ := he
  refine mul_pos (difference_nonlocal hs (by rw [card_insert_of_notMem ha, card_map, hb])
    (fun h => ?_)) (prod_pos_outside hs.large (by rw [card_map, hb, hk, two_mul]) hi hx)
  obtain ⟨l, _, A, heq⟩ := h
  rw [heq] at hm
  obtain ⟨y, hy, w, hw, hne⟩ := hm
  obtain ⟨u, _, rfl⟩ := mem_map.1 hy
  obtain ⟨v, _, rfl⟩ := mem_map.1 hw
  exact hne rfl

private theorem local_test (hs : Spaced M d z) (hl : LowerList d z L) (he : Even d) (hd : 0 < d)
    (hm : b < #(ground m b r)) {i : Fin (m + 1)} (hi : i.val < m) {B : Finset (Fin b)}
    (hb : #B = d) :
    OnLift (ground m b r) (node M) (patchedHeight M d z) (B.map (row i)) ↔ B ∈ L := by
  rw [hl.facets B hb]
  constructor
  · rintro ⟨a, ha⟩
    have hns : ¬ground m b r ⊆ univ.map (row i) := by
      intro h
      have hh := card_le_card h
      rw [card_map, card_univ, Fintype.card_fin] at hh
      exact hm.not_ge hh
    obtain ⟨x, hx, hx'⟩ := not_subset.1 hns
    have hne : x.1 ≠ i := fun h => hx' (mem_map.2 ⟨x.2, mem_univ _, Prod.ext h.symm rfl⟩)
    have hap := ha x hx (fun h => hx' (map_subset_map.2 (subset_univ B) h))
    have hpos := pos_of_mul_pos_left hap (outside_test hs he hd hb hne).le
    intro y hy
    have hn : (i, y) ∉ B.map (row i) := by simpa [mem_map] using hy
    exact (inside_test hs hi hb hy).1
      (pos_of_mul_pos_right (ha (i, y) (mem_ground.2 (Or.inl hi)) hn) hpos.le)
  intro h
  refine ⟨1, ?_⟩
  rintro ⟨j, y⟩ _ hy
  rw [one_mul]
  rcases eq_or_ne j i with rfl | hj
  · have hn : y ∉ B := fun h => hy (mem_map_of_mem _ h)
    exact (inside_test hs hi hb hn).2 (h y hn)
  exact outside_test hs he hd hb hj

/-- Membership in the modified list is equivalent to support on the new lift. -/
theorem onLift_replacements (hs : Spaced M d z) (hl : LowerList d z L)
    (he : Even d) (hd : 0 < d) (hm : b < #(ground m b r)) (hf : F ⊆ ground m b r)
    (hc : #F = d) :
    F ∈ replacements m r d M L ↔ OnLift (ground m b r) (node M) (patchedHeight M d z) F := by
  rw [mem_replacements, and_iff_right ⟨hf, hc⟩]
  constructor
  · rintro (⟨h, h'⟩ | ⟨i, hi, B, hb, rfl⟩)
    · exact (nonlocal_test hs hc h).2 h'
    exact (local_test hs hl he hd hm hi (hl.uniform B hb)).2 hb
  intro h
  by_cases h' : LocalBlock F
  · obtain ⟨i, hi, B, rfl⟩ := h'
    rw [card_map] at hc
    exact Or.inr ⟨i, hi, B, (local_test hs hl he hd hm hi hc).1 h, rfl⟩
  exact Or.inl ⟨h', (nonlocal_test hs hc h').1 h⟩

end

end TopComb.FacetTransversals
