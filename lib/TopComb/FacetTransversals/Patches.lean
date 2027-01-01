module

public import TopComb.FacetTransversals.LowerLists
public import TopComb.FacetTransversals.EvenPolytopes

/-!
# Moment curves with local replacements

Choose `M` large and use parameters `Mi+j` for position `j` in block `i`.
On every full block change the heights by a bounded function of `j`. Thus
all mixed divided differences of the top order keep their signs, while those
within a full block are prescribed by the new function. A final, possibly
empty, partial block retains its original heights.
-/

@[expose] public section

open Finset TopComb.NearlyNeighborly TopComb.Polytope
open scoped Classical

namespace TopComb.FacetTransversals

noncomputable section

variable {m r b d M H : ℕ} {z : Fin b → ℚ} {L : List (Finset (Fin b))}
  {U F : Finset (Fin (m + 1) × Fin b)}

/-- The ground set consists of `m` full blocks and `r` additional vertices. -/
def ground (m b r : ℕ) : Finset (Fin (m + 1) × Fin b) :=
  univ.filter fun x => x.1.val < m ∨ x.2.val < r

@[simp] theorem mem_ground {x : Fin (m + 1) × Fin b} :
    x ∈ ground m b r ↔ x.1.val < m ∨ x.2.val < r := by simp [ground]

/-- A set in one full block. -/
def LocalBlock (U : Finset (Fin (m + 1) × Fin b)) : Prop :=
  ∃ i : Fin (m + 1), i.val < m ∧ ∃ B : Finset (Fin b), U = B.map (row i)

theorem LocalBlock.mono (h : LocalBlock U) (hf : F ⊆ U) : LocalBlock F := by
  obtain ⟨i, hi, B, rfl⟩ := h
  refine ⟨i, hi, F.image Prod.snd, ?_⟩
  ext x
  rw [mem_map]
  constructor
  · intro hx
    obtain ⟨u, _, rfl⟩ := mem_map.1 (hf hx)
    exact ⟨u, mem_image_of_mem Prod.snd hx, rfl⟩
  rintro ⟨u, hu, rfl⟩
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
  obtain ⟨y, _, rfl⟩ := mem_map.1 (hf hx)
  exact hx

/-- The height correction in each full block. -/
def correction (d : ℕ) (z : Fin b → ℚ) (x : Fin (m + 1) × Fin b) : ℝ :=
  if x.1.val < m then z x.2 - (x.2.val : ℝ) ^ d else 0

/-- Monomial height with a separate correction in each block. -/
def patchedHeight (M d : ℕ) (z : Fin b → ℚ) (x : Fin (m + 1) × Fin b) : ℝ :=
  node M x ^ d + correction d z x

/-- The hypotheses for a separation of blocks. -/
structure Spaced (M d : ℕ) (z : Fin b → ℚ) : Prop where
  large : b ≤ M
  bound : ∃ H : ℕ, b + H * (d + 1) ≤ M ∧ ∀ j : Fin b, |z j - (j.val : ℝ) ^ d| ≤ H

theorem exists_spaced (d : ℕ) (z : Fin b → ℚ) : ∃ M, Spaced M d z := by
  obtain ⟨H, hH⟩ := exists_nat_gt (∑ j, |z j - (j.val : ℝ) ^ d|)
  refine ⟨_, Nat.le_add_right _ _, H, le_rfl, fun j => ?_⟩
  exact (single_le_sum (f := fun j : Fin b => |z j - (j.val : ℝ) ^ d|)
    (fun _ _ => abs_nonneg _) (mem_univ _)).trans hH.le

theorem difference_nonlocal (hs : Spaced M d z) (hu : #U = d + 1)
    (h : ¬ LocalBlock U) : 0 < difference (node M) (patchedHeight M d z) U := by
  by_cases hm : MixedBlocks U
  · obtain ⟨H, hM, hH⟩ := hs.bound
    refine mixed_positive hM hm hu _ ?_
    intro x
    unfold correction
    split
    · exact hH _
    simp
  have he (x) (hx : x ∈ U) : ¬ x.1.val < m := by
    intro hx'
    apply h
    refine LocalBlock.mono (U := univ.map (row x.1)) ⟨_, hx', _, rfl⟩ ?_
    intro y hy
    have hxy : x.1 = y.1 := by_contra fun hne => hm ⟨x, hx, y, hy, hne⟩
    exact mem_map.2 ⟨y.2, mem_univ _, Prod.ext hxy rfl⟩
  have heq : difference (node M) (patchedHeight M d z) U =
      difference (node M) (fun x => node M x ^ d) U := by
    apply sum_congr rfl
    intro x hx
    simp [patchedHeight, correction, he x hx]
  rw [heq, difference_monomial (node_injective hs.large) hu]
  exact one_pos

private theorem difference_row (M : ℕ) (g : Fin b → ℝ) (i : Fin (m + 1)) (B : Finset (Fin b)) :
    difference (node M) (fun x => g x.2) (B.map (row i)) =
      difference (fun x : Fin b => (x.val : ℝ)) g B := by
  rw [difference, sum_map, difference]
  refine sum_congr rfl fun j _ => ?_
  rw [← map_erase, prod_map]
  simp [node]

theorem difference_local (hs : Spaced M d z) {i : Fin (m + 1)} (hi : i.val < m)
    {B : Finset (Fin b)} (hb : #B = d + 1) :
    difference (node M) (patchedHeight M d z) (B.map (row i)) = ↑(rationalDiff z B) := by
  let g := fun j : Fin b => (z j : ℝ) - 1 * (j.val : ℝ) ^ d
  have hx : Function.Injective (fun j : Fin b => (j.val : ℝ)) :=
    fun _ _ h => Fin.ext (Nat.cast_injective h)
  have he : difference (node M) (correction d z) (B.map (row i)) =
      difference (node M) (fun x => g x.2) (B.map (row i)) := by
    apply sum_congr rfl
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_map.1 hx
    simp [correction, hi, g]
  unfold patchedHeight
  rw [difference_add, difference_monomial (node_injective hs.large) (by rw [card_map, hb]),
    he, difference_row]
  unfold g
  rw [difference_sub_mul, difference_monomial hx hb, cast_rationalDiff]
  ring

theorem patched_generic (hs : Spaced M d z) (hl : LowerList d z L)
    (U : Finset (Fin (m + 1) × Fin b)) (hu : #U = d + 1) :
    difference (node M) (patchedHeight M d z) U ≠ 0 := by
  by_cases h : LocalBlock U
  · obtain ⟨i, hi, B, rfl⟩ := h
    rw [card_map] at hu
    rw [difference_local hs hi hu]
    exact_mod_cast hl.generic B hu
  exact (difference_nonlocal hs hu h).ne'

end

end TopComb.FacetTransversals
