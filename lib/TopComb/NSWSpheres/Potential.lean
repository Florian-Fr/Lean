module

public import TopComb.NSWSpheres.Grid

/-!
# A quadratic order for the outer faces

On the end vertices of a path the shelling uses a potential depending on
the index sum. A move in coordinate `i` decreases it on the increasing side
if `i ≤ f` and on the decreasing side if `f ≤ i`, where `f` measures distance
to the lower diagonal. Distinct coordinates force the opposite moves,
even when performed together, to increase the potential.
-/

@[expose] public section

open Finset

namespace TopComb.NSWSpheres

variable {d : ℕ} {x y : Cell d} {i : Fin d} {n k : ℤ} {c : Cell d → Prop}

/-- Height above the lower diagonal. -/
def ht (k : ℤ) (x : Cell d) := total x - start d k

/-- Weighted linear part. -/
def moment (x : Cell d) := ∑ i, (i.val : ℤ) * x i

/-- Priority for the two outside walls. -/
def potential (k : ℤ) (x : Cell d) := 2 * moment x - ht k x ^ 2

theorem Active.range (h : Active n c k x) : 0 ≤ ht k x ∧ ht k x ≤ d + 1 := by
  have hu := h.hi
  unfold stop at hu
  have := h.lo
  unfold ht
  omega

theorem moment_shift (x : Cell d) (i : Fin d) (b : Bool) :
    moment (shift x i b) = moment x + (i.val : ℤ) * (if b then -1 else 1) := by
  have he : (∑ j ∈ univ.erase i, (j.val : ℤ) * shift x i b j) =
      ∑ j ∈ univ.erase i, (j.val : ℤ) * x j :=
    sum_congr rfl fun j hj => by rw [shift_ne _ _ (mem_erase.mp hj).1]
  unfold moment
  rw [← sum_erase_add _ _ (mem_univ i), he, ← sum_erase_add _ (fun j => (j.val : ℤ) * x j)
    (mem_univ i), shift_self]
  split <;> ring

theorem potential_up (h : (i.val : ℤ) ≤ ht k x) :
    potential k (shift x i false) < potential k x := by
  simp only [potential, moment_shift, ht, total_shift, Bool.false_eq_true, ↓reduceIte]
  unfold ht at h
  linarith

theorem potential_down (h : ht k x ≤ i.val) :
    potential k (shift x i true) < potential k x := by
  simp only [potential, moment_shift, ht, total_shift, ↓reduceIte]
  unfold ht at h
  linarith

private theorem triangular {A : Finset (Fin d)} {w : Fin d → ℤ}
    (hin : Function.Injective w) (hp : ∀ i ∈ A, 0 < w i) :
    (A.card : ℤ) ^ 2 + A.card ≤ 2 * ∑ i ∈ A, w i := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with he | hA
    · simp [he]
    obtain ⟨j, hj, hm⟩ := A.exists_max_image w hA
    have hb := card_le_card_of_injOn (s := A) (t := Icc 1 (w j)) w
      (fun i hi => mem_Icc.mpr ⟨hp i hi, hm i hi⟩) hin.injOn
    rw [Int.card_Icc] at hb
    have he := ih _ (erase_ssubset hj) fun i hi => hp i (mem_of_mem_erase hi)
    have hc : ((A.erase j).card : ℤ) = A.card - 1 := by
      rw [card_erase_of_mem hj]; have := card_pos.mpr hA; omega
    rw [hc] at he
    have hw : (A.card : ℤ) ≤ w j := by have := hp _ hj; omega
    rw [← sum_erase_add _ w hj]
    linarith

/-- A simultaneous change away from every earlier neighboring cell lies
in the block interior and has strictly larger potential. -/
theorem potential_rise (h : Active n c k x) (hne : y ≠ x)
    (hs : ∀ i, y i = x i ∨ (y i = x i + 1 ∧ ht k x < i.val) ∨
      (y i = x i - 1 ∧ 0 < i.val ∧ (i.val : ℤ) < ht k x)) :
    start d k < total y ∧ total y < stop d k ∧ potential k x < potential k y := by
  let f := ht k x
  let P := univ.filter fun i => x i < y i
  let N := univ.filter fun i => y i < x i
  have pp (i) (hi : i ∈ P) : f < i.val := by
    have := (mem_filter.mp hi).2
    have := hs i; unfold f; omega
  have pn (i) (hi : i ∈ N) : 0 < i.val ∧ (i.val : ℤ) < f := by
    have := (mem_filter.mp hi).2
    have := hs i; unfold f; omega
  have hpc := card_le_card_of_injOn (s := P) (t := Ioo f (d : ℤ))
    (fun i => (i.val : ℤ)) (fun i hi => mem_Ioo.mpr ⟨pp i hi, by dsimp; omega⟩)
    (fun i _ j _ he => Fin.ext (by dsimp at he; omega))
  have hnc := card_le_card_of_injOn (s := N) (t := Ioo 0 f)
    (fun i => (i.val : ℤ)) (fun i hi => mem_Ioo.mpr ⟨by dsimp; have := pn i hi; omega, (pn i hi).2⟩)
    (fun i _ j _ he => Fin.ext (by dsimp at he; omega))
  rw [Int.card_Ioo] at hpc hnc
  have hne' : 0 < P.card + N.card := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    rcases lt_or_gt_of_ne hi with hy | hy
    · have := card_pos.mpr (show N.Nonempty from ⟨i, mem_filter.mpr ⟨mem_univ i, hy⟩⟩)
      omega
    have := card_pos.mpr (show P.Nonempty from ⟨i, mem_filter.mpr ⟨mem_univ i, hy⟩⟩)
    omega
  have ht' : total y - total x = (P.card : ℤ) - N.card := by
    unfold P N total
    rw [add_sub_add_left_eq_sub, ← sum_sub_distrib, ← sum_boole, ← sum_boole,
      ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by have := hs i; split_ifs <;> omega
  have hm : moment y - moment x - f * (total y - total x) =
      (∑ i ∈ P, ((i.val : ℤ) - f)) + ∑ i ∈ N, (f - i.val) := by
    simp only [moment, total, add_sub_add_left_eq_sub, ← sum_sub_distrib, mul_sum,
      P, N, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases hs i with he | ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] <;>
      split_ifs <;> first | omega | ring
  have hf : 0 ≤ f ∧ f ≤ d + 1 := h.range
  refine ⟨by unfold f ht at *; omega, by unfold stop; unfold f ht at *; omega, ?_⟩
  have lp := triangular (w := fun i => (i.val : ℤ) - f)
    (fun i j e => Fin.ext (by dsimp at e; omega)) (fun i hi => sub_pos.mpr (pp i hi))
  have ln := triangular (w := fun i => f - (i.val : ℤ))
    (fun i j e => Fin.ext (by dsimp at e; omega)) (fun i hi => sub_pos.mpr (pn i hi).2)
  have hp : 0 < (P.card : ℤ) + N.card := by omega
  have hq : 0 ≤ (P.card : ℤ) * N.card := by positivity
  have hy : ht k y = f + ((P.card : ℤ) - N.card) := by unfold f ht; omega
  unfold potential
  rw [hy, show ht k x = f from rfl]
  rw [ht'] at hm
  linarith only [hm, hp, hq, lp, ln]

end TopComb.NSWSpheres
