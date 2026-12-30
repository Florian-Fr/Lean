module

public import TopComb.NSWSpheres.Cap

/-!
# Last cell of the block decomposition

With the ceiling in Yang §2.2, a cell of the join lies outside the listed
blocks precisely when it is the top cell and the maximum sum is divisible
by the block width. Path vertex counts are written as `n + 2`.
-/

@[expose] public section

open Finset TopComb.NSWSpheres TopComb.NSWSpheres.Tile

namespace TopComb.NSWConstruction

variable {d : ℕ} {n : ℤ} {x : Cell d}

/-- The literal layer range omits exactly one corner in the divisible case. -/
theorem omitted_iff (hx : Box n x) :
    ¬ Inside n x ↔ (∀ i, x i = n) ∧ (d + 2 : ℤ) ∣ (d * (n + 1 : ℤ)) := by
  let p := (d : ℤ) + 2
  have hp : 0 < p := by unfold p; omega
  have ht (h : ∀ i, x i = n) : total x = d * (n + 1 : ℤ) := by
    rw [show x = fun _ => n from funext h]
    simp [total]
    ring
  constructor
  · intro h
    have hm := excluded_max hx h
    refine ⟨hm,?_⟩
    rw [← ht hm]
    change p ∣ total x
    have hpos : 0 ≤ total x := add_nonneg (by omega) (sum_nonneg fun i _ => (hx i).1)
    rw [Int.dvd_iff_emod_eq_zero]
    by_contra hne
    have h₁ := Int.ediv_mul_add_emod (total x) p
    have h₂ := Int.emod_nonneg (total x) hp.ne'
    have h₃ := Int.emod_lt_of_pos (total x) hp
    apply h
    refine ⟨total x / p, hx, ⟨Int.ediv_nonneg hpos hp.le,?_⟩,?_,?_⟩
    all_goals
      simp only [stop, start, ← ht hm]
      unfold p at *
      omega
  · rintro ⟨hm,j,hj⟩ ⟨k,hk⟩
    have he : total x = start d j := (ht hm).trans (hj.trans (mul_comm _ _))
    have hl : start d k < total x := hk.band.2.trans_eq (ht hm).symm
    have hkj : k < j := by
      by_contra! h
      have hle : start d j ≤ start d k :=
        mul_le_mul_of_nonneg_right h (by positivity)
      omega
    exact (stop_lt_start d hkj).not_ge (he ▸ hk.hi)

end TopComb.NSWConstruction
