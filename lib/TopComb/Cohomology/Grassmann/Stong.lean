module

public import TopComb.Cohomology.Grassmann.InteriorLower
public import TopComb.Cohomology.Grassmann.ThreeUpper

public section

/-!
# Exact heights of real Grassmannians

Stong, *Cup products in Grassmannians* (1982), §1, first Proposition, p. 103.
We combine the mod-two alternant lower bound with geometric upper bounds.
Orthogonal complementation and the projective and full-rank calculations
give a computable answer for every positive rank at most the ambient dimension.
-/

noncomputable section

namespace TopComb.Geometry

open TauCeti ModTwoAlternant

/-- The first vanishing power of the orientation class in the interior range. -/
theorem grassmann_orientation_interior_vanish {k : ℕ+} {N s : ℕ} (hk : 2 ≤ k.val)
    (hd : k.val + k.val ≤ N) (hhi : N ≤ 2^(s+1)) :
    Height.mono (grassmannOrientationClass k N) (interiorHeight k.val N s + 1) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  generalize heqd : interiorHeight k.val n.succ s + 1 = d
  unfold interiorHeight at heqd
  split at heqd
  next he =>
    rw [show 2^(s+1) - 2 + 1 = 2^(s+1) - 1 by omega] at heqd
    subst d
    rcases he with h | ⟨h, h'⟩
    · have heq : k = 2 := Subtype.ext h
      subst k
      exact grassmannOrientationClass_two_pow_pred_zero hhi
    · have heq : k = 3 := Subtype.ext h
      have hn : n = 2^s := Nat.succ.inj h'
      have hs : 2 ≤ s := by
        by_contra! hlt
        interval_cases s <;> norm_num at hhi <;> omega
      subst k n
      exact grassmannOrientationClass_three_pow_pred_zero hs
  next =>
    rw [Nat.sub_add_cancel (show 1 ≤ 2^(s+1) by omega)] at heqd
    subst d
    exact grassmannOrientationClass_pow_two_zero k hhi

/-- **Stong's height formula** for the orientation double cover of `Grₖ(ℝᴺ)`.
At ranks `2 ≤ k ≤ N-k`, the height is one below the least power of two ≥ N,
except at rank two and at rank three with `N = 2^s + 1`, where it is two below. -/
theorem grassmann_orientation_ht_interior {k : ℕ+} {N s : ℕ} (hk : 2 ≤ k.val)
    (hd : k.val + k.val ≤ N) (hlo : 2^s < N) (hhi : N ≤ 2^(s+1)) :
    grassmannOrientationHeight k N = (interiorHeight k.val N s : WithBot ℕ∞) := by
  refine le_antisymm ?_ (grassmann_orientation_ht_interior_lower hk hd hlo hhi)
  let := grassmannOrientationSigns k N
  have hp := grassmann_orientation_principal k N
  let _ : ContinuousConstSMul ℤˣ (finiteOrientedGrassmannian k N) := ⟨hp.continuous_const_smul⟩
  let := hp.isCancelSMul
  exact Z2.ht_le_iff.mpr ((Z2.heightLE_iff_of_cover hp).mpr
    (grassmann_orientation_interior_vanish hk hd hhi))

/-- Symmetric form of Stong's formula, using the smaller of rank and corank. -/
theorem grassmann_orientation_ht_min {k : ℕ+} {N s : ℕ} (hk : 2 ≤ k.val)
    (hc : 2 ≤ N - k.val) (hlo : 2^s < N) (hhi : N ≤ 2^(s+1)) :
    grassmannOrientationHeight k N =
      (interiorHeight (min k.val (N-k.val)) N s : WithBot ℕ∞) := by
  rcases le_total k.val (N-k.val) with h | h
  · rw [min_eq_left h]
    exact grassmann_orientation_ht_interior hk (by omega) hlo hhi
  · rw [min_eq_right h]
    let r : ℕ+ := ⟨N-k.val, by omega⟩
    have he : k.val + r.val = N := Nat.add_sub_of_le (by omega)
    exact (grassmann_orientation_ht_dual he).trans
      (grassmann_orientation_ht_interior (k := r) hc (by dsimp [r]; omega) hlo hhi)

/-- Numerical height for `1 ≤ k ≤ N`, with the dyadic interval chosen by integer logarithm. -/
@[expose] def stongHeight (k N : ℕ) : ℕ :=
  if k = N then 0
  else if k = 1 ∨ N = k + 1 then N - 1
  else interiorHeight (min k (N-k)) N (Nat.log 2 (N-1))

/-- The exact height of the orientation cover in every positive rank. -/
theorem grassmann_orientation_ht_eq {k : ℕ+} {N : ℕ} (hk : k.val ≤ N) :
    grassmannOrientationHeight k N = (stongHeight k.val N : WithBot ℕ∞) := by
  unfold stongHeight
  split
  next h =>
    subst N
    simpa only [Nat.cast_zero] using grassmann_orientation_ht_fullRank k
  next h =>
    split
    next h' =>
      rcases h' with he | he
      · have he' : k = 1 := Subtype.ext he
        subst k
        obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
        exact grassmann_orientation_ht_lines d
      · subst N
        exact grassmann_orientation_ht_hyperplanes k
    next h' =>
      have hl := Nat.pow_log_le_self 2 (show N-1 ≠ 0 by omega)
      have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N-1)
      have h1 : k.val ≠ 1 := fun e => h' (Or.inl e)
      have h2 : N ≠ k.val + 1 := fun e => h' (Or.inr e)
      exact grassmann_orientation_ht_min (k := k) (N := N) (s := Nat.log 2 (N-1))
        (Nat.lt_of_le_of_ne k.property h1.symm)
        (Nat.le_sub_of_add_le' (Nat.lt_of_le_of_ne (Nat.lt_of_le_of_ne hk h) h2.symm))
        (Nat.lt_of_le_pred (by omega) hl) (by omega)

/-- A single criterion for every ordinary power, including the zeroth power. -/
theorem grassmann_orientation_mono_ne_zero_iff {k : ℕ+} {N : ℕ} (hk : k.val ≤ N) (m : ℕ) :
    Height.mono (grassmannOrientationClass k N) m ≠ 0 ↔ m ≤ stongHeight k.val N := by
  rw [← le_grassmannOrientationHeight_iff hk, grassmann_orientation_ht_eq hk]
  exact_mod_cast Iff.rfl

end TopComb.Geometry
