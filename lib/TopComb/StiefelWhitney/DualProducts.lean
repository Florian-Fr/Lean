module

public import TopComb.StiefelWhitney.Dual
public import TopComb.StiefelWhitney.Multiples
public import TopComb.WreathSquare.Bundle

/-!
# Dual Stiefel–Whitney classes of external direct sums

Let `E` be a bundle over `X` and `E'` a bundle over `Y`. The external sum `E ⊞ E'` over `X × Y`
(`ProjectionBundle.prodSum`) has the fibre `E_x ⊕ E'_y` over `(x, y)`, and its dual classes are
`w̄_n(E ⊞ E') = ∑_{i + j = n} w̄_i(E) × w̄_j(E')`.

* `ProjectionBundle.HasRank.dualSeries_pullback`, `ProjectionBundle.HasRank.dualSeries_copies`,
  `ProjectionBundle.HasRank.dualSeries_prodSum`: the series of dual classes of pullbacks, multiples
  and external sums;
* `ProjectionBundle.HasRank.HasDualClassFrom`: a dual class of `E` in some degree `≥ b` is not
  zero;
* `ProjectionBundle.HasRank.HasDualClassFrom.prodSum` and
  `ProjectionBundle.HasRank.HasDualClassFrom.copies_prodSum`: if `E` has a nonzero dual class in a
  degree `≥ b` and `E'` in a degree `≥ b'`, then `E ⊞ E'` has one in a degree `≥ b + b'`, and the
  same holds for the multiples `n E`, `n E'` and `n (E ⊞ E')`.

For the last two statements take the largest degrees `i` and `j` with `w̄_i(E) ≠ 0` and
`w̄_j(E') ≠ 0`. Then `w̄_{i+j}(E ⊞ E') = w̄_i(E) × w̄_j(E')`, which is not zero by the Künneth
theorem.
-/

@[expose] public section

noncomputable section

open Module
open TopComb.Height
open TopComb.Postnikov (pull)

namespace TopComb.ProjectionBundle

variable {X Y V W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {E : ProjectionBundle X V} {E' : ProjectionBundle Y W} {r s : ℕ}

/-! ### The series of dual classes -/

/-- The dual classes of a pullback are the pullbacks of the dual classes. -/
theorem HasRank.dualSeries_pullback (hr : E.HasRank r) (g : C(Y, X)) :
    (hr.pullback g).dualSeries = hr.dualSeries.map (pullRing g) := by
  refine ((hr.pullback g).eq_dualSeries ?_).symm
  have h : (hr.pullback g).swSeries = hr.swSeries.map (pullRing g) := by
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_map, coeff_swSeries, coeff_swSeries, pullRing_cls, ← totalSW_apply,
      ← totalSW_apply, ← pullRing_apply, (hr.pullback g).pullRing_totalSW hr (.ofPullback E g)]
  rw [h, ← map_mul, swSeries_mul_dualSeries, map_one]

/-- The series of dual classes of `n E` is the `n`-th power of the series of `E`. -/
theorem HasRank.dualSeries_copies (hr : E.HasRank r) (n : ℕ) :
    (hr.copies n).dualSeries = hr.dualSeries ^ n := by
  refine ((hr.copies n).eq_dualSeries ?_).symm
  rw [swSeries, totalSW_copies, map_pow, ← mul_pow]
  exact (congrArg (· ^ n) hr.swSeries_mul_dualSeries).trans (one_pow n)

/-- The dual classes of one copy of `E` are those of `E`. -/
theorem HasRank.dualSW_copies_one (hr : E.HasRank r) (i : ℕ) :
    (hr.copies 1).dualSW i = hr.dualSW i :=
  cls_injective i (by rw [← coeff_dualSeries, ← coeff_dualSeries, dualSeries_copies, pow_one])

/-- The dual series of an external direct sum is the external product of the dual series. -/
theorem HasRank.dualSeries_prodSum (hr : E.HasRank r) (hs : E'.HasRank s) :
    (hr.prodSum hs).dualSeries = hr.dualSeries.map (pullRing (.fst : C(X × Y, X))) *
      hs.dualSeries.map (pullRing (.snd : C(X × Y, Y))) := by
  rw [← dualSeries_pullback, ← dualSeries_pullback]
  exact (hr.pullback .fst).dualSeries_sum (hs.pullback .snd)

/-! ### Nonzero dual classes -/

/-- Some dual class of `E` in a degree `≥ b` is not zero. -/
def HasRank.HasDualClassFrom (hr : E.HasRank r) (b : ℕ) : Prop := ∃ i, b ≤ i ∧ hr.dualSW i ≠ 0

theorem HasRank.HasDualClassFrom.mono {hr : E.HasRank r} {b c : ℕ} (h : hr.HasDualClassFrom b)
    (hc : c ≤ b) : hr.HasDualClassFrom c :=
  let ⟨i, hi, h0⟩ := h
  ⟨i, hc.trans hi, h0⟩

/-- The class of degree zero is not zero. -/
theorem HasRank.hasDualClassFrom_zero [Nonempty X] (hr : E.HasRank r) : hr.HasDualClassFrom 0 :=
  ⟨0, le_rfl, by rw [dualSW_zero]; exact one_ne_zero⟩

theorem HasRank.hasDualClassFrom_copies_one {hr : E.HasRank r} {b : ℕ} :
    (hr.copies 1).HasDualClassFrom b ↔ hr.HasDualClassFrom b :=
  exists_congr fun i => by rw [dualSW_copies_one]

/-- There is a largest degree with a nonzero dual class. -/
theorem HasRank.HasDualClassFrom.exists_max {hr : E.HasRank r} {b : ℕ}
    (h : hr.HasDualClassFrom b) :
    ∃ i, b ≤ i ∧ hr.dualSW i ≠ 0 ∧ ∀ j, i < j → hr.dualSW j = 0 := by
  classical
  obtain ⟨i, hi, h0⟩ := h
  have hb : ∀ j, hr.dualSW j ≠ 0 → j ≤ finrank ℝ V := fun j hj => by
    by_contra! hlt
    exact hj (hr.dualSW_eq_zero (.toTrivial E (.const X (.id ℝ V)) fun _ _ _ h => h) (by omega))
  refine ⟨Nat.findGreatest (fun j => hr.dualSW j ≠ 0) (finrank ℝ V),
    hi.trans (Nat.le_findGreatest (hb i h0) h0),
    Nat.findGreatest_spec (P := fun j => hr.dualSW j ≠ 0) (hb i h0) h0, fun j hj => ?_⟩
  by_contra hne
  exact absurd (Nat.le_findGreatest (hb j hne) hne) (not_le.2 hj)

/-- If the dual series of a bundle `F` over `X × Y` is the external product of the dual series of
`E` and `E'`, and these have nonzero dual classes in degrees `≥ b` and `≥ c`, then `F` has a nonzero
dual class in a degree `≥ b + c`. -/
theorem HasRank.hasDualClassFrom_of_dualSeries_eq {U : Type} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] {F : ProjectionBundle (X × Y) U} {t b c : ℕ}
    (hr : E.HasRank r) (hs : E'.HasRank s) (ht : F.HasRank t)
    (h : ht.dualSeries = hr.dualSeries.map (pullRing (.fst : C(X × Y, X))) *
      hs.dualSeries.map (pullRing (.snd : C(X × Y, Y))))
    (hb : hr.HasDualClassFrom b) (hc : hs.HasDualClassFrom c) : ht.HasDualClassFrom (b + c) := by
  obtain ⟨i, hi, hi0, hi1⟩ := hb.exists_max
  obtain ⟨j, hj, hj0, hj1⟩ := hc.exists_max
  refine ⟨i + j, add_le_add hi hj, fun h0 => cross_ne_zero rfl hi0 hj0 (cls_injective _ ?_)⟩
  have h1 := congrArg (PowerSeries.coeff (i + j)) h
  rw [coeff_dualSeries, h0, map_zero, PowerSeries.coeff_mul,
    Finset.sum_eq_single_of_mem (i, j) (Finset.mem_antidiagonal.2 rfl)] at h1
  · rw [map_zero, h1, PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_dualSeries,
      coeff_dualSeries, pullRing_cls, pullRing_cls, cls_mul rfl]
    rfl
  · rintro ⟨p, q⟩ hpq hne
    have hpq' : p + q = i + j := Finset.mem_antidiagonal.1 hpq
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_dualSeries, coeff_dualSeries]
    rcases lt_trichotomy p i with hp | rfl | hp
    · rw [hj1 q (by omega), map_zero, map_zero, mul_zero]
    · exact absurd (congrArg (Prod.mk p) (Nat.add_left_cancel hpq')) hne
    · rw [hi1 p hp, map_zero, map_zero, zero_mul]

/-- **External sums.** Nonzero dual classes of `E` and `E'` in degrees `≥ b` and `≥ c` give a
nonzero dual class of `E ⊞ E'` in a degree `≥ b + c`. -/
theorem HasRank.HasDualClassFrom.prodSum {hr : E.HasRank r} {hs : E'.HasRank s} {b c : ℕ}
    (hb : hr.HasDualClassFrom b) (hc : hs.HasDualClassFrom c) :
    (hr.prodSum hs).HasDualClassFrom (b + c) :=
  hr.hasDualClassFrom_of_dualSeries_eq hs (hr.prodSum hs) (hr.dualSeries_prodSum hs) hb hc

/-- **Multiples of external sums.** Nonzero dual classes of `n E` and `n E'` in degrees `≥ b` and
`≥ c` give a nonzero dual class of `n (E ⊞ E')` in a degree `≥ b + c`. -/
theorem HasRank.HasDualClassFrom.copies_prodSum {hr : E.HasRank r} {hs : E'.HasRank s} {n b c : ℕ}
    (hb : (hr.copies n).HasDualClassFrom b) (hc : (hs.copies n).HasDualClassFrom c) :
    ((hr.prodSum hs).copies n).HasDualClassFrom (b + c) := by
  refine (hr.copies n).hasDualClassFrom_of_dualSeries_eq (hs.copies n)
    ((hr.prodSum hs).copies n) ?_ hb hc
  rw [hr.dualSeries_copies, hs.dualSeries_copies, (hr.prodSum hs).dualSeries_copies,
    hr.dualSeries_prodSum hs, mul_pow, map_pow, map_pow]

end TopComb.ProjectionBundle
