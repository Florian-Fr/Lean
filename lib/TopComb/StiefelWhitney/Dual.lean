module

public import TopComb.StiefelWhitney.Whitney
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Dual Stiefel–Whitney classes

The dual classes `w̄_i(E) ∈ Hⁱ(X; 𝔽₂)` of a vector bundle `E` of rank `r` over `X` are the
coefficients of the inverse of the power series `∑ w_i(E) Tⁱ`, so that `∑_{i + j = n} w_i w̄_j` is
zero for `n ≥ 1` (`ProjectionBundle.HasRank.sum_sw_dualSW`).

* `ProjectionBundle.HasRank.dualSW_eq_zero`: if there is a continuous family of linear maps,
  injective on the fibres, from `E` to a vector space of dimension `M` (or to a bundle in a space of
  dimension `M`), then `w̄_i(E) = 0` for `i > M - r`;
* `ProjectionBundle.HasRank.totalSW_mul_dual`: in this case `w(E) · ∑_{i ≤ M - r} w̄_i(E) = 1`;
* `ProjectionBundle.HasRank.dualSW_eq_of_mul_eq_one`: if `w(E) u = 1` in the cohomology ring, then
  the components of `u` are the dual classes;
* `ProjectionBundle.HasRank.dualSW_eq_sw_compl`: the dual classes of a bundle in a trivial bundle
  are the classes of its orthogonal complement.

The vanishing is proved without a complement: a fibrewise injective map gives `x^M = 0` in the
cohomology of `P(E)`, so `T^M` is a multiple of the polynomial `∑ w_i T^{r-i}`. See J. W. Milnor and
J. D. Stasheff, *Characteristic Classes*, Section 4, for the dual classes.
-/

@[expose] public section

noncomputable section

open Module
open TopComb.Height
open TopComb.Postnikov (pull pull_id)

namespace TopComb

/-! ### The power series of the components -/

namespace Height

variable {X : Type} [TopologicalSpace X]

/-- The ring homomorphism `z ↦ ∑ zₙ Tⁿ` from the cohomology ring to its power series ring, where
`zₙ` is the component of degree `n`. -/
def gradeSeries (X : Type) [TopologicalSpace X] : HRing X →+* PowerSeries (HRing X) where
  toFun z := PowerSeries.mk fun n => cls n (z n)
  map_zero' := PowerSeries.ext fun n => by
    rw [PowerSeries.coeff_mk, map_zero]
    exact map_zero (cls n)
  map_add' z z' := PowerSeries.ext fun n => by
    rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      DirectSum.add_apply, map_add]
  map_one' := PowerSeries.ext fun n => by
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one, ← cls_one]
    split_ifs with h
    · subst h
      rw [cls_apply_same]
    · rw [cls_apply_ne h, map_zero]
  map_mul' z z' := PowerSeries.ext fun n => by
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, mul_apply_antidiagonal, map_sum,
      ← Finset.sum_coe_sort (Finset.antidiagonal n)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, cls_mul]

@[simp] theorem coeff_gradeSeries (z : HRing X) (n : ℕ) :
    PowerSeries.coeff n (gradeSeries X z) = cls n (z n) := by
  change PowerSeries.coeff n (PowerSeries.mk fun n => cls n (z n)) = _
  rw [PowerSeries.coeff_mk]

/-- The cohomology ring of a nonempty space is not zero. -/
theorem nontrivial_hRing [Nonempty X] : Nontrivial (HRing X) :=
  ⟨1, 0, fun h =>
    one_ne_zero (X := X) (cls_injective 0 (cls_one.trans (h.trans (map_zero _).symm)))⟩

end Height

namespace ProjectionBundle

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {E : ProjectionBundle X V} {r : ℕ}

/-! ### Definition -/

/-- The power series `∑ w_i(E) Tⁱ`. -/
def HasRank.swSeries (hr : E.HasRank r) : PowerSeries (HRing X) := gradeSeries X hr.totalSW

@[simp] theorem HasRank.coeff_swSeries (hr : E.HasRank r) (n : ℕ) :
    PowerSeries.coeff n hr.swSeries = cls n (hr.sw n) := by
  rw [swSeries, coeff_gradeSeries, totalSW_apply]

theorem HasRank.constantCoeff_swSeries (hr : E.HasRank r) :
    PowerSeries.constantCoeff hr.swSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_swSeries, sw_zero, cls_one]

/-- The inverse of the power series `∑ w_i(E) Tⁱ`. -/
def HasRank.dualSeries (hr : E.HasRank r) : PowerSeries (HRing X) :=
  PowerSeries.invOfUnit hr.swSeries 1

theorem HasRank.swSeries_mul_dualSeries (hr : E.HasRank r) : hr.swSeries * hr.dualSeries = 1 :=
  PowerSeries.mul_invOfUnit _ _ hr.constantCoeff_swSeries

/-- A power series with `(∑ w_i(E) Tⁱ) f = 1` is the series of the dual classes. -/
theorem HasRank.eq_dualSeries (hr : E.HasRank r) {f : PowerSeries (HRing X)}
    (h : hr.swSeries * f = 1) : f = hr.dualSeries := by
  rw [← one_mul f, ← hr.swSeries_mul_dualSeries, mul_right_comm, h, one_mul]

/-- **The dual Stiefel–Whitney classes** `w̄_i(E) ∈ Hⁱ(X; 𝔽₂)`. -/
def HasRank.dualSW (hr : E.HasRank r) (i : ℕ) : H X i := (PowerSeries.coeff i hr.dualSeries) i

/-- The coefficients of the inverse series are homogeneous. -/
@[simp] theorem HasRank.coeff_dualSeries (hr : E.HasRank r) (n : ℕ) :
    PowerSeries.coeff n hr.dualSeries = cls n (hr.dualSW n) := by
  have key : PowerSeries.coeff n hr.dualSeries ∈ LinearMap.range (cls (X := X) n) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rw [dualSeries, PowerSeries.coeff_invOfUnit, inv_one, Units.val_one]
      split_ifs with h0
      · subst h0
        exact ⟨one X, cls_one⟩
      · rw [neg_one_mul, hRing_neg]
        refine Submodule.sum_mem _ fun p hp => ?_
        split_ifs with hlt
        · obtain ⟨b, hb⟩ := ih p.2 hlt
          refine ⟨cup (Finset.mem_antidiagonal.1 hp) (hr.sw p.1) b, ?_⟩
          rw [← cls_mul, hb, coeff_swSeries]
          rfl
        · exact zero_mem _
  obtain ⟨a, ha⟩ := key
  rw [dualSW, ← ha, cls_apply_same]

@[simp] theorem HasRank.dualSW_zero (hr : E.HasRank r) : hr.dualSW 0 = one X := by
  have h := hr.coeff_dualSeries 0
  rw [dualSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one, ← cls_one] at h
  exact (cls_injective 0 h).symm

/-- The relation `∑_{i + j = n} w_i(E) ⌣ w̄_j(E) = 0` for `n ≥ 1`. -/
theorem HasRank.sum_sw_dualSW (hr : E.HasRank r) {n : ℕ} (hn : 0 < n) :
    ∑ p : {p : ℕ × ℕ // p ∈ Finset.antidiagonal n},
      cup (Finset.mem_antidiagonal.1 p.2) (hr.sw p.1.1) (hr.dualSW p.1.2) = 0 := by
  have h := congrArg (PowerSeries.coeff n) hr.swSeries_mul_dualSeries
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, ite_eq_right hn.ne',
    ← Finset.sum_coe_sort (Finset.antidiagonal n)] at h
  refine cls_injective n ?_
  rw [map_sum, map_zero, ← h]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_swSeries, coeff_dualSeries, cls_mul]

/-- If `w(E) u = 1` in the cohomology ring, then the components of `u` are the dual classes. -/
theorem HasRank.dualSW_eq_of_mul_eq_one (hr : E.HasRank r) {u : HRing X} (h : hr.totalSW * u = 1)
    (n : ℕ) : hr.dualSW n = u n := by
  have h1 : hr.swSeries * gradeSeries X u = 1 := by rw [swSeries, ← map_mul, h, map_one]
  have h2 := congrArg (PowerSeries.coeff n) (hr.eq_dualSeries h1)
  rw [coeff_gradeSeries, coeff_dualSeries] at h2
  exact (cls_injective n h2).symm

/-- The series of a direct sum is the product of the series. -/
theorem HasRank.swSeries_sum {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {E' : ProjectionBundle X W} {s : ℕ} (hr : E.HasRank r)
    (hs : E'.HasRank s) : (hr.sum hs).swSeries = hr.swSeries * hs.swSeries := by
  rw [swSeries, totalSW_sum hr hs, map_mul]
  rfl

/-- The dual series of a direct sum is the product of the dual series. -/
theorem HasRank.dualSeries_sum {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {E' : ProjectionBundle X W} {s : ℕ} (hr : E.HasRank r)
    (hs : E'.HasRank s) : (hr.sum hs).dualSeries = hr.dualSeries * hs.dualSeries :=
  ((hr.sum hs).eq_dualSeries (by
    rw [swSeries_sum hr hs, mul_mul_mul_comm, swSeries_mul_dualSeries, swSeries_mul_dualSeries,
      one_mul])).symm

/-! ### Vanishing -/

section Vanishing

variable {Y W : Type} [TopologicalSpace Y] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {E' : ProjectionBundle Y W} {g : C(X, Y)}

omit [FiniteDimensional ℝ V] in
/-- The rank of a bundle with a fibrewise injective map to a bundle in a space of dimension `M` is
at most `M`. -/
theorem FiberMap.le_finrank [Nonempty X] (φ : FiberMap g E E') (hr : E.HasRank r) :
    r ≤ finrank ℝ W := by
  obtain ⟨x⟩ := ‹Nonempty X›
  rw [← hr x]
  exact (LinearMap.finrank_le_finrank_of_injective (φ.fiberMap_injective x)).trans
    (Submodule.finrank_le _)

/-- A fibrewise injective map to a bundle in a space of dimension `M` makes `T^M` a multiple of the
polynomial `∑ w_i T^{r-i}`. -/
theorem HasRank.exists_swPoly_mul_eq (hr : E.HasRank r) (φ : FiberMap g E E') :
    ∃ s : Polynomial (HRing X), s.natDegree ≤ finrank ℝ W - r ∧
      hr.swPoly * s = Polynomial.X ^ finrank ℝ W := by
  rcases isEmpty_or_nonempty X with h | h
  · have := subsingleton_hRing (X := X)
    exact ⟨0, by simp, Subsingleton.elim _ _⟩
  have := nontrivial_hRing (X := X)
  set M := finrank ℝ W
  have hq := hr.monic_swPoly
  have hd : hr.swPoly.natDegree = r := le_antisymm hr.natDegree_swPoly_le
    (Polynomial.le_natDegree_of_ne_zero (by rw [hr.coeff_swPoly_rank]; exact one_ne_zero))
  have h1 := Polynomial.modByMonic_add_div (Polynomial.X ^ M) hr.swPoly
  have h2 : (Polynomial.X ^ M %ₘ hr.swPoly) = 0 := by
    refine hr.eq_zero_of_eval₂ (fun i hi => ?_) ?_
    · refine Polynomial.coeff_eq_zero_of_degree_lt
        ((Polynomial.degree_modByMonic_lt _ hq).trans_le ?_)
      rw [Polynomial.degree_eq_natDegree hq.ne_zero, hd]
      exact_mod_cast hi
    · have h3 := congrArg (Polynomial.eval₂ (pullRing E.toBase) E.tautRing) h1
      rwa [Polynomial.eval₂_add, Polynomial.eval₂_mul, hr.eval₂_swPoly, zero_mul, add_zero,
        Polynomial.eval₂_X_pow, tautRing, ← cls_mono, φ.mono_taut_eq_zero, map_zero] at h3
  refine ⟨Polynomial.X ^ M /ₘ hr.swPoly, ?_, by rwa [h2, zero_add] at h1⟩
  rw [Polynomial.natDegree_divByMonic _ hq, Polynomial.natDegree_X_pow, hd]

/-- The reflected polynomial `∑ w_i Tⁱ`, as a power series. -/
theorem HasRank.reflect_swPoly (hr : E.HasRank r) :
    (hr.swPoly.reflect r : PowerSeries (HRing X)) = hr.swSeries := by
  refine PowerSeries.ext fun i => ?_
  rw [Polynomial.coeff_coe, Polynomial.coeff_reflect, coeff_swSeries]
  by_cases hi : i ≤ r
  · rw [Polynomial.revAt_le hi, hr.coeff_swPoly (Nat.sub_le r i), Nat.sub_sub_self hi]
  · have hi' := not_le.1 hi
    rw [Polynomial.revAt_eq_self_of_lt hi', hr.sw_eq_zero hi', map_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt (hr.natDegree_swPoly_le.trans_lt hi')]

/-- **Vanishing of dual classes.** Let `E` be a bundle of rank `r` over `X` with a continuous family
of linear maps, injective on the fibres, to a vector space of dimension `M`, or more generally to a
bundle in a space of dimension `M`. Then `w̄_i(E) = 0` for `i > M - r`. -/
theorem HasRank.dualSW_eq_zero (hr : E.HasRank r) (φ : FiberMap g E E') {i : ℕ}
    (hi : finrank ℝ W < i + r) : hr.dualSW i = 0 := by
  rcases isEmpty_or_nonempty X with h | h
  · have := subsingleton_hRing (X := X)
    exact cls_injective i (Subsingleton.elim _ _)
  have hle := φ.le_finrank hr
  obtain ⟨s, hs, h⟩ := hr.exists_swPoly_mul_eq φ
  have h1 := Polynomial.reflect_mul hr.swPoly s hr.natDegree_swPoly_le hs
  rw [h, Nat.add_sub_cancel' hle, Polynomial.reflect_monomial, Polynomial.revAt_le le_rfl,
    Nat.sub_self, pow_zero] at h1
  have h2 : hr.swSeries * (s.reflect (finrank ℝ W - r) : PowerSeries (HRing X)) = 1 := by
    rw [← hr.reflect_swPoly, ← Polynomial.coe_mul, ← h1, Polynomial.coe_one]
  refine cls_injective i ?_
  rw [← coeff_dualSeries, ← hr.eq_dualSeries h2, Polynomial.coeff_coe, Polynomial.coeff_reflect,
    Polynomial.revAt_eq_self_of_lt (by omega), map_zero]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- The vanishing of dual classes for a continuous family of linear maps `V → W` that are injective
on the fibres. -/
theorem HasRank.dualSW_eq_zero_of_injective (hr : E.HasRank r) (op : C(X, V →L[ℝ] W))
    (inj : ∀ x, ∀ v ∈ E.fiber x, op x v = 0 → v = 0) {i : ℕ} (hi : finrank ℝ W < i + r) :
    hr.dualSW i = 0 :=
  hr.dualSW_eq_zero (.toTrivial E op inj) hi

/-- If the dual classes of degree greater than `m` vanish, then `w(E) · ∑_{i ≤ m} w̄_i(E) = 1`. -/
theorem HasRank.totalSW_mul_dual (hr : E.HasRank r) {m : ℕ} (h : ∀ i, m < i → hr.dualSW i = 0) :
    hr.totalSW * ∑ i ∈ Finset.range (m + 1), cls i (hr.dualSW i) = 1 := by
  have h1 : gradeSeries X (∑ i ∈ Finset.range (m + 1), cls i (hr.dualSW i)) = hr.dualSeries := by
    refine PowerSeries.ext fun n => ?_
    rw [coeff_gradeSeries, coeff_dualSeries, DFinsupp.finsetSum_apply]
    congr 1
    by_cases hn : n ≤ m
    · rw [Finset.sum_eq_single n fun j _ hj => cls_apply_ne hj.symm _, cls_apply_same]
      exact fun h => absurd (Finset.mem_range.2 (by omega)) h
    · rw [h n (not_le.1 hn)]
      exact Finset.sum_eq_zero fun j hj =>
        cls_apply_ne (by have := Finset.mem_range.1 hj; omega) _
  have h2 : gradeSeries X (hr.totalSW * ∑ i ∈ Finset.range (m + 1), cls i (hr.dualSW i)) =
      gradeSeries X 1 := by
    rw [map_mul, h1, map_one]
    exact hr.swSeries_mul_dualSeries
  refine DFinsupp.ext fun n => cls_injective n ?_
  have h3 := congrArg (PowerSeries.coeff n) h2
  rwa [coeff_gradeSeries, coeff_gradeSeries] at h3

end Vanishing

/-! ### Complements -/

/-- The isomorphism of the direct sum of a bundle and its orthogonal complement with the trivial
bundle, `(v, w) ↦ v + w`. -/
def FiberMap.sumCompl (E : ProjectionBundle X V) :
    FiberMap (.id X) (E.sum E.compl) (trivial X V) :=
  .toTrivial _ (.const X (WithLp.fstL 2 ℝ V V + WithLp.sndL 2 ℝ V V)) fun x v hv h => by
    obtain ⟨h1, h2⟩ := E.mem_fiber_sum.1 hv
    have h3 : v.fst + v.snd = 0 := h
    have h4 := congrArg (E.pr x) h3
    rw [map_add, map_zero, E.mem_fiber.1 h1, E.mem_fiber_compl.1 h2, add_zero] at h4
    rw [h4, zero_add] at h3
    exact WithLp.ofLp_injective 2 (Prod.ext h4 h3)

/-- The rank of the orthogonal complement. -/
theorem HasRank.compl (hr : E.HasRank r) : E.compl.HasRank (finrank ℝ V - r) := fun x => by
  have h : E.compl.fiber x = (E.pr x : V →ₗ[ℝ] V).ker := by
    ext v
    exact E.mem_fiber_compl
  have h1 := LinearMap.finrank_range_add_finrank_ker (E.pr x : V →ₗ[ℝ] V)
  have h2 : finrank ℝ (E.pr x : V →ₗ[ℝ] V).range = r := hr x
  rw [h]
  omega

/-- The dual classes of a bundle in a trivial bundle are the Stiefel–Whitney classes of its
orthogonal complement. -/
theorem HasRank.dualSW_eq_sw_compl (hr : E.HasRank r) (n : ℕ) :
    hr.dualSW n = hr.compl.sw n := by
  rcases isEmpty_or_nonempty X with h | ⟨⟨x⟩⟩
  · have := subsingleton_hRing (X := X)
    exact cls_injective n (Subsingleton.elim _ _)
  have hle : r ≤ finrank ℝ V := hr x ▸ Submodule.finrank_le _
  have ht : (trivial X V).HasRank (r + (finrank ℝ V - r)) := by
    rw [Nat.add_sub_cancel' hle]
    exact hasRank_trivial
  rw [← totalSW_apply]
  refine hr.dualSW_eq_of_mul_eq_one ?_ n
  rw [← totalSW_sum hr hr.compl, ← ht.totalSW_trivial]
  refine DFinsupp.ext fun i => ?_
  rw [totalSW_apply, totalSW_apply]
  exact (hr.sum hr.compl).sw_eq_of_fiberMap ht (.sumCompl E) i

end ProjectionBundle

end TopComb
