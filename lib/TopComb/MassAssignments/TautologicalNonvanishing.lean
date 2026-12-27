module

public import TopComb.StiefelWhitney.UniversalBundle

/-!
# A nonzero power of the top dual class of the tautological bundle

Let `E` be the tautological bundle over the Grassmannian of the `r`-dimensional subspaces of a real
inner product space `V` of dimension `n`. The power `w̄_{n-r}(E)^r` of the top dual
Stiefel–Whitney class, a class in the top degree `r (n - r)`, is not zero
(`Grassmannian.cls_dualSW_pow_ne_zero`).

* `HasRank.cls_sw_tautCompl`: for a bundle `Q` of rank `m + 1` over `X` with complement `Q'` of the
  tautological line bundle over `π : P(Q) → X`, the class `w_m(Q')` is
  `∑_{i ≤ m} π*(w_{m-i}(Q)) xⁱ`, in the form of the value at `x` of the polynomial of the
  classes of `Q` divided by the variable;
* `HasRank.pullRing_sw_eq_mul_taut`: `π*(w_{m+1}(Q)) = w_m(Q') x`;
* `HasRank.sw_tautCompl_pow_ne_zero`: if `a · w_{m+1}(Q)^j ≠ 0` then `π*(a) · w_m(Q')^{j+1} ≠ 0`.

The last statement follows by multiplication with `x^j`: the result is `π*(a w_{m+1}(Q)^j) w_m(Q')`,
in which `x^m` has the coefficient `a w_{m+1}(Q)^j`, and `1, x, …, x^m` are independent over the
cohomology ring of `X` by the Leray–Hirsch theorem. Over the projective bundle of the complement of
the tautological bundle for `r` the complement `Q'` is the pullback of the one for `r + 1`, so the
theorem follows by induction on `r`.

The class is the Schubert class of a point, and in the literature the nonvanishing is a case of
Giambelli's formula. It is used in P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass
assignments*, Doc. Math. 30 (2025), for the proof of their Corollary 2.8.
-/

@[expose] public section

noncomputable section

open Module
open TopComb.Height
open TopComb.Postnikov (pull)

namespace TopComb.ProjectionBundle

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {Q : ProjectionBundle X V} {m : ℕ}

/-- The polynomial of the tautological line bundle is `T + x`. -/
theorem swPoly_tautLine (Q : ProjectionBundle X V) :
    Q.hasRank_tautLine.swPoly = Polynomial.X + Polynomial.C Q.tautRing := by
  have h : Q.hasRank_tautLine.sw 1 = Q.taut := sw_lineBundle _ _ _ _
  rw [HasRank.swPoly, Finset.sum_range_succ, Finset.sum_range_one, HasRank.sw_zero, h, cls_one,
    map_one, one_mul, Nat.sub_zero, pow_one, Nat.sub_self, pow_zero, mul_one]
  rfl

/-- The polynomial of the classes of a bundle over its projective bundle. -/
theorem HasRank.map_swPoly_toBase (hr : Q.HasRank (m + 1)) :
    hr.swPoly.map (pullRing Q.toBase) =
      hr.tautCompl.swPoly * (Polynomial.X + Polynomial.C Q.tautRing) := by
  rw [(hr.tautCompl.sum Q.hasRank_tautLine).map_swPoly hr Q.tautSplitMap,
    HasRank.swPoly_sum hr.tautCompl Q.hasRank_tautLine, swPoly_tautLine]

/-- **The top class of the complement of the tautological line bundle**:
`w_m(Q') = ∑_{i ≤ m} π*(w_{m-i}(Q)) xⁱ`. The right side is the value at `x` of the polynomial
`(p - p(0)) / T` for the polynomial `p` of the classes of `Q`. -/
theorem HasRank.cls_sw_tautCompl (hr : Q.HasRank (m + 1)) :
    cls m (hr.tautCompl.sw m) =
      hr.swPoly.divX.eval₂ (pullRing Q.toBase) Q.tautRing := by
  set S := hr.tautCompl.swPoly with hS
  set x := Q.tautRing
  have h0 : S.coeff 0 = cls m (hr.tautCompl.sw m) := hr.tautCompl.coeff_swPoly (Nat.zero_le _)
  have h1 : hr.swPoly.divX.map (pullRing Q.toBase) = S + Polynomial.C x * S.divX := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
    rw [Polynomial.coeff_map, Polynomial.coeff_divX, ← Polynomial.coeff_map, hr.map_swPoly_toBase,
      mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_divX, mul_comm x]
  have h2 : S.eval x = S.divX.eval x * x + S.coeff 0 := by
    conv_lhs => rw [← Polynomial.divX_mul_X_add S]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  rw [Polynomial.eval₂_eq_eval_map, h1, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, h2, mul_comm x, add_right_comm, hRing_add_self, zero_add, h0]

/-- The top class of `Q` is the product of the top class of `Q'` with the class `x`. -/
theorem HasRank.pullRing_sw_eq_mul_taut (hr : Q.HasRank (m + 1)) :
    pullRing Q.toBase (cls (m + 1) (hr.sw (m + 1))) =
      cls m (hr.tautCompl.sw m) * Q.tautRing := by
  have h := congrArg (fun p => p.coeff 0) hr.map_swPoly_toBase
  simp only [Polynomial.coeff_map, Polynomial.mul_coeff_zero, Polynomial.coeff_add,
    Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add] at h
  rwa [hr.coeff_swPoly (Nat.zero_le _), hr.tautCompl.coeff_swPoly (Nat.zero_le _), Nat.sub_zero,
    Nat.sub_zero] at h

/-- The product of the top class of `Q'` with a nonzero class of the base is not zero. -/
theorem HasRank.pullRing_mul_sw_tautCompl_ne_zero (hr : Q.HasRank (m + 1)) {a : HRing X}
    (ha : a ≠ 0) : pullRing Q.toBase a * cls m (hr.tautCompl.sw m) ≠ 0 := fun h => by
  rw [hr.cls_sw_tautCompl, ← Polynomial.eval₂_C (pullRing Q.toBase) Q.tautRing,
    ← Polynomial.eval₂_mul] at h
  have h1 := hr.eq_zero_of_eval₂ (fun i hi => by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_divX, Polynomial.coeff_eq_zero_of_natDegree_lt
      (hr.natDegree_swPoly_le.trans_lt (Nat.lt_succ_of_le hi)), mul_zero]) h
  refine ha ?_
  have h2 := congrArg (fun p => p.coeff m) h1
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_divX, hr.coeff_swPoly_rank, mul_one,
    Polynomial.coeff_zero] at h2
  exact h2

/-- **One more power over the projective bundle.** If `a · w_{m+1}(Q)^j ≠ 0` over `X`, then
`π*(a) · w_m(Q')^{j+1} ≠ 0` over `P(Q)`, where `Q'` is the complement of the tautological line
bundle in the pullback of the bundle `Q` of rank `m + 1`. -/
theorem HasRank.sw_tautCompl_pow_ne_zero (hr : Q.HasRank (m + 1)) {a : HRing X} {j : ℕ}
    (ha : a * cls (m + 1) (hr.sw (m + 1)) ^ j ≠ 0) :
    pullRing Q.toBase a * cls m (hr.tautCompl.sw m) ^ (j + 1) ≠ 0 := fun h => by
  refine hr.pullRing_mul_sw_tautCompl_ne_zero ha ?_
  rw [map_mul, map_pow, hr.pullRing_sw_eq_mul_taut, mul_pow]
  have h1 := congrArg (· * Q.tautRing ^ j) h
  simp only [zero_mul] at h1
  rw [← h1, pow_succ]
  ring

omit [FiniteDimensional ℝ V] in
theorem compl_compl_eq (Q : ProjectionBundle X V) : Q.compl.compl = Q :=
  ext_fiber fun x => by
    ext v
    rw [mem_fiber_compl, compl_pr, sub_eq_zero, eq_comm, mem_fiber]

namespace Grassmannian

/-- The power `w_{n-r}(E^⊥)^r` for the orthogonal complement `E^⊥` of the tautological bundle over
the Grassmannian of the `r`-dimensional subspaces of a space of dimension `n = m + r`. -/
theorem cls_sw_compl_pow_ne_zero {r : ℕ} (hn : m + r = finrank ℝ V)
    (h : (universal V r).compl.HasRank m) : cls m (h.sw m) ^ r ≠ 0 := by
  induction r generalizing m with
  | zero =>
    have : Nonempty (Grassmannian V 0) := ⟨(hasRank_zero (X := Unit)).classify ()⟩
    have := nontrivial_hRing (X := Grassmannian V 0)
    rw [pow_zero]
    exact one_ne_zero
  | succ r ih =>
    have hr : (universal V r).compl.HasRank (m + 1) := by
      have h1 := (hasRank_universal (V := V) (r := r)).compl
      rwa [show finrank ℝ V - r = m + 1 by omega] at h1
    have hc : (universal V r).compl.tautCompl.compl.HasRank (r + 1) := by
      have h1 := hr.tautCompl.compl
      rwa [show finrank ℝ V - m = r + 1 by omega] at h1
    have key : ∀ (E' : ProjectionBundle (universal V r).compl.Projective V)
        (_ : E' = (universal V r).compl.tautCompl) (h' : E'.HasRank m),
        cls m (h'.sw m) ^ (r + 1) ≠ 0 := by
      rintro _ rfl h' h0
      refine hr.sw_tautCompl_pow_ne_zero (a := 1) (j := r) ?_ ?_
      · rw [one_mul]
        exact ih (by omega) hr
      · rw [map_one, one_mul]
        exact h0
    intro h0
    refine key ((universal V (r + 1)).compl.pullback hc.classify)
      (compl_compl_eq (universal V r).compl.tautCompl) (h.pullback hc.classify) ?_
    rw [h.sw_pullback, ← pullRing_cls, ← map_pow, h0, map_zero]

/-- **The top power of the top dual class of the tautological bundle is not zero.** For the
tautological bundle `E` over the Grassmannian of the `r`-dimensional subspaces of a space of
dimension `n ≥ r`, `w̄_{n-r}(E)^r ≠ 0` in the cohomology ring with coefficients in `𝔽₂`. -/
theorem cls_dualSW_pow_ne_zero {r : ℕ} (hr : r ≤ finrank ℝ V) :
    cls (finrank ℝ V - r)
      ((hasRank_universal (V := V) (r := r)).dualSW (finrank ℝ V - r)) ^ r ≠ 0 := by
  rw [HasRank.dualSW_eq_sw_compl]
  exact cls_sw_compl_pow_ne_zero (Nat.sub_add_cancel hr) _

end Grassmannian

end TopComb.ProjectionBundle
