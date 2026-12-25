module

public import TopComb.StiefelWhitney.FamilyLerayHirsch
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Stiefel–Whitney classes

Let `E` be a vector bundle of rank `r` over `X`, given as a family of projections. Its
Stiefel–Whitney classes `w_i(E) ∈ Hⁱ(X; 𝔽₂)` are defined by the relation
`x^r + w₁(E) x^{r-1} + ⋯ + w_r(E) = 0` in the cohomology of the projective bundle `P(E)`.

* `ProjectionBundle.HasRank.sw`: the classes, with `w₀ = 1` and `w_i = 0` for `i > r`;
* `ProjectionBundle.HasRank.swPoly`: the polynomial `∑ w_i T^{r-i}` over `H*(X; 𝔽₂)`. It vanishes at
  `x` (`eval₂_swPoly`), and it is the only monic polynomial of degree `r` with this property
  (`eq_swPoly`);
* `ProjectionBundle.HasRank.pull_sw`: naturality, for fibrewise isomorphisms over a map of the
  base spaces; in particular isomorphic bundles have the same classes;
* `ProjectionBundle.HasRank.sw_trivial`, `ProjectionBundle.sw_lineBundle`: the classes of a trivial
  bundle, and `w₁` of the line bundle of a double cover;
* `ProjectionBundle.HasRank.totalSW`: the total class `w(E) = ∑ w_i(E)`.

This is Grothendieck's definition; see A. Hatcher, *Vector Bundles and K-Theory*, Section 3.1.
-/

@[expose] public section

noncomputable section

open Module Polynomial
open TopComb.Height TopComb.Height.DoubleCover
open TopComb.Postnikov (pull pull_comp pull_id)

namespace TopComb.ProjectionBundle

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {E : ProjectionBundle X V} {r : ℕ}

/-- A polynomial with coefficients in `H*(X; 𝔽₂)` and of degree less than the rank which vanishes at
the class `x` of the projective bundle is zero. -/
theorem HasRank.eq_zero_of_eval₂ (hr : E.HasRank r) {q : (HRing X)[X]}
    (hq : ∀ i, r ≤ i → q.coeff i = 0) (h : q.eval₂ (pullRing E.toBase) E.tautRing = 0) : q = 0 := by
  rcases r.eq_zero_or_pos with rfl | hpos
  · exact AddMonoidAlgebra.ext (Finsupp.ext fun i => hq i (Nat.zero_le _))
  have hd : q.natDegree < r := by
    have h1 := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i (hi : r - 1 < i) =>
      hq i (by omega)
    omega
  have h1 : (fun i : Fin r => q.coeff i) = 0 := hr.ring_coeff_unique (by
    rw [Polynomial.eval₂_eq_sum_range' _ hd, Finset.sum_range] at h
    simpa using h)
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  by_cases hi : i < r
  · exact congrFun h1 ⟨i, hi⟩
  · exact hq i (not_lt.1 hi)

/-! ### Definition -/

/-- The coefficients `cᵢ ∈ H*(X; 𝔽₂)` with `x^r = ∑_{i < r} π*(cᵢ) xⁱ`. -/
def HasRank.relCoeff (hr : E.HasRank r) : Fin r → HRing X :=
  (hr.existsUnique_ring_sum (E.tautRing ^ r)).choose

theorem HasRank.taut_pow_eq (hr : E.HasRank r) :
    E.tautRing ^ r = ∑ i, pullRing E.toBase (hr.relCoeff i) * E.tautRing ^ (i : ℕ) :=
  (hr.existsUnique_ring_sum (E.tautRing ^ r)).choose_spec.1

/-- The coefficient `cᵢ` is homogeneous of degree `r - i`. -/
theorem HasRank.relCoeff_eq (hr : E.HasRank r) (i : Fin r) :
    hr.relCoeff i = cls (r - i) (hr.relCoeff i (r - i)) := by
  refine DFinsupp.ext fun q => ?_
  by_cases hq : q = r - i
  · subst hq
    exact (cls_apply_same _ _).symm
  · refine Eq.trans ?_ (cls_apply_ne hq _).symm
    have h1 : (E.tautRing ^ r) (q + i) = 0 := by
      rw [tautRing, ← cls_mono]
      exact cls_apply_ne (by omega) _
    rw [hr.taut_pow_eq, ring_sum_apply] at h1
    have h2 := congrFun ((hr.bijective_lhSum (q + i)).1 (h1.trans (map_zero _).symm))
      ⟨i, Nat.le_add_left _ _⟩
    have h3 : ∀ m, m = q → hr.relCoeff i m = 0 → hr.relCoeff i q = 0 := by
      rintro _ rfl h
      exact h
    exact h3 _ (Nat.add_sub_cancel q i) h2

/-- **The Stiefel–Whitney classes** `w_i(E) ∈ Hⁱ(X; 𝔽₂)` of a bundle `E` of rank `r`: the
coefficients of the relation `x^r = ∑_{i ≥ 1} π*(w_i(E)) x^{r-i}` in the cohomology of the
projective bundle, with `w₀ = 1` and `w_i = 0` for `i > r`. -/
def HasRank.sw (hr : E.HasRank r) : (i : ℕ) → H X i
  | 0 => one X
  | i + 1 => if h : i + 1 ≤ r then hr.relCoeff ⟨r - (i + 1), by omega⟩ (i + 1) else 0

@[simp] theorem HasRank.sw_zero (hr : E.HasRank r) : hr.sw 0 = one X := rfl

theorem HasRank.sw_eq_zero (hr : E.HasRank r) {i : ℕ} (hi : r < i) : hr.sw i = 0 := by
  cases i with
  | zero => omega
  | succ i => exact dite_eq_right (by omega)

/-- The coefficients of the relation are the Stiefel–Whitney classes. -/
theorem HasRank.cls_sw (hr : E.HasRank r) (i : Fin r) :
    cls (r - i) (hr.sw (r - i)) = hr.relCoeff i := by
  obtain ⟨j, hj⟩ : ∃ j, r - i = j + 1 := ⟨r - i - 1, by omega⟩
  rw [hr.relCoeff_eq i, hj]
  congr 1
  rw [HasRank.sw, dite_eq_left (by omega)]
  have h : (⟨r - (j + 1), by omega⟩ : Fin r) = i := Fin.ext (by simp only; omega)
  rw [h]

/-- The polynomial `∑_{i ≤ r} w_i(E) T^{r-i}` with coefficients in the cohomology ring. -/
def HasRank.swPoly (hr : E.HasRank r) : (HRing X)[X] :=
  ∑ i ∈ Finset.range (r + 1), C (cls i (hr.sw i)) * Polynomial.X ^ (r - i)

theorem HasRank.coeff_swPoly (hr : E.HasRank r) {k : ℕ} (hk : k ≤ r) :
    hr.swPoly.coeff k = cls (r - k) (hr.sw (r - k)) := by
  rw [swPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single (r - k)]
  · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left (by omega)]
  · intro j hj hne
    have := Finset.mem_range.1 hj
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

theorem HasRank.natDegree_swPoly_le (hr : E.HasRank r) : hr.swPoly.natDegree ≤ r :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

theorem HasRank.coeff_swPoly_rank (hr : E.HasRank r) : hr.swPoly.coeff r = 1 := by
  rw [hr.coeff_swPoly le_rfl, Nat.sub_self, sw_zero, cls_one]

theorem HasRank.monic_swPoly (hr : E.HasRank r) : hr.swPoly.Monic :=
  Polynomial.monic_of_natDegree_le_of_coeff_eq_one r hr.natDegree_swPoly_le hr.coeff_swPoly_rank

/-- **The defining relation** `x^r + w₁(E) x^{r-1} + ⋯ + w_r(E) = 0` in `H*(P(E); 𝔽₂)`. -/
theorem HasRank.eval₂_swPoly (hr : E.HasRank r) :
    hr.swPoly.eval₂ (pullRing E.toBase) E.tautRing = 0 := by
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hr.natDegree_swPoly_le),
    Finset.sum_range_succ, hr.coeff_swPoly_rank, map_one, one_mul, Finset.sum_range]
  have h : ∑ i : Fin r, pullRing E.toBase (hr.swPoly.coeff i) * E.tautRing ^ (i : ℕ) =
      E.tautRing ^ r := by
    rw [hr.taut_pow_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [hr.coeff_swPoly i.2.le, hr.cls_sw]
  rw [h, hRing_add_self]

/-- **Uniqueness.** The polynomial of the Stiefel–Whitney classes is the only polynomial of degree
`r` with leading coefficient one that vanishes at the class `x`. -/
theorem HasRank.eq_swPoly (hr : E.HasRank r) {q : (HRing X)[X]} (hq : q.natDegree ≤ r)
    (h1 : q.coeff r = 1) (h : q.eval₂ (pullRing E.toBase) E.tautRing = 0) : q = hr.swPoly := by
  refine sub_eq_zero.1 (hr.eq_zero_of_eval₂ (fun i hi => ?_) ?_)
  · rw [Polynomial.coeff_sub]
    rcases hi.eq_or_lt with rfl | hi
    · rw [h1, hr.coeff_swPoly_rank, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt hi),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hr.natDegree_swPoly_le.trans_lt hi), sub_self]
  · rw [Polynomial.eval₂_sub, h, hr.eval₂_swPoly, sub_self]

/-- Bundles with the same polynomial have the same classes. -/
theorem HasRank.sw_eq_of_swPoly_eq {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {E' : ProjectionBundle X W} (hr : E.HasRank r) (hr' : E'.HasRank r)
    (h : hr.swPoly = hr'.swPoly) (i : ℕ) : hr.sw i = hr'.sw i := by
  by_cases hi : i ≤ r
  · have h1 := congrArg (fun q => q.coeff (r - i)) h
    simp only [hr.coeff_swPoly (Nat.sub_le r i), hr'.coeff_swPoly (Nat.sub_le r i)] at h1
    rw [Nat.sub_sub_self hi] at h1
    exact cls_injective i h1
  · rw [hr.sw_eq_zero (not_le.1 hi), hr'.sw_eq_zero (not_le.1 hi)]

/-! ### Naturality -/

section Naturality

variable {Y W : Type} [TopologicalSpace Y] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {E' : ProjectionBundle Y W} {g : C(X, Y)}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Values of polynomials at the class `x`, under a fibrewise injective map. -/
theorem FiberMap.pullRing_eval₂ (φ : FiberMap g E E') (q : (HRing Y)[X]) :
    pullRing φ.projMap (q.eval₂ (pullRing E'.toBase) E'.tautRing) =
      (q.map (pullRing g)).eval₂ (pullRing E.toBase) E.tautRing := by
  have h : (pullRing φ.projMap).comp (pullRing E'.toBase) =
      (pullRing E.toBase).comp (pullRing g) := RingHom.ext fun z => by
    rw [RingHom.comp_apply, RingHom.comp_apply, ← pullRing_comp, ← pullRing_comp, φ.toBase_projMap]
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, h, tautRing, pullRing_cls, φ.pull_projMap,
    tautRing]

/-- Naturality of the polynomial of the Stiefel–Whitney classes. -/
theorem HasRank.map_swPoly (hr : E.HasRank r) (hr' : E'.HasRank r) (φ : FiberMap g E E') :
    hr'.swPoly.map (pullRing g) = hr.swPoly := by
  refine hr.eq_swPoly (Polynomial.natDegree_map_le.trans hr'.natDegree_swPoly_le) ?_ ?_
  · rw [Polynomial.coeff_map, hr'.coeff_swPoly_rank, map_one]
  · rw [← φ.pullRing_eval₂, hr'.eval₂_swPoly, map_zero]

/-- **Naturality of the Stiefel–Whitney classes.** For bundles `E` over `X` and `E'` over `Y` of the
same rank and a fibrewise isomorphism `E → E'` over `g : X → Y`, `g*(w_i(E')) = w_i(E)`. -/
theorem HasRank.pull_sw (hr : E.HasRank r) (hr' : E'.HasRank r) (φ : FiberMap g E E') (i : ℕ) :
    pull g R i (hr'.sw i) = hr.sw i := by
  by_cases hi : i ≤ r
  · have h1 := congrArg (fun q => q.coeff (r - i)) (hr.map_swPoly hr' φ)
    simp only [Polynomial.coeff_map, hr.coeff_swPoly (Nat.sub_le r i),
      hr'.coeff_swPoly (Nat.sub_le r i), pullRing_cls] at h1
    rw [Nat.sub_sub_self hi] at h1
    exact cls_injective i h1
  · rw [hr.sw_eq_zero (not_le.1 hi), hr'.sw_eq_zero (not_le.1 hi), map_zero]

/-- The classes of a pullback are the pullbacks of the classes. -/
theorem HasRank.sw_pullback (hr' : E'.HasRank r) (g : C(X, Y)) (i : ℕ) :
    (hr'.pullback g).sw i = pull g R i (hr'.sw i) :=
  ((hr'.pullback g).pull_sw hr' (.ofPullback E' g) i).symm

/-- Isomorphic bundles have the same Stiefel–Whitney classes. -/
theorem HasRank.sw_eq_of_fiberMap {E' : ProjectionBundle X W} (hr : E.HasRank r)
    (hr' : E'.HasRank r) (φ : FiberMap (.id X) E E') (i : ℕ) : hr.sw i = hr'.sw i :=
  (hr.pull_sw hr' φ i).symm.trans (pull_id _)

end Naturality

/-! ### Trivial bundles and line bundles -/

/-- The polynomial of a trivial bundle is `T^r`. -/
theorem HasRank.swPoly_trivial (hr : (trivial X V).HasRank r) : hr.swPoly = Polynomial.X ^ r := by
  rcases isEmpty_or_nonempty X with h | ⟨⟨x⟩⟩
  · have := subsingleton_hRing (X := X)
    exact Subsingleton.elim _ _
  have h : finrank ℝ V = r := by rw [← hr x, fiber_trivial, finrank_top]
  refine (hr.eq_swPoly (Polynomial.natDegree_X_pow_le r) (Polynomial.coeff_X_pow_self r) ?_).symm
  rw [Polynomial.eval₂_X_pow, tautRing, ← cls_mono, ← h, mono_taut_finrank, map_zero]

/-- The Stiefel–Whitney classes of positive degree of a trivial bundle are zero. -/
theorem HasRank.sw_trivial (hr : (trivial X V).HasRank r) {i : ℕ} (hi : 0 < i) :
    hr.sw i = 0 := by
  by_cases h : i ≤ r
  · have h1 := hr.coeff_swPoly (Nat.sub_le r i)
    rw [hr.swPoly_trivial, Nat.sub_sub_self h, Polynomial.coeff_X_pow, ite_eq_right (by omega)]
      at h1
    exact cls_injective i (h1.symm.trans (map_zero _).symm)
  · exact hr.sw_eq_zero (not_le.1 h)

/-- The class `x` of a line bundle is the pullback of its first Stiefel–Whitney class. -/
theorem HasRank.taut_eq_pull_sw_one (hr : E.HasRank 1) :
    E.taut = pull E.toBase R 1 (hr.sw 1) := by
  have h := hr.eval₂_swPoly
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hr.natDegree_swPoly_le),
    Finset.sum_range_succ, Finset.sum_range_one, hr.coeff_swPoly_rank, map_one, one_mul, pow_one,
    pow_zero, mul_one, hr.coeff_swPoly (Nat.zero_le _), pullRing_cls, tautRing, Nat.sub_zero,
    ← map_add] at h
  have h1 := cls_injective 1 (h.trans (map_zero _).symm)
  have h2 : ∀ z : H E.Projective 1, z + z = 0 := fun z => by
    rw [← two_smul F z, show (2 : F) = 0 by decide, zero_smul]
  exact (add_left_cancel (h1.trans (h2 _).symm)).trans rfl

/-- **The first Stiefel–Whitney class of the line bundle of a double cover** is the class of the
double cover. -/
theorem sw_lineBundle {A : Type} [TopologicalSpace A] [MulAction ℤˣ A] {p : C(A, X)}
    (hp : IsQuotientCoveringMap p ℤˣ) (f : C(A, V)) (hf : ∀ a, ‖f a‖ = 1)
    (hodd : ∀ a, f ((-1 : ℤˣ) • a) = -f a) :
    (hasRank_lineBundle hp f hf hodd).sw 1 = w₁ hp := by
  have h := congrArg (pull (lineSection hp f hf hodd) R 1)
    (hasRank_lineBundle hp f hf hodd).taut_eq_pull_sw_one
  rw [pull_lineSection, ← pull_comp] at h
  have h1 : (lineBundle hp f hf hodd).toBase.comp (lineSection hp f hf hodd) = .id X :=
    ContinuousMap.ext (toBase_lineSection hp f hf hodd)
  rw [h1, pull_id] at h
  exact h.symm

/-! ### The total class -/

/-- The total Stiefel–Whitney class `w(E) = 1 + w₁(E) + ⋯ + w_r(E)` in the cohomology ring. -/
def HasRank.totalSW (hr : E.HasRank r) : HRing X := ∑ i ∈ Finset.range (r + 1), cls i (hr.sw i)

/-- The components of the total class. -/
@[simp] theorem HasRank.totalSW_apply (hr : E.HasRank r) (n : ℕ) : hr.totalSW n = hr.sw n := by
  rw [totalSW, DFinsupp.finsetSum_apply]
  by_cases hn : n ≤ r
  · rw [Finset.sum_eq_single n fun j _ hj => cls_apply_ne hj.symm _, cls_apply_same]
    exact fun h => absurd (Finset.mem_range.2 (by omega)) h
  · rw [hr.sw_eq_zero (not_le.1 hn)]
    exact Finset.sum_eq_zero fun j hj => cls_apply_ne (by have := Finset.mem_range.1 hj; omega) _

/-- The total class is the value at one of the polynomial `∑ w_i T^{r-i}`. -/
theorem HasRank.eval_one_swPoly (hr : E.HasRank r) : hr.swPoly.eval 1 = hr.totalSW := by
  rw [swPoly, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ => by simp

theorem HasRank.totalSW_trivial (hr : (trivial X V).HasRank r) : hr.totalSW = 1 := by
  rw [← eval_one_swPoly, swPoly_trivial, Polynomial.eval_X_pow, one_pow]

end TopComb.ProjectionBundle
