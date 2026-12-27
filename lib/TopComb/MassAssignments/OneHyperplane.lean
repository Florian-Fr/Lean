module

public import TopComb.MassAssignments.BundleIota
public import TopComb.MassAssignments.TautologicalIdeal
public import TopComb.MassAssignments.TautologicalNonvanishing
public import TopComb.StiefelWhitney.CanonicalLine
public import TopComb.StiefelWhitney.UniversalBundle

/-!
# The case of one hyperplane

Let `E` be a vector bundle of rank `n` over `X`, given as a family of projections, with projective
bundle `P(E)`, class `x ∈ H¹(P(E); 𝔽₂)` and dual Stiefel–Whitney classes `w̄_i(E) = w_i(-E)`.

* `ProjectionBundle.HasRank.tautRing_pow_eq_zero_iff`: `x^j = 0` if and only if `w̄_i(E) = 0` for
  all `i > j - n`;
* `MassAssignments.isGreatest_one_iff`: the largest `j` such that `x^j` is not in the ideal
  `(∑_s w_{n-s}(E) x^s)` of `H*(X; 𝔽₂)[x]` is the largest `j` with `w̄_{j-n+1}(E) ≠ 0`;
* `MassAssignments.bundleIota_universal`: for the tautological bundle over the Grassmannian of
  the `l`-dimensional subspaces of a space of dimension `d`, `1 ≤ l ≤ d`, this number is `d - 1`;
* `ProjectionBundle.containing`: the bundle over `P(W^⊥)` with the fibre `W ⊕ L` over a line `L`,
  for a subspace `W` of `V`; the class `x` of its projective bundle satisfies `x^{d-1} ≠ 0`.

## References

* P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
  no. 1, 41–104.
-/

@[expose] public section

noncomputable section

open Module
open scoped RealInnerProductSpace
open TopComb.Height TopComb.Height.DoubleCover

namespace TopComb

namespace ProjectionBundle

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {E : ProjectionBundle X V} {n : ℕ}

/-- The polynomial `∑ w_{n-s}(E) T^s` divides `T^j` if and only if `x^j = 0` on `P(E)`. -/
theorem HasRank.swPoly_dvd_X_pow_iff (hr : E.HasRank n) (j : ℕ) :
    hr.swPoly ∣ Polynomial.X ^ j ↔ E.tautRing ^ j = 0 := by
  rw [hr.swPoly_dvd_iff, Polynomial.eval₂_X_pow]

/-- **Powers of `x` and dual classes.** For a bundle `E` of rank `n` the class `x` of `P(E)`
satisfies `x^j = 0` if and only if `w̄_i(E) = 0` for all `i > j - n`. -/
theorem HasRank.tautRing_pow_eq_zero_iff (hr : E.HasRank n) (j : ℕ) :
    E.tautRing ^ j = 0 ↔ ∀ i, j < i + n → hr.dualSW i = 0 := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have := subsingleton_hRing (X := X)
    refine ⟨fun _ i _ => cls_injective i (Subsingleton.elim _ _), fun _ => ?_⟩
    rw [← hr.swPoly_dvd_X_pow_iff]
    exact ⟨0, Subsingleton.elim _ _⟩
  have := nontrivial_hRing (X := X)
  constructor
  · intro h i hi
    obtain ⟨s, hs⟩ := (hr.swPoly_dvd_X_pow_iff j).2 h
    have hn : hr.swPoly.natDegree = n := le_antisymm hr.natDegree_swPoly_le
      (Polynomial.le_natDegree_of_ne_zero (by rw [hr.coeff_swPoly_rank]; exact one_ne_zero))
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hs
      exact (Polynomial.monic_X_pow j).ne_zero hs
    have hd : n + s.natDegree = j := by
      have h1 := congrArg Polynomial.natDegree hs
      rw [Polynomial.natDegree_X_pow, hr.monic_swPoly.natDegree_mul' hs0, hn] at h1
      exact h1.symm
    have h1 := Polynomial.reflect_mul hr.swPoly s hn.le le_rfl
    rw [← hs, hd, Polynomial.reflect_monomial, Polynomial.revAt_le le_rfl, Nat.sub_self,
      pow_zero] at h1
    have h2 : hr.swSeries * (s.reflect s.natDegree : PowerSeries (HRing X)) = 1 := by
      rw [← hr.reflect_swPoly, ← Polynomial.coe_mul, ← h1, Polynomial.coe_one]
    refine cls_injective i ?_
    rw [← coeff_dualSeries, ← hr.eq_dualSeries h2, Polynomial.coeff_coe, Polynomial.coeff_reflect,
      Polynomial.revAt_eq_self_of_lt (by omega), map_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · intro h
    have hj : n ≤ j := by
      by_contra h0
      have h1 := h 0 (by omega)
      rw [dualSW_zero] at h1
      exact one_ne_zero h1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [← hr.swPoly_dvd_X_pow_iff]
    exact ⟨_, (hr.swPoly_mul_dual fun i hi => h i (by omega)).symm⟩

/-- A nonzero dual class gives a nonzero power of `x`. -/
theorem HasRank.tautRing_pow_ne_zero (hr : E.HasRank n) {i j : ℕ} (h : hr.dualSW i ≠ 0)
    (hj : j < i + n) : E.tautRing ^ j ≠ 0 := fun h0 =>
  h ((hr.tautRing_pow_eq_zero_iff j).1 h0 i hj)

/-- The powers `x^i`, `i < n`, are not zero for a bundle of rank `n` over a nonempty space. -/
theorem HasRank.tautRing_pow_ne_zero_of_lt [Nonempty X] (hr : E.HasRank n) {j : ℕ} (hj : j < n) :
    E.tautRing ^ j ≠ 0 :=
  hr.tautRing_pow_ne_zero (i := 0) (by rw [dualSW_zero]; exact one_ne_zero) (by omega)

/-! ### Dual classes of sums with trivial bundles and of line bundles -/

theorem HasRank.dualSeries_trivial (hr : (trivial X V).HasRank n) : hr.dualSeries = 1 := by
  refine (hr.eq_dualSeries ?_).symm
  rw [mul_one, swSeries, totalSW_trivial, map_one]

/-- Isomorphic bundles have the same dual classes. -/
theorem HasRank.dualSeries_eq_of_fiberMap {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {E' : ProjectionBundle X W} (hr : E.HasRank n)
    (hr' : E'.HasRank n) (φ : FiberMap (.id X) E E') : hr.dualSeries = hr'.dualSeries := by
  refine hr'.eq_dualSeries ?_
  rw [← hr.swSeries_mul_dualSeries]
  congr 1
  exact PowerSeries.ext fun i => by
    rw [HasRank.coeff_swSeries, HasRank.coeff_swSeries, hr.sw_eq_of_fiberMap hr' φ]

/-- The dual classes of the tautological line bundle on `P(E)` are the powers of `x`. -/
theorem cls_dualSW_tautLine (E : ProjectionBundle X V) (i : ℕ) :
    cls i (E.hasRank_tautLine.dualSW i) = E.tautRing ^ i := by
  have h1 : E.tautRing ^ finrank ℝ V = 0 := by
    rw [tautRing, ← cls_mono, mono_taut_finrank, map_zero]
  have hw : E.hasRank_tautLine.totalSW = 1 + E.tautRing := by
    rw [HasRank.totalSW_line]
    congr 2
    exact sw_lineBundle _ _ _ _
  have h2 : (1 + E.tautRing) * ∑ i ∈ Finset.range (finrank ℝ V), E.tautRing ^ i = 1 := by
    have h3 := mul_neg_geom_sum E.tautRing (finrank ℝ V)
    rwa [h1, sub_zero, sub_eq_add_neg, hRing_neg] at h3
  rw [HasRank.dualSW_eq_of_mul_eq_one _ (hw ▸ h2) i, DFinsupp.finsetSum_apply]
  have h4 : ∀ m, E.tautRing ^ m = cls m (mono E.taut m) := fun m => (cls_mono _ _).symm
  simp only [h4]
  by_cases hi : i < finrank ℝ V
  · rw [Finset.sum_eq_single i (fun m _ hm => cls_apply_ne hm.symm _)
      fun h => absurd (Finset.mem_range.2 hi) h, cls_apply_same]
  · rw [Finset.sum_eq_zero fun m hm => cls_apply_ne (by have := Finset.mem_range.1 hm; omega) _,
      map_zero, ← h4, ← Nat.add_sub_cancel' (not_lt.1 hi), pow_add, h1, zero_mul]

/-! ### The subspaces that contain a given subspace -/

/-- The trivial bundle over `X` with the fibre `W`, for a subspace `W` of `V`. -/
def constSubspace (X : Type) [TopologicalSpace X] (W : Submodule ℝ V) : ProjectionBundle X V where
  pr := .const X W.starProjection
  idem _ v := W.starProjection_eq_self_iff.2 (W.starProjection_apply_mem v)
  symm _ v w := W.starProjection_isSymmetric v w

theorem mem_fiber_constSubspace {W : Submodule ℝ V} {x : X} {v : V} :
    v ∈ (constSubspace X W).fiber x ↔ v ∈ W :=
  (mem_fiber _).trans W.starProjection_eq_self_iff

theorem fiber_constSubspace (W : Submodule ℝ V) (x : X) : (constSubspace X W).fiber x = W :=
  Submodule.ext fun _ => mem_fiber_constSubspace

theorem hasRank_constSubspace (W : Submodule ℝ V) :
    (constSubspace X W).HasRank (finrank ℝ W) := fun x => by rw [fiber_constSubspace]

/-- The projective space of the lines orthogonal to `W`. -/
abbrev LinesPerp (W : Submodule ℝ V) : Type := (constSubspace Unit Wᗮ).Projective

theorem pr_tautLine_mem (W : Submodule ℝ V) (y : LinesPerp W) (v : V) :
    (constSubspace Unit Wᗮ).tautLine.pr y v ∈ Wᗮ := by
  have h := (constSubspace Unit Wᗮ).fiber_tautLine_le y
    ((constSubspace Unit Wᗮ).tautLine.pr_mem y v)
  exact mem_fiber_constSubspace.1 h

/-- The bundle over the space of the lines `L` orthogonal to `W` with the fibre `W ⊕ L`. -/
def containing (W : Submodule ℝ V) : ProjectionBundle (LinesPerp W) V :=
  (constSubspace Unit Wᗮ).tautLine.join (constSubspace _ W) fun y v =>
    (W.starProjection_apply_eq_zero_iff).2 (pr_tautLine_mem W y v)

theorem le_fiber_containing (W : Submodule ℝ V) (y : LinesPerp W) : W ≤ (containing W).fiber y := by
  have h := fiber_le_join (E := (constSubspace Unit Wᗮ).tautLine) (F := constSubspace _ W)
    (fun y v => (W.starProjection_apply_eq_zero_iff).2 (pr_tautLine_mem W y v)) y
  rwa [fiber_constSubspace] at h

theorem hasRank_containing (W : Submodule ℝ V) : (containing W).HasRank (1 + finrank ℝ W) :=
  HasRank.join _ (hasRank_tautLine _) (hasRank_constSubspace W)

/-- The dual classes of `W ⊕ L` are those of `L`. -/
theorem dualSeries_containing (W : Submodule ℝ V) :
    (hasRank_containing W).dualSeries = (constSubspace Unit Wᗮ).hasRank_tautLine.dualSeries := by
  have h0 : ∀ y v, (constSubspace _ W).pr y ((constSubspace Unit Wᗮ).tautLine.pr y v) = 0 :=
    fun y v => (W.starProjection_apply_eq_zero_iff).2 (pr_tautLine_mem W y v)
  have hC : (hasRank_constSubspace (X := LinesPerp W) W).dualSeries = 1 := by
    have hT : (trivial (LinesPerp W) W).HasRank (finrank ℝ W) := hasRank_trivial
    rw [← hT.dualSeries_trivial]
    refine (HasRank.dualSeries_eq_of_fiberMap hT (hasRank_constSubspace W)
      { op := .const _ W.subtypeL
        mem := fun _ v _ => mem_fiber_constSubspace.2 v.2
        inj := fun _ v _ h => Subtype.ext h }).symm
  have φ : FiberMap (.id _) ((constSubspace Unit Wᗮ).tautLine.sum (constSubspace _ W))
      (containing W) := by
    have h1 := diffSumMap (fiber_le_join h0)
    rwa [diff_join] at h1
  rw [← HasRank.dualSeries_eq_of_fiberMap ((hasRank_tautLine _).sum (hasRank_constSubspace W)) _ φ,
    HasRank.dualSeries_sum (hasRank_tautLine _) (hasRank_constSubspace W), hC, mul_one]

/-- For a subspace `W ≠ V` of a space `V` of dimension `d` the class `x` of the projective bundle of
the bundle `W ⊕ L` over the space of the lines `L` orthogonal to `W` satisfies `x^{d-1} ≠ 0`. -/
theorem tautRing_containing_pow_ne_zero (W : Submodule ℝ V) (hW : finrank ℝ W < finrank ℝ V) :
    (containing W).tautRing ^ (finrank ℝ V - 1) ≠ 0 := by
  have hP := W.finrank_add_finrank_orthogonal
  refine (hasRank_containing W).tautRing_pow_ne_zero (i := finrank ℝ Wᗮ - 1) (fun h => ?_)
    (by omega)
  have h1 := cls_dualSW_tautLine (constSubspace Unit Wᗮ) (finrank ℝ Wᗮ - 1)
  rw [← HasRank.coeff_dualSeries, ← dualSeries_containing, HasRank.coeff_dualSeries, h,
    map_zero] at h1
  exact (hasRank_constSubspace Wᗮ).tautRing_pow_ne_zero_of_lt (by omega) h1.symm

end ProjectionBundle

namespace MassAssignments

open ProjectionBundle

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {E : ProjectionBundle X V} {n : ℕ}

theorem eulerForm_one (R : Type*) [CommRing R] : eulerForm 1 R = MvPolynomial.X 0 := by
  have h1 : (Finset.univ.filter fun S : Finset (Fin 1) => S.Nonempty) = {{0}} := by decide
  rw [eulerForm, Dickson.nzProd, h1, Finset.prod_singleton, Finset.sum_singleton]

/-- For one bundle `E` of rank `n`: the power `x^j` is not in the ideal `(∑_s w_{n-s}(E) x^s)` of
`H*(X; 𝔽₂)[x]` if and only if some dual class `w̄_i(E)` with `i ≥ j - n + 1` is not zero. -/
theorem eulerForm_one_pow_notMem_iff (hr : E.HasRank n) (j : ℕ) :
    eulerForm 1 (HRing X) ^ j ∉ swIdeal (E := fun _ : Fin 1 => E) (fun _ => hr) ↔
      ∃ i, j < i + n ∧ hr.dualSW i ≠ 0 := by
  rw [swIdeal_eq_relIdeal]
  refine (eulerPowNotMemRel_one_iff hr.monic_swPoly).trans ?_
  rw [hr.swPoly_dvd_X_pow_iff, hr.tautRing_pow_eq_zero_iff]
  push Not
  rfl

/-- **The number `ι₁(E)`** (P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*,
Doc. Math. 30 (2025)). For a bundle `E` of rank `n` over `X` the largest `j` such that `x^j` is not
in the ideal `(∑_s w_{n-s}(E) x^s)` of `H*(X; 𝔽₂)[x]` is the largest `j` with `w̄_{j-n+1}(E) ≠ 0`,
where `w̄(E) = w(-E)`. -/
theorem isGreatest_one_iff (hr : E.HasRank n) (j : ℕ) :
    IsGreatest {j | eulerForm 1 (HRing X) ^ j ∉ swIdeal (E := fun _ : Fin 1 => E) (fun _ => hr)} j ↔
      IsGreatest {j | ∃ i, i + n = j + 1 ∧ hr.dualSW i ≠ 0} j := by
  simp only [eulerForm_one_pow_notMem_iff]
  constructor
  · rintro ⟨⟨i, hi, h0⟩, hu⟩
    have h1 : i + n - 1 ≤ j := hu ⟨i, by omega, h0⟩
    exact ⟨⟨i, by omega, h0⟩, fun l ⟨m, hm, h2⟩ => hu ⟨m, by omega, h2⟩⟩
  · rintro ⟨⟨i, hi, h0⟩, hu⟩
    refine ⟨⟨i, by omega, h0⟩, fun l ⟨m, hm, h2⟩ => ?_⟩
    have h1 : m + n - 1 ≤ j := hu ⟨m, by omega, h2⟩
    omega

/-- For a bundle of rank `n ≥ 1` over a nonempty space the power `x^{n-1}` is not in the ideal. -/
theorem eulerForm_one_pow_notMem_of_lt [Nonempty X] (hr : E.HasRank n) {j : ℕ} (hj : j < n) :
    eulerForm 1 (HRing X) ^ j ∉ swIdeal (E := fun _ : Fin 1 => E) (fun _ => hr) :=
  (eulerForm_one_pow_notMem_iff hr j).2
    ⟨0, by omega, by rw [HasRank.dualSW_zero]; exact one_ne_zero⟩

/-- **The tautological bundle.** For the tautological bundle over the Grassmannian of the
`l`-dimensional subspaces of `V`, `1 ≤ l ≤ d = dim V`, the largest `j` such that `x^j` is not in the
ideal is `d - 1` (P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*,
Doc. Math. 30 (2025)). -/
theorem isGreatest_one_universal {l : ℕ} (h1 : 1 ≤ l) (hl : l ≤ finrank ℝ V) :
    IsGreatest {j | eulerForm 1 (HRing (Grassmannian V l)) ^ j ∉
      swIdeal (E := fun _ : Fin 1 => universal V l) (fun _ => hasRank_universal)}
      (finrank ℝ V - 1) := by
  rw [isGreatest_one_iff]
  constructor
  · refine ⟨finrank ℝ V - l, by omega, fun h0 => ?_⟩
    have h2 := Grassmannian.cls_dualSW_pow_ne_zero hl
    rw [h0, map_zero, zero_pow (by omega)] at h2
    exact h2 rfl
  · rintro j ⟨i, hi, h0⟩
    by_contra h2
    refine h0 ?_
    rw [HasRank.dualSW_eq_sw_compl]
    exact HasRank.sw_eq_zero _ (by omega)

/-- `ι₁ = d - 1` for the tautological bundle over the Grassmannian of the `l`-dimensional subspaces
of a space of dimension `d`, `1 ≤ l ≤ d`. -/
theorem bundleIota_universal {l : ℕ} (h1 : 1 ≤ l) (hl : l ≤ finrank ℝ V) :
    bundleIota (E := fun _ : Fin 1 => universal V l) (fun _ => hasRank_universal) =
      finrank ℝ V - 1 :=
  (isGreatest_one_universal h1 hl).csSup_eq

end MassAssignments

end TopComb
