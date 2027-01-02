module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Measure
public import TopComb.GeometryOfNumbers.CoordinateShaking

/-!
# Anti-blocking bodies

An anti-blocking body is a compact convex set `B` with interior points in the nonnegative orthant of
`ℝ^ι` that contains with a point `x` all points `y` with `0 ≤ y ≤ x`.

* `IsAntiBlocking`: the definition; `isAntiBlocking_of_isDownClosed`: it suffices to decrease one
  coordinate at a time;
* `intercept B i`: the largest `t` with `t e_i ∈ B`, which is also the largest `i`-th coordinate of
  a point of `B` (`IsAntiBlocking.isGreatest_intercept`, `IsAntiBlocking.isGreatest_coord`);
* `IsAntiBlocking.mem_of_sum_div_le_one`: `B` contains the simplex with the vertices `0` and
  `b_i e_i`, where `b_i` are the intercepts;
* `IsAntiBlocking.mem_interior_iff`: `x` is an interior point if and only if its coordinates are
  positive and all of them can be increased by the same positive number.

## References

* D. R. Fulkerson, *Anti-blocking polyhedra*, J. Combin. Theory Ser. B 12 (1972), 50–71.
* S. Artstein-Avidan, S. Sadovsky, R. Sanyal, *Geometric inequalities for anti-blocking bodies*,
  Commun. Contemp. Math. 25 (2023), 2150113.
-/

@[expose] public section

open Set Function MeasureTheory

namespace TopComb.GeometryOfNumbers

variable {ι : Type*} {B K : Set (ι → ℝ)} {x y : ι → ℝ} {i : ι}

/-- **Anti-blocking bodies**: compact convex sets with interior points in the nonnegative orthant
that contain with `x` all `y` with `0 ≤ y ≤ x`. -/
structure IsAntiBlocking (B : Set (ι → ℝ)) : Prop where
  convex : Convex ℝ B
  isCompact : IsCompact B
  interior_nonempty : (interior B).Nonempty
  nonneg : ∀ x ∈ B, 0 ≤ x
  mem_of_le : ∀ x ∈ B, ∀ y, 0 ≤ y → y ≤ x → y ∈ B

theorem IsAntiBlocking.zero_mem (hB : IsAntiBlocking B) : 0 ∈ B :=
  let ⟨x, hx⟩ := hB.interior_nonempty
  hB.mem_of_le x (interior_subset hx) 0 le_rfl (hB.nonneg x (interior_subset hx))

/-- A convex set with positive volume has interior points. -/
theorem interior_nonempty_of_volume_ne_zero [Fintype ι] (hK : Convex ℝ K) (h : volume K ≠ 0) :
    (interior K).Nonempty := by
  by_contra h'
  rw [not_nonempty_iff_eq_empty] at h'
  refine h (measure_mono_null (fun x hx => ?_) (hK.addHaar_frontier volume))
  exact ⟨subset_closure hx, by simp [h']⟩

theorem volume_ne_zero_of_interior_nonempty [Fintype ι] (h : (interior K).Nonempty) :
    volume K ≠ 0 :=
  (Measure.measure_pos_of_nonempty_interior _ h).ne'

/-- Let `L` be a convex set with interior points. A compact subset of `L` with the same volume is
equal to `L`. -/
theorem eq_of_subset_of_volume_le [Fintype ι] {K L : Set (ι → ℝ)} (hKL : K ⊆ L)
    (hK : IsCompact K) (hL : Convex ℝ L) (hi : (interior L).Nonempty)
    (h : volume L ≤ volume K) : K = L := by
  refine hKL.antisymm ?_
  have h1 : volume (interior L \ K) = 0 := by
    have h2 : volume (L \ K) = 0 := by
      rw [measure_sdiff hKL hK.measurableSet.nullMeasurableSet hK.measure_lt_top.ne]
      exact tsub_eq_zero_of_le h
    exact measure_mono_null (sdiff_subset_sdiff_left interior_subset) h2
  have h2 : interior L \ K = ∅ :=
    (isOpen_interior.sdiff hK.isClosed).eq_empty_of_measure_zero h1
  calc L ⊆ closure (interior L) := by
        rw [hL.closure_interior_eq_closure_of_nonempty_interior hi]; exact subset_closure
    _ ⊆ K := closure_minimal (sdiff_eq_empty.1 h2) hK.isClosed

section DecidableEq

variable [DecidableEq ι]

/-- A set that is down-closed in all coordinates contains with `x` all `y` with `0 ≤ y ≤ x`. -/
theorem mem_of_isDownClosed [Fintype ι] (h : ∀ i, IsDownClosed i B) (hx : x ∈ B) (hy : 0 ≤ y)
    (hyx : y ≤ x) : y ∈ B := by
  have key (s : Finset ι) : s.piecewise y x ∈ B := by
    induction s using Finset.induction_on with
    | empty => simpa
    | insert i s hi ih =>
      have h1 := (h i _ ih).2 (y i) (hy i) (by simpa [hi] using hyx i)
      rwa [← Finset.piecewise_insert] at h1
  simpa using key Finset.univ

/-- A compact convex set with interior points that is down-closed in all coordinates is an
anti-blocking body. -/
theorem isAntiBlocking_of_isDownClosed [Fintype ι] (hc : Convex ℝ B) (hB : IsCompact B)
    (hi : (interior B).Nonempty) (h : ∀ i, IsDownClosed i B) : IsAntiBlocking B :=
  ⟨hc, hB, hi, fun x hx i => (h i x hx).1, fun _ hx _ => mem_of_isDownClosed h hx⟩

theorem IsAntiBlocking.isDownClosed (hB : IsAntiBlocking B) (i : ι) : IsDownClosed i B := by
  refine fun x hx => ⟨hB.nonneg x hx i, fun t ht htx => hB.mem_of_le x hx _ ?_ ?_⟩
  · intro k
    by_cases hk : k = i
    · subst hk; simpa using ht
    · simpa [hk] using hB.nonneg x hx k
  · exact update_le_self_iff.2 htx

/-- The `i`-th axial intercept of `B`: the supremum of the numbers `t ≥ 0` with `t e_i ∈ B`. -/
noncomputable def intercept (B : Set (ι → ℝ)) (i : ι) : ℝ := sSup {t | 0 ≤ t ∧ Pi.single i t ∈ B}

theorem IsAntiBlocking.single_mem (hB : IsAntiBlocking B) (hx : x ∈ B) (i : ι) :
    Pi.single i (x i) ∈ B := by
  refine hB.mem_of_le x hx _ (by simpa using hB.nonneg x hx i) fun k => ?_
  by_cases hk : k = i
  · subst hk; simp
  · simpa [hk] using hB.nonneg x hx k

/-- The intercept `b_i` is the largest number `t ≥ 0` with `t e_i ∈ B`. -/
theorem IsAntiBlocking.isGreatest_intercept (hB : IsAntiBlocking B) (i : ι) :
    IsGreatest {t | 0 ≤ t ∧ Pi.single i t ∈ B} (intercept B i) := by
  have h1 : IsCompact {t : ℝ | 0 ≤ t ∧ Pi.single i t ∈ B} := by
    have h2 : IsCompact (coordFiber i B 0) := isCompact_coordFiber hB.isCompact
    exact h2.inter_left isClosed_Ici
  exact h1.isGreatest_sSup ⟨0, le_rfl, by simpa using hB.zero_mem⟩

/-- The intercept `b_i` is the largest `i`-th coordinate of a point of `B`. -/
theorem IsAntiBlocking.isGreatest_coord (hB : IsAntiBlocking B) (i : ι) :
    IsGreatest ((fun x : ι → ℝ => x i) '' B) (intercept B i) := by
  have h := hB.isGreatest_intercept i
  refine ⟨⟨_, h.1.2, by simp⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact h.2 ⟨hB.nonneg x hx i, hB.single_mem hx i⟩

theorem IsAntiBlocking.le_intercept (hB : IsAntiBlocking B) (hx : x ∈ B) (i : ι) :
    x i ≤ intercept B i :=
  (hB.isGreatest_coord i).2 ⟨x, hx, rfl⟩

theorem IsAntiBlocking.intercept_nonneg (hB : IsAntiBlocking B) (i : ι) : 0 ≤ intercept B i :=
  (hB.isGreatest_intercept i).1.1

theorem IsAntiBlocking.single_mem_iff (hB : IsAntiBlocking B) {r : ℝ} (hr : 0 ≤ r) :
    Pi.single i r ∈ B ↔ r ≤ intercept B i := by
  refine ⟨fun h => (hB.isGreatest_intercept i).2 ⟨hr, h⟩, fun h => ?_⟩
  refine hB.mem_of_le _ (hB.isGreatest_intercept i).1.2 _ (by simpa) ?_
  exact Pi.single_le_single.2 h

omit [DecidableEq ι] in
/-- Interior points of an anti-blocking body: all coordinates are positive, and all of them can be
increased by the same positive number. -/
theorem IsAntiBlocking.mem_interior_iff [Fintype ι] (hB : IsAntiBlocking B) :
    x ∈ interior B ↔ (∀ i, 0 < x i) ∧ ∃ ε > 0, (fun i => x i + ε) ∈ B := by
  constructor
  · intro hx
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
    have h1 (δ : ℝ) (hδ : |δ| < ε) : (fun i => x i + δ) ∈ B := by
      refine interior_subset (h ?_)
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro k; simpa [Real.dist_eq] using hδ
    refine ⟨fun i => ?_, ε / 2, by positivity, h1 _ (by rw [abs_of_pos] <;> linarith)⟩
    have h2 := hB.nonneg _ (h1 (-(ε / 2)) (by rw [abs_neg, abs_of_pos] <;> linarith)) i
    simp only [Pi.zero_apply] at h2
    linarith
  · rintro ⟨hx, ε, hε, h⟩
    rw [mem_interior]
    refine ⟨Set.univ.pi fun i => Ioo 0 (x i + ε), fun y hy => ?_,
      isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo, fun i _ => ⟨hx i, by linarith⟩⟩
    exact hB.mem_of_le _ h y (fun i => (hy i trivial).1.le) fun i => (hy i trivial).2.le

theorem IsAntiBlocking.intercept_pos [Fintype ι] (hB : IsAntiBlocking B) (i : ι) :
    0 < intercept B i := by
  obtain ⟨x, hx⟩ := hB.interior_nonempty
  exact ((hB.mem_interior_iff.1 hx).1 i).trans_le (hB.le_intercept (interior_subset hx) i)

/-- A convex set that contains `0` and the points `a_i e_i`, `a_i > 0`, contains the simplex with
these vertices. -/
theorem mem_of_sum_div_le_one [Fintype ι] (hB : Convex ℝ B) (h0 : 0 ∈ B) {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (haB : ∀ i, Pi.single i (a i) ∈ B) (hx : 0 ≤ x)
    (h : ∑ i, x i / a i ≤ 1) : x ∈ B := by
  have h1 := hB.sum_mem (t := Finset.univ)
    (w := fun o : Option ι => o.elim (1 - ∑ i, x i / a i) fun i => x i / a i)
    (z := fun o : Option ι => o.elim 0 fun i => Pi.single i (a i))
    (by
      rintro (_ | i) -
      · simpa using h
      · exact div_nonneg (hx i) (ha i).le)
    (by simp [Fintype.sum_option])
    (by
      rintro (_ | i) -
      · exact h0
      · exact haB i)
  convert h1 using 1
  ext k
  simp [Fintype.sum_option, Finset.sum_apply, Pi.single_apply, (ha k).ne']

theorem IsAntiBlocking.mem_of_sum_div_le_one [Fintype ι] (hB : IsAntiBlocking B) (hx : 0 ≤ x)
    (h : ∑ i, x i / intercept B i ≤ 1) : x ∈ B :=
  GeometryOfNumbers.mem_of_sum_div_le_one hB.convex hB.zero_mem hB.intercept_pos
    (fun i => (hB.isGreatest_intercept i).1.2) hx h

theorem IsAntiBlocking.intercept_mono {C : Set (ι → ℝ)} (hB : IsAntiBlocking B)
    (hC : IsAntiBlocking C) (h : B ⊆ C) (i : ι) : intercept B i ≤ intercept C i :=
  (hC.single_mem_iff (hB.intercept_nonneg i)).1 (h (hB.isGreatest_intercept i).1.2)

end DecidableEq

end TopComb.GeometryOfNumbers
