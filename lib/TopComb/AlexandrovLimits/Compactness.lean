module

public import TopComb.AlexandrovLimits.DimensionLimits
public import TopComb.Strainers.Precompactness

/-!
# Gromov's compactness theorem for Alexandrov spaces

**The Alexandrov spaces of curvature at least `κ`, dimension at most `n` and diameter at most `D`
form a compact subset of the Gromov–Hausdorff space** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Theorem 10.7.2). For `κ > 0` the diameter is at most `π / √κ`, and the
condition on the diameter can be omitted. The class is precompact by the packing estimate of
`TopComb.Strainers.Precompactness`, and it is closed because curvature bounds and bounds for the
dimension pass to limits.

## Main results

* `alexandrovClass κ n`, `alexandrovClassDiam κ n D`: the classes as subsets of Mathlib's `GHSpace`;
  `toGHSpace_mem_alexandrovClass_iff` describes the members.
* `isCompact_alexandrovClassDiam`, `isCompact_alexandrovClass` (for `κ > 0`): **the compactness
  theorem**; `properSpace_alexandrovClass`: for all `κ`, closed bounded subsets of the class are
  compact.
* `exists_subseq_tendsto_isAlexandrov`: the theorem for sequences of spaces.
* `isCompact_closure_setOf_dimH_eq`: the spaces of dimension exactly `n` form a precompact set.
* `compactSpace_of_dimH_ne_top`: bounded Alexandrov spaces of finite dimension are compact.
* `exists_pos_forall_mul_measure_univ_le`, `exists_forall_card_le_of_pairwiseDisjoint_ball`: every
  ball of radius `ε` has a definite part of the volume of the space, so the number of disjoint balls
  of radius `ε` is bounded.
-/

@[expose] public section

open Real Set Filter Metric TauCeti GromovHausdorff TopComb.LengthSpaces TopComb.AlexandrovSpaces
  TopComb.AlexandrovVolume TopComb.MetricConvergence TopComb.Strainers MeasureTheory Measure
open scoped Topology ENNReal

namespace TopComb.AlexandrovLimits

universe u

/-! ### The classes -/

/-- **Bounded Alexandrov spaces of finite dimension are compact.** -/
theorem compactSpace_of_dimH_ne_top (κ : ℝ) (X : Type u) [MetricSpace X] [BoundedSpace X]
    [H : IsAlexandrov κ X] (h : dimH (univ : Set X) ≠ ⊤) : CompactSpace X := by
  have := H.properSpace_of_dimH_ne_top X κ h
  exact ⟨isCompact_of_isClosed_isBounded isClosed_univ (Bornology.IsBounded.all _)⟩

/-- The class `𝔐(n, κ)` of the compact Alexandrov spaces of curvature at least `κ` and Hausdorff
dimension at most `n`, as a subset of the Gromov–Hausdorff space. -/
def alexandrovClass (κ : ℝ) (n : ℕ) : Set GHSpace :=
  {p | IsAlexandrov κ p.Rep ∧ dimH (univ : Set p.Rep) ≤ n}

/-- The class `𝔐(n, κ, D)` of the Alexandrov spaces of curvature at least `κ`, Hausdorff dimension
at most `n` and diameter at most `D`, as a subset of the Gromov–Hausdorff space. -/
def alexandrovClassDiam (κ : ℝ) (n : ℕ) (D : ℝ) : Set GHSpace :=
  {p | p ∈ alexandrovClass κ n ∧ diam (univ : Set p.Rep) ≤ D}

variable {κ D : ℝ} {n : ℕ}

theorem toGHSpace_mem_alexandrovClass_iff (X : Type u) [MetricSpace X] [CompactSpace X]
    [Nonempty X] : toGHSpace X ∈ alexandrovClass κ n ↔
      IsAlexandrov κ X ∧ dimH (univ : Set X) ≤ n := by
  rw [alexandrovClass, mem_ofPred_eq, isAlexandrov_rep_toGHSpace_iff, dimH_rep_toGHSpace]

theorem diam_rep_toGHSpace (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    diam (univ : Set (toGHSpace X).Rep) = diam (univ : Set X) := by
  obtain ⟨e⟩ := toGHSpace_eq_toGHSpace_iff_isometryEquiv.1 (toGHSpace X).toGHSpace_rep
  rw [← e.range_eq_univ, ← image_univ, e.isometry.diam_image]

theorem toGHSpace_mem_alexandrovClassDiam_iff (X : Type u) [MetricSpace X] [CompactSpace X]
    [Nonempty X] : toGHSpace X ∈ alexandrovClassDiam κ n D ↔
      (IsAlexandrov κ X ∧ dimH (univ : Set X) ≤ n) ∧ diam (univ : Set X) ≤ D := by
  rw [alexandrovClassDiam, mem_ofPred_eq, toGHSpace_mem_alexandrovClass_iff, diam_rep_toGHSpace]

/-- **The class `𝔐(n, κ)` is closed.** -/
theorem isClosed_alexandrovClass (κ : ℝ) (n : ℕ) : IsClosed (alexandrovClass κ n) :=
  isClosed_setOf_isAlexandrov_and_dimH_le κ n

/-- The diameter is a continuous function on the Gromov–Hausdorff space, with Lipschitz
constant `2`. -/
theorem lipschitzWith_diam_rep : LipschitzWith 2 fun p : GHSpace => diam (univ : Set p.Rep) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  have h := abs_diam_sub_diam_le (X := p.Rep) (Y := q.Rep)
  rw [← edist_toGHSpace, GHSpace.toGHSpace_rep, GHSpace.toGHSpace_rep, ← dist_edist] at h
  exact h

theorem isClosed_alexandrovClassDiam (κ : ℝ) (n : ℕ) (D : ℝ) :
    IsClosed (alexandrovClassDiam κ n D) :=
  (isClosed_alexandrovClass κ n).inter
    (isClosed_le lipschitzWith_diam_rep.continuous continuous_const)

/-! ### The compactness theorem -/

/-- **Gromov's compactness theorem** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Theorem 10.7.2): the class `𝔐(n, κ, D)` of the Alexandrov spaces of curvature at
least `κ`, Hausdorff dimension at most `n` and diameter at most `D` is a compact subset of the
Gromov–Hausdorff space. -/
theorem isCompact_alexandrovClassDiam (κ : ℝ) (n : ℕ) (D : ℝ) :
    IsCompact (alexandrovClassDiam κ n D) := by
  have (p : alexandrovClassDiam κ n D) : IsAlexandrov κ p.1.Rep := p.2.1.1
  have h : UniformlyTotallyBounded fun p : alexandrovClassDiam κ n D => p.1.Rep :=
    uniformlyTotallyBounded_of_dimH_le (κ := κ) (n := n) (D := D)
      (fun p x y => (dist_le_diam_of_mem (isCompact_univ.isBounded) (mem_univ x)
        (mem_univ y)).trans p.2.2) fun p => p.2.1.2
  have hc := uniformlyTotallyBounded_iff_isCompact_closure.1 h
  have hr : (range fun p : alexandrovClassDiam κ n D => toGHSpace p.1.Rep) =
      alexandrovClassDiam κ n D := by
    simp only [GHSpace.toGHSpace_rep, Subtype.range_coe_subtype, ofPred_mem_eq]
  rwa [hr, (isClosed_alexandrovClassDiam κ n D).closure_eq] at hc

/-- For `κ > 0` every member of the class `𝔐(n, κ)` has diameter at most `π / √κ`. -/
theorem alexandrovClassDiam_eq_of_pos (hκ : 0 < κ) (hD : π / √κ ≤ D) (n : ℕ) :
    alexandrovClassDiam κ n D = alexandrovClass κ n :=
  Subset.antisymm (fun _ h => h.1) fun _ h => ⟨h, (h.1.diam_le hκ univ).trans hD⟩

/-- **Gromov's compactness theorem for positive curvature** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Theorem 10.7.2): for `κ > 0` the class `𝔐(n, κ)` of all Alexandrov
spaces of curvature at least `κ` and dimension at most `n` is compact. The one-dimensional spaces of
diameter greater than `π / √κ` are not Alexandrov spaces of curvature at least `κ` by definition. -/
theorem isCompact_alexandrovClass (hκ : 0 < κ) (n : ℕ) : IsCompact (alexandrovClass κ n) := by
  rw [← alexandrovClassDiam_eq_of_pos hκ le_rfl n]
  exact isCompact_alexandrovClassDiam κ n _

/-- **The class `𝔐(n, κ)` is boundedly compact** for every `κ`: its closed bounded subsets are
compact. -/
theorem isCompact_of_subset_alexandrovClass {S : Set GHSpace} (hS : S ⊆ alexandrovClass κ n)
    (hc : IsClosed S) (hb : Bornology.IsBounded S) : IsCompact S := by
  obtain ⟨r, hr⟩ := hb.subset_closedBall (toGHSpace PUnit.{1})
  refine (isCompact_alexandrovClassDiam κ n (diam (univ : Set (toGHSpace PUnit.{1}).Rep) + 2 * r))
    |>.of_isClosed_subset hc fun p hp => ⟨hS hp, ?_⟩
  have h1 := lipschitzWith_diam_rep.dist_le_mul p (toGHSpace PUnit.{1})
  have h2 := mem_closedBall.1 (hr hp)
  rw [Real.dist_eq] at h1
  have h3 := (le_abs_self _).trans h1
  norm_num at h3
  linarith

/-- The class `𝔐(n, κ)` with the Gromov–Hausdorff distance is a proper metric space. -/
theorem properSpace_alexandrovClass (κ : ℝ) (n : ℕ) : ProperSpace (alexandrovClass κ n) := by
  refine ⟨fun p r => ?_⟩
  rw [Subtype.isCompact_iff]
  refine isCompact_of_subset_alexandrovClass (κ := κ) (n := n) (Subtype.coe_image_subset _ _)
    ((isClosed_alexandrovClass κ n).isClosedEmbedding_subtypeVal.isClosedMap _
      isClosed_closedBall) ?_
  exact isometry_subtype_coe.lipschitzWith.isBounded_image isBounded_closedBall

/-- **The spaces of dimension exactly `n`** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Proposition 10.7.3): the Alexandrov spaces of curvature at least `κ`, dimension `n`
and diameter at most `D` form a precompact subset of the Gromov–Hausdorff space. The closure can
contain spaces of smaller dimension. -/
theorem isCompact_closure_setOf_dimH_eq (κ : ℝ) (n : ℕ) (D : ℝ) :
    IsCompact (closure {p : GHSpace | IsAlexandrov κ p.Rep ∧ dimH (univ : Set p.Rep) = n ∧
      diam (univ : Set p.Rep) ≤ D}) :=
  (isCompact_alexandrovClassDiam κ n D).closure_of_subset fun _ h => ⟨⟨h.1, h.2.1.le⟩, h.2.2⟩

/-- **Gromov's compactness theorem for sequences**: every sequence of Alexandrov spaces of curvature
at least `κ`, dimension at most `n` and diameter at most `D` has a subsequence that converges, in
the sense of Gromov and Hausdorff, to a compact Alexandrov space of curvature at least `κ`,
dimension at most `n` and diameter at most `D`. -/
theorem exists_subseq_tendsto_isAlexandrov {X : ℕ → Type u} [∀ i, MetricSpace (X i)]
    [hX : ∀ i, IsAlexandrov κ (X i)] (hn : ∀ i, dimH (univ : Set (X i)) ≤ n)
    (hD : ∀ i, ∀ x y : X i, dist x y ≤ D) :
    ∃ (φ : ℕ → ℕ) (Y : Type) (_ : MetricSpace Y), StrictMono φ ∧ CompactSpace Y ∧
      IsAlexandrov κ Y ∧ dimH (univ : Set Y) ≤ n ∧ (∀ x y : Y, dist x y ≤ D) ∧
      Tendsto (fun i => correspondenceEGHDist (X (φ i)) Y) atTop (𝓝 0) := by
  have (i : ℕ) : CompactSpace (X i) := by
    have : BoundedSpace (X i) := boundedSpace_iff.2 ⟨D, hD i⟩
    exact compactSpace_of_dimH_ne_top κ (X i) ((hn i).trans_lt (ENNReal.natCast_lt_top n)).ne
  obtain ⟨φ, Y, _, hφ, hY, h⟩ :=
    (uniformlyTotallyBounded_of_dimH_le (κ := κ) hD hn).exists_subseq_tendsto
  obtain ⟨-, h1, h2⟩ := isAlexandrov_and_dimH_le_of_tendsto (k := fun _ => κ) h tendsto_const_nhds
    (.of_forall fun i => ⟨hX (φ i), hn (φ i)⟩)
  refine ⟨φ, Y, _, hφ, hY, h1, h2, fun x y => ?_, h⟩
  obtain ⟨_, z, -, -, hz⟩ := (approximatesFiniteSets_of_tendsto h).exists_seq (P := fun _ => True)
    (.of_forall fun _ => trivial) (tendsto_const_nhds (x := κ)) ![x, y]
  exact le_of_tendsto (hz 0 1) (.of_forall fun _ => hD _ _ _)

/-! ### The proof by volumes -/

/-- **Every ball has a definite part of the volume** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Remark 10.7.4): for `ε > 0` there is a number `c > 0` that depends only on
`n`, `κ`, `D` and `ε` such that, in every Alexandrov space of curvature at least `κ`, dimension `n`
and diameter at most `D`, every ball of radius `ε` has at least `c` times the `n`-dimensional volume
of the space. -/
theorem exists_pos_forall_mul_measure_univ_le (κ : ℝ) (n : ℕ) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ (X : Type u) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [IsAlexandrov κ X],
      dimH (univ : Set X) = n → (∀ x y : X, dist x y ≤ D) → ∀ p : X,
        ENNReal.ofReal c * μHE[n] (univ : Set X) ≤ μHE[n] (ball p ε) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨1, one_pos, fun X _ _ _ H hn _ p => ?_⟩
    have := H.subsingleton_of_dimH_eq_zero (by simpa using hn)
    rw [ENNReal.ofReal_one, one_mul]
    exact measure_mono fun x _ => by rw [Subsingleton.elim x p]; exact mem_ball_self hε
  set R := max D ε
  have hR := radialVolume_pos (κ := κ) (n := n) (hε.trans_le (le_max_right D ε))
  have hr := radialVolume_pos (κ := κ) (n := n) hε
  refine ⟨radialVolume κ n ε / radialVolume κ n R, div_pos hr hR, fun X _ _ _ H hn hD p => ?_⟩
  have h1 := H.measure_closedBall_mul_le (κ := κ) hn0 p hε (le_max_right D ε)
  have h2 : closedBall p R = univ :=
    eq_univ_of_forall fun x => mem_closedBall.2 ((hD x p).trans (le_max_left _ _))
  rw [h2] at h1
  rw [ENNReal.ofReal_div_of_pos hR, mul_comm, ← mul_div_assoc]
  exact ENNReal.div_le_of_le_mul h1

/-- **The number of disjoint balls** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Remark 10.7.4): the volume of a bounded `n`-dimensional Alexandrov space is
positive and finite, so the number of disjoint balls of radius `ε` is bounded in terms of `n`, `κ`,
`D` and `ε`. -/
theorem exists_forall_card_le_of_pairwiseDisjoint_ball (κ : ℝ) (n : ℕ) (D : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ N : ℕ, ∀ (X : Type u) [MetricSpace X] [IsAlexandrov κ X],
      dimH (univ : Set X) = n → (∀ x y : X, dist x y ≤ D) → ∀ s : Finset X,
        (s : Set X).PairwiseDisjoint (fun x => ball x ε) → s.card ≤ N := by
  obtain ⟨c, hc, h⟩ := exists_pos_forall_mul_measure_univ_le.{u} κ n D hε
  refine ⟨⌊1 / c⌋₊, fun X _ H hn hD s hs => ?_⟩
  borelize X
  rcases s.eq_empty_or_nonempty with rfl | ⟨p, -⟩
  · simp
  have h0 : μHE[n] (univ : Set X) ≠ 0 :=
    ((H.measure_ball_pos κ hn p one_pos).trans_le (measure_mono (subset_univ _))).ne'
  have htop : μHE[n] (univ : Set X) ≠ ∞ :=
    (H.measure_lt_top_of_isBounded κ hn (Metric.isBounded_iff.2 ⟨D, fun x _ y _ => hD x y⟩)).ne
  have h1 : (s.card : ℝ≥0∞) * ENNReal.ofReal c * μHE[n] (univ : Set X) ≤
      1 * μHE[n] (univ : Set X) := by
    calc _ = ∑ x ∈ s, ENNReal.ofReal c * μHE[n] (univ : Set X) := by simp [mul_assoc]
      _ ≤ ∑ x ∈ s, μHE[n] (ball x ε) := Finset.sum_le_sum fun x _ => h X hn hD x
      _ = μHE[n] (⋃ x ∈ s, ball x ε) :=
        (measure_biUnion_finset hs fun x _ => measurableSet_ball).symm
      _ ≤ _ := by rw [one_mul]; exact measure_mono (subset_univ _)
  have h2 := (ENNReal.mul_le_mul_iff_left h0 htop).1 h1
  refine Nat.le_floor ((le_div_iff₀ hc).2 ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_one] at h2
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 h2

end TopComb.AlexandrovLimits
