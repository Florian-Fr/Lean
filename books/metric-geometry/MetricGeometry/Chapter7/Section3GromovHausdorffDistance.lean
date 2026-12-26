module

public import TopComb.MetricConvergence.Overview

/-!
# Chapter 7, Section 3: the Hausdorff distance and the Gromov–Hausdorff distance

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 7.3, pp. 251–260.

The Hausdorff distance of two subsets is `Metric.hausdorffEDist`, with values in `[0, ∞]`. The space
`M(X)` of closed subsets of `X` is `TopologicalSpace.Closeds X`, whose distance is the Hausdorff
distance. The Gromov–Hausdorff distance is `Metric.correspondenceEGHDist`, with values in `[0, ∞]`,
half the infimum of the distortions of the correspondences; `definition_7_3_10` and `theorem_7_3_25`
identify it with the infimum of the Hausdorff distances of isometric copies in a common space. For
nonempty compact spaces it is `GromovHausdorff.ghDist`.
-/

@[expose] public section

open Filter Metric Set TopologicalSpace Topology TopComb.MetricConvergence
open scoped ENNReal NNReal

namespace MetricGeometry

universe u v

/-! ### The Hausdorff distance -/

section Hausdorff

variable {X : Type*} [MetricSpace X] {A B C : Set X}

/-- **Definition 7.3.1** (p. 252): the Hausdorff distance of `A` and `B` is the infimum of the
numbers `r > 0` such that `A` is contained in the open `r`-neighborhood of `B` and conversely. -/
theorem definition_7_3_1 : hausdorffEDist A B =
    ⨅ (r : ℝ) (_ : 0 < r ∧ A ⊆ thickening r B ∧ B ⊆ thickening r A), ENNReal.ofReal r := by
  refine le_antisymm (le_iInf₂ fun r hr ↦ hausdorffEDist_le_of_infEDist
    (fun x hx ↦ (mem_thickening_iff_infEDist_lt.1 (hr.2.1 hx)).le)
    fun x hx ↦ (mem_thickening_iff_infEDist_lt.1 (hr.2.2 hx)).le) ?_
  refine le_of_forall_gt fun c hc ↦ ?_
  obtain ⟨r, hr, hrc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
  refine lt_of_le_of_lt
    (iInf₂_le (r : ℝ) ⟨by simpa using pos_of_gt hr, fun x hx ↦ ?_, fun x hx ↦ ?_⟩)
    (by simpa using hrc) <;> rw [mem_thickening_iff_infEDist_lt, ENNReal.ofReal_coe_nnreal]
  · exact (infEDist_le_hausdorffEDist_of_mem hx).trans_lt hr
  · rw [hausdorffEDist_comm] at hr
    exact (infEDist_le_hausdorffEDist_of_mem hx).trans_lt hr

/-- **Exercise 7.3.2 (1)** (p. 252): the Hausdorff distance is the maximum of the suprema of the
distances of the points of one set from the other set. -/
theorem exercise_7_3_2_1 : hausdorffEDist A B =
    max (⨆ a ∈ A, infEDist a B) (⨆ b ∈ B, infEDist b A) := by
  rw [hausdorffEDist_def]

/-- **Exercise 7.3.2 (2)** (p. 252): `d_H(A, B) ≤ r` if and only if all points of `A` have distance
at most `r` from `B` and conversely. -/
theorem exercise_7_3_2_2 {r : ℝ≥0∞} : hausdorffEDist A B ≤ r ↔
    (∀ a ∈ A, infEDist a B ≤ r) ∧ ∀ b ∈ B, infEDist b A ≤ r := by
  rw [exercise_7_3_2_1]
  simp only [max_le_iff, iSup_le_iff]

/-- **Exercise 7.3.2 (3)** (p. 252): the statement with `<` in place of `≤` does not hold: for
`A = (0, 1)`, `B = {0}` in the real line and `r = 1` all distances are less than `r`, and the
Hausdorff distance is not. -/
theorem exercise_7_3_2_3 : (∀ a ∈ Ioo (0 : ℝ) 1, infEDist a {0} < 1) ∧
    (∀ b ∈ ({0} : Set ℝ), infEDist b (Ioo 0 1) < 1) ∧ ¬ hausdorffEDist (Ioo (0 : ℝ) 1) {0} < 1 := by
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_, fun h ↦ ?_⟩
  · rw [infEDist_singleton, edist_dist, Real.dist_eq, sub_zero, abs_of_pos ha.1]
    simpa using ha.2
  · rw [mem_singleton_iff.1 hb]
    have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    refine (infEDist_le_edist_of_mem h2).trans_lt ?_
    rw [edist_dist, Real.dist_eq]
    norm_num
  · obtain ⟨r, hr, hr1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
    have hr1' : (r : ℝ) < 1 := by exact_mod_cast hr1
    have ha : ((1 : ℝ) + r) / 2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨by positivity, by linarith⟩
    have h1 := (infEDist_le_hausdorffEDist_of_mem ha).trans_lt hr
    rw [infEDist_singleton, edist_dist, Real.dist_eq, sub_zero, abs_of_pos ha.1,
      ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha.1.le] at h1
    linarith

/-- **Proposition 7.3.3** (p. 252): the Hausdorff distance is a semi-metric on the set of subsets,
with values in `[0, ∞]`; a set has distance zero from its closure; closed sets at distance zero are
equal. -/
theorem proposition_7_3_3 :
    (hausdorffEDist A A = 0 ∧ hausdorffEDist A B = hausdorffEDist B A ∧
      hausdorffEDist A C ≤ hausdorffEDist A B + hausdorffEDist B C) ∧
    hausdorffEDist A (closure A) = 0 ∧
    (IsClosed A → IsClosed B → hausdorffEDist A B = 0 → A = B) :=
  ⟨⟨hausdorffEDist_self, hausdorffEDist_comm, hausdorffEDist_triangle⟩,
    by rw [hausdorffEDist_closure_right, hausdorffEDist_self],
    fun hA hB h ↦ (hA.hausdorffEDist_zero_iff hB).1 h⟩

/-- **Exercise 7.3.4** (p. 253): if closed sets `A n` converge to the closed set `Z`, then `Z` is
the set of limits of the converging sequences of points `a n ∈ A n`, and `Z` is the intersection of
the closures of the unions `⋃ m ≥ n, A m`. The first statement uses that the sets `A n` are not
empty. -/
theorem exercise_7_3_4 {A : ℕ → Closeds X} {Z : Closeds X} (h : Tendsto A atTop (𝓝 Z)) :
    ((∀ n, (A n : Set X).Nonempty) →
      (Z : Set X) = {x | ∃ a : ℕ → X, (∀ n, a n ∈ A n) ∧ Tendsto a atTop (𝓝 x)}) ∧
    (Z : Set X) = ⋂ n, closure (⋃ m ≥ n, (A m : Set X)) :=
  ⟨fun hA ↦ ext fun _ ↦ mem_iff_exists_tendsto_of_tendsto_of_nonempty h hA,
    coe_eq_iInter_closure_of_tendsto h⟩

/-- **Exercise 7.3.5** (p. 253): in a compact space, a decreasing sequence of closed sets converges
to the intersection, and an increasing sequence converges to the closure of the union. -/
theorem exercise_7_3_5 [CompactSpace X] {A : ℕ → Closeds X} :
    (Antitone A → Tendsto A atTop (𝓝 (⨅ n, A n))) ∧
      (Monotone A → Tendsto A atTop (𝓝 (Closeds.closure (⋃ n, (A n : Set X))))) :=
  ⟨tendsto_closeds_of_antitone, tendsto_closeds_of_monotone⟩

/-- **Exercise 7.3.6** (p. 253): a limit of closed convex subsets of `ℝⁿ` is convex, that is, the
set of closed convex sets is closed in `M(ℝⁿ)`. -/
theorem exercise_7_3_6 {n : ℕ} :
    IsClosed {A : Closeds (EuclideanSpace ℝ (Fin n)) |
      Convex ℝ (A : Set (EuclideanSpace ℝ (Fin n)))} :=
  isClosed_setOf_convex

/-- **Proposition 7.3.7** (p. 253): if `X` is complete, then the space `M(X)` of closed subsets with
the Hausdorff distance is complete. -/
theorem proposition_7_3_7 [CompleteSpace X] : CompleteSpace (Closeds X) := inferInstance

/-- **Theorem 7.3.8** (p. 253), Blaschke's theorem: if `X` is compact, then the space `M(X)` of
closed subsets with the Hausdorff distance is compact. -/
theorem theorem_7_3_8 [CompactSpace X] :
    CompactSpace (Closeds X) ∧ ∀ A B : Closeds X, edist A B = hausdorffEDist (A : Set X) B :=
  ⟨inferInstance, fun _ _ ↦ rfl⟩

/-- **Remark 7.3.9** (p. 254): the set of the compact convex subsets of a closed ball of `ℝⁿ` is
compact for the Hausdorff distance. -/
theorem remark_7_3_9 {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    IsCompact {A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) |
      Convex ℝ (A : Set (EuclideanSpace ℝ (Fin n))) ∧
        (A : Set (EuclideanSpace ℝ (Fin n))) ⊆ closedBall x r} :=
  isCompact_setOf_convex_subset_nonemptyCompacts (isCompact_closedBall x r)

end Hausdorff

/-! ### The Gromov–Hausdorff distance -/

section GromovHausdorff

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

/-- **Definition 7.3.10** (p. 254): `d_GH(X, Y) < r` if and only if there are a metric space `Z` and
subspaces `X'`, `Y'` isometric to `X` and `Y` such that `d_H(X', Y') < r`. -/
theorem definition_7_3_10 {r : ℝ} : correspondenceEGHDist X Y < ENNReal.ofReal r ↔
    ∃ (Z : Type (max u v)) (_ : MetricSpace Z) (X' Y' : Set Z), Nonempty (X ≃ᵢ X') ∧
      Nonempty (Y ≃ᵢ Y') ∧ hausdorffEDist X' Y' < ENNReal.ofReal r := by
  rw [correspondenceEGHDist_lt_iff_exists_isometry]
  constructor
  · rintro ⟨Z, _, φ, ψ, hφ, hψ, h⟩
    exact ⟨Z, _, range φ, range ψ, ⟨hφ.isometryEquivOnRange⟩, ⟨hψ.isometryEquivOnRange⟩, h⟩
  · rintro ⟨Z, _, X', Y', ⟨e⟩, ⟨e'⟩, h⟩
    refine ⟨Z, _, fun x ↦ e x, fun y ↦ e' y, isometry_subtype_coe.comp e.isometry,
      isometry_subtype_coe.comp e'.isometry, ?_⟩
    have h1 : range (fun x ↦ (e x : Z)) = X' := by
      rw [← Function.comp_def Subtype.val e, e.surjective.range_comp, Subtype.range_coe]
    have h2 : range (fun y ↦ (e' y : Z)) = Y' := by
      rw [← Function.comp_def Subtype.val e', e'.surjective.range_comp, Subtype.range_coe]
    rwa [h1, h2]

/-- **Example 7.3.11** (p. 255): an `ε`-net `S` in `X` has distance at most `ε` from `X`. -/
theorem example_7_3_11 {S : Set X} {ε : ℝ} (hS : ∀ x, infEDist x S ≤ ENNReal.ofReal ε) :
    correspondenceEGHDist X S ≤ ENNReal.ofReal ε := by
  refine (TopComb.correspondenceEGHDist_le_hausdorffEDist_range isometry_id
    (isometry_subtype_coe (s := S))).trans (hausdorffEDist_le_of_infEDist (fun x _ ↦ ?_) ?_)
  · rw [Subtype.range_coe]
    exact hS x
  · intro x _
    rw [range_id, infEDist_zero_of_mem (mem_univ x)]
    exact zero_le

/-- **Remark 7.3.12** (p. 255): `d_GH(X, Y) < r` if and only if there is a semi-metric on the
disjoint union of `X` and `Y` that extends the metrics of `X` and `Y` and for which `d_H(X, Y) < r`;
and the same holds with a metric in place of a semi-metric. -/
theorem remark_7_3_12 {r : ℝ} :
    (correspondenceEGHDist X Y < ENNReal.ofReal r ↔ ∃ _ : PseudoMetricSpace (X ⊕ Y),
      Isometry (Sum.inl : X → X ⊕ Y) ∧ Isometry (Sum.inr : Y → X ⊕ Y) ∧
        hausdorffEDist (range (Sum.inl : X → X ⊕ Y)) (range Sum.inr) < ENNReal.ofReal r) ∧
    (correspondenceEGHDist X Y < ENNReal.ofReal r ↔ ∃ _ : MetricSpace (X ⊕ Y),
      Isometry (Sum.inl : X → X ⊕ Y) ∧ Isometry (Sum.inr : Y → X ⊕ Y) ∧
        hausdorffEDist (range (Sum.inl : X → X ⊕ Y)) (range Sum.inr) < ENNReal.ofReal r) :=
  ⟨correspondenceEGHDist_lt_iff_exists_pseudoMetricSpace_sum,
    correspondenceEGHDist_lt_iff_exists_metricSpace_sum⟩

/-- **Exercise 7.3.13** (p. 255): nonempty bounded metric spaces have finite distance. -/
theorem exercise_7_3_13 [Nonempty X] [Nonempty Y] [BoundedSpace X] [BoundedSpace Y] :
    correspondenceEGHDist X Y < ⊤ :=
  correspondenceEGHDist_ne_top.lt_top

/-- **Exercise 7.3.14** (p. 255): the distance of two bounded metric spaces is at least half the
difference of the diameters. -/
theorem exercise_7_3_14 [Nonempty X] [Nonempty Y] [BoundedSpace X] [BoundedSpace Y] :
    ENNReal.ofReal (|diam (univ : Set X) - diam (univ : Set Y)| / 2) ≤
      correspondenceEGHDist X Y := by
  refine ENNReal.ofReal_le_of_le_toReal ?_
  linarith [abs_diam_sub_diam_le (X := X) (Y := Y)]

/-- **Exercise 7.3.14** (p. 255), for all metric spaces, with diameters in `[0, ∞]`. In particular a
bounded space has infinite distance from an unbounded space. -/
theorem exercise_7_3_14_ediam :
    ediam (univ : Set X) ≤ ediam (univ : Set Y) + 2 * correspondenceEGHDist X Y :=
  ediam_le_ediam_add_correspondenceEGHDist

/-- **Exercise 7.3.15** (p. 255): the distance of a nonempty metric space from a one-point space is
half the diameter. -/
theorem exercise_7_3_15 [Nonempty X] [Unique Y] :
    correspondenceEGHDist X Y = ediam (univ : Set X) / 2 :=
  correspondenceEGHDist_unique

/-- **Proposition 7.3.16** (p. 255): the Gromov–Hausdorff distance satisfies the triangle
inequality. -/
theorem proposition_7_3_16 {X₁ X₂ X₃ : Type*} [MetricSpace X₁] [MetricSpace X₂] [MetricSpace X₃] :
    correspondenceEGHDist X₁ X₃ ≤ correspondenceEGHDist X₁ X₂ + correspondenceEGHDist X₂ X₃ :=
  correspondenceEGHDist_triangle X₁ X₂ X₃

/-! ### Correspondences -/

/-- **Definition 7.3.17** (p. 256): a correspondence between `X` and `Y` (`IsCorrespondence`) is a
subset `R` of `X × Y` such that every point of `X` and every point of `Y` occurs in a pair of `R`.
-/
theorem definition_7_3_17 {X Y : Type*} {R : Set (X × Y)} :
    IsCorrespondence R ↔ (∀ x, ∃ y, (x, y) ∈ R) ∧ ∀ y, ∃ x, (x, y) ∈ R :=
  isCorrespondence_iff

/-- **Example 7.3.18** (p. 256): the graph of a surjective map is a correspondence. -/
theorem example_7_3_18 {X Y : Type*} {f : X → Y} (hf : Function.Surjective f) :
    IsCorrespondence {p : X × Y | ∃ x, p = (x, f x)} := by
  have h := isCorrespondence_range_prodMk (f := id) Function.surjective_id hf
  convert h using 1
  ext p
  simp [eq_comm]

/-- **Example 7.3.19** (p. 257): surjective maps `f : I → X` and `g : I → Y` give a correspondence,
the set of the pairs `(f z, g z)`. -/
theorem example_7_3_19 {X Y I : Type*} {f : I → X} {g : I → Y} (hf : Function.Surjective f)
    (hg : Function.Surjective g) : IsCorrespondence (range fun z ↦ (f z, g z)) :=
  isCorrespondence_range_prodMk hf hg

/-- **Exercise 7.3.20** (p. 257): every correspondence is given by two surjective maps as in
Example 7.3.19. -/
theorem exercise_7_3_20 {X : Type u} {Y : Type v} {R : Set (X × Y)} (hR : IsCorrespondence R) :
    ∃ (I : Type (max u v)) (f : I → X) (g : I → Y), Function.Surjective f ∧ Function.Surjective g ∧
      R = range fun z ↦ (f z, g z) :=
  let ⟨f, g, h⟩ := hR.exists_surjective
  ⟨R, f, g, h⟩

/-- **Definition 7.3.21** (p. 257): the distortion of a correspondence `R` (`edistortion R`) is the
supremum of `|d(x, x') - d(y, y')|` for `(x, y), (x', y') ∈ R`. -/
theorem definition_7_3_21 (R : Set (X × Y)) : edistortion R =
    ⨆ (p ∈ R) (q ∈ R), ENNReal.ofReal |dist p.1 q.1 - dist p.2 q.2| := by
  simp only [edistortion_def, edist_dist, Real.dist_eq]

/-- **Exercise 7.3.22** (p. 257): the correspondence of a map `f` has the distortion of `f`. -/
theorem exercise_7_3_22 (f : X → Y) : edistortion (range fun x ↦ (x, f x)) = mapEDistortion f :=
  edistortion_range_graph f

/-- **Exercise 7.3.23** (p. 257): the distortion of the correspondence given by two maps `f` and `g`
is the supremum of `|d(f z, f z') - d(g z, g z')|`. -/
theorem exercise_7_3_23 {I : Type*} (f : I → X) (g : I → Y) :
    edistortion (range fun z ↦ (f z, g z)) =
      ⨆ (z) (z'), ENNReal.ofReal |dist (f z) (f z') - dist (g z) (g z')| := by
  simp only [edistortion_range_prodMk, edist_dist, Real.dist_eq]

/-- **Exercise 7.3.24** (p. 257): a correspondence has distortion zero if and only if it is given by
an isometry from `X` onto `Y`. -/
theorem exercise_7_3_24 {R : Set (X × Y)} (hR : IsCorrespondence R) :
    edistortion R = 0 ↔ ∃ e : X ≃ᵢ Y, R = range fun x ↦ (x, e x) :=
  edistortion_eq_zero_iff hR

/-- **Theorem 7.3.25** (p. 257): the Gromov–Hausdorff distance is half the infimum of the
distortions of the correspondences. -/
theorem theorem_7_3_25 : correspondenceEGHDist X Y =
    (⨅ (R : Set (X × Y)) (_ : IsCorrespondence R), edistortion R) / 2 :=
  correspondenceEGHDist_def X Y

/-- **Theorem 7.3.25** (p. 257), for the distance of Definition 7.3.10: there are isometric copies
of `X` and `Y` in a common metric space with Hausdorff distance less than `r` if and only if there
is a correspondence with distortion less than `2r`. -/
theorem theorem_7_3_25_iff {r : ℝ} :
    (∃ (Z : Type (max u v)) (_ : MetricSpace Z) (X' Y' : Set Z), Nonempty (X ≃ᵢ X') ∧
      Nonempty (Y ≃ᵢ Y') ∧ hausdorffEDist X' Y' < ENNReal.ofReal r) ↔
    ∃ R : Set (X × Y), IsCorrespondence R ∧ edistortion R < ENNReal.ofReal (2 * r) := by
  rw [← definition_7_3_10, theorem_7_3_25, ENNReal.div_lt_iff (.inl two_ne_zero)
    (.inl ENNReal.ofNat_ne_top), mul_comm, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  simp only [iInf_lt_iff, exists_prop]

/-- **Exercise 7.3.26** (p. 258): the composition of correspondences is a correspondence, and its
distortion is at most the sum of the distortions. -/
theorem exercise_7_3_26 {Z : Type*} [MetricSpace Z] {R₁ : Set (X × Y)} {R₂ : Set (Y × Z)}
    (h₁ : IsCorrespondence R₁) (h₂ : IsCorrespondence R₂) :
    IsCorrespondence {p : X × Z | ∃ y, (p.1, y) ∈ R₁ ∧ (y, p.2) ∈ R₂} ∧
      edistortion {p : X × Z | ∃ y, (p.1, y) ∈ R₁ ∧ (y, p.2) ∈ R₂} ≤
        edistortion R₁ + edistortion R₂ :=
  ⟨h₁.comp h₂, edistortion_comp_le R₁ R₂⟩

/-! ### Approximate isometries -/

/-- **Definition 7.3.27** (p. 258): the distortion of `f` is at most `ε` and all distances of points
of `Y` from the image are at most `ε` if and only if `f` satisfies `IsApproxIsometry ε' f` for all
`ε' > ε`. The library notion `IsApproxIsometry ε' f` demands for every `y` a point `x` with
`d(f x, y) ≤ ε'`. -/
theorem definition_7_3_27 {f : X → Y} {ε : ℝ} (hε : 0 ≤ ε) :
    (mapEDistortion f ≤ ENNReal.ofReal ε ∧ ∀ y, infEDist y (range f) ≤ ENNReal.ofReal ε) ↔
      ∀ ε' > ε, IsApproxIsometry ε' f :=
  (forall_isApproxIsometry_iff hε).symm

/-- **Corollary 7.3.28 (1)** (p. 258): if `d_GH(X, Y) < ε`, then there is a `2ε`-isometry from `X`
to `Y`. -/
theorem corollary_7_3_28_1 {ε : ℝ} (h : correspondenceEGHDist X Y < ENNReal.ofReal ε) :
    ∃ f : X → Y, mapEDistortion f ≤ ENNReal.ofReal (2 * ε) ∧
      ∀ y, infEDist y (range f) ≤ ENNReal.ofReal (2 * ε) := by
  have hε : 0 < ε := ENNReal.ofReal_pos.1 h.bot_lt
  obtain ⟨f, hf⟩ := exists_isApproxIsometry_of_correspondenceEGHDist_lt h
  exact ⟨f, (forall_isApproxIsometry_iff (by positivity)).1 fun ε' h' ↦ hf.mono h'.le⟩

/-- **Corollary 7.3.28 (2)** (p. 258): if there is an `ε`-isometry from `X` to `Y`, then
`d_GH(X, Y) < 2ε`. -/
theorem corollary_7_3_28_2 {ε : ℝ} (hε : 0 < ε) {f : X → Y}
    (hf : mapEDistortion f ≤ ENNReal.ofReal ε)
    (hnet : ∀ y, infEDist y (range f) ≤ ENNReal.ofReal ε) :
    correspondenceEGHDist X Y < ENNReal.ofReal (2 * ε) := by
  have h := (forall_isApproxIsometry_iff hε.le).2 ⟨hf, hnet⟩ (7 / 6 * ε) (by linarith)
  exact h.correspondenceEGHDist_le.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))

/-- **Remark 7.3.29** (p. 259): spaces at a small distance need not have continuous maps with small
distortion. For every `ε > 0` there is a finite set `S ⊆ [0, 1]` with `d_GH([0, 1], S) ≤ ε` such
that all continuous maps `[0, 1] → S` have distortion at least one. The example in the book is a
sphere with a small handle. -/
theorem remark_7_3_29 {ε : ℝ} (hε : 0 < ε) : ∃ S : Set unitInterval, S.Finite ∧
    correspondenceEGHDist unitInterval S ≤ ENNReal.ofReal ε ∧
      ∀ f : unitInterval → S, Continuous f → 1 ≤ mapEDistortion f := by
  obtain ⟨N, x, hx⟩ := exists_fin_net (isCompact_univ (X := unitInterval)).totallyBounded hε
  refine ⟨range x, finite_range x, ?_, fun f hf ↦ ?_⟩
  · rw [correspondenceEGHDist_comm]
    exact correspondenceEGHDist_subtype_le hε.le fun p ↦
      let ⟨i, hi⟩ := hx p; ⟨x i, mem_range_self i, hi⟩
  · have : Finite (range x) := (finite_range x).to_subtype
    have h1 : f 0 = f 1 := Continuous.isConst_of_preconnectedSpace hf 0 1
    have h2 := edist_dist_le_mapEDistortion f 0 1
    rw [h1, dist_self, edist_dist, Subtype.dist_eq] at h2
    simpa using h2

/-- **Theorem 7.3.30** (p. 259): on nonempty compact metric spaces the Gromov–Hausdorff distance is
finite, symmetric, satisfies the triangle inequality, and is zero if and only if the spaces are
isometric. -/
theorem theorem_7_3_30 {Z : Type*} [MetricSpace Z] [CompactSpace X] [CompactSpace Y] [Nonempty X]
    [Nonempty Y] : correspondenceEGHDist X Y ≠ ⊤ ∧
      correspondenceEGHDist X Y = correspondenceEGHDist Y X ∧
      correspondenceEGHDist X Z ≤ correspondenceEGHDist X Y + correspondenceEGHDist Y Z ∧
      (correspondenceEGHDist X Y = 0 ↔ Nonempty (X ≃ᵢ Y)) :=
  ⟨correspondenceEGHDist_ne_top, correspondenceEGHDist_comm X Y,
    correspondenceEGHDist_triangle X Y Z, correspondenceEGHDist_eq_zero_iff⟩

/-- **Exercise 7.3.31** (p. 260): if `d_GH(X, Y) = 0`, `X` is compact and `Y` is complete, then `X`
and `Y` are isometric. -/
theorem exercise_7_3_31 [CompactSpace X] [CompleteSpace Y] (h : correspondenceEGHDist X Y = 0) :
    Nonempty (X ≃ᵢ Y) :=
  nonempty_isometryEquiv_of_correspondenceEGHDist_eq_zero h

end GromovHausdorff

end MetricGeometry
