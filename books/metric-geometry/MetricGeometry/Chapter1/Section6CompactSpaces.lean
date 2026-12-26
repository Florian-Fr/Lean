module

public import MetricGeometry.Chapter1.Section4LipschitzMaps
public import Mathlib.Topology.Compactness.CountablyCompact
public import TauCeti.Topology.MetricSpace.Isometry.Group
import TopComb.HausdorffDimension.SelfSimilar

/-!
# Chapter 1, Section 6: compact spaces

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 1.6, pp. 13–17.

* `IsNet ε S Y`: `S` is an `ε`-net for `Y`, that is `dist(y, S) ≤ ε` for all `y ∈ Y`.
* `BoundedlyCompact X`: the closed sets of finite diameter in `X` are compact. For finite metrics
  this is `ProperSpace X`.
* `setEDist A B`: the infimum of the distances between points of `A` and points of `B`.
-/

@[expose] public section

open Set Filter
open scoped ENNReal NNReal Topology

namespace MetricGeometry

section Nets

variable {X : Type*} [EMetricSpace X]

/-- **Definition 1.6.1**, **Exercise 1.6.2** (p. 13): `S` is an `ε`-net for `Y` if `dist(y, S) ≤ ε`
for all `y ∈ Y`. The `ε`-nets of the space are those for `Y = X`. -/
def IsNet (ε : ℝ≥0∞) (S Y : Set X) : Prop := ∀ y ∈ Y, Metric.infEDist y S ≤ ε

/-- A finite `ε`-net has for each point of `Y` a point at distance at most `ε`. -/
theorem isNet_iff_of_finite {ε : ℝ≥0} {S Y : Set X} (hS : S.Finite) :
    IsNet ε S Y ↔ ∀ y ∈ Y, ∃ s ∈ S, edist y s ≤ ε := by
  refine forall₂_congr fun y _ => ⟨fun h => ?_, fun ⟨s, hs, h⟩ =>
    (Metric.infEDist_le_edist_of_mem hs).trans h⟩
  have hne : S.Nonempty := nonempty_iff_ne_empty.2 fun h0 => by
    rw [h0, Metric.infEDist_empty] at h
    exact ENNReal.coe_ne_top (top_le_iff.1 h)
  obtain ⟨s, hs, hs'⟩ := hS.isCompact.exists_infEDist_eq_edist hne y
  exact ⟨s, hs, hs' ▸ h⟩

/-- **Definition 1.6.1** (p. 13): a space, or a subset `Y` of a space, is totally bounded if and
only if for each `ε > 0` there is a finite `ε`-net. -/
theorem definition_1_6_1 {Y : Set X} :
    TotallyBounded Y ↔ ∀ ε : ℝ≥0, 0 < ε → ∃ S : Set X, S.Finite ∧ IsNet ε S Y := by
  rw [EMetric.totallyBounded_iff]
  constructor
  · intro h ε hε
    obtain ⟨S, hS, hY⟩ := h ε (by exact_mod_cast hε)
    refine ⟨S, hS, (isNet_iff_of_finite hS).2 fun y hy => ?_⟩
    obtain ⟨s, hs, h⟩ := mem_iUnion₂.1 (hY hy)
    exact ⟨s, hs, (Metric.mem_eball.1 h).le⟩
  · intro h ε hε
    obtain ⟨δ, hδ0, hδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    obtain ⟨S, hS, hY⟩ := h δ (by exact_mod_cast hδ0)
    refine ⟨S, hS, fun y hy => ?_⟩
    obtain ⟨s, hs, h⟩ := (isNet_iff_of_finite hS).1 hY y hy
    exact mem_iUnion₂.2 ⟨s, hs, Metric.mem_eball.2 (h.trans_lt hδ)⟩

/-- **Exercise 1.6.2** (p. 13): if there is a finite `ε`-net for `Y`, then there is a finite
`(2ε)`-net for `Y` contained in `Y`. -/
theorem exercise_1_6_2 {ε : ℝ≥0} {S Y : Set X} (hS : S.Finite) (h : IsNet ε S Y) :
    ∃ T ⊆ Y, T.Finite ∧ IsNet (2 * ε) T Y := by
  classical
  rw [isNet_iff_of_finite hS] at h
  let S' := {s ∈ S | ∃ y ∈ Y, edist y s ≤ ε}
  have hS' : ∀ s : S', ∃ y ∈ Y, edist y s ≤ ε := fun s => s.2.2
  choose f hfY hf using hS'
  have : Finite S' := hS.subset (sep_subset _ _)
  refine ⟨range f, range_subset_iff.2 hfY, finite_range f, fun y hy => ?_⟩
  obtain ⟨s, hs, hys⟩ := h y hy
  let s' : S' := ⟨s, hs, y, hy, hys⟩
  refine (Metric.infEDist_le_edist_of_mem (mem_range_self s')).trans ?_
  refine (edist_triangle_right y (f s') s).trans ?_
  rw [two_mul]
  exact add_le_add hys (hf s')

/-- **Exercise 1.6.3** (a) (p. 14): subsets of totally bounded sets are totally bounded. -/
theorem exercise_1_6_3_a {A B : Set X} (hAB : A ⊆ B) (hB : TotallyBounded B) : TotallyBounded A :=
  hB.subset hAB

/-- **Exercise 1.6.3** (b) (p. 14): in `ℝⁿ` the sets of finite diameter are totally bounded. -/
theorem exercise_1_6_3_b {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Metric.ediam A ≠ ∞) : TotallyBounded A :=
  (Metric.isBounded_iff_ediam_ne_top.2 hA).isCompact_closure.totallyBounded.subset subset_closure

/-- **Exercise 1.6.4** 1. (p. 14): if there is an `(ε/3)`-net with `n` points, then an `ε`-separated
set has at most `n` points. -/
theorem exercise_1_6_4_1 {ε : ℝ≥0} (hε : 0 < ε) {S T : Set X} (hS : S.Finite)
    (h : IsNet (ε / 3 : ℝ≥0) S univ) (hT : T.Pairwise fun x y => (ε : ℝ≥0∞) ≤ edist x y) :
    T.Finite ∧ T.ncard ≤ S.ncard := by
  rw [isNet_iff_of_finite hS] at h
  choose f hf hd using fun x => h x (mem_univ x)
  have hinj : InjOn f T := fun x hx y hy hxy => by
    by_contra hne
    have h1 := hT hx hy hne
    have h2 : edist x y ≤ (ε / 3 : ℝ≥0) + (ε / 3 : ℝ≥0) :=
      (edist_triangle_right x y (f x)).trans (add_le_add (hd x) (hxy ▸ hd y))
    have h3 := h1.trans h2
    rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at h3
    have h4 : (0 : ℝ) < ε := hε
    push_cast at h3
    linarith
  have hm : MapsTo f T S := fun x _ => hf x
  exact ⟨hS.of_injOn hm hinj, ncard_le_ncard_of_injOn f hm hinj hS⟩

/-- **Exercise 1.6.4** 2. (p. 14): a maximal `ε`-separated set is an `ε`-net. -/
theorem exercise_1_6_4_2 {ε : ℝ≥0∞} {S : Set X}
    (hS : Maximal (fun S : Set X => S.Pairwise fun x y => ε ≤ edist x y) S) : IsNet ε S univ := by
  intro y _
  by_contra! h
  have hy : ∀ s ∈ S, ε < edist y s := fun s hs => h.trans_le (Metric.infEDist_le_edist_of_mem hs)
  have hins : (insert y S).Pairwise fun x y => ε ≤ edist x y := by
    refine hS.1.insert fun s hs _ => ⟨(hy s hs).le, ?_⟩
    rw [edist_comm]
    exact (hy s hs).le
  have hyS : y ∈ S := hS.2 hins (subset_insert y S) (mem_insert y S)
  have := hy y hyS
  rw [edist_self] at this
  exact not_lt_zero this

end Nets

/-! ### Compactness -/

section Compact

/-- **Theorem 1.6.5** (p. 14): equivalent definitions of compactness: open coverings, subsequences,
accumulation points, completeness together with total boundedness. -/
theorem theorem_1_6_5 (X : Type*) [EMetricSpace X] : List.TFAE [CompactSpace X,
    ∀ x : ℕ → X, ∃ (a : X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a),
    ∀ S : Set X, S.Infinite → ∃ a, AccPt a (𝓟 S),
    CompleteSpace X ∧ TotallyBounded (univ : Set X)] := by
  have h2 : (∀ x : ℕ → X, ∃ (a : X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a)) ↔
      IsSeqCompact (univ : Set X) := by simp [IsSeqCompact]
  tfae_have 1 ↔ 2 := by rw [h2, ← isCompact_univ_iff, isCompact_iff_isSeqCompact]
  tfae_have 2 ↔ 3 := by
    rw [h2, ← isCountablyCompact_iff_isSeqCompact,
      isCountablyCompact_iff_infinite_subset_has_accPt]
    simp
  tfae_have 1 ↔ 4 := by
    rw [← isCompact_univ_iff, isCompact_iff_totallyBounded_isComplete,
      ← completeSpace_iff_isComplete_univ, and_comm]
  tfae_finish

section Topological

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]

/-- **Proposition 1.6.6** (1) (p. 14): compact sets are closed. -/
theorem proposition_1_6_6_1 {S : Set X} (h : IsCompact S) : IsClosed S := h.isClosed

omit [T2Space X] in
/-- **Proposition 1.6.6** (2) (p. 14): closed subsets of a compact space are compact. -/
theorem proposition_1_6_6_2 [CompactSpace X] {S : Set X} (h : IsClosed S) : IsCompact S :=
  h.isCompact

/-- **Proposition 1.6.6** (3) (p. 14): a decreasing sequence of nonempty compact sets has a common
point. -/
theorem proposition_1_6_6_3 {A : ℕ → Set X} (hA : ∀ n, IsCompact (A n)) (hne : ∀ n, (A n).Nonempty)
    (hmono : ∀ n, A (n + 1) ⊆ A n) : (⋂ n, A n).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A hmono hne (hA 0)
    fun n => (hA n).isClosed

/-- **Proposition 1.6.6** (4) (p. 14): the compact subsets of `ℝⁿ` are the closed and bounded sets.
-/
theorem proposition_1_6_6_4 {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} :
    IsCompact S ↔ IsClosed S ∧ Bornology.IsBounded S :=
  Metric.isCompact_iff_isClosed_bounded

omit [T2Space X] [T2Space Y] in
/-- **Proposition 1.6.6** (5) (p. 14): continuous images of compact spaces are compact. -/
theorem proposition_1_6_6_5 [CompactSpace X] {f : X → Y} (hf : Continuous f) :
    IsCompact (range f) :=
  isCompact_range hf

omit [T2Space X] in
/-- **Proposition 1.6.6** (6) (p. 14): a bijective continuous map of a compact space is a
homeomorphism. -/
theorem proposition_1_6_6_6 [CompactSpace X] {f : X → Y} (hf : Continuous f)
    (hb : Function.Bijective f) : IsHomeomorph f :=
  isHomeomorph_iff_continuous_bijective.2 ⟨hf, hb⟩

omit [T2Space X] in
/-- **Proposition 1.6.6** (7) (p. 14): a continuous function on a nonempty compact space attains its
maximum and its minimum. -/
theorem proposition_1_6_6_7 [CompactSpace X] [Nonempty X] {f : X → ℝ} (hf : Continuous f) :
    (∃ x, ∀ y, f y ≤ f x) ∧ ∃ x, ∀ y, f x ≤ f y := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuousOn
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
  exact ⟨⟨x, fun z => hx (mem_univ z)⟩, y, fun z => hy (mem_univ z)⟩

end Topological

/-- **Definition 1.6.7** (p. 14): a metric space is boundedly compact if its closed bounded sets are
compact. A set is bounded if its diameter is finite. -/
def BoundedlyCompact (X : Type*) [EMetricSpace X] : Prop :=
  ∀ S : Set X, IsClosed S → Metric.ediam S ≠ ∞ → IsCompact S

/-- **Definition 1.6.7** (p. 14): for finite metrics the boundedly compact spaces are the proper
spaces of Mathlib. -/
theorem definition_1_6_7 {X : Type*} [MetricSpace X] : BoundedlyCompact X ↔ ProperSpace X := by
  constructor
  · intro h
    exact ⟨fun x r => h _ Metric.isClosed_closedBall
      (Metric.isBounded_iff_ediam_ne_top.1 Metric.isBounded_closedBall)⟩
  · intro _ S hS hd
    exact Metric.isCompact_of_isClosed_isBounded hS (Metric.isBounded_iff_ediam_ne_top.2 hd)

variable {X : Type*} [EMetricSpace X]

/-- **Exercise 1.6.8** (p. 15): a metric space is compact if and only if it is a union of a finite
number of compact subsets with finite metrics. -/
theorem exercise_1_6_8 : CompactSpace X ↔ ∃ (n : ℕ) (A : Fin n → Set X),
    (∀ i, IsCompact (A i) ∧ ∀ x ∈ A i, ∀ y ∈ A i, edist x y ≠ ∞) ∧ ⋃ i, A i = univ := by
  constructor
  · intro _
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X => Metric.eball x ∞)
      (fun x => Metric.isOpen_eball) fun x _ =>
        mem_iUnion.2 ⟨x, Metric.mem_eball_self ENNReal.zero_lt_top⟩
    refine ⟨t.card, fun i => Metric.eball (t.equivFin.symm i : X) ∞, fun i =>
      ⟨Metric.isClosed_eball_top.isCompact, fun x hx y hy => ?_⟩, ?_⟩
    · exact ((edist_triangle_right x y _).trans_lt (ENNReal.add_lt_top.2 ⟨hx, hy⟩)).ne
    · refine eq_univ_iff_forall.2 fun x => ?_
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ x))
      exact mem_iUnion.2 ⟨t.equivFin ⟨y, hy⟩, by simpa using hxy⟩
  · rintro ⟨n, A, hA, hU⟩
    exact isCompact_univ_iff.1 (hU ▸ isCompact_iUnion fun i => (hA i).1)

/-- **Exercise 1.6.9** 2. (p. 15): in a nonempty compact space there are two points at distance
`diam X`. -/
theorem exercise_1_6_9_2 [CompactSpace X] [Nonempty X] :
    ∃ x y : X, edist x y = Metric.ediam (univ : Set X) := by
  obtain ⟨p, -, hp⟩ := (isCompact_univ (X := X × X)).exists_isMaxOn univ_nonempty
    (f := fun p : X × X => edist p.1 p.2) continuous_edist.continuousOn
  exact ⟨p.1, p.2, le_antisymm (Metric.edist_le_ediam_of_mem (mem_univ _) (mem_univ _))
    (Metric.ediam_le fun x _ y _ => hp (mem_univ (x, y)))⟩

/-- **Exercise 1.6.9** 1. (p. 15): a compact space with a finite metric has finite diameter. -/
theorem exercise_1_6_9_1 [CompactSpace X] (h : ∀ x y : X, edist x y ≠ ∞) :
    Metric.ediam (univ : Set X) < ∞ := by
  cases isEmpty_or_nonempty X
  · simp [Set.eq_empty_of_isEmpty]
  · obtain ⟨x, y, hxy⟩ := exercise_1_6_9_2 (X := X)
    exact hxy ▸ (h x y).lt_top

/-- **Exercise 1.6.10** (p. 15): the distance between two subsets, the infimum of the distances
between their points. -/
noncomputable def setEDist (A B : Set X) : ℝ≥0∞ := ⨅ x ∈ A, ⨅ y ∈ B, edist x y

theorem setEDist_eq_iInf_infEDist (A B : Set X) : setEDist A B = ⨅ x ∈ A, Metric.infEDist x B := rfl

theorem setEDist_le {A B : Set X} {x y : X} (hx : x ∈ A) (hy : y ∈ B) : setEDist A B ≤ edist x y :=
  (iInf₂_le x hx).trans (iInf₂_le y hy)

/-- A nonempty compact set `A` has a point whose distance to `B` is `dist(A, B)`. -/
theorem exists_infEDist_eq_setEDist {A : Set X} (hA : IsCompact A) (hne : A.Nonempty) (B : Set X) :
    ∃ x ∈ A, Metric.infEDist x B = setEDist A B := by
  obtain ⟨x, hx, h⟩ := hA.exists_isMinOn hne (Metric.continuous_infEDist (s := B)).continuousOn
  exact ⟨x, hx, le_antisymm (le_iInf₂ fun y hy => h hy) (iInf₂_le x hx)⟩

/-- **Exercise 1.6.10** 1. (p. 15): the distance between nonempty compact sets is attained. -/
theorem exercise_1_6_10_1 {A B : Set X} (hA : IsCompact A) (hB : IsCompact B) (hA' : A.Nonempty)
    (hB' : B.Nonempty) : ∃ x ∈ A, ∃ y ∈ B, edist x y = setEDist A B := by
  obtain ⟨x, hx, h⟩ := exists_infEDist_eq_setEDist hA hA' B
  obtain ⟨y, hy, h'⟩ := hB.exists_infEDist_eq_edist hB' x
  exact ⟨x, hx, y, hy, h'.symm.trans h⟩

/-- **Exercise 1.6.10** 2. (p. 15): in `ℝⁿ` it is enough that `A` is compact and `B` is closed. -/
theorem exercise_1_6_10_2 {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : IsCompact A)
    (hB : IsClosed B) (hA' : A.Nonempty) (hB' : B.Nonempty) :
    ∃ x ∈ A, ∃ y ∈ B, edist x y = setEDist A B := by
  obtain ⟨x, hx, h⟩ := exists_infEDist_eq_setEDist hA hA' B
  obtain ⟨y, hy, h'⟩ := hB.exists_infDist_eq_dist hB' x
  refine ⟨x, hx, y, hy, Eq.trans ?_ h⟩
  rw [edist_dist, ← h', Metric.infDist, ENNReal.ofReal_toReal (Metric.infEDist_ne_top hB')]

/-- **Exercise 1.6.10** (p. 15), the warning: this distance does not satisfy the triangle
inequality: for `A = {0}`, `B = {0, 1}` and `C = {1}` in `ℝ` the distances of `A` and `B` and of `B`
and `C` are `0`, and the distance of `A` and `C` is `1`. -/
theorem exercise_1_6_10_warning : setEDist ({0} : Set ℝ) {0, 1} = 0 ∧
    setEDist ({0, 1} : Set ℝ) {1} = 0 ∧ setEDist ({0} : Set ℝ) {1} = 1 := by
  refine ⟨le_antisymm ?_ zero_le, le_antisymm ?_ zero_le, by simp [setEDist, edist_dist]⟩
  · exact (setEDist_le (x := (0 : ℝ)) (y := (0 : ℝ)) (by simp) (by simp)).trans (by simp)
  · exact (setEDist_le (x := (1 : ℝ)) (y := (1 : ℝ)) (by simp) (by simp)).trans (by simp)

/-- **Theorem 1.6.11** (p. 15), Lebesgue's lemma. -/
theorem theorem_1_6_11 [CompactSpace X] {ι : Type*} {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = univ) : ∃ ρ > 0, ∀ x, ∃ i, Metric.eball x ρ ⊆ U i := by
  obtain ⟨ρ, hρ, h⟩ := lebesgue_number_lemma_of_emetric isCompact_univ hU hcov.ge
  exact ⟨ρ, hρ, fun x => h x (mem_univ x)⟩

section Maps

variable {Y : Type*} [EMetricSpace Y]

/-- **Theorem 1.6.12** (p. 15): continuous maps of a compact space are uniformly continuous. -/
theorem theorem_1_6_12 [CompactSpace X] {f : X → Y} (hf : Continuous f) :
    ∀ ε > 0, ∃ δ > 0, ∀ x₁ x₂, edist x₁ x₂ < δ → edist (f x₁) (f x₂) < ε := by
  have h := EMetric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous hf)
  exact fun ε hε => by simpa using h ε hε

/-- **Exercise 1.6.13** (p. 15): a locally Lipschitz map from a compact space to a space with a
finite metric is Lipschitz. -/
theorem exercise_1_6_13 [CompactSpace X] {f : X → Y} (hY : ∀ y₁ y₂ : Y, edist y₁ y₂ ≠ ∞)
    (hf : LocallyLipschitz f) : ∃ C, LipschitzWith C f := by
  choose C U hU hC using hf
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (U x))
    (fun x => isOpen_interior) fun x _ => mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hU x)⟩
  obtain ⟨δ, hδ0, hδ⟩ := theorem_1_6_11 (U := fun x : t => interior (U x))
    (fun x => isOpen_interior) (eq_univ_iff_forall.2 fun x => by
      obtain ⟨y, hy, h⟩ := mem_iUnion₂.1 (ht (mem_univ x))
      exact mem_iUnion.2 ⟨⟨y, hy⟩, h⟩)
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x =>
    (hC x).continuousOn.continuousAt (hU x)
  have hD : Metric.ediam (range f) ≠ ∞ := by
    have := isCompact_iff_compactSpace.1 (isCompact_range hcont)
    have h := exercise_1_6_9_1 (X := range f) fun x y => hY x y
    have h1 := isometry_subtype_coe.ediam_image (univ : Set (range f))
    rw [image_univ, Subtype.range_coe] at h1
    exact h1 ▸ h.ne
  obtain ⟨δ', hδ'0, hδ'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ0
  have hδ'0 : 0 < δ' := by exact_mod_cast hδ'0
  refine ⟨t.sup C + (Metric.ediam (range f)).toNNReal / δ', fun x y => ?_⟩
  rcases lt_or_ge (edist x y) δ' with h | h
  · obtain ⟨i, hi⟩ := hδ x
    have hx := interior_subset (hi (Metric.mem_eball_self hδ0))
    have hy := interior_subset (hi (Metric.mem_eball'.2 (h.trans hδ')))
    refine (hC i hx hy).trans ?_
    gcongr
    exact (Finset.le_sup (f := C) i.2).trans le_self_add
  · calc edist (f x) (f y) ≤ Metric.ediam (range f) :=
          Metric.edist_le_ediam_of_mem (mem_range_self x) (mem_range_self y)
      _ = (((Metric.ediam (range f)).toNNReal / δ' : ℝ≥0) : ℝ≥0∞) * δ' := by
          rw [← ENNReal.coe_mul, div_mul_cancel₀ _ hδ'0.ne', ENNReal.coe_toNNReal hD]
      _ ≤ _ := by
          gcongr
          exact le_add_self

/-- **Exercise 1.6.13** (p. 15): the metric of the target space has to be finite: the space `{0, 1}`
is compact, and the identity to the space with the same points at distance `∞` is locally Lipschitz
and not Lipschitz. -/
theorem exercise_1_6_13_example :
    ∃ (X Y : Type) (_ : MetricSpace X) (_ : EMetricSpace Y) (f : X → Y),
      CompactSpace X ∧ LocallyLipschitz f ∧ ¬∃ C, LipschitzWith C f := by
  obtain ⟨m, hm⟩ := exists_eMetricSpace (fun x y : ({0, 1} : Set ℝ) => if x = y then 0 else ∞)
    (fun x y => by simp) (fun x y => by simp only [eq_comm]) fun x y z => by
      by_cases h1 : x = y
      · subst h1; simp
      · simp [h1]
  have hfin : Finite ({0, 1} : Set ℝ) := (toFinite {0, 1})
  refine ⟨({0, 1} : Set ℝ), ({0, 1} : Set ℝ), inferInstance, m, id, inferInstance, fun x => ?_, ?_⟩
  · refine ⟨0, {x}, mem_nhds_discrete.2 rfl, ?_⟩
    rintro a rfl b rfl
    simp [hm]
  · rintro ⟨C, hC⟩
    have h1 := hC ⟨0, by simp⟩ ⟨1, by simp⟩
    rw [show m.edist (id _) (id _) = _ from hm _ _] at h1
    simp [edist_dist, ENNReal.mul_eq_top] at h1

end Maps

/-! ### Isometries of compact spaces -/

/-- **Theorem 1.6.14** (p. 16): a distance-preserving map of a compact space to itself is
surjective.
-/
theorem theorem_1_6_14 [CompactSpace X] {f : X → X} (hf : ∀ x y, edist (f x) (f y) = edist x y) :
    range f = univ :=
  (Isometry.surjective_of_compactSpace hf).range_eq

/-- **Theorem 1.6.15** (2) (p. 16): a map of a compact space to itself that does not decrease
distances is an isometry onto the space. -/
theorem theorem_1_6_15_2 [CompactSpace X] {f : X → X} (hf : ∀ x y, edist x y ≤ edist (f x) (f y)) :
    Isometry f ∧ Function.Surjective f :=
  TopComb.HausdorffDimension.isometry_of_edist_le hf

/-- **Theorem 1.6.15** (1) (p. 16): a nonexpanding surjective map of a compact space to itself is an
isometry. -/
theorem theorem_1_6_15_1 [CompactSpace X] {f : X → X} (hf : ∀ x y, edist (f x) (f y) ≤ edist x y)
    (hs : Function.Surjective f) : Isometry f ∧ Function.Bijective f := by
  obtain ⟨g, hg⟩ := hs.hasRightInverse
  obtain ⟨h1, h2⟩ := theorem_1_6_15_2 (f := g) fun x y => by
    simpa only [hg x, hg y] using hf (g x) (g y)
  have h : Isometry f := fun x y => by
    obtain ⟨x, rfl⟩ := h2 x
    obtain ⟨y, rfl⟩ := h2 y
    rw [hg, hg, h1.edist_eq]
  exact ⟨h, h.injective, hs⟩

end Compact

end MetricGeometry
