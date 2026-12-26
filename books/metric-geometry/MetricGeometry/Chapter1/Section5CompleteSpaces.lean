module

public import MetricGeometry.Chapter1.Section4LipschitzMaps
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# Chapter 1, Section 5: complete spaces

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 1.5, pp. 10–13.

The spaces have distances in `[0, ∞]`. For the completion this needs a construction, because the
completion in Mathlib has a metric only if the distances are finite: `X` is embedded isometrically
into a space of functions with the supremum distance, `exists_isometry_uniformFun`.
-/

@[expose] public section

open Set Filter
open scoped ENNReal NNReal Topology UniformConvergence

universe u

namespace MetricGeometry

/-! ### Cauchy sequences and completeness -/

section Complete

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]

/-- **Definition 1.5.1** (p. 10): Cauchy sequences. -/
theorem definition_1_5_1 {x : ℕ → X} :
    CauchySeq x ↔ ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, edist (x n) (x m) < ε :=
  EMetric.cauchySeq_iff

/-- **Definition 1.5.1** (p. 10): a space is complete if every Cauchy sequence in it has a limit. -/
theorem definition_1_5_1_complete :
    CompleteSpace X ↔ ∀ x : ℕ → X, CauchySeq x → ∃ a, Tendsto x atTop (𝓝 a) :=
  ⟨fun _ _ hx => cauchySeq_tendsto_of_complete hx, EMetric.complete_of_cauchySeq_tendsto⟩

/-- **Exercise 1.5.2** (p. 10): completeness is preserved by a bi-Lipschitz homeomorphism. -/
theorem exercise_1_5_2 {f : X → Y} {K₁ K₂ : ℝ≥0} (hf : BiLipschitzWith K₁ K₂ f)
    (hs : Function.Surjective f) : CompleteSpace X ↔ CompleteSpace Y :=
  ((Equiv.ofBijective f ⟨hf.1.injective, hs⟩).isUniformEmbedding
    hf.2.uniformContinuous (hf.1.to_rightInverse
      (Equiv.ofBijective f ⟨hf.1.injective, hs⟩).right_inv
        |>.uniformContinuous)).completeSpace_congr hs

/-- **Exercise 1.5.2** (p. 10): Lipschitz equivalent metrics share completeness. -/
theorem exercise_1_5_2_equivalent {X : Type*} (m₁ m₂ : EMetricSpace X)
    (h : LipschitzEquivalent m₁.edist m₂.edist) :
    @CompleteSpace X m₁.toUniformSpace ↔ @CompleteSpace X m₂.toUniformSpace := by
  obtain ⟨a, b, -, -, h1, h2⟩ := h.exists_le
  exact @exercise_1_5_2 X X m₁ m₂ id a b ⟨h1, h2⟩ Function.surjective_id

/-- **Exercise 1.5.3** (p. 11): completeness is not a topological property: the line is complete and
homeomorphic to an open interval, which is not complete. -/
theorem exercise_1_5_3 : ∃ (X Y : Type) (_ : MetricSpace X) (_ : MetricSpace Y),
    Nonempty (X ≃ₜ Y) ∧ CompleteSpace X ∧ ¬CompleteSpace Y := by
  refine ⟨ℝ, Metric.ball (0 : ℝ) 1, inferInstance, inferInstance, ⟨Homeomorph.unitBall⟩,
    inferInstance, fun h => ?_⟩
  have h1 : IsClosed (Metric.ball (0 : ℝ) 1) := (completeSpace_coe_iff_isComplete.1 h).isClosed
  have h2 := h1.closure_eq
  rw [closure_ball _ one_ne_zero] at h2
  have h3 : (1 : ℝ) ∈ Metric.closedBall (0 : ℝ) 1 := by simp
  rw [h2] at h3
  simp at h3

/-- **Exercise 1.5.4** (p. 11): a metric space is complete if and only if every decreasing sequence
of nonempty closed subsets whose diameters tend to `0` has a common point. -/
theorem exercise_1_5_4 : CompleteSpace X ↔ ∀ A : ℕ → Set X, (∀ n, IsClosed (A n)) →
    (∀ n, (A n).Nonempty) → (∀ n, A (n + 1) ⊆ A n) →
      Tendsto (fun n => Metric.ediam (A n)) atTop (𝓝 0) → (⋂ n, A n).Nonempty := by
  constructor
  · intro _ A hA hne hmono hdiam
    have hanti : Antitone A := antitone_nat_of_succ_le hmono
    choose x hx using hne
    have hc : CauchySeq x := by
      refine definition_1_5_1.2 fun ε hε => ?_
      obtain ⟨n₀, hn₀⟩ := (hdiam.eventually_lt_const hε).exists
      exact ⟨n₀, fun n hn m hm => (Metric.edist_le_ediam_of_mem (hanti hn (hx n))
        (hanti hm (hx m))).trans_lt hn₀⟩
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨a, mem_iInter.2 fun n => (hA n).mem_of_tendsto ha ?_⟩
    filter_upwards [eventually_ge_atTop n] with m hm using hanti hm (hx m)
  · refine fun h => definition_1_5_1_complete.2 fun x hx => ?_
    have h1 : Tendsto (fun n => Metric.ediam (closure (x '' Ici n))) atTop (𝓝 0) := by
      refine ENNReal.tendsto_atTop_zero.2 fun ε hε => ?_
      obtain ⟨n₀, hn₀⟩ := definition_1_5_1.1 hx ε hε
      refine ⟨n₀, fun n hn => ?_⟩
      rw [Metric.ediam_closure]
      refine Metric.ediam_le ?_
      rintro _ ⟨k, hk, rfl⟩ _ ⟨m, hm, rfl⟩
      exact (hn₀ k (le_trans hn hk) m (le_trans hn hm)).le
    obtain ⟨a, ha⟩ := h (fun n => closure (x '' Ici n)) (fun n => isClosed_closure)
      (fun n => ⟨x n, subset_closure (mem_image_of_mem _ self_mem_Ici)⟩)
      (fun n => closure_mono (image_mono (Ici_subset_Ici.2 n.le_succ))) h1
    refine ⟨a, tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds h1 (fun _ => zero_le) fun n => ?_)⟩
    exact Metric.edist_le_ediam_of_mem (subset_closure (mem_image_of_mem _ self_mem_Ici))
      (mem_iInter.1 ha n)

/-- **Exercise 1.5.4** (p. 11): the assumption on the diameters is essential: in `ℝ` the closed sets
`[n, ∞)` have no common point. -/
theorem exercise_1_5_4_example : (∀ n : ℕ, IsClosed (Ici (n : ℝ)) ∧ (Ici (n : ℝ)).Nonempty ∧
    Ici ((n + 1 : ℕ) : ℝ) ⊆ Ici (n : ℝ)) ∧ ⋂ n : ℕ, Ici (n : ℝ) = ∅ := by
  refine ⟨fun n => ⟨isClosed_Ici, nonempty_Ici, Ici_subset_Ici.2 (by simp)⟩, ?_⟩
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt x
  exact hn.not_ge (mem_iInter.1 hx n)

/-- **Proposition 1.5.5** (1) (p. 11): a complete subspace is closed. -/
theorem proposition_1_5_5_1 {A : Set X} (h : CompleteSpace A) : IsClosed A :=
  (completeSpace_coe_iff_isComplete.1 h).isClosed

/-- **Proposition 1.5.5** (2) (p. 11): a closed subset of a complete space is complete. -/
theorem proposition_1_5_5_2 [CompleteSpace X] {A : Set X} (h : IsClosed A) : CompleteSpace A :=
  h.completeSpace_coe

/-- **Exercise 1.5.6** (a) (p. 11): a Cauchy sequence with a converging subsequence converges. -/
theorem exercise_1_5_6_a {x : ℕ → X} (hx : CauchySeq x) {φ : ℕ → ℕ} (hφ : StrictMono φ) {a : X}
    (h : Tendsto (x ∘ φ) atTop (𝓝 a)) : Tendsto x atTop (𝓝 a) :=
  tendsto_nhds_of_cauchySeq_of_subseq hx hφ.tendsto_atTop h

/-- **Exercise 1.5.6** (b) (p. 11): for positive numbers `εₙ` a Cauchy sequence has a subsequence
`yₙ` with `|yₙ yₙ₊₁| < εₙ` for all `n`. -/
theorem exercise_1_5_6_b {x : ℕ → X} (hx : CauchySeq x) {ε : ℕ → ℝ≥0∞} (hε : ∀ n, 0 < ε n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, edist (x (φ n)) (x (φ (n + 1))) < ε n := by
  choose N hN using fun n => definition_1_5_1.1 hx (ε n) (hε n)
  obtain ⟨φ, hφ, h⟩ := extraction_forall_of_eventually fun n => eventually_ge_atTop (N n)
  exact ⟨φ, hφ, fun n => hN n _ (h n) _ ((h n).trans (hφ n.lt_succ_self).le)⟩

/-- **Exercise 1.5.7** (p. 11): if the sum of the distances `|xₙ xₙ₊₁|` is finite, then the sequence
is a Cauchy sequence. -/
theorem exercise_1_5_7 {x : ℕ → X} (h : ∑' n, edist (x n) (x (n + 1)) ≠ ∞) : CauchySeq x :=
  cauchySeq_of_edist_le_of_tsum_ne_top _ (fun _ => le_rfl) h

/-- **Exercise 1.5.8** (p. 11), the fixed-point theorem: a contraction of a nonempty complete space
with a finite metric has a unique fixed point. -/
theorem exercise_1_5_8 {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) {f : X → X} (hf : ∀ x y, dist (f x) (f y) ≤ c * dist x y) :
    ∃! x₀, f x₀ = x₀ := by
  have h : ContractingWith ⟨c, hc0.le⟩ f :=
    ⟨by exact_mod_cast hc1, LipschitzWith.of_dist_le_mul hf⟩
  exact ⟨h.fixedPoint f, h.fixedPoint_isFixedPt, fun x hx => h.fixedPoint_unique hx⟩

/-- **Exercise 1.5.8** (p. 11) for distances in `[0, ∞]`: a contraction has a fixed point if some
point has a finite distance to its image, and the fixed point is unique in the set of points at
finite distance from it. -/
theorem exercise_1_5_8_infinite [CompleteSpace X] {c : ℝ≥0} (hc1 : c < 1) {f : X → X}
    (hf : ∀ x y, edist (f x) (f y) ≤ c * edist x y) :
    (∀ x, edist x (f x) ≠ ∞ → ∃ x₀, f x₀ = x₀ ∧ edist x x₀ ≠ ∞) ∧
      ∀ x y, f x = x → f y = y → edist x y ≠ ∞ → x = y := by
  have h : ContractingWith c f := ⟨hc1, hf⟩
  refine ⟨fun x hx => ?_, fun x y hx hy hxy => ?_⟩
  · exact ⟨h.efixedPoint f x hx, h.efixedPoint_isFixedPt hx, (h.edist_efixedPoint_lt_top hx).ne⟩
  · exact (h.eq_or_edist_eq_top_of_fixedPoints hx hy).resolve_right hxy

/-- **Exercise 1.5.8** (p. 11): if infinite distances are allowed, then both existence and
uniqueness can fail. The space of two points at distance `∞` is complete, all its self-maps satisfy
the inequality for `0 < c < 1`, the exchange of the points has no fixed point and the identity has
two. -/
theorem exercise_1_5_8_example : ∃ m : EMetricSpace Bool, @CompleteSpace Bool m.toUniformSpace ∧
    (∀ (f : Bool → Bool) (c : ℝ≥0), 0 < c → ∀ x y, m.edist (f x) (f y) ≤ c * m.edist x y) ∧
      ¬∃ x, Bool.not x = x := by
  obtain ⟨m, hm⟩ := exists_eMetricSpace (fun x y : Bool => if x = y then 0 else ∞)
    (fun x y => by simp) (fun x y => by simp only [eq_comm]) fun x y z => by
      by_cases h1 : x = y
      · subst h1; simp
      · simp [h1]
  refine ⟨m, ?_, fun f c hc x y => ?_, by simp⟩
  · exact @definition_1_5_1_complete Bool m |>.2 fun x hx => by
      obtain ⟨n₀, h⟩ := (@definition_1_5_1 Bool m x).1 hx 1 one_pos
      refine ⟨x n₀, fun U hU => mem_map.2 ?_⟩
      have hx₀ : x n₀ ∈ U := @mem_of_mem_nhds _ m.toUniformSpace.toTopologicalSpace _ _ hU
      suffices ∀ᶠ n in atTop, x n = x n₀ by
        filter_upwards [this] with n hn
        rwa [mem_preimage, hn]
      filter_upwards [eventually_ge_atTop n₀] with n hn
      by_contra hne
      have h1 := h n hn n₀ le_rfl
      rw [show edist (x n) (x n₀) = _ from hm _ _, ite_eq_right hne] at h1
      exact not_top_lt h1
  · rw [hm, hm]
    by_cases h : x = y
    · simp [h]
    · rw [ite_eq_right h, ENNReal.mul_top (by exact_mod_cast hc.ne')]
      exact le_top

end Complete

/-! ### Extension from dense subsets -/

section Extension

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y] [CompleteSpace Y]

/-- A uniformly continuous map from a space that is densely and isometrically contained in `X` has a
continuous extension. -/
theorem exists_continuous_extension {Z : Type*} [EMetricSpace Z] {i : Z → X} (hi : Isometry i)
    (hd : DenseRange i) {f : Z → Y} (hf : UniformContinuous f) :
    ∃ g : X → Y, Continuous g ∧ ∀ z, g (i z) = f z :=
  ⟨_, (uniformContinuous_uniformly_extend hi.isUniformInducing hd hf).continuous,
    fun z => uniformly_extend_of_ind hi.isUniformInducing hd hf z⟩

/-- **Proposition 1.5.9** (p. 11): a Lipschitz map from a dense subset of `X` to a complete space
has a unique continuous extension to `X`; it is Lipschitz with the same dilatation. -/
theorem proposition_1_5_9 {A : Set X} (hA : Dense A) {f : A → Y} (hf : dil f < ∞) :
    (∃! g : X → Y, Continuous g ∧ ∀ x : A, g x = f x) ∧
      ∀ g : X → Y, Continuous g → (∀ x : A, g x = f x) → dil g = dil f := by
  obtain ⟨C, hC⟩ := definition_1_4_1.2.2 hf
  have hex : ∃ g : X → Y, Continuous g ∧ ∀ x : A, g x = f x :=
    exists_continuous_extension isometry_subtype_coe hA.denseRange_val hC.uniformContinuous
  obtain ⟨g, hg, hgf⟩ := hex
  refine ⟨⟨g, ⟨hg, hgf⟩, fun g' ⟨hg', hgf'⟩ => hg'.ext_on hA hg fun x hx => ?_⟩,
    fun g hg hgf => le_antisymm ?_ ?_⟩
  · rw [hgf' ⟨x, hx⟩, hgf ⟨x, hx⟩]
  · refine le_iInf₂ fun C hC => dil_le ?_
    refine lipschitzOnWith_univ.1 ?_
    rw [← hA.closure_eq]
    refine LipschitzOnWith.closure hg.continuousOn fun x hx y hy => ?_
    rw [hgf ⟨x, hx⟩, hgf ⟨y, hy⟩]
    exact hC ⟨x, hx⟩ ⟨y, hy⟩
  · refine le_iInf₂ fun C hC => dil_le fun x y => ?_
    rw [← hgf, ← hgf]
    exact hC x y

end Extension

/-! ### Completion -/

/-- Every metric space with distances in `[0, ∞]` embeds isometrically into a complete space, a
space of functions with the supremum distance. To `x` belongs the function on `X × ℕ` that is
`n + |xz|` at `(z, n)` if `|xz|` is finite, and `0` otherwise. -/
theorem exists_isometry_uniformFun (X : Type*) [EMetricSpace X] :
    ∃ F : X → ((X × ℕ) →ᵤ ℝ), Isometry F := by
  classical
  let F (x : X) : (X × ℕ) → ℝ := fun p => if edist x p.1 = ∞ then 0 else p.2 + (edist x p.1).toReal
  refine ⟨fun x => UniformFun.ofFun (F x), fun x y => ?_⟩
  rw [UniformFun.edist_def]
  simp only [UniformFun.toFun_ofFun]
  rcases eq_or_ne (edist x y) ∞ with h | h
  · rw [h]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge r
    refine le_trans ?_ (le_iSup _ (x, n))
    have h1 : F x (x, n) = n := by simp [F]
    have h2 : F y (x, n) = 0 := by simp [F, edist_comm y x, h]
    rw [h1, h2, edist_dist, Real.dist_eq, sub_zero, Nat.abs_cast, ENNReal.ofReal_natCast]
    exact_mod_cast hn
  · have hfin (z : X) : edist x z = ∞ ↔ edist y z = ∞ := by
      constructor
      · intro hz
        by_contra hz'
        exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, hz'⟩) (edist_triangle x y z) hz
      · intro hz
        by_contra hz'
        rw [edist_comm] at h
        exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, hz'⟩) (edist_triangle y x z) hz
    refine le_antisymm (iSup_le fun p => ?_) ?_
    · by_cases hz : edist x p.1 = ∞
      · simp [F, hz, (hfin p.1).1 hz]
      · have hz' : ¬edist y p.1 = ∞ := fun h' => hz ((hfin p.1).2 h')
        simp only [F, hz, hz', ite_false]
        rw [edist_dist, Real.dist_eq, ENNReal.ofReal_le_iff_le_toReal h, abs_le]
        have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h, hz'⟩) (edist_triangle x y p.1)
        have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h, hz⟩)
          ((edist_triangle y x p.1).trans_eq (by rw [edist_comm y x]))
        rw [ENNReal.toReal_add h hz'] at h1
        rw [ENNReal.toReal_add h hz] at h2
        constructor <;> linarith
    · refine le_trans (le_of_eq ?_) (le_iSup _ (y, 0))
      simp [F, h, edist_dist]

/-- **Theorem 1.5.10** (p. 12), existence: every metric space `X` is, up to isometry, a dense
subspace of a complete metric space. -/
theorem theorem_1_5_10_exists (X : Type u) [EMetricSpace X] :
    ∃ (X' : Type u) (_ : EMetricSpace X') (i : X → X'), CompleteSpace X' ∧ Isometry i ∧
      DenseRange i := by
  obtain ⟨F, hF⟩ := exists_isometry_uniformFun X
  refine ⟨closure (range F), inferInstance, fun x => ⟨F x, subset_closure (mem_range_self x)⟩,
    isClosed_closure.completeSpace_coe, fun x y => hF x y, ?_⟩
  rw [DenseRange, dense_iff_closure_eq, eq_univ_iff_forall]
  rintro ⟨y, hy⟩
  rw [closure_subtype, ← range_comp]
  exact hy

/-- **Theorem 1.5.10** (p. 12), uniqueness: for two complete spaces that contain `X` as a dense
subspace there is a unique isometry that is the identity on `X`. -/
theorem theorem_1_5_10_unique {X X₁ X₂ : Type*} [EMetricSpace X] [EMetricSpace X₁]
    [EMetricSpace X₂] [CompleteSpace X₁] [CompleteSpace X₂] {i₁ : X → X₁} {i₂ : X → X₂}
    (h₁ : Isometry i₁) (h₂ : Isometry i₂) (hd₁ : DenseRange i₁) (hd₂ : DenseRange i₂) :
    ∃! e : X₁ ≃ᵢ X₂, ∀ x, e (i₁ x) = i₂ x := by
  obtain ⟨g, hg, hgi⟩ := exists_continuous_extension h₁ hd₁ h₂.uniformContinuous
  obtain ⟨g', hg', hgi'⟩ := exists_continuous_extension h₂ hd₂ h₁.uniformContinuous
  have h1 : g' ∘ g = id := hd₁.equalizer (hg'.comp hg) continuous_id (by
    ext x
    simp [hgi, hgi'])
  have h2 : g ∘ g' = id := hd₂.equalizer (hg.comp hg') continuous_id (by
    ext x
    simp [hgi, hgi'])
  have hiso : Isometry g := fun x y => by
    have hc : (fun p : X₁ × X₁ => edist (g p.1) (g p.2)) = fun p => edist p.1 p.2 := by
      refine (hd₁.prodMap hd₁).equalizer (by fun_prop) continuous_edist ?_
      ext p
      simp only [Function.comp, Prod.map_fst, Prod.map_snd, hgi, h₁.edist_eq, h₂.edist_eq]
    exact congrFun hc (x, y)
  refine ⟨⟨⟨g, g', congrFun h1, congrFun h2⟩, hiso⟩, hgi, fun e he => ?_⟩
  refine IsometryEquiv.ext fun x => congrFun (hd₁.equalizer e.continuous hg ?_) x
  ext x
  exact (he x).trans (hgi x).symm

/-- **Definition 1.5.11** (p. 12): the completion. For spaces with finite distances the completion
of Mathlib has the properties of Theorem 1.5.10. -/
theorem definition_1_5_11 (X : Type*) [MetricSpace X] :
    CompleteSpace (UniformSpace.Completion X) ∧
      Isometry ((↑) : X → UniformSpace.Completion X) ∧
        DenseRange ((↑) : X → UniformSpace.Completion X) :=
  ⟨inferInstance, UniformSpace.Completion.coe_isometry, UniformSpace.Completion.denseRange_coe⟩

/-! ### Baire's theorem -/

/-- **Definition 1.5.12** (p. 13): a set is nowhere dense if its closure has empty interior;
equivalently, the interior of its complement is dense. -/
theorem definition_1_5_12 {X : Type*} [TopologicalSpace X] {A : Set X} :
    (IsNowhereDense A ↔ interior (closure A) = ∅) ∧
      (IsNowhereDense A ↔ Dense (interior Aᶜ)) := by
  refine ⟨Iff.rfl, ?_⟩
  rw [interior_compl, ← interior_eq_empty_iff_dense_compl]
  rfl

/-- **Definition 1.5.12** (p. 13), in a metric space: a set `A` is nowhere dense if and only if
every nonempty open set contains a ball that does not meet `A`. -/
theorem definition_1_5_12_ball {X : Type*} [EMetricSpace X] {A : Set X} :
    IsNowhereDense A ↔ ∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ x, ∃ r > 0, Metric.eball x r ⊆ U ∧ Disjoint (Metric.eball x r) A := by
  rw [definition_1_5_12.2]
  constructor
  · intro h U hU hne
    obtain ⟨x, hxU, hxA⟩ := h.inter_open_nonempty U hU hne
    obtain ⟨r, hr, hball⟩ := EMetric.isOpen_iff.1 (hU.inter isOpen_interior) x ⟨hxU, hxA⟩
    exact ⟨x, r, hr, hball.trans inter_subset_left, disjoint_left.2 fun y hy =>
      interior_subset (hball hy).2⟩
  · intro h
    refine dense_iff_inter_open.2 fun U hU hne => ?_
    obtain ⟨x, r, hr, h1, h2⟩ := h U hU hne
    have hx : x ∈ Metric.eball x r := Metric.mem_eball_self hr
    exact ⟨x, h1 hx, mem_interior.2 ⟨_, h2.subset_compl_right, Metric.isOpen_eball, hx⟩⟩

section Baire

variable {X : Type*} [EMetricSpace X] [CompleteSpace X]

/-- **Theorem 1.5.13** (p. 13), Baire's theorem: in a complete metric space the complement of a
union of countably many nowhere dense sets is dense. -/
theorem theorem_1_5_13 {A : ℕ → Set X} (hA : ∀ n, IsNowhereDense (A n)) : Dense (⋃ n, A n)ᶜ := by
  have h := dense_iInter_of_isOpen_nat (f := fun n => interior (A n)ᶜ) (fun n => isOpen_interior)
    fun n => definition_1_5_12.2.1 (hA n)
  rw [compl_iUnion]
  exact h.mono (iInter_mono fun n => interior_subset)

/-- **Theorem 1.5.13** (p. 13): a nonempty complete metric space is not covered by countably many
nowhere dense sets. -/
theorem theorem_1_5_13_cover [Nonempty X] {A : ℕ → Set X} (hA : ∀ n, IsNowhereDense (A n)) :
    ⋃ n, A n ≠ univ := by
  obtain ⟨x, hx⟩ := (theorem_1_5_13 hA).nonempty
  exact fun h => hx (h ▸ mem_univ x)

/-- **Remark 1.5.14** (p. 13): in a complete space the intersection of countably many sets whose
interiors are dense is dense. -/
theorem remark_1_5_14 {A : ℕ → Set X} (hA : ∀ n, Dense (interior (A n))) : Dense (⋂ n, A n) :=
  (dense_iInter_of_isOpen_nat (fun _ => isOpen_interior) hA).mono
    (iInter_mono fun _ => interior_subset)

end Baire

/-- **Remark 1.5.15** (p. 13): a union of countably many nowhere dense sets need not be nowhere
dense: the set `ℚ ⊆ ℝ` is a countable union of points and it is dense. -/
theorem remark_1_5_15 : (∀ q : ℚ, IsNowhereDense ({(q : ℝ)} : Set ℝ)) ∧
    range ((↑) : ℚ → ℝ) = ⋃ q : ℚ, {(q : ℝ)} ∧ ¬IsNowhereDense (range ((↑) : ℚ → ℝ)) := by
  refine ⟨fun q => ?_, (iUnion_singleton_eq_range _).symm, fun h => ?_⟩
  · rw [definition_1_5_12.1, closure_singleton]
    exact interior_singleton _
  · rw [definition_1_5_12.1, Rat.denseRange_cast.closure_range, interior_univ] at h
    exact empty_ne_univ h.symm

end MetricGeometry
