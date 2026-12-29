module

public import TopComb.MetricThickening.Vietoris.ScaleSelection
public import TopComb.MetricThickening.RealizationComplex
public import TopComb.Simplicial.StraightLine
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Topology.Order.Lattice

@[expose] public section

/-!
# Approximation of a map into the measures by a map into the realization

Let `X` be a metric space, `K` a simplicial complex on `X`, and `F` a continuous map from a
topological space `T` to the finitely supported probability measures on `X`. From a scale selection
`(φ_i)` for `F` and `θ` (`TopComb.ScaleSelection`) two maps are constructed
(`TopComb.ScaleSelection.exists_approximation`).

* `R(t)` is the measure `F t` reweighted by `x ↦ min_i (1 - φ_i(t) (1 - h_i(x)))`.
* For every finite set `s` of indices whose functions are positive at a common point `t_s` let `y_s`
  be the measure `F t_s` reweighted by `min_{i ∈ s} h_i`. Then `G(t) = ∑_s g_s(t) y_s`, where
  `g_s(t)` is the length of the interval of all `r ≥ 0` with `{i | φ_i(t) > r} = s`.

The map `G` is continuous for the weak topology of the realization of `K`. If `φ_i(t) = 1`, then
`h_i` is positive on the supports of `R(t)` and `G(t)`, so these lie in a common face. With
`e(ν) = ∫ (1 + d(x, x₀)) dν(x)`, the distances of `G(t)` and `R(t)` to `F t` are at most
`13 θ(t) e(F t)` and `3 θ(t) e(F t)`.

The lengths `g_s` are studied for an arbitrary finite family of nonnegative numbers
(`TopComb.levelLength`); their sum is the maximum of the family (`TopComb.sum_levelLength`).

Source: new; see `new-results/metric-thickenings`.
-/

noncomputable section

open Set Filter Topology Function
open scoped NNReal

universe u

namespace TopComb

/-! ### Superlevel sets of a finite family of numbers -/

section LevelLength

variable {ι : Type*} [DecidableEq ι]

/-- The length `max (0, min_{i ∈ s} φ_i - max_{i ∈ J ∖ s} φ_i)` of the interval of all `r ≥ 0` with
`{i ∈ J | φ_i > r} = s`, for `s ⊆ J`. It is zero for the empty set `s`. -/
def levelLength (φ : ι → ℝ≥0) (J s : Finset ι) : ℝ≥0 :=
  if hs : s.Nonempty then s.inf' hs φ - (J \ s).sup φ else 0

variable {φ : ι → ℝ≥0} {J J' s : Finset ι}

theorem levelLength_pos_iff :
    0 < levelLength φ J s ↔ ∃ hs : s.Nonempty, (J \ s).sup φ < s.inf' hs φ := by
  unfold levelLength
  split_ifs with hs
  · simp [hs]
  · simp [hs]

theorem levelLength_eq_zero_of_le {i j : ι} (hi : i ∈ s) (hj : j ∈ J \ s) (h : φ i ≤ φ j) :
    levelLength φ J s = 0 := by
  by_contra h0
  obtain ⟨hs, h1⟩ := levelLength_pos_iff.1 (pos_iff_ne_zero.2 h0)
  exact (((Finset.inf'_le φ hi).trans h).trans (Finset.le_sup hj)).not_gt h1

/-- If the length of `s` is positive, then all numbers with index in `s` are positive. -/
theorem pos_of_levelLength_pos (h : 0 < levelLength φ J s) : ∀ i ∈ s, 0 < φ i := by
  obtain ⟨hs, h1⟩ := levelLength_pos_iff.1 h
  exact fun i hi => (pos_of_gt h1).trans_le (Finset.inf'_le φ hi)

/-- If the length of `s` is positive, then `s` contains every index of a maximal number. -/
theorem mem_of_levelLength_pos (h : 0 < levelLength φ J s) {i : ι} (hi : i ∈ J)
    (hmax : ∀ j, φ j ≤ φ i) : i ∈ s := by
  by_contra his
  obtain ⟨⟨j, hj⟩, -⟩ := levelLength_pos_iff.1 h
  exact h.ne' (levelLength_eq_zero_of_le hj (Finset.mem_sdiff.2 ⟨hi, his⟩) (hmax j))

/-- The lengths do not change if indices of vanishing numbers are added. -/
theorem levelLength_congr (hJ : J ⊆ J') (h : ∀ i ∈ J', i ∉ J → φ i = 0) :
    levelLength φ J' s = levelLength φ J s := by
  have h1 : (J' \ s).sup φ = (J \ s).sup φ := by
    refine le_antisymm (Finset.sup_le fun i hi => ?_) (Finset.sup_mono (Finset.sdiff_subset_sdiff hJ
      subset_rfl))
    rw [Finset.mem_sdiff] at hi
    by_cases hiJ : i ∈ J
    · exact Finset.le_sup (Finset.mem_sdiff.2 ⟨hiJ, hi.2⟩)
    · rw [h i hi.1 hiJ]
      exact zero_le
  simp only [levelLength, h1]

/-- Sums over the subsets do not change if indices of vanishing numbers are added. -/
theorem sum_levelLength_mul_congr (hJ : J ⊆ J') (h : ∀ i ∈ J', i ∉ J → φ i = 0)
    (f : Finset ι → ℝ) :
    ∑ s ∈ J'.powerset, (levelLength φ J' s : ℝ) * f s =
      ∑ s ∈ J.powerset, (levelLength φ J s : ℝ) * f s := by
  simp only [levelLength_congr hJ h]
  refine (Finset.sum_subset (Finset.powerset_mono.2 hJ) fun s hs hsJ => ?_).symm
  obtain ⟨i, hi, hiJ⟩ := Finset.not_subset.1 fun h => hsJ (Finset.mem_powerset.2 h)
  have h0 : levelLength φ J s = 0 := by
    by_contra h0
    exact (pos_of_levelLength_pos (pos_iff_ne_zero.2 h0) i hi).ne'
      (h i (Finset.mem_powerset.1 hs hi) hiJ)
  rw [h0, NNReal.coe_zero, zero_mul]

/-- The lengths of all subsets of `J` add up to the maximum of the numbers. -/
theorem sum_levelLength (φ : ι → ℝ≥0) (J : Finset ι) :
    ∑ s ∈ J.powerset, levelLength φ J s = J.sup φ := by
  induction J using Finset.induction_on_max_value φ with
  | empty => simp [levelLength]
  | insert a J ha hmax ih =>
    rw [Finset.sum_powerset_insert ha, Finset.sum_eq_zero, zero_add]
    · have h1 : ∀ s ∈ J.powerset, levelLength φ (insert a J) (insert a s) =
          levelLength φ J s + if s = ∅ then φ a - J.sup φ else 0 := by
        intro s hs
        have has : a ∉ s := fun h => ha (Finset.mem_powerset.1 hs h)
        have hd : insert a J \ insert a s = J \ s := by
          ext i
          by_cases hi : i = a
          · simp [hi, ha]
          · simp [hi]
        rcases s.eq_empty_or_nonempty with rfl | hne
        · simp [levelLength, Finset.sdiff_singleton_eq_erase, ha]
        · rw [ite_eq_right hne.ne_empty, add_zero, levelLength, levelLength,
            dite_eq_left (Finset.insert_nonempty a s), dite_eq_left hne, hd, Finset.inf'_insert hne,
            inf_eq_right.2]
          obtain ⟨i, hi⟩ := hne
          exact (Finset.inf'_le φ hi).trans (hmax i (Finset.mem_powerset.1 hs hi))
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ih, Finset.sum_ite_eq' _ ∅,
        ite_eq_left (Finset.empty_mem_powerset J), Finset.sup_insert]
      have h2 : J.sup φ ≤ φ a := Finset.sup_le hmax
      rw [add_tsub_cancel_of_le h2, sup_eq_left.2 h2]
    · intro s hs
      by_contra h0
      have hpos := pos_iff_ne_zero.2 h0
      obtain ⟨⟨i, hi⟩, -⟩ := levelLength_pos_iff.1 hpos
      have hsJ := Finset.mem_powerset.1 hs
      exact h0 (levelLength_eq_zero_of_le hi
        (Finset.mem_sdiff.2 ⟨Finset.mem_insert_self a J, fun h => ha (hsJ h)⟩) (hmax i (hsJ hi)))

theorem continuous_levelLength {T : Type*} [TopologicalSpace T] {φ : ι → T → ℝ≥0}
    (hφ : ∀ i, Continuous (φ i)) (J s : Finset ι) :
    Continuous fun t => levelLength (fun i => φ i t) J s := by
  unfold levelLength
  split_ifs with hs
  · exact (Continuous.finset_inf'_apply hs fun i _ => hφ i).sub
      (Continuous.finset_sup_apply fun i _ => hφ i)
  · exact continuous_const

end LevelLength

/-! ### The two maps -/

open FiniteProbability ComplexThickening

variable {X : Type u} [MetricSpace X] {T : Type*} [TopologicalSpace T]

namespace ScaleSelection

variable {P : ScalePartition X} {K : AbstractSimplicialComplex X} {x₀ : X}
  {F : T → FiniteProbability X} {θ : T → ℝ} (S : ScaleSelection P K x₀ F θ)

/-- The finite set of the indices whose function is positive at `t`. -/
def active (t : T) : Finset S.Index := (S.locallyFinite_weight.point_finite t).toFinset

theorem mem_active {t : T} {i : S.Index} : i ∈ S.active t ↔ 0 < S.weight i t := by
  simp [active, (S.weight_nonneg i t).lt_iff_ne']

theorem weight_eq_zero {t : T} {i : S.Index} (h : i ∉ S.active t) : S.weight i t = 0 :=
  le_antisymm (not_lt.1 fun h' => h (S.mem_active.2 h')) (S.weight_nonneg i t)

theorem active_nonempty (t : T) : (S.active t).Nonempty := by
  obtain ⟨i, hi⟩ := S.exists_weight_eq_one t
  exact ⟨i, S.mem_active.2 (hi ▸ one_pos)⟩

/-- Near every point only finitely many functions are positive. -/
theorem exists_eventually_active_subset (t₀ : T) :
    ∃ J : Finset S.Index, ∀ᶠ t in 𝓝 t₀, S.active t ⊆ J := by
  obtain ⟨U, hU, hfin⟩ := S.locallyFinite_weight t₀
  refine ⟨hfin.toFinset, mem_of_superset hU fun t ht i hi => ?_⟩
  exact hfin.mem_toFinset.2 ⟨t, (S.mem_active.1 hi).ne', ht⟩

/-- A nonempty set of indices with positive functions at `t` has scale factor `2^(-n)` at most `1/2`
and less than `θ t`, and `F` moves by at most four times this factor. -/
theorem inf'_scale_le {s : Finset S.Index} (hs : s.Nonempty) {t : T}
    (h : ∀ i ∈ s, 0 < S.weight i t) :
    ((1 / 2 : ℝ) ^ s.inf' hs S.scale ≤ 1 / 2 ∧ (1 / 2 : ℝ) ^ s.inf' hs S.scale < θ t) ∧
      ∀ t', (∀ i ∈ s, 0 < S.weight i t') →
        dist (F t') (F t) ≤ 4 * (1 / 2) ^ s.inf' hs S.scale := by
  obtain ⟨i, hi, hsi⟩ := s.exists_mem_eq_inf' hs S.scale
  rw [hsi]
  refine ⟨⟨?_, S.scale_lt i t (h i hi)⟩, fun t' h' => S.dist_le i t' t (h' i hi) (h i hi)⟩
  exact pow_le_of_le_one (by norm_num) (by norm_num)
    (Nat.one_le_iff_ne_zero.1 (S.isAdmissible i).one_le)

/-- A function `w ≥ min_{i ∈ s} h_i` has a small weighted loss at `F t`, if the functions with index
in `s` are positive at `t`. -/
theorem loss_lt_of_le {s : Finset S.Index} (hs : s.Nonempty) {t : T}
    (h : ∀ i ∈ s, 0 < S.weight i t) {w : X → ℝ} (hw : ∀ x, s.inf' hs (fun i => S.bump i x) ≤ w x) :
    linearExt (fun x => (1 - w x) * radialWeight x₀ x) (F t) < (1 / 2) ^ s.inf' hs S.scale :=
  (linearExt_mono _ fun x _ => mul_le_mul_of_nonneg_right (sub_le_sub_left (hw x) 1)
    (radialWeight_nonneg x₀ x)).trans_lt (S.loss_lt t s hs h)

/-- Such a function has a positive integral if it is at most one. -/
theorem linearExt_pos_of_le {s : Finset S.Index} (hs : s.Nonempty) {t : T}
    (h : ∀ i ∈ s, 0 < S.weight i t) {w : X → ℝ} (hw : ∀ x, s.inf' hs (fun i => S.bump i x) ≤ w x)
    (hw1 : ∀ x, w x ≤ 1) : 0 < linearExt w (F t) := by
  have h1 : 1 - linearExt w (F t) ≤ linearExt (fun x => (1 - w x) * radialWeight x₀ x) (F t) := by
    have h0 : linearExt (fun x => 1 - w x) (F t) = 1 - linearExt w (F t) := by
      rw [linearExt_sub, linearExt_const]
    rw [← h0]
    exact linearExt_mono _ fun x _ =>
      le_mul_of_one_le_right (sub_nonneg.2 (hw1 x)) (one_le_radialWeight x₀ x)
  linarith [S.loss_lt_of_le hs h hw, (S.inf'_scale_le hs h).1.1]

/-- The measures `y_s`: for every finite set `s` of indices there is a measure such that, for every
`t` at which the functions with index in `s` are positive, it is close to `F t` and all `h_i` with
`i ∈ s` are positive on its support. -/
theorem exists_vertexMeasure [Nonempty T] (s : Finset S.Index) :
    ∃ y : FiniteProbability X, ∀ t, s.Nonempty → (∀ i ∈ s, 0 < S.weight i t) →
      (∀ i ∈ s, ∀ x ∈ y.weights.support, 0 < S.bump i x) ∧
        dist y (F t) ≤ 13 * θ t * linearExt (radialWeight x₀) (F t) := by
  by_cases hex : ∃ t, s.Nonempty ∧ ∀ i ∈ s, 0 < S.weight i t
  swap
  · exact ⟨F (Classical.arbitrary T), fun t hs h => (hex ⟨t, hs, h⟩).elim⟩
  obtain ⟨t₀, hs, h₀⟩ := hex
  let w (x : X) : ℝ := s.inf' hs fun i => S.bump i x
  have hw (x : X) : 0 ≤ w x := (Finset.le_inf'_iff hs _).2 fun i _ => S.bump_nonneg i x
  have hw1 (x : X) : w x ≤ 1 :=
    (Finset.inf'_le _ hs.choose_spec).trans (S.bump_le_one hs.choose x)
  have hpos : 0 < linearExt w (F t₀) := S.linearExt_pos_of_le hs h₀ (fun _ => le_rfl) hw1
  refine ⟨withWeight (F t₀) w hw hpos, fun t _ h => ⟨fun i hi x hx => ?_, ?_⟩⟩
  · exact (mem_support_withWeight.1 hx).2.trans_le (Finset.inf'_le _ hi)
  · obtain ⟨⟨hε, hεθ⟩, hd⟩ := S.inf'_scale_le hs h
    have hd := hd t₀ h₀
    have h1 := dist_withWeight_le x₀ hw hw1 hpos hε (S.loss_lt_of_le hs h₀ fun _ => le_rfl)
    have h2 := linearExt_radialWeight_le_add_dist x₀ (F t₀) (F t)
    have h3 := one_le_linearExt_radialWeight x₀ (F t)
    have h4 := dist_triangle (withWeight (F t₀) w hw hpos) (F t₀) (F t)
    have hε0 : 0 < (1 / 2 : ℝ) ^ s.inf' hs S.scale := by positivity
    set ε := (1 / 2 : ℝ) ^ s.inf' hs S.scale
    set e := linearExt (radialWeight x₀) (F t)
    have h5 : linearExt (radialWeight x₀) (F t₀) ≤ 3 * e := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 3 * ε)
    have h7 : ε * e ≤ θ t * e := mul_le_mul_of_nonneg_right hεθ.le (zero_le_one.trans h3)
    have h8 : ε ≤ ε * e := le_mul_of_one_le_right hε0.le h3
    linarith

/-- The reweighting function `min_i (1 - φ_i(t) (1 - h_i(x)))`. -/
def lossWeight (t : T) (x : X) : ℝ :=
  (S.active t).inf' (S.active_nonempty t) fun i => 1 - S.weight i t * (1 - S.bump i x)

theorem lossWeight_term_le_one (i : S.Index) (t : T) (x : X) :
    1 - S.weight i t * (1 - S.bump i x) ≤ 1 :=
  sub_le_self _ (mul_nonneg (S.weight_nonneg i t) (sub_nonneg.2 (S.bump_le_one i x)))

theorem bump_le_lossWeight_term (i : S.Index) (t : T) (x : X) :
    S.bump i x ≤ 1 - S.weight i t * (1 - S.bump i x) := by
  nlinarith [S.weight_le_one i t, S.bump_le_one i x]

/-- The minimum can be taken over every finite set that contains the indices of the functions that
are positive at `t`. -/
theorem lossWeight_eq {t : T} {J : Finset S.Index} (h : S.active t ⊆ J) (x : X) :
    S.lossWeight t x = J.inf' ((S.active_nonempty t).mono h)
      fun i => 1 - S.weight i t * (1 - S.bump i x) := by
  refine le_antisymm ((Finset.le_inf'_iff _ _).2 fun i _ => ?_) (Finset.inf'_mono _ h _)
  by_cases hi : i ∈ S.active t
  · exact Finset.inf'_le _ hi
  · obtain ⟨j, hj⟩ := S.active_nonempty t
    rw [S.weight_eq_zero hi, zero_mul, sub_zero]
    exact (Finset.inf'_le _ hj).trans (S.lossWeight_term_le_one j t x)

theorem continuous_lossWeight : Continuous fun p : T × X => S.lossWeight p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨J, hJ⟩ := S.exists_eventually_active_subset p.1
  have hne : J.Nonempty := (S.active_nonempty p.1).mono hJ.self_of_nhds
  have hc : Continuous fun q : T × X =>
      J.inf' hne fun i => 1 - S.weight i q.1 * (1 - S.bump i q.2) :=
    Continuous.finset_inf'_apply hne fun i _ => continuous_const.sub
      (((S.continuous_weight i).comp continuous_fst).mul
        (continuous_const.sub ((S.continuous_bump i).comp continuous_snd)))
  exact hc.continuousAt.congr ((continuous_fst.continuousAt.eventually hJ).mono fun q hq =>
    (S.lossWeight_eq hq q.2).symm)

theorem lossWeight_nonneg (t : T) (x : X) : 0 ≤ S.lossWeight t x :=
  (Finset.le_inf'_iff _ _).2 fun i _ => (S.bump_nonneg i x).trans (S.bump_le_lossWeight_term i t x)

theorem lossWeight_le_one (t : T) (x : X) : S.lossWeight t x ≤ 1 :=
  (Finset.inf'_le _ (S.active_nonempty t).choose_spec).trans (S.lossWeight_term_le_one _ t x)

theorem inf'_bump_le_lossWeight (t : T) (x : X) :
    (S.active t).inf' (S.active_nonempty t) (fun i => S.bump i x) ≤ S.lossWeight t x :=
  Finset.inf'_mono_fun fun i _ => S.bump_le_lossWeight_term i t x

theorem lossWeight_le_bump {t : T} {i : S.Index} (hi : S.weight i t = 1) (x : X) :
    S.lossWeight t x ≤ S.bump i x := by
  refine (Finset.inf'_le _ (S.mem_active.2 (hi ▸ one_pos))).trans_eq ?_
  rw [hi]
  ring

/-- **Continuous choice of reweighted measures.** There is a continuous map `R` such that the
support of `R t` lies in the support of `F t`, the functions `h_i` with `φ_i(t) = 1` are positive on
it, and the distance of `R t` and `F t` is at most `3 θ(t) ∫ (1 + d(x, x₀)) d(F t)(x)`. -/
theorem exists_reweighting (hF : Continuous F) :
    ∃ R : C(T, FiniteProbability X), (∀ t, (R t).weights.support ⊆ (F t).weights.support) ∧
      (∀ t i, S.weight i t = 1 → ∀ x ∈ (R t).weights.support, 0 < S.bump i x) ∧
      ∀ t, dist (R t) (F t) ≤ 3 * θ t * linearExt (radialWeight x₀) (F t) := by
  have hact (t : T) : ∀ i ∈ S.active t, 0 < S.weight i t := fun i => S.mem_active.1
  have hpos (t : T) : 0 < linearExt (S.lossWeight t) (F t) :=
    S.linearExt_pos_of_le (S.active_nonempty t) (hact t) (S.inf'_bump_le_lossWeight t)
      (S.lossWeight_le_one t)
  refine ⟨⟨fun t => withWeight (F t) (S.lossWeight t) (S.lossWeight_nonneg t) (hpos t),
    continuous_withWeight hF S.continuous_lossWeight S.lossWeight_nonneg S.lossWeight_le_one hpos⟩,
    fun t => support_withWeight_subset _ _ (S.lossWeight_nonneg t) (hpos t),
    fun t i hi x hx => ?_, fun t => ?_⟩
  · have hx' := (mem_support_withWeight (hw := S.lossWeight_nonneg t) (hpos := hpos t)).1 hx
    exact hx'.2.trans_le (S.lossWeight_le_bump hi x)
  · obtain ⟨⟨hε, hεθ⟩, -⟩ := S.inf'_scale_le (S.active_nonempty t) (hact t)
    refine (dist_withWeight_le x₀ (S.lossWeight_nonneg t) (S.lossWeight_le_one t) (hpos t) hε
      (S.loss_lt_of_le (S.active_nonempty t) (hact t) (S.inf'_bump_le_lossWeight t))).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεθ.le (by norm_num))
      (zero_le_one.trans (one_le_linearExt_radialWeight x₀ _))

/-- **Continuous choice of points of the realization.** There is a continuous map `G` to the
realization of `K` such that the functions `h_i` with `φ_i(t) = 1` are positive on the support of
`G t`, and the distance of the measure `G t` and `F t` is at most
`13 θ(t) ∫ (1 + d(x, x₀)) d(F t)(x)`. -/
theorem exists_realization_approximation :
    ∃ G : C(T, K.Realization),
      (∀ t i, S.weight i t = 1 → ∀ x ∈ (G t).1.support, 0 < S.bump i x) ∧
      ∀ t, dist (toThickening K (G t)).1 (F t) ≤
        13 * θ t * linearExt (radialWeight x₀) (F t) := by
  classical
  rcases isEmpty_or_nonempty T with hT | hT
  · exact ⟨⟨fun t => isEmptyElim t, continuous_of_const fun t => isEmptyElim t⟩,
      fun t => isEmptyElim t, fun t => isEmptyElim t⟩
  choose y hy using S.exists_vertexMeasure
  let φ (i : S.Index) (t : T) : ℝ≥0 := ⟨S.weight i t, S.weight_nonneg i t⟩
  have hφ (i : S.Index) : Continuous (φ i) := (S.continuous_weight i).subtype_mk _
  have hφpos {i : S.Index} {t : T} : 0 < φ i t ↔ 0 < S.weight i t := Iff.rfl
  let c (t : T) (s : Finset S.Index) : ℝ≥0 := levelLength (fun i => φ i t) (S.active t) s
  have hsum (t : T) : ∑ s ∈ (S.active t).powerset, (c t s : ℝ) = 1 := by
    rw [← NNReal.coe_sum, sum_levelLength, NNReal.coe_eq_one]
    obtain ⟨i, hi⟩ := S.exists_weight_eq_one t
    refine le_antisymm (Finset.sup_le fun j _ => S.weight_le_one j t) ?_
    rw [show (1 : ℝ≥0) = φ i t from Subtype.ext hi.symm]
    exact Finset.le_sup (f := fun i => φ i t) (S.mem_active.2 (hi ▸ one_pos))
  let g (t : T) : FiniteProbability X :=
    convexSum (S.active t).powerset (fun s => (c t s : ℝ)) y (fun s _ => (c t s).2) (hsum t)
  have hc {t : T} {s : Finset S.Index} (h : 0 < c t s) :
      s.Nonempty ∧ ∀ i ∈ s, 0 < S.weight i t :=
    ⟨(levelLength_pos_iff.1 h).1, fun i hi => hφpos.1 (pos_of_levelLength_pos h i hi)⟩
  have hbump (t : T) (i : S.Index) (hi : S.weight i t = 1) :
      ∀ x ∈ (g t).weights.support, 0 < S.bump i x := by
    intro x hx
    obtain ⟨s, -, hs, hxs⟩ := exists_mem_support_of_mem_support_convexSum hx
    have hs := NNReal.coe_pos.1 hs
    refine (hy s t (hc hs).1 (hc hs).2).1 i ?_ x hxs
    refine mem_of_levelLength_pos hs (S.mem_active.2 (hi ▸ one_pos)) fun j => ?_
    exact (S.weight_le_one j t).trans_eq hi.symm
  have hmem (t : T) : (g t).weights.support ∈ K := by
    obtain ⟨i, hi⟩ := S.exists_weight_eq_one t
    exact (S.isAdmissible i).mem _ (g t).support_nonempty (hbump t i hi)
  choose G hG using fun t => (ofRealization_bijective K).2 ⟨g t, hmem t⟩
  have hG' (t : T) : (G t).1 = (g t).weights :=
    congrArg (fun μ : ComplexThickening K => μ.1.weights) (hG t)
  -- the coordinates, computed with a larger set of indices
  have hcoord {t : T} {J : Finset S.Index} (hJ : S.active t ⊆ J) (x : X) :
      (G t).1 x = ∑ s ∈ J.powerset,
        (levelLength (fun i => φ i t) J s : ℝ) * (y s).weights x := by
    rw [hG']
    refine (weights_convexSum_apply x).trans ?_
    exact (sum_levelLength_mul_congr hJ (fun i _ hi => Subtype.ext (S.weight_eq_zero hi)) _).symm
  have hcont : Continuous G := by
    refine Simplicial.continuous_realization_of_eventually_support_subset (fun x => ?_) fun t₀ => ?_
    · refine continuous_iff_continuousAt.2 fun t₀ => ?_
      obtain ⟨J, hJ⟩ := S.exists_eventually_active_subset t₀
      have h1 : Continuous fun t => ∑ s ∈ J.powerset,
          (levelLength (fun i => φ i t) J s : ℝ) * (y s).weights x :=
        continuous_finsetSum _ fun s _ =>
          (NNReal.continuous_coe.comp (continuous_levelLength hφ J s)).mul continuous_const
      exact h1.continuousAt.congr (hJ.mono fun t ht => (hcoord ht x).symm)
    · obtain ⟨J, hJ⟩ := S.exists_eventually_active_subset t₀
      refine ⟨J.powerset.biUnion fun s => (y s).weights.support, hJ.mono fun t ht x hx => ?_⟩
      rw [hG'] at hx
      obtain ⟨s, hs, -, hxs⟩ := exists_mem_support_of_mem_support_convexSum hx
      exact Finset.mem_biUnion.2 ⟨s, Finset.powerset_mono.2 ht hs, hxs⟩
  refine ⟨⟨G, hcont⟩, fun t i hi x hx => hbump t i hi x (hG' t ▸ hx), fun t => ?_⟩
  have h1 : (toThickening K (G t)).1 = g t := congrArg Subtype.val (hG t)
  change dist (toThickening K (G t)).1 (F t) ≤ _
  rw [h1]
  exact dist_convexSum_le_of_forall_le fun s _ hs =>
    (hy s t (hc (NNReal.coe_pos.1 hs)).1 (hc (NNReal.coe_pos.1 hs)).2).2

/-- **Approximation by maps into the realization.** Let `F` be a continuous map from `T` to the
finitely supported probability measures on `X`, with a scale selection for `F`, `θ` and `K`. Let
`e(ν) = ∫ (1 + d(x, x₀)) dν(x)`. There are a continuous map `G` to the realization of `K` and a
continuous map `R` to the measures such that the support of `R t` lies in the support of `F t`, the
supports of `R t` and `G t` lie in a common face of `K`, the distance of `G t` and `F t` is at most
`13 θ(t) e(F t)`, and the distance of `R t` and `F t` is at most `3 θ(t) e(F t)`. -/
theorem exists_approximation {P : ScalePartition X} {K : AbstractSimplicialComplex X}
    {x₀ : X} {F : T → FiniteProbability X} {θ : T → ℝ} (S : ScaleSelection P K x₀ F θ)
    (hF : Continuous F) :
    ∃ (G : C(T, K.Realization)) (R : C(T, FiniteProbability X)),
      (∀ t, (R t).weights.support ⊆ (F t).weights.support) ∧
      (∀ t, ∃ ρ ∈ K, (R t).weights.support ⊆ ρ ∧ (G t).1.support ⊆ ρ) ∧
      (∀ t, dist (toThickening K (G t)).1 (F t) ≤ 13 * θ t * linearExt (radialWeight x₀) (F t)) ∧
      ∀ t, dist (R t) (F t) ≤ 3 * θ t * linearExt (radialWeight x₀) (F t) := by
  classical
  obtain ⟨R, hRs, hRb, hR⟩ := S.exists_reweighting hF
  obtain ⟨G, hGb, hG⟩ := S.exists_realization_approximation
  refine ⟨G, R, hRs, fun t => ⟨(R t).weights.support ∪ (G t).1.support, ?_,
    Finset.subset_union_left, Finset.subset_union_right⟩, hG, hR⟩
  obtain ⟨i, hi⟩ := S.exists_weight_eq_one t
  refine (S.isAdmissible i).mem _ ((R t).support_nonempty.mono Finset.subset_union_left)
    fun x hx => ?_
  exact (Finset.mem_union.1 hx).elim (hRb t i hi x) (hGb t i hi x)

end ScaleSelection

end TopComb
