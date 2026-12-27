module

public import TopComb.Basic.Defs
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Piecewise linear approximation by random rounding

Let `x` be a point of the simplex with the vertices `0, …, n`, and let `N ≥ 1`. For `θ ∈ [0, 1)` the
numbers `⌊N (x k + ⋯ + x n) + θ⌋`, `k ≤ n + 1`, are the partial sums of nonnegative integers with
sum `N`. This gives a point of the simplex with coordinates in `(1 / N) ℤ`, the *node* of `x` for
`θ`. If `y` is a function on the nodes, the mean value over `θ` of its values at the nodes of `x` is
a continuous function of `x`; it is linear on the simplices of the edgewise subdivision.

* `roundNode N θ x`: the node, and `roundNodes N x`: the set of all nodes of `x`;
* `ne_zero_of_roundNode`: the support of a node lies in the support of `x`;
* `abs_nodePoint_sub_le`: the coordinates of a node differ from those of `x` by at most `1 / N`;
* `card_roundNodes_le`: the number of nodes of `x` is at most the number of vertices in the support
  of `x`;
* `roundAverage y`: the mean value, with `continuous_roundAverage` and
  `roundAverage_mem_convexHull`.
-/

@[expose] public section

noncomputable section

namespace TopComb.TverbergNumbers

open Finset MeasureTheory Classical

variable {n N : ℕ}

/-- The sum of the coordinates of `x` with the indices `k, …, n`. -/
def tailSum (x : Fin (n + 1) → ℝ) (k : ℕ) : ℝ := ∑ j : Fin (n + 1), if k ≤ j then x j else 0

/-- The rounded partial sum `⌊N (x k + ⋯ + x n) + θ⌋`. -/
def roundLevel (N : ℕ) (θ : ℝ) (x : Fin (n + 1) → ℝ) (k : ℕ) : ℤ := ⌊N * tailSum x k + θ⌋

/-- The node of `x` for `θ`: the differences of consecutive rounded partial sums, as elements of
`{0, …, N}`. -/
def roundNode (N : ℕ) (θ : ℝ) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : Fin (N + 1) :=
  ⟨min N (roundLevel N θ x i - roundLevel N θ x (i + 1)).toNat, Nat.lt_succ_of_le (min_le_left _ _)⟩

/-- The point of the simplex given by a node. -/
def nodePoint (u : Fin (n + 1) → Fin (N + 1)) : Fin (n + 1) → ℝ := fun i => (u i : ℝ) / N

/-- The set of the nodes of `x` for `θ ∈ [0, 1)`. -/
def roundNodes (N : ℕ) (x : Fin (n + 1) → ℝ) : Finset (Fin (n + 1) → Fin (N + 1)) :=
  univ.filter fun u => ∃ θ ∈ Set.Ico (0 : ℝ) 1, roundNode N θ x = u

theorem tailSum_eq_add (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    tailSum x i = x i + tailSum x (i + 1) := by
  rw [tailSum, tailSum, ← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase (a := i) univ (fun j : Fin (n + 1) => if (i : ℕ) + 1 ≤ j then x j else 0)
      (mem_univ i)]
  simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false, zero_add]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have : (j : ℕ) ≠ i := fun h => (mem_erase.mp hj).1 (Fin.ext h)
  exact if_congr (by omega) rfl rfl

theorem tailSum_top (x : Fin (n + 1) → ℝ) : tailSum x (n + 1) = 0 :=
  sum_eq_zero fun j _ => ite_eq_right (by omega)

theorem roundLevel_top (x : Fin (n + 1) → ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    roundLevel N θ x (n + 1) = 0 := by
  rw [roundLevel, tailSum_top, mul_zero, zero_add]
  exact Int.floor_eq_zero_iff.mpr hθ

/-- A nonzero tail sum is the tail sum at an index of the support. -/
theorem exists_tailSum_eq (x : Fin (n + 1) → ℝ) {k : ℕ} (hk : k ≤ n + 1) :
    tailSum x k = 0 ∨ ∃ i ∈ supp x, tailSum x k = tailSum x i := by
  induction hk using Nat.decreasingInduction with
  | self => exact Or.inl (tailSum_top x)
  | of_succ k hk ih =>
    by_cases hx : x ⟨k, hk⟩ = 0
    · have h := tailSum_eq_add x ⟨k, hk⟩
      simp only [hx, zero_add] at h
      rwa [h]
    · exact Or.inr ⟨⟨k, hk⟩, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩

section Simplex

variable {x : Fin (n + 1) → ℝ} (hx : x ∈ Simplex n)

include hx

theorem tailSum_zero : tailSum x 0 = 1 := by
  rw [← hx.2, tailSum]
  simp

theorem tailSum_nonneg (k : ℕ) : 0 ≤ tailSum x k :=
  sum_nonneg fun j _ => by split_ifs <;> simp [hx.1 j]

theorem tailSum_le_one (k : ℕ) : tailSum x k ≤ 1 := by
  rw [← hx.2]
  exact sum_le_sum fun j _ => by split_ifs <;> simp [hx.1 j]

theorem roundLevel_zero {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) : roundLevel N θ x 0 = N := by
  rw [roundLevel, tailSum_zero hx, mul_one, Int.floor_natCast_add, Int.floor_eq_zero_iff.mpr hθ,
    add_zero]

theorem coe_roundNode (θ : ℝ) (i : Fin (n + 1)) :
    ((roundNode N θ x i : ℕ) : ℤ) = roundLevel N θ x i - roundLevel N θ x (i + 1) := by
  have h1 : roundLevel N θ x (i + 1) ≤ roundLevel N θ x i := by
    refine Int.floor_le_floor ?_
    rw [tailSum_eq_add x i]
    have := hx.1 i
    gcongr
    linarith
  have h2 : roundLevel N θ x i ≤ ⌊θ⌋ + N := by
    rw [← Int.floor_add_natCast]
    refine Int.floor_le_floor ?_
    have := mul_le_mul_of_nonneg_left (tailSum_le_one hx i) (Nat.cast_nonneg (α := ℝ) N)
    linarith
  have h3 : ⌊θ⌋ ≤ roundLevel N θ x (i + 1) := by
    refine Int.floor_le_floor ?_
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (tailSum_nonneg hx (i + 1))
    linarith
  have h4 : (roundNode N θ x i : ℕ) =
      min N (roundLevel N θ x i - roundLevel N θ x (i + 1)).toNat := rfl
  rw [h4]
  omega

/-- The support of a node lies in the support of `x`. -/
theorem ne_zero_of_roundNode {θ : ℝ} {i : Fin (n + 1)} (h : (roundNode N θ x i : ℕ) ≠ 0) :
    x i ≠ 0 := by
  intro h0
  refine h ?_
  have := coe_roundNode (N := N) hx θ i
  rw [roundLevel, roundLevel, tailSum_eq_add x i, h0, zero_add, sub_self] at this
  exact_mod_cast this

theorem sum_roundNode {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    ∑ i, (roundNode N θ x i : ℕ) = N := by
  have h : ((∑ i, (roundNode N θ x i : ℕ) : ℕ) : ℤ) = N := by
    push_cast
    simp only [coe_roundNode hx]
    rw [Fin.sum_univ_eq_sum_range (fun i => roundLevel N θ x i - roundLevel N θ x (i + 1)) (n + 1),
      sum_range_sub', roundLevel_zero hx hθ, roundLevel_top x hθ, sub_zero]
  exact_mod_cast h

theorem nodePoint_roundNode_mem (hN : 0 < N) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    nodePoint (roundNode N θ x) ∈ Simplex n := by
  refine ⟨fun i => by unfold nodePoint; positivity, ?_⟩
  have h : ∑ i, ((roundNode N θ x i : ℕ) : ℝ) = N := by exact_mod_cast sum_roundNode hx hθ
  simp only [nodePoint, ← sum_div]
  rw [h, div_self (by positivity)]

/-- The coordinates of a node differ from the coordinates of `x` by at most `1 / N`. -/
theorem abs_nodePoint_sub_le (hN : 0 < N) (θ : ℝ) (i : Fin (n + 1)) :
    |nodePoint (roundNode N θ x) i - x i| ≤ 1 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h : ((roundNode N θ x i : ℕ) : ℝ) =
      (roundLevel N θ x i : ℝ) - (roundLevel N θ x (i + 1) : ℝ) := by
    exact_mod_cast coe_roundNode (N := N) hx θ i
  have h1 := Int.floor_le (N * tailSum x i + θ)
  have h2 := Int.lt_floor_add_one (N * tailSum x i + θ)
  have h3 := Int.floor_le (N * tailSum x (i + 1) + θ)
  have h4 := Int.lt_floor_add_one (N * tailSum x (i + 1) + θ)
  have h5 : (N : ℝ) * tailSum x i = N * x i + N * tailSum x (i + 1) := by
    rw [tailSum_eq_add x i]
    ring
  have h6 : nodePoint (roundNode N θ x) i - x i = ((roundNode N θ x i : ℕ) - N * x i) / N := by
    rw [nodePoint]
    field_simp
  rw [h6, abs_div, abs_of_pos hN']
  gcongr
  rw [h, abs_le]
  simp only [roundLevel]
  constructor <;> linarith

omit hx in
theorem roundNodes_nonempty : (roundNodes N x).Nonempty :=
  ⟨roundNode N 0 x, mem_filter.mpr ⟨mem_univ _, 0, ⟨le_rfl, one_pos⟩, rfl⟩⟩

/-- The number of nodes of `x` is at most the number of vertices in the support of `x`. -/
theorem card_roundNodes_le : (roundNodes N x).card ≤ (supp x).card := by
  have hex : ∀ u ∈ roundNodes N x, ∃ θ ∈ Set.Ico (0 : ℝ) 1, roundNode N θ x = u :=
    fun u hu => (mem_filter.mp hu).2
  choose! θ hθ hu using hex
  -- the sum of the levels on the support
  let c (t : ℝ) : ℤ := ∑ i ∈ supp x, roundLevel N t x i
  have hmono {s t : ℝ} (hst : s ≤ t) (k : ℕ) : roundLevel N s x k ≤ roundLevel N t x k :=
    Int.floor_le_floor (by linarith)
  have hkey {s t : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) (ht : t ∈ Set.Ico (0 : ℝ) 1) (hst : s ≤ t)
      (h : c s = c t) : roundNode N s x = roundNode N t x := by
    have h1 := (sum_eq_sum_iff_of_le fun i (_ : i ∈ supp x) => hmono hst (i : ℕ)).mp h
    have h2 (k : ℕ) (hk : k ≤ n + 1) : roundLevel N s x k = roundLevel N t x k := by
      rcases exists_tailSum_eq x hk with h0 | ⟨i, hi, h0⟩
      · rw [roundLevel, roundLevel, h0, mul_zero, zero_add, zero_add, Int.floor_eq_zero_iff.mpr hs,
          Int.floor_eq_zero_iff.mpr ht]
      · have := h1 i hi
        rwa [roundLevel, roundLevel, h0]
    funext i
    refine Fin.ext ?_
    have h3 := coe_roundNode (N := N) hx s i
    rw [h2 i (by omega), h2 (i + 1) (by omega), ← coe_roundNode hx t i] at h3
    exact_mod_cast h3
  obtain ⟨i₀, hi₀, htail⟩ : ∃ i ∈ supp x, tailSum x i = 1 := by
    rcases exists_tailSum_eq x (Nat.zero_le (n + 1)) with h | ⟨i, hi, h⟩
    · rw [tailSum_zero hx] at h
      exact absurd h one_ne_zero
    · exact ⟨i, hi, by rw [← h, tailSum_zero hx]⟩
  have hrange {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      c t ∈ Finset.Ico (c 0) (c 0 + (supp x).card) := by
    refine Finset.mem_Ico.mpr ⟨sum_le_sum fun i _ => hmono ht.1 i, ?_⟩
    have hle : ∀ i ∈ supp x, roundLevel N t x i ≤ roundLevel N 0 x i + 1 := fun i _ => by
      rw [roundLevel, roundLevel, add_zero, ← Int.floor_add_one]
      exact Int.floor_le_floor (by linarith [ht.2])
    have hlt : roundLevel N t x i₀ < roundLevel N 0 x i₀ + 1 := by
      rw [roundLevel, roundLevel, htail, mul_one, Int.floor_natCast_add, Int.floor_natCast_add,
        Int.floor_eq_zero_iff.mpr ht, Int.floor_zero]
      omega
    have := sum_lt_sum hle ⟨i₀, hi₀, hlt⟩
    rw [sum_add_distrib, sum_const, nsmul_one] at this
    exact this
  calc (roundNodes N x).card ≤ (Finset.Ico (c 0) (c 0 + (supp x).card)).card := by
        refine card_le_card_of_injOn (fun u => c (θ u)) (fun u hu' => mem_coe.mpr
          (hrange (hθ u hu'))) fun u hu' v hv' h => ?_
        rw [← hu u hu', ← hu v hv']
        rcases le_total (θ u) (θ v) with h' | h'
        · exact hkey (hθ u hu') (hθ v hv') h' h
        · exact (hkey (hθ v hv') (hθ u hu') h' h.symm).symm
    _ = (supp x).card := by simp

end Simplex

/-! ### The mean value -/

variable {d : ℕ}

/-- The mean value of a function `y` of the nodes over the nodes of `x` for `θ ∈ [0, 1)`. -/
def roundAverage (y : (Fin (n + 1) → Fin (N + 1)) → Fin d → ℝ) (x : Fin (n + 1) → ℝ) :
    Fin d → ℝ :=
  ∫ θ in Set.Ico (0 : ℝ) 1, y (roundNode N θ x)

theorem measurable_roundNode (x : Fin (n + 1) → ℝ) : Measurable fun θ => roundNode N θ x := by
  have h (k : ℕ) : Measurable fun θ => roundLevel N θ x k :=
    Int.measurable_floor.comp (measurable_const.add measurable_id)
  refine measurable_pi_iff.mpr fun i => ?_
  have h2 : Measurable fun q : ℤ × ℤ =>
      (⟨min N (q.1 - q.2).toNat, Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (N + 1)) :=
    .of_discrete
  exact h2.comp ((h i).prodMk (h (i + 1)))

theorem stronglyMeasurable_roundNode (y : (Fin (n + 1) → Fin (N + 1)) → Fin d → ℝ)
    (x : Fin (n + 1) → ℝ) : StronglyMeasurable fun θ => y (roundNode N θ x) :=
  ((measurable_of_finite y).comp (measurable_roundNode x)).stronglyMeasurable

instance : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  ⟨by simp⟩

theorem norm_le_sum (y : (Fin (n + 1) → Fin (N + 1)) → Fin d → ℝ) (u) : ‖y u‖ ≤ ∑ v, ‖y v‖ :=
  single_le_sum (f := fun v => ‖y v‖) (fun _ _ => norm_nonneg _) (mem_univ u)

theorem integrable_roundNode (y : (Fin (n + 1) → Fin (N + 1)) → Fin d → ℝ)
    (x : Fin (n + 1) → ℝ) :
    Integrable (fun θ => y (roundNode N θ x)) (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  Integrable.of_bound (stronglyMeasurable_roundNode y x).aestronglyMeasurable (∑ v, ‖y v‖)
    (Filter.Eventually.of_forall fun _ => norm_le_sum y _)

/-- The mean value lies in the convex hull of the values at the nodes of `x`. -/
theorem roundAverage_mem_convexHull (y : (Fin (n + 1) → Fin (N + 1)) → Fin d → ℝ)
    (x : Fin (n + 1) → ℝ) :
    roundAverage y x ∈ convexHull ℝ (y '' (roundNodes N x : Set (Fin (n + 1) → Fin (N + 1)))) := by
  refine (convex_convexHull ℝ _).integral_mem
    (((Set.toFinite _).image y).isClosed_convexHull ℝ) ?_ (integrable_roundNode y x)
  refine (ae_restrict_iff' measurableSet_Ico).mpr (Filter.Eventually.of_forall fun θ hθ => ?_)
  exact subset_convexHull ℝ _ ⟨_, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, θ, hθ, rfl⟩), rfl⟩

theorem continuous_tailSum (k : ℕ) : Continuous fun x : Fin (n + 1) → ℝ => tailSum x k :=
  continuous_finsetSum _ fun j _ => by
    split_ifs
    · exact continuous_apply j
    · exact continuous_const

/-- The mean value is a continuous function of `x`. -/
theorem continuous_roundAverage (y : (Fin (n + 1) → Fin (N + 1)) → Fin d → ℝ) :
    Continuous (roundAverage y) := by
  refine continuous_iff_continuousAt.mpr fun x₀ => ?_
  refine continuousAt_of_dominated (bound := fun _ => ∑ v, ‖y v‖)
    (Filter.Eventually.of_forall fun x => (stronglyMeasurable_roundNode y x).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => Filter.Eventually.of_forall fun _ => norm_le_sum y _)
    (integrable_const _) ?_
  refine ae_restrict_of_ae ?_
  have hbad : (⋃ k : ℕ, ⋃ m : ℤ, {(m : ℝ) - N * tailSum x₀ k}).Countable :=
    Set.countable_iUnion fun k => Set.countable_iUnion fun m => Set.countable_singleton _
  filter_upwards [hbad.ae_notMem volume] with θ hθ
  have hlevel (k : ℕ) : ∀ᶠ x in nhds x₀, roundLevel N θ x k = roundLevel N θ x₀ k := by
    have hcont : ContinuousAt (fun x : Fin (n + 1) → ℝ => N * tailSum x k + θ) x₀ :=
      ((continuous_const.mul (continuous_tailSum k)).add continuous_const).continuousAt
    have hne : (⌊N * tailSum x₀ k + θ⌋ : ℝ) ≠ N * tailSum x₀ k + θ := fun h => hθ
      (Set.mem_iUnion₂.mpr ⟨k, _, by rw [Set.mem_singleton_iff, h]; ring⟩)
    have h1 : (⌊N * tailSum x₀ k + θ⌋ : ℝ) < N * tailSum x₀ k + θ :=
      lt_of_le_of_ne (Int.floor_le _) hne
    filter_upwards [hcont.eventually (Ioo_mem_nhds h1 (Int.lt_floor_add_one _))] with x hx
    exact Int.floor_eq_iff.mpr ⟨hx.1.le, hx.2⟩
  have hnode : ∀ᶠ x in nhds x₀, roundNode N θ x = roundNode N θ x₀ := by
    have := (Filter.eventually_all.mpr fun i : Fin (n + 1) => hlevel i).and
      (Filter.eventually_all.mpr fun i : Fin (n + 1) => hlevel (i + 1))
    filter_upwards [this] with x hx
    funext i
    simp only [roundNode, hx.1 i, hx.2 i]
  exact (continuousAt_const (y := y (roundNode N θ x₀))).congr
    (hnode.mono fun x hx => by simp only [hx])

end TopComb.TverbergNumbers
