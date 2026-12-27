module

public import TopComb.ConvexEquipartitions.Cells
public import TopComb.ConvexEquipartitions.ModelMapLevels
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Indicator

@[expose] public section

/-!
# The equivariant map from the configuration space to its complex of cells

Let `x` be a configuration of `n` different points of `ℝ^d`. At the scale `t > 0` the numbers
`x a k`, `a ∈ Fin n`, form clusters for each coordinate `k` (`scaleLevel`), and if `t` is small
compared with the distances of the points, the clusters separate the points and determine a cell.
This cell can only become smaller when `t` grows, and for fixed `t` it is locally constant in `x`
unless `t` is one of the finitely many differences `x b k - x a k`. Hence the measures of the sets
of scales that belong to the cells are the barycentric coordinates of a point of the order complex,
which depends continuously on `x`. The construction commutes with permutations of the points.

* `scaleSize x`: a positive number that is small compared with the distances of the points and
  depends continuously on `x`.
* `scaledPoint x u`: the levels at the scale `u * scaleSize x`, a configuration for `0 ≤ u ≤ 1`.
* `modelMap x`: the vector of the measures of the sets of `u ∈ (0, 1)` for which `scaledPoint x u`
  lies in a given cell.
* `continuousOn_modelMap`, `modelMap_mem_realization`, `modelMap_tupAct`: **`modelMap` is an
  equivariant map from the configuration space to the realization of `cellComplex d n`.**
* `le_of_modelMap_ne_zero`: the cells with a positive coordinate are at most the cell of `x`.

## References

* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77.
-/

open Finset Filter Topology MeasureTheory

namespace TopComb.ConvexEquipartitions

variable {d n : ℕ}

/-- If the coordinates of `y` separate the points only where the coordinates of `x` do so in the
same order, then the cell of `y` is at most the cell of `x`. -/
theorem ofInjective_le_ofInjective {x y : Fin n → Fin d → ℝ} (hx : Function.Injective x)
    (hy : Function.Injective y) (h : ∀ k a b, y a k < y b k → x a k < x b k) :
    ConfigurationCell.ofInjective y hy ≤ ConfigurationCell.ofInjective x hx := by
  intro k a b hk
  simp only [ConfigurationCell.before_ofInjective] at hk ⊢
  by_cases h1 : ∀ j < k, x a j = x b j
  · exact Or.inl ⟨h1, h k a b hk.2⟩
  · right
    push Not at h1
    obtain ⟨j, hj, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin d))
      {j | j < k ∧ x a j ≠ x b j} h1
    have h2 : ∀ i < j, x a i = x b i := by
      intro i hi
      by_contra h3
      exact hmin i ⟨hi.trans hj.1, h3⟩ hi
    refine ⟨j, hj.1, ?_⟩
    rcases lt_or_gt_of_ne hj.2 with h3 | h3
    · exact Or.inl ⟨h2, h3⟩
    · exact Or.inr ⟨fun i hi => (h2 i hi).symm, h3⟩

/-! ### The scale of a configuration -/

/-- A positive number that is small compared with the distances of the points `x a`. -/
noncomputable def scaleSize (x : Fin n → Fin d → ℝ) : ℝ :=
  ((n + 1) * (1 + ∑ a, ∑ b, (dist (x a) (x b))⁻¹))⁻¹

theorem scaleSize_pos (x : Fin n → Fin d → ℝ) : 0 < scaleSize x := by
  unfold scaleSize
  positivity

theorem mul_scaleSize_lt {x : Fin n → Fin d → ℝ} {a b : Fin n} (h : x a ≠ x b) :
    n * scaleSize x < dist (x a) (x b) := by
  have h0 : 0 < dist (x a) (x b) := dist_pos.2 h
  have h1 : (dist (x a) (x b))⁻¹ ≤ ∑ a, ∑ b, (dist (x a) (x b))⁻¹ :=
    (single_le_sum (f := fun b => (dist (x a) (x b))⁻¹) (fun _ _ => by positivity)
      (mem_univ b)).trans (single_le_sum (f := fun a => ∑ b, (dist (x a) (x b))⁻¹)
        (fun _ _ => by positivity) (mem_univ a))
  set S := ∑ a, ∑ b, (dist (x a) (x b))⁻¹
  have h2 : 1 < dist (x a) (x b) * (1 + S) := by
    have h3 := mul_le_mul_of_nonneg_left h1 h0.le
    rw [mul_inv_cancel₀ h0.ne'] at h3
    linarith
  have hS : 0 < 1 + S := by
    have : 0 < (dist (x a) (x b))⁻¹ := by positivity
    linarith
  rw [scaleSize, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

theorem continuousAt_scaleSize {x : Fin n → Fin d → ℝ} (hx : Function.Injective x) :
    ContinuousAt scaleSize x := by
  unfold scaleSize
  refine ContinuousAt.inv₀ (continuousAt_const.mul (continuousAt_const.add ?_)) (by positivity)
  refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
  by_cases hab : a = b
  · subst hab
    simp
  · exact ContinuousAt.inv₀ (by fun_prop) (dist_pos.2 (hx.ne hab)).ne'

theorem scaleSize_tupAct (σ : Equiv.Perm (Fin n)) (x : Fin n → Fin d → ℝ) :
    scaleSize (tupAct σ x) = scaleSize x := by
  have h : ∑ a, ∑ b, (dist (x (σ.symm a)) (x (σ.symm b)))⁻¹ = ∑ a, ∑ b, (dist (x a) (x b))⁻¹ := by
    rw [Equiv.sum_comp σ.symm fun a => ∑ b, (dist (x a) (x (σ.symm b)))⁻¹]
    exact sum_congr rfl fun a _ => Equiv.sum_comp σ.symm fun b => (dist (x a) (x b))⁻¹
  simp only [scaleSize, tupAct, h]

/-! ### The levels of a configuration at a given scale -/

/-- The levels of the coordinates of a configuration at the scale `u * scaleSize x`. -/
noncomputable def scaledPoint (x : Fin n → Fin d → ℝ) (u : ℝ) : Fin n → Fin d → ℝ :=
  fun a k => scaleLevel (fun b => x b k) (u * scaleSize x) a

theorem injective_scaledPoint {x : Fin n → Fin d → ℝ} (hx : Function.Injective x) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) : Function.Injective (scaledPoint x u) := by
  intro a b hab
  by_contra h
  have hs := scaleSize_pos x
  have ht : 0 ≤ u * scaleSize x := mul_nonneg hu.1 hs.le
  have key : ∀ a b : Fin n, scaledPoint x u a = scaledPoint x u b → ∀ k,
      x a k - x b k ≤ n * scaleSize x := by
    intro a b hab k
    have h1 := ((scaleLevel_le_iff ht a b).1 (congrFun hab k).le).le_add ht
    rw [Nat.card_fin] at h1
    have h2 : (n : ℝ) * (u * scaleSize x) ≤ n * scaleSize x :=
      mul_le_mul_of_nonneg_left (by nlinarith [hu.2]) n.cast_nonneg
    linarith
  refine (mul_scaleSize_lt (hx.ne h)).not_ge ((dist_pi_le_iff (by positivity)).2 fun k => ?_)
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [key a b hab k, key b a hab.symm k]

theorem scaledPoint_tupAct (σ : Equiv.Perm (Fin n)) (x : Fin n → Fin d → ℝ) (u : ℝ) :
    scaledPoint (tupAct σ x) u = tupAct σ (scaledPoint x u) := by
  funext a k
  simp only [scaledPoint, scaleSize_tupAct]
  exact scaleLevel_comp_equiv (fun b => x b k) _ σ.symm a

/-- A larger scale separates less. -/
theorem lt_of_scaledPoint_lt {x : Fin n → Fin d → ℝ} {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    {k : Fin d} {a b : Fin n} (h : scaledPoint x v a k < scaledPoint x v b k) :
    scaledPoint x u a k < scaledPoint x u b k := by
  have hs := scaleSize_pos x
  have hv := hu.trans huv
  rw [scaledPoint, scaledPoint, scaleLevel_lt_iff (by positivity)] at h ⊢
  exact fun h1 => h (h1.mono (by gcongr))

/-- The levels separate only points that are separated by the coordinates. -/
theorem lt_of_scaledPoint_lt_self {x : Fin n → Fin d → ℝ} {u : ℝ} (hu : 0 ≤ u)
    {k : Fin d} {a b : Fin n} (h : scaledPoint x u a k < scaledPoint x u b k) :
    x a k < x b k := by
  have hs := scaleSize_pos x
  have ht : 0 ≤ u * scaleSize x := by positivity
  rw [scaledPoint, scaledPoint, scaleLevel_lt_iff ht] at h
  by_contra! h1
  exact h (.single (h1.trans (by linarith)))

/-! ### The sets of scales -/

/-- The scales `u ∈ (0, 1)` at which the levels of `x` lie in the cell `p`. -/
def scaleSet (x : Fin n → Fin d → ℝ) (p : Cell d n) : Set ℝ :=
  {u | u ∈ Set.Ioo 0 1 ∧ ∃ h, ConfigurationCell.ofInjective (scaledPoint x u) h = p}

/-- The cell becomes smaller when the scale grows. -/
theorem le_of_mem_scaleSet {x : Fin n → Fin d → ℝ} {p q : Cell d n} {u v : ℝ}
    (hu : u ∈ scaleSet x p) (hv : v ∈ scaleSet x q) (huv : u ≤ v) : q ≤ p := by
  obtain ⟨hu, h, rfl⟩ := hu
  obtain ⟨-, h', rfl⟩ := hv
  exact ofInjective_le_ofInjective h h' fun k a b => lt_of_scaledPoint_lt hu.1.le huv

theorem ordConnected_scaleSet (x : Fin n → Fin d → ℝ) (p : Cell d n) :
    (scaleSet x p).OrdConnected := by
  refine ⟨fun u hu w hw v hv => ?_⟩
  have hv0 : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1.1.trans_le hv.1, hv.2.trans_lt hw.1.2⟩
  have hinj : Function.Injective (scaledPoint x v) := by
    intro a b hab
    refine hw.2.choose (funext fun k => ?_)
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · exact (lt_of_scaledPoint_lt hv0.1.le hv.2 h).ne (congrFun hab k)
    · exact (lt_of_scaledPoint_lt hv0.1.le hv.2 h).ne' (congrFun hab k)
  have hv1 : v ∈ scaleSet x (ConfigurationCell.ofInjective _ hinj) := ⟨hv0, hinj, rfl⟩
  exact ⟨hv0, hinj, le_antisymm (le_of_mem_scaleSet hu hv1 hv.1) (le_of_mem_scaleSet hv1 hw hv.2)⟩

theorem measurableSet_scaleSet (x : Fin n → Fin d → ℝ) (p : Cell d n) :
    MeasurableSet (scaleSet x p) := (ordConnected_scaleSet x p).measurableSet

theorem disjoint_scaleSet (x : Fin n → Fin d → ℝ) {p q : Cell d n} (h : p ≠ q) :
    Disjoint (scaleSet x p) (scaleSet x q) := by
  rw [Set.disjoint_left]
  rintro u ⟨-, h1, rfl⟩ ⟨-, h2, rfl⟩
  exact h rfl

theorem iUnion_scaleSet {x : Fin n → Fin d → ℝ} (hx : Function.Injective x) :
    ⋃ p, scaleSet x p = Set.Ioo 0 1 := by
  ext u
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨p, hp⟩ => hp.1, fun hu =>
    ⟨_, hu, injective_scaledPoint hx (Set.Ioo_subset_Icc_self hu), rfl⟩⟩

theorem scaleSet_tupAct (σ : Equiv.Perm (Fin n)) (x : Fin n → Fin d → ℝ) (p : Cell d n) :
    scaleSet (tupAct σ x) p = scaleSet x (σ⁻¹ • p) := by
  ext u
  refine and_congr_right fun _ => ?_
  simp only [scaledPoint_tupAct]
  constructor
  · rintro ⟨h, rfl⟩
    have h1 : Function.Injective (scaledPoint x u) := by
      have := h.comp σ.injective
      simpa [Function.comp_def, tupAct] using this
    exact ⟨h1, by rw [ofInjective_tupAct σ h1, inv_smul_smul]⟩
  · rintro ⟨h, h1⟩
    exact ⟨h.comp σ.symm.injective, by rw [ofInjective_tupAct σ h, h1, smul_inv_smul]⟩

/-! ### The map -/

/-- **The map from the configuration space to the complex of cells**: the coordinate of the cell `p`
is the measure of the set of the scales `u ∈ (0, 1)` at which the levels of `x` lie in `p`. -/
noncomputable def modelMap (x : Fin n → Fin d → ℝ) : Cell d n → ℝ :=
  fun p => volume.real (scaleSet x p)

theorem volume_scaleSet_ne_top (x : Fin n → Fin d → ℝ) (p : Cell d n) :
    volume (scaleSet x p) ≠ ⊤ :=
  ((measure_mono fun _ (h : _ ∈ scaleSet x p) => h.1).trans_lt measure_Ioo_lt_top).ne

theorem nonempty_scaleSet_of_modelMap_ne_zero {x : Fin n → Fin d → ℝ} {p : Cell d n}
    (h : modelMap x p ≠ 0) : (scaleSet x p).Nonempty := by
  by_contra h1
  rw [Set.not_nonempty_iff_eq_empty] at h1
  exact h (by rw [modelMap, h1, measureReal_empty])

theorem sum_modelMap {x : Fin n → Fin d → ℝ} (hx : Function.Injective x) :
    ∑ p, modelMap x p = 1 := by
  have h := measureReal_biUnion_finset (μ := volume) (s := univ) (f := scaleSet x)
    (fun p _ q _ h => disjoint_scaleSet x h) (fun p _ => measurableSet_scaleSet x p)
    fun p _ => volume_scaleSet_ne_top x p
  simp only [modelMap, ← h, mem_univ, Set.iUnion_true, iUnion_scaleSet hx]
  simp

/-- The cells with a positive coordinate are at most the cell of the configuration. -/
theorem le_of_modelMap_ne_zero {x : Fin n → Fin d → ℝ} (hx : Function.Injective x) {p : Cell d n}
    (h : modelMap x p ≠ 0) : p ≤ ConfigurationCell.ofInjective x hx := by
  obtain ⟨u, hu, h1, rfl⟩ := nonempty_scaleSet_of_modelMap_ne_zero h
  exact ofInjective_le_ofInjective hx h1 fun k a b => lt_of_scaledPoint_lt_self hu.1.le

/-- The map goes to the realization of the complex of the chains of cells. -/
theorem modelMap_mem_realization {x : Fin n → Fin d → ℝ} (hx : Function.Injective x) :
    modelMap x ∈ Realization (cellComplex d n) := by
  refine ⟨fun p => measureReal_nonneg, sum_modelMap hx,
    AKS.supp_nonempty_of_sum (sum_modelMap hx), fun p hp q hq _ => ?_⟩
  obtain ⟨u, hu⟩ := nonempty_scaleSet_of_modelMap_ne_zero (mem_supp.1 (mem_coe.1 hp))
  obtain ⟨v, hv⟩ := nonempty_scaleSet_of_modelMap_ne_zero (mem_supp.1 (mem_coe.1 hq))
  rcases le_total u v with h | h
  · exact Or.inr (le_of_mem_scaleSet hu hv h)
  · exact Or.inl (le_of_mem_scaleSet hv hu h)

/-- The map commutes with permutations of the points. -/
theorem modelMap_tupAct (σ : Equiv.Perm (Fin n)) (x : Fin n → Fin d → ℝ) :
    modelMap (tupAct σ x) = AKS.pAct σ (modelMap x) := by
  funext p
  simp only [modelMap, scaleSet_tupAct, AKS.pAct]

theorem continuousAt_modelMap {x : Fin n → Fin d → ℝ} (hx : Function.Injective x) :
    ContinuousAt modelMap x := by
  refine tendsto_pi_nhds.2 fun p => ?_
  refine (ENNReal.tendsto_toReal (volume_scaleSet_ne_top x p)).comp ?_
  refine tendsto_measure_of_ae_tendsto_indicator (𝓝 x) (measurableSet_scaleSet x p)
    (fun y => measurableSet_scaleSet y p) (B := Set.Ioo 0 1) measurableSet_Ioo
    measure_Ioo_lt_top.ne (Eventually.of_forall fun y u hu => hu.1) ?_
  have hs := scaleSize_pos x
  have h1 : ∀ᵐ u : ℝ, ∀ k : Fin d, ∀ a b, x b k - x a k ≠ u * scaleSize x := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton ((x b k - x a k) / scaleSize x))]
      with u hu h2
    exact hu (Set.mem_singleton_iff.2 (eq_div_iff hs.ne' |>.2 h2.symm))
  filter_upwards [h1] with u hu
  have h2 : ∀ᶠ y in 𝓝 x, ∀ k : Fin d, scaleLevel (fun b => y b k) (u * scaleSize y) =
      scaleLevel (fun b => x b k) (u * scaleSize x) :=
    eventually_all.2 fun k => eventually_scaleLevel_eq
      ((by fun_prop : Continuous fun (y : Fin n → Fin d → ℝ) b => y b k).tendsto x)
      (tendsto_const_nhds.mul (continuousAt_scaleSize hx)) (hu k)
  filter_upwards [h2] with y hy
  have h3 : scaledPoint y u = scaledPoint x u := funext₂ fun a k => congrFun (hy k) a
  simp only [scaleSet, Set.mem_ofPred_eq, h3]

/-- The map is continuous on the configuration space. -/
theorem continuousOn_modelMap :
    ContinuousOn (modelMap (d := d) (n := n)) {x | Function.Injective x} :=
  fun _ hx => (continuousAt_modelMap hx).continuousWithinAt

end TopComb.ConvexEquipartitions
