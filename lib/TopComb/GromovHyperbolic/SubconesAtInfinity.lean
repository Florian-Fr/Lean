module

public import TopComb.GromovHyperbolic.RealTrees
public import TopComb.PointedConvergence.Cones

/-!
# Hyperbolic spaces look like trees on the large scale

A space `Y` is a **subcone at infinity** of `X` if every finite set of points of `Y` is, with all
its distances, a limit of finite sets of points of `X` with the distances divided by numbers that
tend to infinity (`IsSubconeAtInfinity Y X`). The asymptotic cones of `X`, and the pointed
Gromov–Hausdorff limits of `(c i X, p i)` for `c i → 0`, are subcones at infinity
(`isSubconeAtInfinity_of_tendstoPointed`, `isSubconeAtInfinity_of_isAsymptoticCone`).

## Main results

* `IsSubconeAtInfinity.isGromovHyperbolicWith_zero`: the subcones at infinity of a hyperbolic space
  are `0`-hyperbolic, and so are subspaces of real trees
  (`IsSubconeAtInfinity.exists_isometry_isRealTree`).
* `IsSubconeAtInfinity.isRealTree`: **the connected subcones at infinity of a hyperbolic space are
  real trees**. The connectedness is necessary, since subsets of subcones are subcones
  (`IsSubconeAtInfinity.of_isometry`).
* `IsGromovHyperbolicWith.of_tendstoPointed`: `δ`-hyperbolicity is preserved by pointed
  Gromov–Hausdorff limits.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Definition 8.4.13 and
  Lemma 8.4.14
-/

@[expose] public section

open Set Metric TauCeti Filter Topology
open TopComb.MetricConvergence TopComb.PointedConvergence

namespace TopComb.GromovHyperbolic

universe u

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z] {δ : ℝ}

/-- The space `Y` is a **subcone at infinity** of `X`: for every finite set `S` of points of `Y`
there are numbers `N i → ∞` and maps `q i : Y → X` such that `dist (q i y) (q i z) / N i → dist y z`
for all `y`, `z` in `S`. -/
def IsSubconeAtInfinity (Y X : Type*) [PseudoMetricSpace Y] [PseudoMetricSpace X] : Prop :=
  ∀ S : Finset Y, ∃ N : ℕ → ℝ, Tendsto N atTop atTop ∧ ∃ q : ℕ → Y → X, ∀ y ∈ S, ∀ z ∈ S,
    Tendsto (fun i ↦ dist (q i y) (q i z) / N i) atTop (𝓝 (dist y z))

/-- Subspaces of subcones at infinity are subcones at infinity. -/
theorem IsSubconeAtInfinity.of_isometry (h : IsSubconeAtInfinity Y X) {f : Z → Y}
    (hf : Isometry f) : IsSubconeAtInfinity Z X := by
  classical
  intro S
  obtain ⟨N, hN, q, hq⟩ := h (S.image f)
  exact ⟨N, hN, fun i ↦ q i ∘ f, fun y hy z hz ↦ by
    simpa only [hf.dist_eq, Function.comp_apply] using
      hq _ (Finset.mem_image_of_mem f hy) _ (Finset.mem_image_of_mem f hz)⟩

/-- **Hyperbolicity is preserved by limits**: if `Y` is a pointed Gromov–Hausdorff limit of
`d i`-hyperbolic spaces and `d i → δ`, then `Y` is `δ`-hyperbolic. -/
theorem _root_.Metric.IsGromovHyperbolicWith.of_tendstoPointed {ι : Type*} {l : Filter ι} [l.NeBot]
    {A : ι → Type*} [∀ i, PseudoMetricSpace (A i)] {p : ∀ i, A i} {o : Y} {d : ι → ℝ}
    (hA : ∀ i, IsGromovHyperbolicWith (d i) (A i)) (hd : Tendsto d l (𝓝 δ))
    (h : TendstoPointed p l o) : IsGromovHyperbolicWith δ Y := by
  refine ⟨ge_of_tendsto' hd fun i ↦ (hA i).nonneg, fun w x y z ↦ ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨i, ⟨q, -, hq⟩, hi⟩ := ((h.eventually_exists_points ![w, x, y, z]
    (show 0 < ε / 4 by positivity)).and (hd.eventually_lt_const
      (show δ < δ + ε / 4 by linarith))).exists
  have h1 := (hA i).le_gromovProduct (q 0) (q 1) (q 2) (q 3)
  have h01 := abs_le.1 (hq 0 1)
  have h02 := abs_le.1 (hq 0 2)
  have h03 := abs_le.1 (hq 0 3)
  have h12 := abs_le.1 (hq 1 2)
  have h13 := abs_le.1 (hq 1 3)
  have h23 := abs_le.1 (hq 2 3)
  simp only [Matrix.cons_val] at h01 h02 h03 h12 h13 h23
  simp only [gromovProduct_eq] at h1 ⊢
  rcases min_le_iff.1 (sub_le_iff_le_add.1 h1) with h2 | h2
  · linarith [min_le_left ((dist w x + dist w y - dist x y) / 2)
      ((dist w y + dist w z - dist y z) / 2)]
  · linarith [min_le_right ((dist w x + dist w y - dist x y) / 2)
      ((dist w y + dist w z - dist y z) / 2)]

/-- **The subcones at infinity of a hyperbolic space are `0`-hyperbolic.** -/
theorem IsSubconeAtInfinity.isGromovHyperbolicWith_zero [IsGromovHyperbolic X]
    (h : IsSubconeAtInfinity Y X) : IsGromovHyperbolicWith 0 Y := by
  classical
  obtain ⟨δ, hδ⟩ := (isGromovHyperbolic_iff X).1 ‹_›
  refine ⟨le_rfl, fun w x y z ↦ ?_⟩
  obtain ⟨N, hN, q, hq⟩ := h {w, x, y, z}
  have hg {a b c : Y} (ha : a ∈ ({w, x, y, z} : Finset Y)) (hb : b ∈ ({w, x, y, z} : Finset Y))
      (hc : c ∈ ({w, x, y, z} : Finset Y)) :
      Tendsto (fun i ↦ gromovProduct (q i a) (q i b) (q i c) / N i) atTop
        (𝓝 (gromovProduct a b c)) := by
    simp only [gromovProduct_eq]
    refine (((hq a ha b hb).add (hq a ha c hc)).sub (hq b hb c hc)).div_const 2 |>.congr fun i ↦ ?_
    ring
  refine le_of_tendsto_of_tendsto (((hg (by simp) (by simp) (by simp)).min
    (hg (by simp) (by simp) (by simp))).sub (hN.const_div_atTop δ))
    (hg (by simp) (by simp) (by simp)) ?_
  filter_upwards [hN.eventually_gt_atTop 0] with i hi
  rw [min_div_div_right hi.le, ← sub_div]
  exact div_le_div_of_nonneg_right (hδ.le_gromovProduct _ _ _ _) hi.le

/-- **A subcone at infinity of a hyperbolic space is a subspace of a real tree.** This applies in
particular to finite spaces. -/
theorem IsSubconeAtInfinity.exists_isometry_isRealTree {Y : Type u} [MetricSpace Y] [Nonempty Y]
    [IsGromovHyperbolic X] (h : IsSubconeAtInfinity Y X) :
    ∃ (T : Type u) (_ : MetricSpace T) (f : Y → T), IsRealTree T ∧ Isometry f := by
  obtain ⟨o⟩ := ‹Nonempty Y›
  obtain ⟨T, hT, f, h1, h2, -⟩ :=
    GromovHyperbolic.exists_isometry_isRealTree h.isGromovHyperbolicWith_zero o
  exact ⟨T, hT, f, h1, h2⟩

/-- **The connected subcones at infinity of a hyperbolic space are real trees.** This is the second
part of Lemma 8.4.14 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001). -/
theorem IsSubconeAtInfinity.isRealTree {Y : Type*} [MetricSpace Y] [PreconnectedSpace Y]
    [IsGromovHyperbolic X] (h : IsSubconeAtInfinity Y X) : IsRealTree Y :=
  (isRealTree_iff_preconnectedSpace Y).2 ⟨‹_›, h.isGromovHyperbolicWith_zero⟩

/-! ### Limits of scaled spaces -/

/-- **A pointed Gromov–Hausdorff limit of the spaces `(c i X, p i)` with `c i → 0`, `c i > 0`, is a
subcone at infinity of `X`.** -/
theorem isSubconeAtInfinity_of_tendstoPointed {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hc0 : ∀ i, 0 < c i) {p : ℕ → X} {o : Y}
    (h : TendstoPointed (fun i ↦ toScaled (c i) (p i)) atTop o) : IsSubconeAtInfinity Y X := by
  classical
  intro S
  -- For every `n` the points of `S` are approximated up to `1 / (n + 1)` for large `i`.
  have h1 (n : ℕ) : ∃ i ≥ n, ∃ q : S → X, ∀ y z : S,
      |c i * dist (q y) (q z) - dist (y : Y) z| ≤ 1 / ((n : ℝ) + 1) := by
    obtain ⟨i, ⟨q, -, hq⟩, hi⟩ := ((h.eventually_exists_points (fun y : S ↦ (y : Y))
      (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)).and (eventually_ge_atTop n)).exists
    refine ⟨i, hi, fun y ↦ (toScaled (c i)).symm (q y), fun y z ↦ ?_⟩
    have := hq y z
    rwa [dist_scaledSpace, abs_of_pos (hc0 i)] at this
  choose i hi q hq using h1
  have hi' : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
  refine ⟨fun n ↦ (c (i n))⁻¹, (tendsto_nhdsWithin_iff.2
    ⟨hc.comp hi', .of_forall fun n ↦ hc0 (i n)⟩).inv_tendsto_nhdsGT_zero,
    fun n y ↦ if hy : y ∈ S then q n ⟨y, hy⟩ else p 0, fun y hy z hz ↦ ?_⟩
  simp only [hy, hz, ↓reduceDIte, div_inv_eq_mul]
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [Real.dist_eq, mul_comm]
  exact hq n ⟨y, hy⟩ ⟨z, hz⟩

/-- **The asymptotic cones are subcones at infinity.** -/
theorem isSubconeAtInfinity_of_isAsymptoticCone {p : X} {o : Y} (h : IsAsymptoticCone p o) :
    IsSubconeAtInfinity Y X :=
  isSubconeAtInfinity_of_tendstoPointed (c := fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ by positivity)
    (isAsymptoticCone_iff_seq.1 h _ tendsto_one_div_add_atTop_nhds_zero_nat fun _ ↦ by positivity)

/-- **The asymptotic cones of a hyperbolic length space are real trees.** -/
theorem isRealTree_of_isAsymptoticCone {T : Type*} [MetricSpace T] [CompleteSpace T]
    [IsLengthSpace X] [IsGromovHyperbolic X] {p : X} {o : T} (h : IsAsymptoticCone p o) :
    IsRealTree T := by
  have : IsLengthSpace T := TendstoPointed.isLengthSpace h
    (Eventually.frequently (eventually_mem_nhdsWithin.mono fun c (hc : 0 < c) ↦
      have := NeZero.mk hc.ne'
      inferInstance))
  exact isRealTree_of_isLengthSpace
    (isSubconeAtInfinity_of_isAsymptoticCone h).isGromovHyperbolicWith_zero

end TopComb.GromovHyperbolic
