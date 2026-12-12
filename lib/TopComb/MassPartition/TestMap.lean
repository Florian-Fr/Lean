module

public import TopComb.Index.Products.Regular
public import TopComb.MassPartition.Basic
public import Mathlib.MeasureTheory.Integral.Indicator

/-!
# The test map for equipartitions of measures by hyperplanes

A point `p = (u, a)` of the unit sphere `S^d ⊂ ℝ^{d+1}` (`u ∈ ℝ^d` its first `d` coordinates,
`a` its last) is an oriented affine hyperplane `⟪u, y⟫ = a`, with the open half-space
`⟪u, y⟫ > a` as positive side; the two points with `u = 0` are the hyperplanes at infinity, whose
positive side is everything or nothing. For `x ∈ (S^d)^k` and `β ∈ (ℤ/2)^k` the orthant
`orthant x β` is the open region on side `(-1)^{βᵢ}` of every hyperplane `xᵢ`.

For absolutely continuous probability measures `μ_l` the map
`x ↦ (μ_l(orthant x β) − 2^{-k})_{l, β}` is continuous on `(S^d)^k` (dominated convergence: every
hyperplane, including those at infinity, has null boundary), has coordinate sum zero over `β`, and
is equivariant: the antipode on the factor `i` translates `β` by `eᵢ`. This is the test map of
P. Mani-Levitska, S. Vrećica and R. Živaljević (*Topology and Combinatorics of Partitions of Masses
by Hyperplanes*, arXiv:math/0310377), with values in `j` copies of the reduced regular
representation `U_k`. Its zeros are common equipartitions.

* `exists_orthant_equipartition_of_admissibleOdd`: if `Dickson.AdmissibleOdd k j d`, any `j`
  absolutely continuous probability measures on `ℝ^d` have a common equipartition by `k`
  hyperplanes;
* `exists_orthant_equipartition_mlvz`: the bound `Δ(2^t + r, k) ≤ 2^{t+k-1} + r`, `r < 2^t`;
* `equipartProp_mlvz`: its case `k = 2`, `Δ(m, 2) ≤ m + 2^{⌊log₂ m⌋}` for `m ≥ 1`
  (arXiv:math/0310377, Theorem 39), in the form `EquipartProp m (m + 2 ^ Nat.log 2 m)`.

From the formalization of arXiv:2609.26723 (`papers/2609.26723`): the upper bound of its
Corollary 1.2.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace TopComb.MassPartition

open TopComb.Products

variable {d : ℕ}

/-- The normal `u ∈ ℝ^d` of the oriented hyperplane `p = (u, a) ∈ ℝ^{d+1}`. -/
def hypNormal (p : EuclideanSpace ℝ (Fin (d + 1))) : E d :=
  WithLp.toLp 2 fun i => p (Fin.castSucc i)

/-- The value `⟪u, y⟫ − a` of the oriented hyperplane `p = (u, a)` at `y`. -/
def hypValue (p : EuclideanSpace ℝ (Fin (d + 1))) (y : E d) : ℝ :=
  inner ℝ (hypNormal p) y - p (Fin.last d)

/-- The open orthant on side `(-1)^{βᵢ}` of every hyperplane `xᵢ`. -/
def orthant {k : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin (d + 1))) (β : Fin k → ZMod 2) :
    Set (E d) :=
  {y | ∀ i, 0 < walshSign (β i) * hypValue (x i) y}

theorem hypValue_eq (p : EuclideanSpace ℝ (Fin (d + 1))) (y : E d) :
    hypValue p y = ∑ i, p (Fin.castSucc i) * y i - p (Fin.last d) := by
  simp [hypValue, hypNormal, PiLp.inner_apply, mul_comm]

theorem continuous_hypValue (y : E d) :
    Continuous fun p : EuclideanSpace ℝ (Fin (d + 1)) => hypValue p y := by
  simp_rw [hypValue_eq]
  fun_prop

theorem measurable_hypValue (p : EuclideanSpace ℝ (Fin (d + 1))) :
    Measurable (hypValue p) := by
  unfold hypValue
  fun_prop

theorem hypValue_neg (p : EuclideanSpace ℝ (Fin (d + 1))) (y : E d) :
    hypValue (-p) y = -hypValue p y := by
  simp only [hypValue_eq, PiLp.neg_apply, neg_mul, Finset.sum_neg_distrib]
  ring

theorem measurableSet_orthant {k : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin (d + 1)))
    (β : Fin k → ZMod 2) : MeasurableSet (orthant x β) := by
  have : orthant x β = ⋂ i, {y | 0 < walshSign (β i) * hypValue (x i) y} := by
    ext y; simp [orthant]
  rw [this]
  exact MeasurableSet.iInter fun i =>
    measurableSet_lt measurable_const (measurable_const.mul (measurable_hypValue _))

/-- An affine hyperplane with a nonzero normal is Lebesgue-null. -/
theorem volume_setOf_inner_eq {u : E d} (hu : u ≠ 0) (a : ℝ) :
    volume {y : E d | inner ℝ u y = a} = 0 := by
  have hn : inner ℝ u u ≠ 0 := inner_self_ne_zero.mpr hu
  let K : Submodule ℝ (E d) := LinearMap.ker (innerₛₗ ℝ u)
  have hK : K ≠ ⊤ := by
    intro h
    have : u ∈ K := h ▸ Submodule.mem_top
    exact hn (by simpa [K] using this)
  let y₀ : E d := (a / inner ℝ u u) • u
  have hset : {y : E d | inner ℝ u y = a} = (fun y => y + (-y₀)) ⁻¹' (K : Set (E d)) := by
    ext y
    have : inner ℝ u (y + -y₀) = inner ℝ u y - a := by
      rw [inner_add_right, inner_neg_right, inner_smul_right, div_mul_cancel₀ _ hn,
        ← sub_eq_add_neg]
    simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, K, LinearMap.mem_ker]
    change _ ↔ inner ℝ u (y + -y₀) = 0
    rw [this, sub_eq_zero]
  rw [hset, measure_preimage_add_right]
  exact Measure.addHaar_submodule volume K hK

/-- The point `(u, a)` of a sphere around the origin has `u ≠ 0` or `a ≠ 0`. -/
theorem hypNormal_ne_zero_or {p : EuclideanSpace ℝ (Fin (d + 1))} (hp : p ≠ 0) :
    hypNormal p ≠ 0 ∨ p (Fin.last d) ≠ 0 := by
  by_contra! h
  apply hp
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa using h.2
  · simpa [hypNormal] using congrArg (fun w : E d => w i) h.1

/-- The boundary of a hyperplane of the sphere, at infinity or not, is null for every absolutely
continuous measure. -/
theorem measure_hypValue_eq_zero {μ : Measure (E d)} (hμ : μ ≪ volume)
    {p : EuclideanSpace ℝ (Fin (d + 1))} (hp : p ≠ 0) :
    μ {y | hypValue p y = 0} = 0 := by
  rcases hypNormal_ne_zero_or hp with hu | ha
  · apply hμ
    convert volume_setOf_inner_eq hu (p (Fin.last d)) using 2
    simp [hypValue, sub_eq_zero]
  · by_cases h0 : hypNormal p = 0
    · rw [show {y | hypValue p y = 0} = ∅ by
        ext y
        simp [hypValue, h0, ha]]
      exact measure_empty
    · apply hμ
      convert volume_setOf_inner_eq h0 (p (Fin.last d)) using 2
      simp [hypValue, sub_eq_zero]

/-- The antipode on the factor `i` translates the orthant label by `eᵢ`. -/
theorem orthant_update_neg {k : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin (d + 1))) (i : Fin k)
    (β : Fin k → ZMod 2) :
    orthant (Function.update x i (-x i)) β = orthant x (β + Pi.single i 1) := by
  ext y
  simp only [orthant, mem_ofPred_eq]
  refine forall_congr' fun l => ?_
  rcases eq_or_ne l i with rfl | hl
  · simp [hypValue_neg, walshSign_add, walshSign_one]
  · simp [Function.update_of_ne hl, Pi.single_eq_of_ne hl]

/-- Off the hyperplanes, every point lies in exactly one orthant. -/
theorem existsUnique_mem_orthant {k : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin (d + 1))) {y : E d}
    (hy : ∀ i, hypValue (x i) y ≠ 0) : ∃! β, y ∈ orthant x β := by
  refine ⟨fun i => if 0 < hypValue (x i) y then 0 else 1, fun i => ?_, fun β hβ => ?_⟩
  · dsimp only
    split_ifs with h
    · simpa [walshSign_zero] using h
    · simpa [walshSign_one] using lt_of_le_of_ne (not_lt.mp h) (hy i)
  · funext i
    have hi := hβ i
    have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases h01 (β i) with h | h <;> rw [h] at hi ⊢
    · simp [walshSign_zero] at hi; simp [hi]
    · simp [walshSign_one] at hi; simp [not_lt.mpr hi.le]

/-- Orthants with different labels are disjoint. -/
theorem disjoint_orthant {k : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin (d + 1)))
    {β γ : Fin k → ZMod 2} (h : β ≠ γ) : Disjoint (orthant x β) (orthant x γ) := by
  rw [Set.disjoint_left]
  intro y hβ hγ
  apply h
  have hy : ∀ i, hypValue (x i) y ≠ 0 := fun i hi => by simpa [hi] using hβ i
  exact (existsUnique_mem_orthant x hy).unique hβ hγ

/-- For a probability measure for which the hyperplanes are null, the orthant masses sum to one. -/
theorem sum_measureReal_orthant {k : ℕ} {μ : Measure (E d)} [IsProbabilityMeasure μ]
    (x : Fin k → EuclideanSpace ℝ (Fin (d + 1))) (hx : ∀ i, μ {y | hypValue (x i) y = 0} = 0) :
    ∑ β, μ.real (orthant x β) = 1 := by
  have hunion : μ.real (⋃ β, orthant x β) = ∑ β, μ.real (orthant x β) :=
    measureReal_iUnion_fintype (fun β γ h => disjoint_orthant x h) (measurableSet_orthant x)
  have hnull : μ (⋃ β, orthant x β)ᶜ = 0 := by
    refine measure_mono_null (t := ⋃ i, {y | hypValue (x i) y = 0}) ?_
      (measure_iUnion_null hx)
    intro y hy
    by_contra h
    simp only [mem_iUnion, mem_ofPred_eq, not_exists] at h
    exact hy (mem_iUnion.mpr (existsUnique_mem_orthant x h).exists)
  rw [← hunion, measureReal_def, (prob_compl_eq_zero_iff (MeasurableSet.iUnion
    (measurableSet_orthant x))).mp hnull]
  simp

/-- The orthant masses depend continuously on the hyperplanes. -/
theorem continuous_measureReal_orthant {k : ℕ} {μ : Measure (E d)} [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) (β : Fin k → ZMod 2) :
    Continuous fun x : Fin k → Examples.Sphere d =>
      μ.real (orthant (fun i => (x i : EuclideanSpace ℝ (Fin (d + 1)))) β) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hx₀ : ∀ i, (x₀ i : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := fun i h => by
    simpa [h] using (x₀ i).2
  have hae : ∀ᵐ y ∂μ, ∀ i, hypValue (x₀ i : EuclideanSpace ℝ (Fin (d + 1))) y ≠ 0 := by
    rw [ae_all_iff]
    intro i
    exact measure_mono_null (fun y hy => by simpa using hy) (measure_hypValue_eq_zero hμ (hx₀ i))
  have hlim := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) (𝓝 x₀)
    (measurableSet_orthant _ β) (fun x => measurableSet_orthant
      (fun i => (x i : EuclideanSpace ℝ (Fin (d + 1)))) β) (by
    filter_upwards [hae] with y hy
    have hev : ∀ i, ∀ᶠ x in 𝓝 x₀, (0 < walshSign (β i) *
        hypValue ((x : Fin k → Examples.Sphere d) i : EuclideanSpace ℝ (Fin (d + 1))) y ↔
        0 < walshSign (β i) * hypValue (x₀ i : EuclideanSpace ℝ (Fin (d + 1))) y) := by
      intro i
      have hc : Continuous fun x : Fin k → Examples.Sphere d =>
          walshSign (β i) * hypValue (x i : EuclideanSpace ℝ (Fin (d + 1))) y :=
        continuous_const.mul ((continuous_hypValue y).comp
          (continuous_subtype_val.comp (continuous_apply i)))
      have hs : walshSign (β i) ≠ 0 := by
        unfold walshSign; split_ifs <;> norm_num
      rcases lt_or_gt_of_ne (mul_ne_zero hs (hy i)) with hneg | hpos
      · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hneg)] with x hx
        exact iff_of_false (not_lt.mpr hx.le) (not_lt.mpr hneg.le)
      · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hpos)] with x hx
        exact iff_of_true hx hpos
    filter_upwards [eventually_all.mpr hev] with x hx
    simp only [orthant, mem_ofPred_eq]
    exact forall_congr' hx)
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim

/-- **Equipartitions by `k` hyperplanes from the parity condition.** If `D_k^j` has a monomial
with odd coefficient whose exponents are at most `d` (`Dickson.AdmissibleOdd k j d`), then any
`j` absolutely continuous probability measures on `ℝ^d` have a common equipartition by `k`
oriented affine hyperplanes (points of `S^d`, possibly at infinity): every orthant has mass
`2^{-k}` for every measure. -/
theorem exists_orthant_equipartition_of_admissibleOdd {k j : ℕ}
    (h : Dickson.AdmissibleOdd k j d) (μ : Fin j → Measure (E d))
    (hμ : ∀ l, IsProbabilityMeasure (μ l) ∧ μ l ≪ volume) :
    ∃ x : Fin k → Examples.Sphere d, ∀ l β,
      μ l (orthant (fun i => (x i : EuclideanSpace ℝ (Fin (d + 1)))) β) = (2 ^ k)⁻¹ := by
  have := fun l => (hμ l).1
  let F : (Fin k → Examples.Sphere d) → Fin j → (Fin k → ZMod 2) → ℝ := fun x l β =>
    (μ l).real (orthant (fun i => (x i : EuclideanSpace ℝ (Fin (d + 1)))) β) - (2 ^ k)⁻¹
  have hF : Continuous F := continuous_pi fun l => continuous_pi fun β =>
    (continuous_measureReal_orthant (hμ l).2 β).sub continuous_const
  have hsum : ∀ x l, ∑ β, F x l β = 0 := by
    intro x l
    simp only [F, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
    rw [sum_measureReal_orthant _ fun i => measure_hypValue_eq_zero (hμ l).2 (fun h0 => by
      simpa [h0] using (x i).2)]
    simp [ZMod.card]
  have hFeq : ∀ x i l β, F (Function.update x i (-x i)) l β = F x l (β + Pi.single i 1) := by
    intro x i l β
    simp only [F]
    congr 2
    rw [← orthant_update_neg]
    congr 1
    funext l'
    rcases eq_or_ne l' i with rfl | hl
    · simp
    · simp [Function.update_of_ne hl]
  obtain ⟨x, hx⟩ := exists_zero_regular_of_admissibleOdd h F hF hsum hFeq
  refine ⟨x, fun l β => ?_⟩
  have h0 := congrFun (congrFun hx l) β
  simp only [F, Pi.zero_apply, sub_eq_zero] at h0
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, h0,
    ENNReal.ofReal_inv_of_pos (by positivity)]
  simp

/-- **The Mani-Levitska–Vrećica–Živaljević bound** `Δ(2^t + r, k) ≤ 2^{t+k-1} + r` for
`r < 2^t` (arXiv:math/0310377; Theorem 3.2 of arXiv:1502.02975): any `2^t + r` absolutely
continuous probability measures on `ℝ^{2^{t+k-1}+r}` have a common equipartition by `k` oriented
affine hyperplanes. -/
theorem exists_orthant_equipartition_mlvz {k t r : ℕ} (hr : r < 2 ^ t)
    (μ : Fin (2 ^ t + r) → Measure (E (2 ^ (t + k - 1) + r)))
    (hμ : ∀ l, IsProbabilityMeasure (μ l) ∧ μ l ≪ volume) :
    ∃ x : Fin k → Examples.Sphere (2 ^ (t + k - 1) + r), ∀ l β,
      μ l (orthant (fun i => (x i : EuclideanSpace ℝ (Fin _))) β) = (2 ^ k)⁻¹ :=
  exists_orthant_equipartition_of_admissibleOdd (Dickson.admissibleOdd_mlvz hr) μ hμ

/-- A common equipartition by two oriented hyperplanes in the sense of orthants is one in the
sense of `IsEquipartition`. -/
theorem isEquipartition_of_orthant {μ : Measure (E d)}
    (x : Fin 2 → EuclideanSpace ℝ (Fin (d + 1)))
    (h : ∀ β, μ (orthant x β) = 1 / 4) :
    IsEquipartition μ (hypNormal (x 0)) (x 0 (Fin.last d))
      (hypNormal (x 1)) (x 1 (Fin.last d)) := by
  have key : ∀ s : SignType, s ≠ 0 → ∃ b : ZMod 2, walshSign b = (s : ℝ) := by
    intro s hs
    rcases s with _ | _ | _
    · exact absurd rfl hs
    · exact ⟨1, by simp [walshSign_one]⟩
    · exact ⟨0, by simp [walshSign_zero]⟩
  intro s t hs ht
  obtain ⟨b₀, hb₀⟩ := key s hs
  obtain ⟨b₁, hb₁⟩ := key t ht
  convert h ![b₀, b₁] using 2
  ext y
  simp [orthant, Fin.forall_fin_two, hypValue, hb₀, hb₁]

/-- **The Mani-Levitska–Vrećica–Živaljević bound for two hyperplanes**, `Δ(m, 2) ≤ m +
2^{⌊log₂ m⌋}` for `m ≥ 1` (arXiv:math/0310377, Theorem 39): any `m` absolutely continuous
probability measures on `ℝ^{m + 2^{⌊log₂ m⌋}}` have a common equipartition by two affine
hyperplanes. -/
theorem equipartProp_mlvz {m : ℕ} (hm : 1 ≤ m) : EquipartProp m (m + 2 ^ Nat.log 2 m) := by
  obtain ⟨t, ht_def⟩ : ∃ t, Nat.log 2 m = t := ⟨_, rfl⟩
  rw [ht_def]
  intro μ hμ
  have ht : 2 ^ t ≤ m := ht_def ▸ Nat.pow_log_le_self 2 (by omega)
  have ht' : m < 2 ^ (t + 1) := ht_def ▸ Nat.lt_pow_succ_log_self (by norm_num) m
  have hadm := Dickson.admissibleOdd_two (t := t) (r := m - 2 ^ t) (by rw [pow_succ] at ht'; omega)
  rw [show 2 ^ t + (m - 2 ^ t) = m by omega,
    show 2 ^ (t + 1) + (m - 2 ^ t) = m + 2 ^ t by rw [pow_succ]; omega] at hadm
  obtain ⟨x, hx⟩ := exists_orthant_equipartition_of_admissibleOdd hadm μ hμ
  exact ⟨_, _, _, _, fun l => isEquipartition_of_orthant _ fun β => by
    rw [hx l β]; norm_num⟩

end TopComb.MassPartition
