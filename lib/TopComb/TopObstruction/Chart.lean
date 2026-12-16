module

public import TopComb.TopObstruction.Homogeneous
public import TopComb.Obstruction.DegreeCalculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section

/-!
# The simplex chart and the obstruction cochain of a simplexwise linear map

* `sum_bary`, `bary_injective`, `exists_bary_eq`: the barycentric coordinates `bary b` identify
  `V` with the hyperplane `∑ αᵢ = 1` of `ℝ^{m+2}`;
* `isOpen_simplexInt`, `isBounded_simplexInt`, `closure_simplexInt_subset`,
  `subset_closure_simplexInt`: the standard simplex is a bounded convex body;
* `sum_bary_smul_eq`: the affine map `z ↦ ∑ᵢ (bary b z i) • Y i` is `Y 0`-centred with linear part
  `z ↦ ∑ₖ (b.repr z k) • (Y (k + 1) - Y 0)`, whose determinant is `hdet b Y`;
* `obs_linMap`: for the simplexwise linear map with vertex values `y` and an ordered face `x`
  with `hdet b (y ∘ x) ≠ 0`, the obstruction cochain is `[0 ∈ int (y ∘ x)] · sign hdet b (y ∘ x)`.
-/

noncomputable section

open Finset Metric Set TauCeti

namespace TopComb.TopObstruction

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
  (b : Module.Basis (Fin (m + 1)) ℝ V)

@[simp] theorem bary_zero_idx (z : V) : bary b z 0 = 1 / (m + 2) - ∑ i, b.repr z i := rfl

@[simp] theorem bary_succ (z : V) (i : Fin (m + 1)) :
    bary b z i.succ = 1 / (m + 2) + b.repr z i := rfl

theorem sum_bary (z : V) : ∑ i, bary b z i = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [bary_zero_idx, bary_succ, Finset.sum_add_distrib, Finset.sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have h : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  push_cast
  ring

theorem bary_injective : Function.Injective (bary b) := by
  intro z z' h
  apply b.ext_elem
  intro i
  have h' := congrFun h i.succ
  simp only [bary_succ] at h'
  linarith

/-- The point of `V` with barycentric coordinates `α`. -/
def baryInv (α : Fin (m + 2) → ℝ) : V :=
  ∑ k, (α k.succ - 1 / (m + 2)) • b k

theorem continuous_baryInv : Continuous (baryInv b) :=
  continuous_finsetSum _ fun k _ =>
    ((continuous_apply k.succ).sub continuous_const).smul continuous_const

theorem bary_baryInv {α : Fin (m + 2) → ℝ} (hα : ∑ i, α i = 1) : bary b (baryInv b α) = α := by
  have hrep : ∀ k, b.repr (baryInv b α) k = α k.succ - 1 / (m + 2) := by
    intro k
    simp [baryInv, map_sum, Finsupp.single_apply]
  funext i
  cases i using Fin.cases with
  | zero =>
    simp only [bary_zero_idx, hrep, Finset.sum_sub_distrib, Finset.sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Fin.sum_univ_succ] at hα
    have h : (1 : ℝ) / (m + 2) + ((m + 1 : ℕ) : ℝ) * (1 / (m + 2)) = 1 := by
      have : (m : ℝ) + 2 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    linarith
  | succ i =>
    rw [bary_succ, hrep]
    ring

/-- Every point of the hyperplane `∑ αᵢ = 1` has barycentric coordinates in `V`. -/
theorem exists_bary_eq {α : Fin (m + 2) → ℝ} (hα : ∑ i, α i = 1) :
    ∃ z : V, bary b z = α :=
  ⟨baryInv b α, bary_baryInv b hα⟩

theorem bary_comb {s t : ℝ} (hst : s + t = 1) (z z' : V) (i : Fin (m + 2)) :
    bary b (s • z + t • z') i = s * bary b z i + t * bary b z' i := by
  cases i using Fin.cases with
  | zero =>
    simp only [bary_zero_idx, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination (-(1 / ((m : ℝ) + 2))) * hst
  | succ i =>
    simp only [bary_succ, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    linear_combination (-(1 / ((m : ℝ) + 2))) * hst

theorem convex_simplexInt : Convex ℝ (simplexInt b) := by
  intro z hz z' hz' s t hs ht hst i
  rw [bary_comb b hst]
  rcases hs.lt_or_eq with hs | hs
  · exact add_pos_of_pos_of_nonneg (mul_pos hs (hz i)) (mul_nonneg ht (hz' i).le)
  · subst hs
    rw [zero_add] at hst
    subst hst
    simpa using hz' i

theorem zero_mem_simplexInt : (0 : V) ∈ simplexInt b := by
  intro i
  cases i using Fin.cases with
  | zero => simp only [bary_zero_idx, map_zero, Finsupp.coe_zero, Pi.zero_apply,
      Finset.sum_const_zero, sub_zero]; positivity
  | succ i => simp only [bary_succ, map_zero, Finsupp.coe_zero, Pi.zero_apply, add_zero]; positivity

theorem continuous_bary (i : Fin (m + 2)) [FiniteDimensional ℝ V] :
    Continuous fun z => bary b z i := by
  have hc : ∀ k, Continuous fun z : V => b.repr z k := fun k =>
    (b.coord k).continuous_of_finiteDimensional
  cases i using Fin.cases with
  | zero => exact continuous_const.sub (continuous_finsetSum _ fun k _ => hc k)
  | succ i => exact continuous_const.add (hc i)

theorem isOpen_simplexInt [FiniteDimensional ℝ V] : IsOpen (simplexInt b) := by
  have : simplexInt b = ⋂ i, {z | 0 < bary b z i} := by
    ext z
    simp [simplexInt]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_bary b i)

theorem isBounded_simplexInt : Bornology.IsBounded (simplexInt b) := by
  rw [isBounded_iff_subset_closedBall 0]
  refine ⟨∑ k, ‖b k‖, fun z hz => ?_⟩
  have hb : ∀ k, |b.repr z k| ≤ 1 := by
    intro k
    have h0 := hz 0
    have hk := hz k.succ
    simp only [bary_zero_idx, bary_succ] at h0 hk
    have hall : ∀ j, -(1 / ((m : ℝ) + 2)) < b.repr z j := fun j => by
      have := hz j.succ
      simp only [bary_succ] at this
      linarith
    have hsum : ∑ j, b.repr z j = b.repr z k + ∑ j ∈ univ.erase k, b.repr z j :=
      (Finset.add_sum_erase _ _ (mem_univ k)).symm
    have hrest : -((m : ℝ) / (m + 2)) ≤ ∑ j ∈ univ.erase k, b.repr z j := by
      calc -((m : ℝ) / (m + 2)) = ∑ _j ∈ univ.erase k, -(1 / ((m : ℝ) + 2)) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ k), card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
        _ ≤ ∑ j ∈ univ.erase k, b.repr z j :=
            Finset.sum_le_sum fun j _ => (hall j).le
    have hm : (0 : ℝ) < m + 2 := by positivity
    have h1 : b.repr z k < 1 := by
      have : (1 : ℝ) / (m + 2) + (m : ℝ) / (m + 2) ≤ 1 := by
        rw [← add_div, div_le_one hm]
        linarith
      linarith
    have h2 : -1 < b.repr z k := by
      have : (1 : ℝ) / (m + 2) ≤ 1 := by rw [div_le_one hm]; linarith
      linarith [hall k]
    rw [abs_le]
    constructor <;> linarith
  rw [mem_closedBall, dist_zero_right]
  conv_lhs => rw [← b.sum_repr z]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hb k))

theorem closure_simplexInt_subset [FiniteDimensional ℝ V] :
    closure (simplexInt b) ⊆ {z | ∀ i, 0 ≤ bary b z i} := by
  refine closure_minimal (fun z hz i => (hz i).le) ?_
  have : {z : V | ∀ i, 0 ≤ bary b z i} = ⋂ i, {z | 0 ≤ bary b z i} := by
    ext z
    simp
  rw [this]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_bary b i)

theorem bary_smul (s : ℝ) (z : V) (i : Fin (m + 2)) :
    bary b (s • z) i = s * bary b z i + (1 - s) * (1 / (m + 2)) := by
  cases i using Fin.cases with
  | zero =>
    simp only [bary_zero_idx, map_smul, Finsupp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring
  | succ i =>
    simp only [bary_succ, map_smul, Finsupp.smul_apply, smul_eq_mul]
    ring

theorem subset_closure_simplexInt [FiniteDimensional ℝ V] :
    {z | ∀ i, 0 ≤ bary b z i} ⊆ closure (simplexInt b) := by
  intro z hz
  have hm : (0 : ℝ) < 1 / (m + 2) := by positivity
  have hlim : Filter.Tendsto (fun s : ℝ => (1 - s) • z) (nhdsWithin 0 (Ioo 0 1)) (nhds z) := by
    have hc : Continuous fun s : ℝ => (1 - s) • z :=
      (continuous_const.sub continuous_id).smul continuous_const
    have := hc.tendsto 0
    simp only [sub_zero, one_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have : (nhdsWithin (0 : ℝ) (Ioo 0 1)).NeBot := left_nhdsWithin_Ioo_neBot zero_lt_one
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with s hs i
  rw [bary_smul]
  have h1 : 0 ≤ (1 - s) * bary b z i := mul_nonneg (by linarith [hs.2]) (hz i)
  have h2 : 0 < (1 - (1 - s)) * (1 / (m + 2)) := mul_pos (by linarith [hs.1]) hm
  linarith

theorem frontier_simplexInt_subset [FiniteDimensional ℝ V] :
    frontier (simplexInt b) ⊆ {z | (∀ i, 0 ≤ bary b z i) ∧ ∃ i, bary b z i = 0} := by
  intro z hz
  rw [(isOpen_simplexInt b).frontier_eq] at hz
  refine ⟨closure_simplexInt_subset b hz.1, ?_⟩
  by_contra h
  push Not at h
  exact hz.2 fun i => lt_of_le_of_ne (closure_simplexInt_subset b hz.1 i) (h i).symm

/-! ## The affine map of a simplex -/

/-- The affine map `z ↦ ∑ᵢ (bary b z i) • Y i`, written through its linear part. -/
theorem sum_bary_smul_eq (Y : Fin (m + 2) → V) (z : V) :
    ∑ i, bary b z i • Y i =
      ∑ i, (1 / ((m : ℝ) + 2)) • Y i + ∑ k, b.repr z k • (Y k.succ - Y 0) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i => (1 / ((m : ℝ) + 2)) • Y i)]
  simp only [bary_zero_idx, bary_succ, sub_smul, add_smul, Finset.sum_add_distrib, smul_sub,
    Finset.sum_sub_distrib, Finset.sum_smul]
  abel

/-- The linear part of the affine map of a simplex. -/
def linPart (Y : Fin (m + 2) → V) : V →ₗ[ℝ] V :=
  ∑ k, (b.coord k).smulRight (Y k.succ - Y 0)

theorem linPart_apply (Y : Fin (m + 2) → V) (z : V) :
    linPart b Y z = ∑ k, b.repr z k • (Y k.succ - Y 0) := by
  simp [linPart, LinearMap.sum_apply]

theorem det_linPart (Y : Fin (m + 2) → V) : LinearMap.det (linPart b Y) = hdet b Y := by
  have h := Module.Basis.det_comp b (linPart b Y) b
  rw [Module.Basis.det_self, mul_one] at h
  rw [← h, hdet_eq_det]
  congr 1
  funext k
  rw [Function.comp_apply, linPart_apply]
  simp [Finsupp.single_apply]

variable {U : Type*} [DecidableEq U] [Fintype U]

theorem linMap_chart (y : U → V) (x : Fin (m + 2) → U) (z : V) :
    linMap y (chart b x z) = ∑ i, bary b z i • y (x i) := by
  simp only [linMap, chart, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (x i)]
  · simp
  · intro u _ hu
    rw [ite_eq_right (Ne.symm hu), zero_smul]
  · simp

open scoped Classical in
/-- **The obstruction cochain of a simplexwise linear map.** -/
theorem obs_linMap [FiniteDimensional ℝ V] (y : U → V) (x : Fin (m + 2) → U)
    (hY : hdet b (fun i => y (x i)) ≠ 0) :
    obs b (linMap y) x =
      if Inside (fun i => y (x i)) then (SignType.sign (hdet b fun i => y (x i)) : ℤ) else 0 := by
  set Y : Fin (m + 2) → V := fun i => y (x i) with hYdef
  have hg : (fun z => linMap y (chart b x z)) =
      fun z => ∑ i, (1 / ((m : ℝ) + 2)) • Y i + linPart b Y z := by
    funext z
    rw [linMap_chart, sum_bary_smul_eq, linPart_apply]
  have hcont : Continuous fun z => linMap y (chart b x z) := by
    rw [hg]
    exact continuous_const.add (linPart b Y).continuous_of_finiteDimensional
  unfold obs
  by_cases hin : Inside Y
  · rw [ite_eq_left hin]
    obtain ⟨α, hpos, hα1, hαY⟩ := hin
    obtain ⟨z₀, hz₀⟩ := exists_bary_eq b hα1
    have hz₀Ω : z₀ ∈ simplexInt b := fun i => by rw [hz₀]; exact hpos i
    have huniq : ∀ z ∈ closure (simplexInt b), linMap y (chart b x z) = 0 → z = z₀ := by
      intro z _ hz
      rw [linMap_chart] at hz
      apply bary_injective b
      rw [hz₀]
      exact (existsUnique_hcoord_comb b hY (hcoord b 0)).unique
        (hcoord_eq_sum b (sum_bary b z) hz).symm (hcoord_eq_sum b hα1 hαY).symm
    have hderiv : HasFDerivAt (fun z => linMap y (chart b x z))
        (LinearMap.toContinuousLinearMap (linPart b Y)) z₀ := by
      rw [hg]
      exact (LinearMap.toContinuousLinearMap (linPart b Y)).hasFDerivAt.const_add _
    have hdet : (LinearMap.toContinuousLinearMap (linPart b Y)).det = hdet b Y := by
      rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, det_linPart]
    rw [brouwerDegree_eq_sign_det_of_unique (isOpen_simplexInt b) (isBounded_simplexInt b)
      hcont.continuousOn hz₀Ω (by rw [linMap_chart, hz₀]; exact hαY) huniq hderiv
      (by rw [hdet]; exact hY), hdet]
  · rw [ite_eq_right hin]
    refine brouwerDegree_eq_zero_of_forall_ne fun z hz hz0 => hin ?_
    rw [linMap_chart] at hz0
    exact ⟨bary b z, hz, sum_bary b z, hz0⟩

end TopComb.TopObstruction
