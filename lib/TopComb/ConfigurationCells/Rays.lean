module

public import TopComb.ConfigurationCells.Charts
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

@[expose] public section

/-!
# The part of a chart that is renumbered into a cell

Let `codim a = codim l + 1` and let `σ` be a permutation. The tuples `x` of `chart a` for which
`x ∘ σ` lies in `cell l` form the preimage of an open ray under the linear map `gaps a`, or there is
no such tuple.

* `lt_of_gaps_eq_smul`: for `x ∈ chart a` the first coordinate in which two points of `x` differ,
  and the sign of the difference, depend only on the direction of `gaps a x`;
* `rayPerms l a`: the permutations `σ` for which there is such a tuple;
* `mem_cell_comp_iff`, `exists_ray`: the description of these tuples by a ray.

The number of elements of `rayPerms l a` is the number of ways in which the cell of type `a` lies in
the closure of the cell of type `l`.
-/

noncomputable section

namespace TopComb.ConfigurationCells

open Module Topology

variable {d N : ℕ} {a l : Fin N → Fin d} {x y : Tuple d N}

/-- If no gap between `i` and `j` has a level at most `m`, the difference of the coordinates `m` of
the points `i` and `j` is a sum of components of `gaps a x`. -/
theorem sub_eq_smul_of_gaps {t : ℝ} (h : gaps a y = t • gaps a x) {m : Fin d} {i j : Fin (N + 1)}
    (hij : i ≤ j) (hm : ∀ k : Fin N, i.1 ≤ k.1 → k.1 < j.1 → m < a k) :
    y j m - y i m = t * (x j m - x i m) := by
  obtain ⟨j, hj⟩ := j
  change i.1 ≤ j at hij
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have h₁ := ih (by omega) fun k h₁ h₂ ↦ hm k h₁ (h₂.trans (Nat.lt_succ_self j))
    let k : Fin N := ⟨j, by omega⟩
    have h₂ : y k.succ m - y k.castSucc m = t * (x k.succ m - x k.castSucc m) :=
      congrArg (· ⟨(k, m), hm k hij (Nat.lt_succ_self j)⟩) h
    change y k.succ m - y i m = t * (x k.succ m - x i m)
    change y k.castSucc m - y i m = t * (x k.castSucc m - x i m) at h₁
    linear_combination h₁ + h₂

/-- For `x ∈ chart a` the lexicographic comparison of two points of `x`, together with the first
coordinate in which they differ, depends only on the direction of `gaps a x`. -/
theorem lt_of_gaps_eq_smul (hx : x ∈ chart a) (hy : y ∈ chart a) {t : ℝ} (ht : 0 < t)
    (h : gaps a y = t • gaps a x) {i j : Fin (N + 1)} {m : Fin d}
    (h₁ : ∀ m' < m, x i m' = x j m') (h₂ : x i m < x j m) :
    (∀ m' < m, y i m' = y j m') ∧ y i m < y j m := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · obtain ⟨k, hk₁, hk₂, hk₃⟩ := exists_min_gap a hij
    have hmk : m ≤ a k := not_lt.mp fun hlt ↦ (hx i j k hk₁ hk₂ hk₃).ne (h₁ _ hlt)
    have key (m' : Fin d) (hm' : m' < a k) := sub_eq_smul_of_gaps h hij.le (m := m')
      fun k' h₁ h₂ ↦ hm'.trans_le (hk₃ k' h₁ h₂)
    refine ⟨fun m' hm' ↦ ?_, ?_⟩
    · have := key m' (hm'.trans_le hmk)
      rw [h₁ m' hm', sub_self, mul_zero, sub_eq_zero] at this
      exact this.symm
    · rcases eq_or_lt_of_le hmk with rfl | hlt
      · exact hy i j k hk₁ hk₂ hk₃
      · exact sub_pos.mp (key m hlt ▸ mul_pos ht (sub_pos.mpr h₂))
  · exact absurd h₂ (lt_irrefl _)
  · obtain ⟨k, hk₁, hk₂, hk₃⟩ := exists_min_gap a hij
    have hmk : m < a k := by
      refine lt_of_le_of_ne (not_lt.mp fun hlt ↦ (hx j i k hk₁ hk₂ hk₃).ne' (h₁ _ hlt)) ?_
      rintro rfl
      exact lt_asymm h₂ (hx j i k hk₁ hk₂ hk₃)
    have key (m' : Fin d) (hm' : m' < a k) := sub_eq_smul_of_gaps h hij.le (m := m')
      fun k' h₁ h₂ ↦ hm'.trans_le (hk₃ k' h₁ h₂)
    refine ⟨fun m' hm' ↦ ?_, ?_⟩
    · have := key m' (hm'.trans hmk)
      rwa [h₁ m' hm', sub_self, mul_zero, sub_eq_zero] at this
    · exact sub_neg.mp (key m hmk ▸ mul_neg_of_pos_of_neg ht (sub_neg.mpr h₂))

/-- Whether `x ∘ σ` lies in `cell l` depends, for `x ∈ chart a`, only on the direction of
`gaps a x`. -/
theorem comp_mem_cell_of_gaps_eq_smul (hx : x ∈ chart a) (hy : y ∈ chart a) {t : ℝ} (ht : 0 < t)
    (h : gaps a y = t • gaps a x) {σ : Equiv.Perm (Fin (N + 1))} (hσ : x ∘ σ ∈ cell l) :
    y ∘ σ ∈ cell l :=
  fun k ↦ lt_of_gaps_eq_smul hx hy ht h (hσ k).1 (hσ k).2

/-- Renumbering of tuples as a linear map. -/
def compPerm (d : ℕ) (σ : Equiv.Perm (Fin (N + 1))) : Tuple d N →L[ℝ] Tuple d N :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (σ i)

@[simp] theorem compPerm_apply (σ : Equiv.Perm (Fin (N + 1))) (x : Tuple d N) :
    compPerm d σ x = x ∘ σ := rfl

theorem convex_cell (l : Fin N → Fin d) : Convex ℝ (cell l) := by
  have h : cell l = chart l ∩ (gaps l).toLinearMap ⁻¹' {0} := Set.ext fun _ ↦ mem_cell_iff
  exact h ▸ (convex_chart l).inter ((convex_singleton 0).linear_preimage _)

/-- If `x ∈ chart a` and `x ∘ σ ∈ cell l`, then `gaps l (y ∘ σ)` is a linear function of
`gaps a y`. -/
theorem gaps_comp_eq_zero (hx : x ∈ chart a) {σ : Equiv.Perm (Fin (N + 1))} (hσ : x ∘ σ ∈ cell l)
    (hy : gaps a y = 0) : gaps l (y ∘ σ) = 0 := by
  have hc : Continuous fun ε : ℝ ↦ x + ε • y := by fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ((isOpen_chart a).preimage hc) 0 (by simpa using hx)
  have hmem : x + (ε / 2) • y ∈ chart a := hball (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  have h₁ := (mem_cell_iff.mp (comp_mem_cell_of_gaps_eq_smul hx hmem one_pos
    (by rw [map_add, map_smul, hy, smul_zero, add_zero, one_smul]) hσ)).2
  have h₂ : (ε / 2) • gaps l (y ∘ σ) = 0 := by
    rw [← map_smul, ← h₁, show (x + (ε / 2) • y) ∘ σ = x ∘ σ + (ε / 2) • (y ∘ σ) from rfl, map_add,
      (mem_cell_iff.mp hσ).2, zero_add]
  exact (smul_eq_zero.mp h₂).resolve_left (half_pos hε).ne'

/-- A tuple of `cell a` has no renumbering in a cell of another type. -/
theorem gaps_ne_zero_of_comp_mem_cell (hal : a ≠ l) (hx : x ∈ chart a)
    {σ : Equiv.Perm (Fin (N + 1))} (hσ : x ∘ σ ∈ cell l) : gaps a x ≠ 0 := fun h₀ ↦
  hal (eq_of_mem_cell (p := ⟨x, injective_of_mem_chart hx⟩)
    (q := ⟨x ∘ σ, (injective_of_mem_chart hx).comp σ.injective⟩) (mem_cell_iff.mpr ⟨hx, h₀⟩) hσ
    (proj_eq_iff.mpr ⟨σ.symm, funext fun i ↦ (congrArg x (σ.apply_symm_apply i)).symm⟩))

/-- Let `codim a = codim l + 1`, `x ∈ chart a` and `x ∘ σ ∈ cell l`. For `y ∈ chart a` the
renumbering `y ∘ σ` lies in `cell l` if and only if `gaps a y` is a positive multiple of
`gaps a x`. -/
theorem mem_cell_comp_iff (h : codim a = codim l + 1) (hx : x ∈ chart a)
    {σ : Equiv.Perm (Fin (N + 1))} (hσ : x ∘ σ ∈ cell l) (hy : y ∈ chart a) :
    y ∘ σ ∈ cell l ↔ ∃ t : ℝ, 0 < t ∧ gaps a y = t • gaps a x := by
  refine ⟨fun hyσ ↦ ?_, fun ⟨t, ht, hty⟩ ↦ comp_mem_cell_of_gaps_eq_smul hx hy ht hty hσ⟩
  have hal : a ≠ l := fun he ↦ by rw [he] at h; omega
  let Q : EuclideanSpace ℝ (GapIndex a) →ₗ[ℝ] EuclideanSpace ℝ (GapIndex l) :=
    ((gaps l).comp ((compPerm d σ).comp (gapsSection a))).toLinearMap
  have hQ (z : Tuple d N) : Q (gaps a z) = gaps l (z ∘ σ) := by
    have := gaps_comp_eq_zero hx hσ (y := gapsSection a (gaps a z) - z)
      (by rw [map_sub, gaps_gapsSection, sub_self])
    exact sub_eq_zero.mp ((map_sub (gaps l) _ _).symm.trans this)
  have hs : Function.Surjective Q := fun v ↦
    ⟨gaps a (gapsSection l v ∘ σ.symm), by
      rw [hQ, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, gaps_gapsSection]⟩
  have hd : finrank ℝ (LinearMap.ker Q) = 1 := by
    have := Q.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_euclideanSpace, finrank_euclideanSpace,
      card_gapIndex, card_gapIndex, h] at this
    omega
  have hker {z : Tuple d N} (hz : z ∘ σ ∈ cell l) : gaps a z ∈ LinearMap.ker Q :=
    LinearMap.mem_ker.mpr ((hQ z).trans (mem_cell_iff.mp hz).2)
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨gaps a x, hker hσ⟩ : LinearMap.ker Q)
    fun h₀ ↦ gaps_ne_zero_of_comp_mem_cell hal hx hσ (congrArg Subtype.val h₀)).mp hd
      ⟨gaps a y, hker hyσ⟩
  have ht' : t • gaps a x = gaps a y := congrArg Subtype.val ht
  refine ⟨t, not_le.mp fun hle ↦ ?_, ht'.symm⟩
  -- otherwise a convex combination of `x` and `y` lies in `cell a`
  have h₁ : 0 < 1 - t := by linarith
  have hc : -t / (1 - t) + 1 / (1 - t) = 1 := by
    rw [← add_div, neg_add_eq_sub, div_self h₁.ne']
  have h₀ : 0 ≤ -t / (1 - t) := div_nonneg (by linarith) h₁.le
  have h₀' : 0 ≤ 1 / (1 - t) := div_nonneg zero_le_one h₁.le
  refine gaps_ne_zero_of_comp_mem_cell hal (convex_chart a hx hy h₀ h₀' hc) (σ := σ)
    (convex_cell l hσ hyσ h₀ h₀' hc) ?_
  rw [map_add, map_smul, map_smul, ← ht', smul_smul, ← add_smul]
  convert zero_smul ℝ _
  field_simp
  ring

open Classical in
/-- The permutations `σ` such that `x ∘ σ ∈ cell l` for some `x ∈ chart a`. -/
def rayPerms (l a : Fin N → Fin d) : Finset (Equiv.Perm (Fin (N + 1))) :=
  Finset.univ.filter fun σ ↦ ∃ x ∈ chart a, x ∘ σ ∈ cell l

theorem mem_rayPerms {σ : Equiv.Perm (Fin (N + 1))} :
    σ ∈ rayPerms l a ↔ ∃ x ∈ chart a, x ∘ σ ∈ cell l := by simp [rayPerms]

/-- If `codim a = codim l + 1` and `σ ∈ rayPerms l a`, the tuples of `chart a` whose renumbering by
`σ` lies in `cell l` are those that `gaps a` maps to an open ray. -/
theorem exists_ray (h : codim a = codim l + 1) {σ : Equiv.Perm (Fin (N + 1))}
    (hσ : σ ∈ rayPerms l a) : ∃ e ≠ 0, ∀ x ∈ chart a,
      x ∘ σ ∈ cell l ↔ ∃ t : ℝ, 0 < t ∧ gaps a x = t • e := by
  obtain ⟨x, hx, hxσ⟩ := mem_rayPerms.mp hσ
  exact ⟨gaps a x, gaps_ne_zero_of_comp_mem_cell (fun he ↦ by rw [he] at h; omega) hx hxσ,
    fun y hy ↦ mem_cell_comp_iff h hx hxσ hy⟩

end TopComb.ConfigurationCells
