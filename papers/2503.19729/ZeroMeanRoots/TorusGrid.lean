module

public import ZeroMeanRoots.Defs
public import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section

/-!
# The grid of Lemma 5.1

The grid `L = {(k₁/p, …, kₙ/p)}` of `p^n` points of the torus `(S¹)^n` (`grid n p`, the image of
the additive map `gridPt n p : (ℤ/p)^n → (S¹)^n`), the translation action of `(ℤ/p)^n` on the
torus (`translate`), and Lemma 5.1: for every `x ∈ L` the set `L ∖ {x}` lies in a closed ball of
radius `r = √((n − 1)/4 + ((p − 2)/(2p))²)` (`lemma_5_1`). The ball is centered at
`x + (1/2, …, 1/2)`: every other grid point has a coordinate `k/p` with `1 ≤ k ≤ p − 1`, at circle
distance `|1/2 − k/p| ≤ 1/2 − 1/p` from `1/2`.

The file also proves that closed balls of the torus are preconnected
(`isPreconnected_closedBall_torus`): every point of the ball `B(c, r)` is joined to `c` by the image
of a straight segment of `ℝ^n` of the same length.
-/

noncomputable section

namespace ZeroMeanRoots

open Real Metric

variable {n p : ℕ}

/-- The grid point `(k₁/p, …, kₙ/p)` of `(S¹)^n`, for `k ∈ (ℤ/p)^n`. -/
def gridPt (n p : ℕ) [NeZero p] : (Fin n → ZMod p) →+ Torus n :=
  AddMonoidHom.mk' (fun k => WithLp.toLp 2 fun i => ZMod.toAddCircle (k i)) fun k l => by
    rw [← WithLp.toLp_add]
    congr 1
    funext i
    simp

theorem gridPt_apply [NeZero p] (k : Fin n → ZMod p) (i : Fin n) :
    gridPt n p k i = ZMod.toAddCircle (k i) := rfl

theorem gridPt_injective [NeZero p] : Function.Injective (gridPt n p) := by
  intro k l h
  funext i
  have := congrArg (fun t : Torus n => t i) h
  simpa [gridPt_apply] using this

/-- The translation of `(S¹)^n` by the grid point of `g ∈ (ℤ/p)^n`: the action of the subgroup
`(ℤ/p)^n` of the torus. -/
def translate [NeZero p] (g : Fin n → ZMod p) (t : Torus n) : Torus n := t + gridPt n p g

theorem translate_add [NeZero p] (g h : Fin n → ZMod p) (t : Torus n) :
    translate (g + h) t = translate g (translate h t) := by
  simp only [translate, map_add]
  abel

theorem translate_zero [NeZero p] (t : Torus n) : translate (0 : Fin n → ZMod p) t = t := by
  simp [translate]

theorem dist_translate [NeZero p] (g : Fin n → ZMod p) (x y : Torus n) :
    dist (translate g x) (translate g y) = dist x y :=
  dist_add_right _ _ _

/-- The grid `L` of the `p^n` points `(k₁/p, …, kₙ/p)` of `(S¹)^n`. -/
def grid (n p : ℕ) [NeZero p] : Finset (Torus n) :=
  Finset.univ.map ⟨gridPt n p, gridPt_injective⟩

theorem card_grid [NeZero p] : (grid n p).card = p ^ n := by
  simp [grid, Finset.card_univ, ZMod.card]

theorem mem_grid [NeZero p] {x : Torus n} : x ∈ grid n p ↔ ∃ k, gridPt n p k = x := by
  simp [grid]

/-- The circle distance from `j/p` to `1/2` is `|j/p − 1/2|`. -/
private theorem norm_coe_val_div_sub_half [NeZero p] (j : ZMod p) :
    ‖((j.val / p - 1 / 2 : ℝ) : S1)‖ = |(j.val : ℝ) / p - 1 / 2| := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (NeZero.pos p)
  have h0 : (0 : ℝ) ≤ j.val / p := by positivity
  have h1 : (j.val : ℝ) / p < 1 := by
    rw [div_lt_one hp]
    exact_mod_cast ZMod.val_lt j
  rw [AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero, abs_one, abs_le]
  constructor <;> linarith

/-- The grid points other than `0` lie in the closed ball of radius `r` around `(1/2, …, 1/2)`. -/
theorem dist_gridPt_half_le [Fact p.Prime] {k : Fin n → ZMod p} (hk : k ≠ 0) :
    dist (gridPt n p k) (toTorus fun _ => 1 / 2) ≤ radius n p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp : (0 : ℝ) < p := by linarith
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hk
  rw [Pi.zero_apply] at hi₀
  set d : Fin n → ℝ := fun i => |((k i).val : ℝ) / p - 1 / 2| with hd
  have hdist : ∀ i, dist (gridPt n p k i) (toTorus (fun _ => (1 / 2 : ℝ)) i) = d i := by
    intro i
    rw [gridPt_apply, ZMod.toAddCircle_apply, toTorus, PiLp.toLp_apply, dist_eq_norm,
      ← AddCircle.coe_sub, norm_coe_val_div_sub_half]
  have hle : ∀ i, d i ≤ 1 / 2 := by
    intro i
    have h0 : (0 : ℝ) ≤ (k i).val / p := by positivity
    have h1 : ((k i).val : ℝ) / p < 1 := by
      rw [div_lt_one hp]
      exact_mod_cast ZMod.val_lt (k i)
    rw [hd, abs_le]
    constructor <;> linarith
  have hle₀ : d i₀ ≤ 1 / 2 - 1 / p := by
    have hv1 : (1 : ℝ) ≤ (k i₀).val := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 ((ZMod.val_ne_zero (k i₀)).2 hi₀)
    have hv2 : ((k i₀).val : ℝ) + 1 ≤ p := by exact_mod_cast ZMod.val_lt (k i₀)
    have h1 : 1 / (p : ℝ) ≤ (k i₀).val / p := div_le_div_of_nonneg_right hv1 hp.le
    have h2 : ((k i₀).val : ℝ) / p ≤ 1 - 1 / p := by
      rw [div_le_iff₀ hp, sub_mul, one_div, inv_mul_cancel₀ hp.ne']
      linarith
    rw [hd, abs_le]
    constructor <;> linarith
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 fun h => (h ▸ i₀).elim0
  rw [PiLp.dist_eq_of_L2, radius]
  refine Real.sqrt_le_sqrt ?_
  simp_rw [hdist]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hrest : ∑ i ∈ Finset.univ.erase i₀, d i ^ 2 ≤ ((n : ℝ) - 1) / 4 := by
    have := Finset.sum_le_card_nsmul (Finset.univ.erase i₀) (fun i => d i ^ 2) ((1 / 2) ^ 2)
      fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hle i) 2
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hn] at this
    linarith
  have hfirst : d i₀ ^ 2 ≤ (((p : ℝ) - 2) / (2 * p)) ^ 2 := by
    have : ((p : ℝ) - 2) / (2 * p) = 1 / 2 - 1 / p := by
      field_simp
    rw [this]
    exact pow_le_pow_left₀ (abs_nonneg _) hle₀ 2
  linarith

/-- Every grid point other than `k` lies in the closed ball of radius `r` around
`k + (1/2, …, 1/2)`. -/
theorem gridPt_mem_closedBall [Fact p.Prime] {k l : Fin n → ZMod p} (hlk : l ≠ k) :
    gridPt n p l ∈ Metric.closedBall (gridPt n p k + toTorus fun _ => 1 / 2) (radius n p) := by
  rw [Metric.mem_closedBall, show gridPt n p l = gridPt n p (l - k) + gridPt n p k by simp,
    add_comm (gridPt n p k) (toTorus _), dist_add_right]
  exact dist_gridPt_half_le (sub_ne_zero.2 hlk)

/-- **Lemma 5.1** of arXiv:2503.19729. The grid `L` of the `p^n` points `(k₁/p, …, kₙ/p)` of
`(S¹)^n` is invariant under the translations by `(ℤ/p)^n`, and for every `x ∈ L` the set `L ∖ {x}`
lies in a closed ball of radius `r = √((n − 1)/4 + ((p − 2)/(2p))²)`. -/
theorem lemma_5_1 (n p : ℕ) [Fact p.Prime] :
    ∃ L : Finset (Torus n), L.card = p ^ n ∧
      (∀ g : Fin n → ZMod p, translate g '' (L : Set (Torus n)) = L) ∧
      ∀ x ∈ L, ∃ c, (↑(L.erase x) : Set (Torus n)) ⊆ Metric.closedBall c (radius n p) := by
  refine ⟨grid n p, card_grid, fun g => ?_, fun x hx => ?_⟩
  · ext y
    simp only [Set.mem_image, Finset.mem_coe, mem_grid]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k + g, by simp [translate]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨gridPt n p (k - g), ⟨k - g, rfl⟩, by simp [translate]⟩
  · obtain ⟨k, rfl⟩ := mem_grid.1 hx
    refine ⟨gridPt n p k + toTorus fun _ => 1 / 2, fun y hy => ?_⟩
    obtain ⟨hyx, hy⟩ := Finset.mem_erase.1 hy
    obtain ⟨l, rfl⟩ := mem_grid.1 hy
    exact gridPt_mem_closedBall fun h => hyx (h ▸ rfl)

/-! ### Closed balls of the torus are preconnected -/

theorem continuous_toTorus : Continuous (toTorus : (Fin n → ℝ) → Torus n) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => AddCircle.continuous_mk' 1 |>.comp (continuous_apply i))

theorem toTorus_zero : toTorus (0 : Fin n → ℝ) = 0 := by
  ext i
  simp [toTorus]

/-- The norm of the image of `t ∈ ℝ^n` in the torus is at most the Euclidean norm of `t`. -/
theorem norm_toTorus_le (t : Fin n → ℝ) : ‖toTorus t‖ ≤ √(∑ i, t i ^ 2) := by
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [toTorus, PiLp.toLp_apply, ← sq_abs (t i)]
  exact pow_le_pow_left₀ (norm_nonneg _) (QuotientAddGroup.norm_mk_le_norm.trans_eq
    (Real.norm_eq_abs _)) 2

/-- Every point of `S¹` has a representative `s ∈ ℝ` with `|s| = ‖z‖`. -/
theorem exists_coe_eq_abs_eq_norm (z : S1) : ∃ s : ℝ, (s : S1) = z ∧ |s| = ‖z‖ := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective z
  refine ⟨s - round s, ?_, ?_⟩
  · rw [AddCircle.coe_sub, sub_eq_self]
    exact (AddCircle.coe_eq_zero_iff 1).2 ⟨round s, by simp⟩
  · change |s - round s| = ‖(s : S1)‖
    rw [AddCircle.norm_eq]
    simp

/-- **Closed balls of the torus are preconnected**: every point of `B(c, r)` is joined to `c` by
the image of a segment of `ℝ^n` of length at most `r`. -/
theorem isPreconnected_closedBall_torus (c : Torus n) (r : ℝ) :
    IsPreconnected (Metric.closedBall c r) := by
  by_cases hr : r < 0
  · rw [Metric.closedBall_eq_empty.2 hr]
    exact isPreconnected_empty
  refine isPreconnected_of_forall c fun y hy => ?_
  choose s hs habs using fun i => exists_coe_eq_abs_eq_norm ((y - c) i)
  let φ : ℝ → Torus n := fun u => c + toTorus (u • s)
  have hφ : Continuous φ := continuous_const.add
    (continuous_toTorus.comp (continuous_id.smul continuous_const))
  refine ⟨φ '' Set.Icc 0 1, ?_, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [φ, toTorus_zero]⟩,
    ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, isPreconnected_Icc.image φ hφ.continuousOn⟩
  · rintro _ ⟨u, ⟨hu0, hu1⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, show φ u - c = toTorus (u • s) by
      simp [φ]]
    refine (norm_toTorus_le _).trans ?_
    rw [Metric.mem_closedBall, dist_eq_norm, PiLp.norm_eq_of_L2] at hy
    refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)) hy
    rw [← habs i, sq_abs, Pi.smul_apply, smul_eq_mul, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hu0 hu1)
  · change c + toTorus (1 • s) = y
    rw [one_smul]
    have : toTorus s = y - c := by
      ext i
      simp [toTorus, hs i]
    rw [this, add_sub_cancel]

end ZeroMeanRoots
