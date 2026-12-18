module

public import TopComb.PLTop.Whitney.ThinTube
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Rail surfaces and their thin tubes

The core disk of the injective Whitney move (`PLTop/Whitney/InjStatement.lean`) is a *rail
surface*: `W(t, σ) = Σᵢ tent(σ - i) Aᵢ(t)`, the interpolation of rails `A₀, …, Aₙ` that are
piecewise affine in `t` with common breakpoints `τ₀ < τ₁ < ⋯ < τ_N` (`railW`). It is bilinear on
each cell `[τₖ, τₖ₊₁] × [j, j + 1]`, with creases along the lines `t = τₖ` and the rails
`σ = j`.

The secant of two near points is exact: `W(b') - W(b) = (t' - t) c₁ + (σ' - σ) c₂`, where `c₁`
is a mixture of the one-sided `t`-derivatives at a breakpoint between `t` and `t'` (at height
`σ'`) and `c₂` a mixture of the one-sided `σ`-derivatives at a rail between `σ` and `σ'` (at
`t`). So the thin tube `W b + ε Fr b z` over the surface is injective as soon as, at every point
of the rectangle, every such mixture together with the frame `Fr` is injective
(`injOn_railTube`); no vertex analysis is needed.

* `exists_two_piece_secant`: secants of a piecewise affine function of one variable over short
  intervals are mixtures of two consecutive slopes.
* `exists_margin_of_compact`: a compact family of injective maps `(v, z) ↦ v₁ c₁ + v₂ c₂ + M z`
  has a uniform margin, which survives small perturbations.
* `injOn_railTube`: the thin tube over a rail surface.
-/

noncomputable section

open Set Filter Topology Metric

namespace TopComb

namespace InjMove

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Two-piece secants -/

/-- A point of `[τ₀, τ_N]` lies in some `[τₖ, τₖ₊₁]`. -/
theorem exists_piece {τ : ℕ → ℝ} {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : x ∈ Icc (τ 0) (τ N)) :
    ∃ k < N, x ∈ Icc (τ k) (τ (k + 1)) := by
  classical
  have hex : ∃ k, k < N ∧ x ≤ τ (k + 1) := ⟨N - 1, by omega, by
    rw [Nat.sub_add_cancel hN]; exact hx.2⟩
  set k := Nat.find hex with hk
  obtain ⟨hkN, hxk⟩ := Nat.find_spec hex
  refine ⟨k, hkN, ?_, hxk⟩
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · rw [h0]; exact hx.1
  · have hmin := Nat.find_min hex (show k - 1 < k by omega)
    rw [not_and, not_le, Nat.sub_add_cancel hpos] at hmin
    exact (hmin (by omega)).le

/-- **Two-piece secants.** If `f` is affine with slope `s k` on each `[τₖ, τₖ₊₁]` (`k < N`) and
the pieces have length at least `g`, the secant of `f` over an interval of length `< g` is a
mixture of the slopes of the (at most two) pieces meeting it at a common point `y`. -/
theorem exists_two_piece_secant {f : ℝ → V} {τ : ℕ → ℝ} {N : ℕ} {s : ℕ → V} {g : ℝ}
    (hN : 0 < N) (hgap : ∀ k < N, g ≤ τ (k + 1) - τ k)
    (hf : ∀ k < N, ∀ x ∈ Icc (τ k) (τ (k + 1)), f x = f (τ k) + (x - τ k) • s k)
    {x x' : ℝ} (hx : x ∈ Icc (τ 0) (τ N)) (hx' : x' ∈ Icc (τ 0) (τ N)) (hd : |x' - x| < g) :
    ∃ k < N, ∃ k' < N, ∃ y, y ∈ uIcc x x' ∧ y ∈ Icc (τ k) (τ (k + 1)) ∧
      y ∈ Icc (τ k') (τ (k' + 1)) ∧ ∃ θ ∈ Icc (0 : ℝ) 1,
        f x' - f x = (x' - x) • (θ • s k + (1 - θ) • s k') := by
  -- the increasing case
  have key : ∀ x x', x ∈ Icc (τ 0) (τ N) → x' ∈ Icc (τ 0) (τ N) → x ≤ x' → x' - x < g →
      ∃ k < N, ∃ k' < N, ∃ y, y ∈ Icc x x' ∧ y ∈ Icc (τ k) (τ (k + 1)) ∧
        y ∈ Icc (τ k') (τ (k' + 1)) ∧ ∃ θ ∈ Icc (0 : ℝ) 1,
          f x' - f x = (x' - x) • (θ • s k + (1 - θ) • s k') := by
    intro x x' hx hx' hxx hd
    obtain ⟨k, hkN, hxk⟩ := exists_piece hN hx
    by_cases hx'k : x' ≤ τ (k + 1)
    · refine ⟨k, hkN, k, hkN, x, ⟨le_rfl, hxx⟩, hxk, hxk, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [hf k hkN x' ⟨hxk.1.trans hxx, hx'k⟩, hf k hkN x hxk]
      simp only [one_smul, sub_self, zero_smul, add_zero]
      rw [add_sub_add_left_eq_sub, ← sub_smul, sub_sub_sub_cancel_right]
    · push Not at hx'k
      have hk1 : k + 1 < N := by
        by_contra hc
        have : k + 1 = N := by omega
        rw [this] at hx'k
        linarith [hx'.2]
      have hg1 := hgap (k + 1) hk1
      have hx'k2 : x' ≤ τ (k + 1 + 1) := by linarith [hxk.2]
      have hpos : 0 < x' - x := by linarith [hxk.2]
      refine ⟨k, hkN, k + 1, hk1, τ (k + 1), ⟨hxk.2, hx'k.le⟩, ⟨hxk.1.trans hxk.2, le_rfl⟩,
        ⟨le_rfl, by linarith [hgap (k + 1) hk1, hx'k2]⟩, (τ (k + 1) - x) / (x' - x),
        ⟨div_nonneg (by linarith [hxk.2]) hpos.le, (div_le_one hpos).2 (by linarith)⟩, ?_⟩
      have e1 := hf (k + 1) hk1 x' ⟨hx'k.le, hx'k2⟩
      have e2 := hf k hkN (τ (k + 1)) ⟨hxk.1.trans hxk.2, le_rfl⟩
      have e3 := hf k hkN x hxk
      have h1 : (x' - x) * ((τ (k + 1) - x) / (x' - x)) = τ (k + 1) - x := by field_simp
      have h2 : (x' - x) * (1 - (τ (k + 1) - x) / (x' - x)) = x' - τ (k + 1) := by
        field_simp; ring
      rw [smul_add, smul_smul, smul_smul, h1, h2, e1, e2, e3]
      module
  rcases le_total x x' with h | h
  · obtain ⟨k, hk, k', hk', y, hy, h1, h2, θ, hθ, he⟩ :=
      key x x' hx hx' h (by rwa [abs_of_nonneg (sub_nonneg.2 h)] at hd)
    exact ⟨k, hk, k', hk', y, Icc_subset_uIcc hy, h1, h2, θ, hθ, he⟩
  · obtain ⟨k, hk, k', hk', y, hy, h1, h2, θ, hθ, he⟩ :=
      key x' x hx' hx h (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)] at hd)
    refine ⟨k, hk, k', hk', y, Icc_subset_uIcc' hy, h1, h2, θ, hθ, ?_⟩
    rw [← neg_sub, he, ← neg_smul, neg_sub]

/-- Points of `uIcc x x'` are within `|x' - x|` of both ends. -/
theorem abs_sub_le_of_mem_uIcc {x x' y : ℝ} (hy : y ∈ uIcc x x') :
    |y - x| ≤ |x' - x| ∧ |y - x'| ≤ |x' - x| := by
  rcases le_total x x' with h | h
  · rw [uIcc_of_le h] at hy
    rw [abs_of_nonneg (sub_nonneg.2 hy.1), abs_of_nonpos (sub_nonpos.2 hy.2),
      abs_of_nonneg (sub_nonneg.2 h)]
    constructor <;> linarith [hy.1, hy.2]
  · rw [uIcc_of_ge h] at hy
    rw [abs_of_nonpos (sub_nonpos.2 hy.2), abs_of_nonneg (sub_nonneg.2 hy.1),
      abs_of_nonpos (sub_nonpos.2 h)]
    constructor <;> linarith [hy.1, hy.2]

/-! ### Uniform margins of compact families -/

variable {P Z : Type*} [TopologicalSpace P] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z]

/-- The linear map `(v, z) ↦ v₁ c₁ + v₂ c₂ + M z`. -/
def frameMap (c₁ c₂ : V) (M : Z →L[ℝ] V) (v : ℝ × ℝ) (z : Z) : V := v.1 • c₁ + v.2 • c₂ + M z

/-- **Uniform margins.** If `(v, z) ↦ v₁ c₁ p + v₂ c₂ p + M p z` is injective for every `p` of a
compact set `K`, with `c₁, c₂, M` continuous on `K`, then for some `C` and `δ > 0`, every map
`(v, z) ↦ v₁ c₁' + v₂ c₂' + M' z` with `c₁', c₂', M'` within `δ` of the data at a point of `K`
satisfies `‖(v, z)‖ ≤ C ‖v₁ c₁' + v₂ c₂' + M' z‖`. -/
theorem exists_margin_of_compact {K : Set P} (hK : IsCompact K) {c₁ c₂ : P → V}
    {M : P → Z →L[ℝ] V} (hc₁ : ContinuousOn c₁ K) (hc₂ : ContinuousOn c₂ K)
    (hM : ContinuousOn M K)
    (hinj : ∀ p ∈ K, ∀ v z, frameMap (c₁ p) (c₂ p) (M p) v z = 0 → v = 0 ∧ z = 0) :
    ∃ C, 0 ≤ C ∧ ∃ δ > 0, ∀ p ∈ K, ∀ (c₁' c₂' : V) (M' : Z →L[ℝ] V), ‖c₁' - c₁ p‖ ≤ δ →
      ‖c₂' - c₂ p‖ ≤ δ → ‖M' - M p‖ ≤ δ → ∀ v z, ‖(v, z)‖ ≤ C * ‖frameMap c₁' c₂' M' v z‖ := by
  set S : Set ((ℝ × ℝ) × Z) := sphere 0 1 with hS
  have hSc : IsCompact S := isCompact_sphere 0 1
  set Φ : P × ((ℝ × ℝ) × Z) → ℝ := fun x =>
    ‖frameMap (c₁ x.1) (c₂ x.1) (M x.1) x.2.1 x.2.2‖ with hΦ
  have hΦc : ContinuousOn Φ (K ×ˢ S) := by
    refine ContinuousOn.norm ?_
    simp only [frameMap]
    refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
    · exact (continuous_fst.comp (continuous_fst.comp continuous_snd)).continuousOn.smul
        (hc₁.comp continuousOn_fst fun x (hx : x ∈ K ×ˢ S) => hx.1)
    · exact (continuous_snd.comp (continuous_fst.comp continuous_snd)).continuousOn.smul
        (hc₂.comp continuousOn_fst fun x (hx : x ∈ K ×ˢ S) => hx.1)
    · exact (hM.comp continuousOn_fst fun x (hx : x ∈ K ×ˢ S) => hx.1).clm_apply
        (continuous_snd.comp continuous_snd).continuousOn
  rcases (K ×ˢ S).eq_empty_or_nonempty with hE | hne
  · -- no unit vectors or no parameters
    refine ⟨0, le_rfl, 1, one_pos, fun p hp c₁' c₂' M' _ _ _ v z => ?_⟩
    by_contra hcon
    have hvz : (v, z) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hcon; simp at hcon
    have hn : 0 < ‖(v, z)‖ := norm_pos_iff.2 hvz
    have hmem : (p, ‖(v, z)‖⁻¹ • (v, z)) ∈ K ×ˢ S := ⟨hp, by
      rw [hS, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hn.ne']⟩
    rw [hE] at hmem
    exact hmem
  obtain ⟨x₀, hx₀, hmin⟩ := (hK.prod hSc).exists_isMinOn hne hΦc
  set m := Φ x₀ with hm
  have hmpos : 0 < m := by
    rw [hm, hΦ]
    refine norm_pos_iff.2 fun h0 => ?_
    obtain ⟨hv, hz⟩ := hinj x₀.1 hx₀.1 _ _ h0
    have : x₀.2 = 0 := Prod.ext hv hz
    have h1 := hx₀.2
    rw [hS, mem_sphere_zero_iff_norm, this, norm_zero] at h1
    exact zero_ne_one h1
  refine ⟨2 / m, by positivity, m / 6, by positivity,
    fun p hp c₁' c₂' M' h1 h2 h3 v z => ?_⟩
  -- homogeneity
  rcases eq_or_ne (v, z) 0 with h0 | h0
  · rw [h0, norm_zero]; positivity
  have hn : 0 < ‖(v, z)‖ := norm_pos_iff.2 h0
  set u : (ℝ × ℝ) × Z := ‖(v, z)‖⁻¹ • (v, z) with hu
  have huS : u ∈ S := by
    rw [hS, mem_sphere_zero_iff_norm, hu, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hn.ne']
  have hmu : m ≤ ‖frameMap (c₁ p) (c₂ p) (M p) u.1 u.2‖ :=
    isMinOn_iff.1 hmin (p, u) ⟨hp, huS⟩
  have hu1 : |u.1.1| ≤ 1 ∧ |u.1.2| ≤ 1 ∧ ‖u.2‖ ≤ 1 := by
    have hnu : ‖u‖ = 1 := by rwa [hS, mem_sphere_zero_iff_norm] at huS
    refine ⟨?_, ?_, ?_⟩
    · rw [← Real.norm_eq_abs, ← hnu]
      exact (norm_fst_le u.1).trans (norm_fst_le u)
    · rw [← Real.norm_eq_abs, ← hnu]
      exact (norm_snd_le u.1).trans (norm_fst_le u)
    · rw [← hnu]; exact norm_snd_le u
  have hdiff : frameMap c₁' c₂' M' u.1 u.2 = frameMap (c₁ p) (c₂ p) (M p) u.1 u.2 +
      (u.1.1 • (c₁' - c₁ p) + u.1.2 • (c₂' - c₂ p) + (M' - M p) u.2) := by
    simp only [frameMap, smul_sub, sub_apply]; abel
  have hsmall : ‖u.1.1 • (c₁' - c₁ p) + u.1.2 • (c₂' - c₂ p) + (M' - M p) u.2‖ ≤ m / 2 := by
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) ((M' - M p).le_opNorm u.2)).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have := hu1.1; have := hu1.2.1; have := hu1.2.2
    have e1 : |u.1.1| * ‖c₁' - c₁ p‖ ≤ m / 6 := by
      nlinarith [abs_nonneg u.1.1, norm_nonneg (c₁' - c₁ p)]
    have e2 : |u.1.2| * ‖c₂' - c₂ p‖ ≤ m / 6 := by
      nlinarith [abs_nonneg u.1.2, norm_nonneg (c₂' - c₂ p)]
    have e3 : ‖M' - M p‖ * ‖u.2‖ ≤ m / 6 := by
      nlinarith [norm_nonneg (M' - M p), norm_nonneg u.2]
    linarith
  have hlow : m / 2 ≤ ‖frameMap c₁' c₂' M' u.1 u.2‖ := by
    rw [hdiff]
    have := norm_add_le (frameMap (c₁ p) (c₂ p) (M p) u.1 u.2 +
      (u.1.1 • (c₁' - c₁ p) + u.1.2 • (c₂' - c₂ p) + (M' - M p) u.2))
      (-(u.1.1 • (c₁' - c₁ p) + u.1.2 • (c₂' - c₂ p) + (M' - M p) u.2))
    rw [add_neg_cancel_right, norm_neg] at this
    linarith
  have hscale : frameMap c₁' c₂' M' u.1 u.2 = ‖(v, z)‖⁻¹ • frameMap c₁' c₂' M' v z := by
    simp only [hu, frameMap, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul, map_smul,
      mul_smul, smul_add]
  rw [hscale, norm_smul, norm_inv, norm_norm] at hlow
  rw [div_mul_eq_mul_div, le_div_iff₀ hmpos]
  have := (le_inv_mul_iff₀ hn).1 hlow
  nlinarith

/-! ### Rail surfaces -/

/-- The tent function `max 0 (1 - |x|)`. -/
def tent (x : ℝ) : ℝ := max 0 (1 - |x|)

theorem continuous_tent : Continuous tent :=
  continuous_const.max (continuous_const.sub continuous_abs)

theorem abs_tent_sub_le (x y : ℝ) : |tent x - tent y| ≤ |x - y| := by
  unfold tent
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs (1 - |x|) (1 - |y|) 0).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm x y]
  exact abs_abs_sub_abs_le_abs_sub y x

theorem tent_nonneg (x : ℝ) : 0 ≤ tent x := le_max_left _ _

theorem tent_le_one (x : ℝ) : tent x ≤ 1 :=
  max_le zero_le_one (by linarith [abs_nonneg x])

/-- The rail surface: `W(t, σ) = Σᵢ tent(σ - i) Aᵢ(t)`, `i ≤ n`. -/
def railW (n : ℕ) (A : ℕ → ℝ → V) (b : ℝ × ℝ) : V :=
  ∑ i ∈ Finset.range (n + 1), tent (b.2 - i) • A i b.1

/-- The `t`-derivative of the rail surface on the `k`-th piece. -/
def railS (n : ℕ) (a : ℕ → ℕ → V) (k : ℕ) (σ : ℝ) : V :=
  ∑ i ∈ Finset.range (n + 1), tent (σ - i) • a k i

/-- The `σ`-derivative of the rail surface on the `j`-th band. -/
def railU (A : ℕ → ℝ → V) (j : ℕ) (t : ℝ) : V := A (j + 1) t - A j t

/-- On the band `σ ∈ [j, j + 1]` the rail surface interpolates `A j` and `A (j + 1)`. -/
theorem railW_band {n j : ℕ} (hj : j < n) (A : ℕ → ℝ → V) (t : ℝ) {σ : ℝ}
    (hσ : σ ∈ Icc (j : ℝ) (j + 1)) : railW n A (t, σ) = A j t + (σ - j) • railU A j t := by
  have hj1 : (((j + 1 : ℕ) : ℝ)) = j + 1 := by push_cast; ring
  rw [railW, Finset.sum_eq_add_of_mem j (j + 1) (Finset.mem_range.2 (by omega))
    (Finset.mem_range.2 (by omega)) (by omega)]
  · have h1 : tent (σ - j) = 1 - (σ - j) := by
      rw [tent, abs_of_nonneg (by linarith [hσ.1]), max_eq_right (by linarith [hσ.2])]
    have h2 : tent (σ - ((j + 1 : ℕ) : ℝ)) = σ - j := by
      rw [hj1, tent, abs_of_nonpos (by linarith [hσ.2]), max_eq_right (by linarith [hσ.1])]
      ring
    simp only
    rw [h1, h2, railU]
    module
  · intro i _ hi
    have : 1 ≤ |σ - i| := by
      rcases lt_or_gt_of_ne hi.1 with h | h
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith [hσ.1])]; linarith [hσ.1]
      · have : (j : ℝ) + 2 ≤ i := by
          have : j + 2 ≤ i := by omega
          exact_mod_cast this
        rw [abs_of_nonpos (by linarith [hσ.2])]; linarith [hσ.2]
    simp only
    rw [tent, max_eq_left (by linarith), zero_smul]

theorem railW_nat {n j : ℕ} (hj : j ≤ n) (A : ℕ → ℝ → V) (t : ℝ) :
    railW n A (t, j) = A j t := by
  rcases Nat.lt_or_ge j n with h | h
  · rw [railW_band h A t ⟨le_rfl, by linarith⟩, sub_self, zero_smul, add_zero]
  · have hjn : j = n := le_antisymm hj h
    subst hjn
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simp [railW, tent]
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [railW_band (show m < m + 1 by omega) A t ⟨by push_cast; linarith, by push_cast; linarith⟩]
    simp only [railU]
    push_cast
    rw [show (m : ℝ) + 1 - m = 1 by ring, one_smul]
    abel

/-- On the `k`-th piece the rail surface is affine in `t`. -/
theorem railW_piece {n N : ℕ} {A : ℕ → ℝ → V} {τ : ℕ → ℝ} {a : ℕ → ℕ → V}
    (hA : ∀ k < N, ∀ i ≤ n, ∀ t ∈ Icc (τ k) (τ (k + 1)), A i t = A i (τ k) + (t - τ k) • a k i)
    {k : ℕ} (hk : k < N) (σ : ℝ) {t : ℝ} (ht : t ∈ Icc (τ k) (τ (k + 1))) :
    railW n A (t, σ) = railW n A (τ k, σ) + (t - τ k) • railS n a k σ := by
  simp only [railW, railS, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hA k hk i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) t ht, smul_add, smul_comm]

section Tube

variable {n N : ℕ} {A : ℕ → ℝ → V} {τ : ℕ → ℝ} {a : ℕ → ℕ → V} {g : ℝ}

/-- A bound for all slopes. -/
def slopeBound (n N : ℕ) (a : ℕ → ℕ → V) : ℝ :=
  ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (n + 1), ‖a k i‖

omit [NormedSpace ℝ V] in
theorem norm_slope_le {k i : ℕ} (hk : k < N) (hi : i ≤ n) : ‖a k i‖ ≤ slopeBound n N a := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => ∑ i ∈ Finset.range (n + 1), ‖a k i‖)
    (fun k _ => Finset.sum_nonneg fun i _ => norm_nonneg _) (Finset.mem_range.2 hk))
  exact Finset.single_le_sum (f := fun i => ‖a k i‖) (fun i _ => norm_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

omit [NormedSpace ℝ V] in
theorem slopeBound_nonneg : 0 ≤ slopeBound n N a :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- Rails are Lipschitz on near pairs. -/
theorem norm_rail_sub_le (hN : 0 < N) (hgap : ∀ k < N, g ≤ τ (k + 1) - τ k)
    (hA : ∀ k < N, ∀ i ≤ n, ∀ t ∈ Icc (τ k) (τ (k + 1)), A i t = A i (τ k) + (t - τ k) • a k i)
    {i : ℕ} (hi : i ≤ n) {t t' : ℝ} (ht : t ∈ Icc (τ 0) (τ N)) (ht' : t' ∈ Icc (τ 0) (τ N))
    (hd : |t' - t| < g) : ‖A i t' - A i t‖ ≤ slopeBound n N a * |t' - t| := by
  obtain ⟨k, hk, k', hk', -, -, -, -, θ, hθ, he⟩ :=
    exists_two_piece_secant (f := A i) (s := fun k => a k i) hN hgap
      (fun k hk x hx => hA k hk i hi x hx) ht ht' hd
  rw [he, norm_smul, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hθ.1,
    abs_of_nonneg (sub_nonneg.2 hθ.2)]
  have h1 := norm_slope_le (n := n) (a := a) hk hi
  have h2 := norm_slope_le (n := n) (a := a) hk' hi
  nlinarith [hθ.1, hθ.2]

theorem norm_railS_sub_le {k : ℕ} (hk : k < N) (σ σ' : ℝ) :
    ‖railS n a k σ - railS n a k σ'‖ ≤ slopeBound n N a * |σ - σ'| := by
  rw [railS, railS, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range (n + 1), ‖tent (σ - i) • a k i - tent (σ' - i) • a k i‖
      ≤ ∑ i ∈ Finset.range (n + 1), |σ - σ'| * ‖a k i‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sub_smul, norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have := abs_tent_sub_le (σ - i) (σ' - i)
        rwa [sub_sub_sub_cancel_right] at this
    _ = |σ - σ'| * ∑ i ∈ Finset.range (n + 1), ‖a k i‖ := by rw [Finset.mul_sum]
    _ ≤ |σ - σ'| * slopeBound n N a := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact Finset.single_le_sum (f := fun k => ∑ i ∈ Finset.range (n + 1), ‖a k i‖)
          (fun k _ => Finset.sum_nonneg fun i _ => norm_nonneg _) (Finset.mem_range.2 hk)
    _ = _ := mul_comm _ _

theorem continuousOn_rail (hN : 0 < N) (hg : 0 < g) (hgap : ∀ k < N, g ≤ τ (k + 1) - τ k)
    (hA : ∀ k < N, ∀ i ≤ n, ∀ t ∈ Icc (τ k) (τ (k + 1)), A i t = A i (τ k) + (t - τ k) • a k i)
    {i : ℕ} (hi : i ≤ n) : ContinuousOn (A i) (Icc (τ 0) (τ N)) := by
  refine Metric.continuousOn_iff.2 fun t ht ε hε => ?_
  refine ⟨min g (ε / (slopeBound n N a + 1)), lt_min hg (by
    have := slopeBound_nonneg (n := n) (N := N) (a := a); positivity), fun t' ht' hd => ?_⟩
  rw [Real.dist_eq] at hd
  rw [dist_eq_norm]
  have hb := norm_rail_sub_le hN hgap hA hi ht ht' (hd.trans_le (min_le_left _ _))
  have h0 := slopeBound_nonneg (n := n) (N := N) (a := a)
  have hd' : |t' - t| < ε / (slopeBound n N a + 1) := hd.trans_le (min_le_right _ _)
  have h1 : (slopeBound n N a + 1) * |t' - t| < ε := by
    rwa [lt_div_iff₀ (by linarith), mul_comm] at hd'
  nlinarith [abs_nonneg (t' - t)]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem tau_mono (hgap : ∀ k < N, g ≤ τ (k + 1) - τ k) (hg : 0 < g) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ N) : τ i ≤ τ j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => linarith [ih (by omega), hgap m (by omega)]

theorem continuous_railS (k : ℕ) : Continuous (railS n a k) :=
  continuous_finsetSum _ fun _ _ =>
    (continuous_tent.comp (continuous_id.sub continuous_const)).smul continuous_const

set_option maxHeartbeats 1000000 in
/-- **The thin tube over a rail surface is injective.** Let the rails `A i`, `i ≤ n`, be affine
with slopes `a k i` on the pieces `[τₖ, τₖ₊₁]`, `k < N`, of length `≥ g`, let the frame `Fr` be
Lipschitz and bounded on the rectangle `[τ₀, τ_N] × [0, n]`, and assume the pointwise condition:
at every point `(t, σ)` of the rectangle, every mixture of the one-sided `t`-derivatives
`railS n a k σ` (pieces `k` containing `t`) and every mixture of the one-sided `σ`-derivatives
`railU A j t` (bands `j` containing `σ`), together with `Fr (t, σ)`, is injective. If the rail
surface is injective on a compact `B` in the rectangle, then `W b + ε Fr b z` is injective on
`B × B̄(0, 1)` for all small `ε > 0`. -/
theorem injOn_railTube (hn : 0 < n) (hN : 0 < N) (hg : 0 < g)
    (hgap : ∀ k < N, g ≤ τ (k + 1) - τ k)
    (hA : ∀ k < N, ∀ i ≤ n, ∀ t ∈ Icc (τ k) (τ (k + 1)), A i t = A i (τ k) + (t - τ k) • a k i)
    {Fr : ℝ × ℝ → Z →L[ℝ] V} {LF CF : ℝ}
    (hFrL : ∀ b ∈ Icc (τ 0) (τ N) ×ˢ Icc (0 : ℝ) n, ∀ b' ∈ Icc (τ 0) (τ N) ×ˢ Icc (0 : ℝ) n,
      ‖Fr b - Fr b'‖ ≤ LF * dist b b')
    (hFrB : ∀ b ∈ Icc (τ 0) (τ N) ×ˢ Icc (0 : ℝ) n, ‖Fr b‖ ≤ CF)
    (hP : ∀ k < N, ∀ k' < N, ∀ j < n, ∀ j' < n,
      ∀ t ∈ Icc (τ k) (τ (k + 1)) ∩ Icc (τ k') (τ (k' + 1)),
      ∀ σ ∈ Icc (j : ℝ) (j + 1) ∩ Icc (j' : ℝ) (j' + 1), ∀ θ ∈ Icc (0 : ℝ) 1,
      ∀ θ' ∈ Icc (0 : ℝ) 1, ∀ v z, frameMap (θ • railS n a k σ + (1 - θ) • railS n a k' σ)
        (θ' • railU A j t + (1 - θ') • railU A j' t) (Fr (t, σ)) v z = 0 → v = 0 ∧ z = 0)
    {B : Set (ℝ × ℝ)} (hB : IsCompact B) (hBR : B ⊆ Icc (τ 0) (τ N) ×ˢ Icc (0 : ℝ) n)
    (hinj : InjOn (railW n A) B) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀,
      InjOn (fun x : (ℝ × ℝ) × Z => railW n A x.1 + ε • Fr x.1 x.2)
      (B ×ˢ closedBall 0 1) := by
  classical
  set R := Icc (τ 0) (τ N) ×ˢ Icc (0 : ℝ) n with hR
  set LF' := max LF 0 with hLF'
  have hLF'0 : 0 ≤ LF' := le_max_right _ _
  have hFrL' : ∀ b ∈ R, ∀ b' ∈ R, ‖Fr b - Fr b'‖ ≤ LF' * dist b b' := fun b hb b' hb' =>
    (hFrL b hb b' hb').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  have hFrc : ContinuousOn Fr R := by
    refine Metric.continuousOn_iff.2 fun b hb ε hε => ⟨ε / (LF' + 1), by positivity,
      fun b' hb' hd => ?_⟩
    rw [dist_eq_norm]
    have h1 := hFrL' b' hb' b hb
    have h2 : LF' * dist b' b < ε := by
      calc LF' * dist b' b ≤ (LF' + 1) * dist b' b := by nlinarith [dist_nonneg (x := b') (y := b)]
        _ < (LF' + 1) * (ε / (LF' + 1)) := by gcongr
        _ = ε := by field_simp
    linarith
  have hτR : ∀ k < N, Icc (τ k) (τ (k + 1)) ⊆ Icc (τ 0) (τ N) := fun k hk x hx =>
    ⟨(tau_mono hgap hg (Nat.zero_le k) hk.le).trans hx.1,
      hx.2.trans (tau_mono hgap hg (by omega) le_rfl)⟩
  have hjR : ∀ j < n, Icc (j : ℝ) (j + 1) ⊆ Icc (0 : ℝ) n := fun j hj x hx =>
    ⟨(Nat.cast_nonneg j).trans hx.1, hx.2.trans (by exact_mod_cast hj)⟩
  have hUc : ∀ j < n, ContinuousOn (railU A j) (Icc (τ 0) (τ N)) := fun j hj =>
    (continuousOn_rail hN hg hgap hA (show j + 1 ≤ n by omega)).sub
      (continuousOn_rail hN hg hgap hA (show j ≤ n by omega))
  -- the compact families and their margins
  set I := (Finset.range N ×ˢ Finset.range N) ×ˢ (Finset.range n ×ˢ Finset.range n) with hI
  set Kset : (ℕ × ℕ) × (ℕ × ℕ) → Set ((ℝ × ℝ) × (ℝ × ℝ)) := fun idx =>
    ((Icc (τ idx.1.1) (τ (idx.1.1 + 1)) ∩ Icc (τ idx.1.2) (τ (idx.1.2 + 1))) ×ˢ
      (Icc (idx.2.1 : ℝ) (idx.2.1 + 1) ∩ Icc (idx.2.2 : ℝ) (idx.2.2 + 1))) ×ˢ
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) with hKset
  set c₁ : (ℕ × ℕ) × (ℕ × ℕ) → (ℝ × ℝ) × (ℝ × ℝ) → V := fun idx p =>
    p.2.1 • railS n a idx.1.1 p.1.2 + (1 - p.2.1) • railS n a idx.1.2 p.1.2 with hc₁
  set c₂ : (ℕ × ℕ) × (ℕ × ℕ) → (ℝ × ℝ) × (ℝ × ℝ) → V := fun idx p =>
    p.2.2 • railU A idx.2.1 p.1.1 + (1 - p.2.2) • railU A idx.2.2 p.1.1 with hc₂
  have hmar : ∀ idx ∈ I, ∃ C, 0 ≤ C ∧ ∃ δ > 0, ∀ p ∈ Kset idx, ∀ (c₁' c₂' : V)
      (M' : Z →L[ℝ] V), ‖c₁' - c₁ idx p‖ ≤ δ → ‖c₂' - c₂ idx p‖ ≤ δ → ‖M' - Fr p.1‖ ≤ δ →
      ∀ v z, ‖(v, z)‖ ≤ C * ‖frameMap c₁' c₂' M' v z‖ := by
    rintro ⟨⟨k, k'⟩, ⟨j, j'⟩⟩ hidx
    simp only [hI, Finset.mem_product, Finset.mem_range] at hidx
    obtain ⟨⟨hk, hk'⟩, ⟨hj, hj'⟩⟩ := hidx
    have hKc : IsCompact (Kset ((k, k'), (j, j'))) :=
      ((isCompact_Icc.inter_right isClosed_Icc).prod (isCompact_Icc.inter_right isClosed_Icc)).prod
        (isCompact_Icc.prod isCompact_Icc)
    have hKR : ∀ p ∈ Kset ((k, k'), (j, j')), p.1 ∈ R := fun p hp =>
      ⟨hτR k hk hp.1.1.1, hjR j hj hp.1.2.1⟩
    refine exists_margin_of_compact (c₁ := c₁ ((k, k'), (j, j')))
      (c₂ := c₂ ((k, k'), (j, j'))) (M := fun p => Fr p.1) hKc ?_ ?_ ?_ ?_
    · exact (((continuous_fst.comp continuous_snd).smul ((continuous_railS k).comp
        (continuous_snd.comp continuous_fst))).add (((continuous_const.sub
        (continuous_fst.comp continuous_snd))).smul ((continuous_railS k').comp
        (continuous_snd.comp continuous_fst)))).continuousOn
    · refine ContinuousOn.add ?_ ?_
      · exact (continuous_snd.comp continuous_snd).continuousOn.smul
          ((hUc j hj).comp (continuous_fst.comp continuous_fst).continuousOn
            fun p hp => (hKR p hp).1)
      · exact (continuous_const.sub (continuous_snd.comp continuous_snd)).continuousOn.smul
          ((hUc j' hj').comp (continuous_fst.comp continuous_fst).continuousOn
            fun p hp => by
              have h := hp.1.1.2
              exact hτR k' hk' h)
    · exact hFrc.comp continuous_fst.continuousOn hKR
    · rintro ⟨⟨t, σ⟩, ⟨θ, θ'⟩⟩ ⟨⟨ht, hσ⟩, ⟨hθ, hθ'⟩⟩ v z hvz
      exact hP k hk k' hk' j hj j' hj' t ht σ hσ θ hθ θ' hθ' v z hvz
  choose! Cm hCm δm hδm hm using hmar
  have hIne : I.Nonempty := ⟨((0, 0), (0, 0)), by simp [hI, hN, hn]⟩
  set C := ∑ idx ∈ I, Cm idx with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun idx hidx => hCm idx hidx
  have hCle : ∀ idx ∈ I, Cm idx ≤ C := fun idx hidx =>
    Finset.single_le_sum (f := Cm) (fun i hi => hCm i hi) hidx
  set δ := I.inf' hIne δm with hδ
  have hδ0 : 0 < δ := (Finset.lt_inf'_iff hIne).2 fun idx hidx => hδm idx hidx
  have hδle : ∀ idx ∈ I, δ ≤ δm idx := fun idx hidx => Finset.inf'_le _ hidx
  -- the size of near pairs
  set Ma := slopeBound n N a with hMa
  have hMa0 : 0 ≤ Ma := slopeBound_nonneg
  set Ls := 3 * Ma + LF' + 1 with hLs
  set ρ := min (g / 2) (min (1 / 2) (δ / Ls)) with hρ
  have hLs0 : 0 < Ls := by positivity
  have hρ0 : 0 < ρ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hρg : ρ < g := (min_le_left _ _).trans_lt (by linarith)
  have hρ1 : ρ < 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hρδ : Ls * ρ ≤ δ := by
    have : ρ ≤ δ / Ls := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ hLs0, mul_comm] at this
  -- the thin tube lemma
  obtain ⟨CF', hCF'⟩ : ∃ CF' : ℝ, CF' = max CF 0 := ⟨_, rfl⟩
  have hGc : ContinuousOn (railW n A) B := by
    refine (ContinuousOn.mono ?_ hBR)
    refine continuousOn_finsetSum _ fun i hi => ContinuousOn.smul ?_ ?_
    · exact (continuous_tent.comp (continuous_snd.sub continuous_const)).continuousOn
    · exact (continuousOn_rail hN hg hgap hA (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).comp
        continuous_fst.continuousOn fun b hb => hb.1
  refine exists_injOn_thin_tube (D := fun b z => Fr b z) (𝓜 := fun b => {Fr b})
    (L := LF') (C₀ := CF') (C' := 2 * C) (η := 0) hB hGc hinj
    (fun b hb z hz z' hz' => ⟨Fr b, rfl, (map_sub (Fr b) z' z).symm⟩)
    (fun b hb b' hb' z hz => ?_) (fun b hb z hz => ?_) hρ0 (by positivity) (by simp)
    (fun b hb b' hb' hd => ?_)
  · rw [← sub_apply, ← dist_eq_norm]
    rw [mem_closedBall, dist_zero_right] at hz
    calc ‖(Fr b - Fr b') z‖ ≤ ‖Fr b - Fr b'‖ * ‖z‖ := (Fr b - Fr b').le_opNorm z
      _ ≤ LF' * dist b b' * 1 := by
          gcongr
          · exact hFrL' b (hBR hb) b' (hBR hb')
      _ = LF' * dist b b' := mul_one _
  · rw [mem_closedBall, dist_zero_right] at hz
    calc ‖Fr b z‖ ≤ ‖Fr b‖ * ‖z‖ := (Fr b).le_opNorm z
      _ ≤ CF' * 1 := by
          gcongr
          · rw [hCF']; exact le_max_right _ _
          · rw [hCF']; exact (hFrB b (hBR hb)).trans (le_max_left _ _)
      _ = CF' := mul_one _
  -- the margin of near pairs
  obtain ⟨t, σ⟩ := b
  obtain ⟨t', σ'⟩ := b'
  obtain ⟨ht, hσ⟩ := hBR hb
  obtain ⟨ht', hσ'⟩ := hBR hb'
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hd
  have hdt : |t' - t| < g := by rw [abs_sub_comm]; exact hd.1.trans hρg
  have hdσ : |σ' - σ| < 1 := by rw [abs_sub_comm]; exact hd.2.trans hρ1
  obtain ⟨k, hk, k', hk', y, hy, hyk, hyk', θ, hθ, he1⟩ :=
    exists_two_piece_secant (f := fun x => railW n A (x, σ')) (s := fun k => railS n a k σ')
      hN hgap (fun k hk x hx => railW_piece hA hk σ' hx) ht ht' hdt
  have hσ0 : σ ∈ Icc (((0 : ℕ) : ℝ)) ((n : ℕ) : ℝ) := by rwa [Nat.cast_zero]
  have hσ0' : σ' ∈ Icc (((0 : ℕ) : ℝ)) ((n : ℕ) : ℝ) := by rwa [Nat.cast_zero]
  obtain ⟨j, hj, j', hj', ς, hς, hςj, hςj', θ', hθ', he2⟩ :=
    exists_two_piece_secant (f := fun x => railW n A (t, x)) (τ := fun j : ℕ => (j : ℝ))
      (s := fun j => railU A j t) (g := 1) hn (fun j _ => by push_cast; linarith)
      (fun j hj x hx => by
        have hx' : x ∈ Icc (j : ℝ) (j + 1) := by push_cast at hx; exact hx
        show railW n A (t, x) = railW n A (t, (j : ℝ)) + (x - j) • railU A j t
        rw [railW_band hj A t hx', railW_nat hj.le A t])
      hσ0 hσ0' hdσ
  push_cast at hςj hςj'
  set v₁ : V := θ • railS n a k σ' + (1 - θ) • railS n a k' σ' with hv₁
  set v₂ : V := θ' • railU A j t + (1 - θ') • railU A j' t with hv₂
  set Lm : ℝ × ℝ →L[ℝ] V := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v₁ +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v₂ with hLm
  have hLmap : ∀ w : ℝ × ℝ, Lm w = w.1 • v₁ + w.2 • v₂ := fun w => by
    simp [hLm]
  refine ⟨Lm, ?_, ?_⟩
  · have hsplit : railW n A (t', σ') - railW n A (t, σ) =
        (railW n A (t', σ') - railW n A (t, σ')) + (railW n A (t, σ') - railW n A (t, σ)) := by
      abel
    rw [hsplit]
    simp only at he1 he2
    rw [he1, he2, Prod.mk_sub_mk, hLmap, sub_self, norm_zero, zero_mul]
  rintro M rfl z
  set idx : (ℕ × ℕ) × (ℕ × ℕ) := ((k, k'), (j, j')) with hidx
  have hidxI : idx ∈ I := by simp [hidx, hI, hk, hk', hj, hj']
  set p : (ℝ × ℝ) × (ℝ × ℝ) := ((y, ς), (θ, θ')) with hp
  have hpK : p ∈ Kset idx := ⟨⟨⟨hyk, hyk'⟩, ⟨hςj, hςj'⟩⟩, ⟨hθ, hθ'⟩⟩
  have hyR : (y, ς) ∈ R := ⟨hτR k hk hyk, hjR j hj hςj⟩
  have hty := (abs_sub_le_of_mem_uIcc hy)
  have hσς := (abs_sub_le_of_mem_uIcc hς)
  have hdt' : |t' - t| < ρ := by rw [abs_sub_comm]; exact hd.1
  have hdσ' : |σ' - σ| < ρ := by rw [abs_sub_comm]; exact hd.2
  -- the three distances
  have e1 : ‖v₁ - c₁ idx p‖ ≤ δm idx := by
    have : v₁ - c₁ idx p = θ • (railS n a k σ' - railS n a k ς) +
        (1 - θ) • (railS n a k' σ' - railS n a k' ς) := by
      simp only [hv₁, hc₁, hidx, hp]; module
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hθ.1,
      abs_of_nonneg (sub_nonneg.2 hθ.2)]
    have h1 := norm_railS_sub_le (n := n) (a := a) hk σ' ς
    have h2 := norm_railS_sub_le (n := n) (a := a) hk' σ' ς
    have h3 : |σ' - ς| ≤ ρ := by
      rw [abs_sub_comm]; exact hσς.2.trans hdσ'.le
    have h4 : Ma * |σ' - ς| ≤ Ma * ρ := mul_le_mul_of_nonneg_left h3 hMa0
    have h5 : Ma * ρ ≤ δ := by nlinarith
    have := hδle idx hidxI
    nlinarith [hθ.1, hθ.2, norm_nonneg (railS n a k σ' - railS n a k ς),
      norm_nonneg (railS n a k' σ' - railS n a k' ς)]
  have hU : ∀ i < n, ‖railU A i t - railU A i y‖ ≤ 2 * Ma * ρ := by
    intro i hi
    have hyt : |y - t| < g := (hty.1.trans_lt hdt)
    have hyR' : y ∈ Icc (τ 0) (τ N) := hτR k hk hyk
    have a1 := norm_rail_sub_le hN hgap hA (show i + 1 ≤ n by omega) ht hyR' hyt
    have a2 := norm_rail_sub_le hN hgap hA (show i ≤ n by omega) ht hyR' hyt
    have hyρ : |y - t| ≤ ρ := hty.1.trans hdt'.le
    have : railU A i t - railU A i y = -((A (i + 1) y - A (i + 1) t) - (A i y - A i t)) := by
      simp only [railU]; abel
    rw [this, norm_neg]
    refine (norm_sub_le _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hyρ hMa0]
  have e2 : ‖v₂ - c₂ idx p‖ ≤ δm idx := by
    have : v₂ - c₂ idx p = θ' • (railU A j t - railU A j y) +
        (1 - θ') • (railU A j' t - railU A j' y) := by
      simp only [hv₂, hc₂, hidx, hp]; module
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hθ'.1,
      abs_of_nonneg (sub_nonneg.2 hθ'.2)]
    have h1 := hU j hj
    have h2 := hU j' hj'
    have h5 : 2 * Ma * ρ ≤ δ := by nlinarith
    have := hδle idx hidxI
    nlinarith [hθ'.1, hθ'.2, norm_nonneg (railU A j t - railU A j y),
      norm_nonneg (railU A j' t - railU A j' y)]
  have e3 : ‖Fr (t', σ') - Fr p.1‖ ≤ δm idx := by
    have h1 := hFrL' (t', σ') ⟨ht', hσ'⟩ (y, ς) hyR
    have h2 : dist (t', σ') (y, ς) ≤ ρ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      refine max_le ?_ ?_
      · rw [abs_sub_comm]; exact hty.2.trans hdt'.le
      · rw [abs_sub_comm]; exact hσς.2.trans hdσ'.le
    have h3 : LF' * dist (t', σ') (y, ς) ≤ LF' * ρ := mul_le_mul_of_nonneg_left h2 hLF'0
    have h5 : LF' * ρ ≤ δ := by nlinarith
    have := hδle idx hidxI
    simp only [hp]
    linarith
  have hb := hm idx hidxI p hpK v₁ v₂ (Fr (t', σ')) e1 e2 e3 (t' - t, σ' - σ) z
  have hfm : frameMap v₁ v₂ (Fr (t', σ')) (t' - t, σ' - σ) z =
      Lm ((t', σ') - (t, σ)) + Fr (t', σ') z := by
    rw [Prod.mk_sub_mk, hLmap, frameMap]
  rw [hfm] at hb
  have hn2 : ‖(t', σ') - (t, σ)‖ + ‖z‖ ≤ 2 * ‖(((t', σ') - (t, σ) : ℝ × ℝ), z)‖ := by
    have h1 := norm_fst_le ((((t', σ') - (t, σ)) : ℝ × ℝ), z)
    have h2 := norm_snd_le ((((t', σ') - (t, σ)) : ℝ × ℝ), z)
    simp only at h1 h2
    linarith
  rw [Prod.mk_sub_mk] at hn2
  have hCm := hCle idx hidxI
  calc ‖(t', σ') - (t, σ)‖ + ‖z‖ ≤ 2 * ‖((t' - t, σ' - σ), z)‖ := by
        rw [Prod.mk_sub_mk]; exact hn2
    _ ≤ 2 * (Cm idx * ‖Lm ((t', σ') - (t, σ)) + Fr (t', σ') z‖) := by linarith
    _ ≤ 2 * C * ‖Lm ((t', σ') - (t, σ)) + Fr (t', σ') z‖ := by
        rw [mul_assoc]
        gcongr

end Tube

end InjMove

end TopComb
