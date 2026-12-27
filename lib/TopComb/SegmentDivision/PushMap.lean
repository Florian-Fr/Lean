module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Push maps with multiplicities

Let `V` be a real inner product space of finite dimension, let `y i` be finitely many unit vectors
of `V`, let `U i` be subspaces orthogonal to `y i`, and let `m i` be integers. The *push map* is a
continuous map `Ψ : V → V` that is the identity outside narrow cones around the rays through the
points `y i`. In the cone of `i` write `x = τ y + u + u'` with `u ∈ U i` and `u'` orthogonal to
`y = y i` and to `U i`. Then `z = τ + ‖u‖ √-1` behaves as a complex number: the point `x` is mapped
to the point with the same `u'` whose first two parts are given by the product of `z` with

`∏_{j < |m i|} (1 - f_j (1 ± ‖u‖ √-1))`, where `f_j x = max (g x - 2 j) 0` and
`g x = L (τ - 1) - K (‖x‖ - τ)`.

The factor of `j` vanishes in one point of the ray only. The subspaces `U i` make it possible to
have zeros of the same sign with any multiplicity; for this `U i` has to be of odd dimension.

* `pushCoeff`: the two coefficients of the product, `pushCoeff_eq_zero_iff`;
* `PushData`, `PushData.pushMap`, `PushData.continuous_pushMap`;
* `PushData.IsAdmissible`, `PushData.IsAdmissible.pushMap_eq_zero_iff`: the zeros of the push map
  are `0` and the points `(1 + (2 j + 1) / L) • y i` with `j < |m i|`;
* `PushData.pushMap_map`: the push map commutes at `x` with a linear isometry that permutes the
  data, where the subspaces have to be permuted only for the cones that contain `x`.

The maps are used for the modifications of the identity in Section 4 of S. Avvakumov, R. Karasev,
*Envy-free division using mapping degree*, arXiv:1907.11183, where the images of the centers of
faces are pulled through the center of the simplex, with flips of the tangent spaces.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

/-! ## The coefficients -/

/-- The numbers `a` and `c` with
`a + c √(-r) = ∏_{j < k} (1 - f_j + e f_j √(-r))`, where `f_j = max (g - 2 j) 0`. -/
def pushCoeff (e g r : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | j + 1 =>
    ((pushCoeff e g r j).1 * (1 - max (g - 2 * j) 0) -
        e * r * (pushCoeff e g r j).2 * max (g - 2 * j) 0,
      e * (pushCoeff e g r j).1 * max (g - 2 * j) 0 +
        (pushCoeff e g r j).2 * (1 - max (g - 2 * j) 0))

theorem pushCoeff_of_nonpos (e r : ℝ) {g : ℝ} (hg : g ≤ 0) (k : ℕ) :
    pushCoeff e g r k = (1, 0) := by
  induction k with
  | zero => rfl
  | succ j ih =>
    have h : max (g - 2 * j) 0 = 0 := max_eq_right (by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith)
    simp [pushCoeff, ih, h]

/-- The norm of the product is the product of the norms. -/
theorem pushCoeff_norm_succ {e : ℝ} (he : e ^ 2 = 1) (g r : ℝ) (j : ℕ) :
    (pushCoeff e g r (j + 1)).1 ^ 2 + r * (pushCoeff e g r (j + 1)).2 ^ 2 =
      ((pushCoeff e g r j).1 ^ 2 + r * (pushCoeff e g r j).2 ^ 2) *
        ((1 - max (g - 2 * j) 0) ^ 2 + r * max (g - 2 * j) 0 ^ 2) := by
  simp only [pushCoeff]
  linear_combination
    (r ^ 2 * (pushCoeff e g r j).2 ^ 2 + r * (pushCoeff e g r j).1 ^ 2) *
      max (g - 2 * j) 0 ^ 2 * he

/-- The product vanishes only if one of its factors vanishes. -/
theorem pushCoeff_eq_zero_iff {e : ℝ} (he : e ^ 2 = 1) (g : ℝ) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    (pushCoeff e g r k).1 ^ 2 + r * (pushCoeff e g r k).2 ^ 2 = 0 ↔
      r = 0 ∧ ∃ j < k, g = 2 * j + 1 := by
  induction k with
  | zero => simp [pushCoeff]
  | succ k ih =>
    rw [pushCoeff_norm_succ he, mul_eq_zero, ih]
    have key : (1 - max (g - 2 * k) 0) ^ 2 + r * max (g - 2 * k) 0 ^ 2 = 0 ↔
        r = 0 ∧ g = 2 * k + 1 := by
      constructor
      · intro h
        have h₁ : (1 - max (g - 2 * k) 0) ^ 2 = 0 := by
          have := sq_nonneg (1 - max (g - 2 * k) 0)
          have := mul_nonneg hr (sq_nonneg (max (g - 2 * k) 0))
          linarith
        have h₂ : max (g - 2 * k) 0 = 1 := by
          have := pow_eq_zero_iff (two_ne_zero) |>.1 h₁
          linarith
        rw [h₂] at h
        refine ⟨by linarith, ?_⟩
        rcases max_choice (g - 2 * k) 0 with h₃ | h₃ <;> rw [h₃] at h₂
        · linarith
        · norm_num at h₂
      · rintro ⟨rfl, rfl⟩
        have : max (2 * (k : ℝ) + 1 - 2 * k) 0 = 1 := by
          rw [show 2 * (k : ℝ) + 1 - 2 * k = 1 by ring]; norm_num
        rw [this]; norm_num
    rw [key]
    constructor
    · rintro (⟨h, j, hj, hg⟩ | ⟨h, hg⟩)
      · exact ⟨h, j, by omega, hg⟩
      · exact ⟨h, k, by omega, hg⟩
    · rintro ⟨h, j, hj, hg⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact Or.inl ⟨h, j, hj, hg⟩
      · exact Or.inr ⟨h, hg⟩

theorem continuous_pushCoeff (e : ℝ) (k : ℕ) :
    Continuous fun p : ℝ × ℝ => pushCoeff e p.1 p.2 k := by
  induction k with
  | zero => exact continuous_const
  | succ j ih =>
    have h₁ := continuous_fst.comp ih
    have h₂ := continuous_snd.comp ih
    have h₃ : Continuous fun p : ℝ × ℝ => max (p.1 - 2 * j) 0 := by fun_prop
    simp only [pushCoeff]
    exact ((h₁.mul (continuous_const.sub h₃)).sub
      (((continuous_const.mul continuous_snd).mul h₂).mul h₃)).prodMk
      (((continuous_const.mul h₁).mul h₃).add (h₂.mul (continuous_const.sub h₃)))

/-! ## The push map -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- The data of a push map: points, subspaces, multiplicities, and two numbers for the shape of the
cones. -/
structure PushData (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ι : Type*) where
  /-- the points `y i` -/
  pt : ι → V
  /-- the subspaces `U i` -/
  space : ι → Submodule ℝ V
  /-- the multiplicities `m i` -/
  mult : ι → ℤ
  /-- the speed `L` on the rays -/
  speed : ℝ
  /-- the number `K`; the cones are narrow if it is large -/
  steep : ℝ

namespace PushData

variable {ι : Type*} (D : PushData V ι)

/-- The function `g x = L (⟪x, y⟫ - 1) - K (‖x‖ - ⟪x, y⟫)` of the index `i`. It is positive only in
a cone around the ray through `y = y i`. -/
def level (i : ι) (x : V) : ℝ :=
  D.speed * (⟪x, D.pt i⟫ - 1) - D.steep * (‖x‖ - ⟪x, D.pt i⟫)

/-- The sign of the multiplicity `m i`, up to a factor `-1`. -/
def flip (i : ι) : ℝ := if 0 < D.mult i then -1 else 1

theorem flip_sq (i : ι) : D.flip i ^ 2 = 1 := by
  unfold flip; split_ifs <;> norm_num

theorem continuous_level (i : ι) : Continuous (D.level i) := by
  unfold level
  have : Continuous fun x : V => ⟪x, D.pt i⟫ := continuous_id.inner continuous_const
  fun_prop

variable [FiniteDimensional ℝ V]

/-- The coefficients at the point `x` for the index `i`. -/
def coeff (i : ι) (x : V) : ℝ × ℝ :=
  pushCoeff (D.flip i) (D.level i x) (‖(D.space i).starProjection x‖ ^ 2) (D.mult i).natAbs

/-- The change of `x` in the cone of the index `i`. -/
def term (i : ι) (x : V) : V :=
  ((D.coeff i x).1 - 1) • (⟪x, D.pt i⟫ • D.pt i + (D.space i).starProjection x) +
    (D.coeff i x).2 • (⟪x, D.pt i⟫ • (D.space i).starProjection x -
      ‖(D.space i).starProjection x‖ ^ 2 • D.pt i)

/-- The push map. -/
def pushMap [Fintype ι] (x : V) : V := x + ∑ i, D.term i x

theorem continuous_term (i : ι) : Continuous (D.term i) := by
  have hP : Continuous (D.space i).starProjection := (D.space i).starProjection.continuous
  have hy : Continuous fun x : V => ⟪x, D.pt i⟫ := continuous_id.inner continuous_const
  have hc : Continuous (D.coeff i) :=
    (continuous_pushCoeff (D.flip i) (D.mult i).natAbs).comp
      ((D.continuous_level i).prodMk (hP.norm.pow 2))
  exact ((((continuous_fst.comp hc).sub continuous_const).smul
    ((hy.smul continuous_const).add hP))).add
    ((continuous_snd.comp hc).smul ((hy.smul hP).sub ((hP.norm.pow 2).smul continuous_const)))

theorem continuous_pushMap [Fintype ι] : Continuous D.pushMap :=
  continuous_id.add (continuous_finsetSum _ fun i _ => D.continuous_term i)

theorem term_of_nonpos {i : ι} {x : V} (h : D.level i x ≤ 0) : D.term i x = 0 := by
  simp [term, coeff, pushCoeff_of_nonpos _ _ h]

/-! ### Equivariance -/

/-- A linear isometry `a` and a permutation `σ` of the indices with `a (y i) = y (σ i)` and
`m i = m (σ i)`. If moreover `a (U i) = U (σ i)` for the indices `i` of the cones that contain `x`,
then the push map commutes with `a` at the point `x`. -/
theorem pushMap_map [Fintype ι] (a : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm ι)
    (hpt : ∀ i, D.pt (σ i) = a (D.pt i)) (hmult : ∀ i, D.mult (σ i) = D.mult i) {x : V}
    (hspace : ∀ i, 0 < D.level i x →
      D.space (σ i) = (D.space i).map (a.toLinearEquiv : V →ₗ[ℝ] V)) :
    D.pushMap (a x) = a (D.pushMap x) := by
  have hin (i : ι) : ⟪a x, D.pt (σ i)⟫ = ⟪x, D.pt i⟫ := by rw [hpt, a.inner_map_map]
  have hlevel (i : ι) : D.level (σ i) (a x) = D.level i x := by
    rw [level, level, hin, a.norm_map]
  unfold pushMap
  rw [map_add, map_sum, ← Equiv.sum_comp σ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_or_gt (D.level i x) 0 with h | h
  · rw [D.term_of_nonpos h, D.term_of_nonpos (by rwa [hlevel]), map_zero]
  · have hP : (D.space (σ i)).starProjection (a x) = a ((D.space i).starProjection x) := by
      have h₁ := Submodule.starProjection_map_apply a (D.space i) (a x)
      rw [a.symm_apply_apply] at h₁
      rw [← h₁]
      congr 1
      simp only [hspace i h]
    have hflip : D.flip (σ i) = D.flip i := by rw [flip, flip, hmult]
    have hcoeff : D.coeff (σ i) (a x) = D.coeff i x := by
      rw [coeff, coeff, hflip, hlevel, hmult, hP, a.norm_map]
    rw [term, term, hcoeff, hP, hin, hpt, a.norm_map]
    simp

/-! ### Zeros -/

/-- Conditions on the data: the points are unit vectors, the subspaces are orthogonal to them, the
cones are disjoint, and the numbers `L` and `K` are positive, with `L` at least twice the
multiplicities. -/
structure IsAdmissible : Prop where
  norm_pt : ∀ i, ‖D.pt i‖ = 1
  space_le : ∀ i, ∀ u ∈ D.space i, ⟪u, D.pt i⟫ = 0
  speed_pos : 0 < D.speed
  steep_pos : 0 < D.steep
  mult_le : ∀ i, 2 * ((D.mult i).natAbs : ℝ) ≤ D.speed
  eq_of_pos : ∀ i j x, 0 < D.level i x → 0 < D.level j x → i = j

/-- The zero with number `j` of the push map on the ray through `y i`. -/
def zeroPt (i : ι) (j : ℕ) : V := (1 + (2 * j + 1) / D.speed) • D.pt i

namespace IsAdmissible

variable {D}

omit [FiniteDimensional ℝ V] in
theorem inner_pt_self (h : D.IsAdmissible) (i : ι) : ⟪D.pt i, D.pt i⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, h.norm_pt]; norm_num

theorem starProjection_pt (h : D.IsAdmissible) (i : ι) :
    (D.space i).starProjection (D.pt i) = 0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  exact h.space_le i

theorem inner_starProjection (h : D.IsAdmissible) (i : ι) (x : V) :
    ⟪(D.space i).starProjection x, D.pt i⟫ = 0 :=
  h.space_le i _ (Submodule.starProjection_apply_mem _ _)

/-- In the cone of `i` only the term of `i` is present. -/
theorem pushMap_eq_of_pos [Fintype ι] (h : D.IsAdmissible) {i : ι} {x : V}
    (hx : 0 < D.level i x) : D.pushMap x = x + D.term i x := by
  unfold pushMap
  rw [Finset.sum_eq_single i]
  · intro j _ hj
    exact D.term_of_nonpos (not_lt.1 fun hj' => hj (h.eq_of_pos j i x hj' hx))
  · simp

omit [FiniteDimensional ℝ V] in
/-- In the cone of `i` the inner product with `y i` is larger than `1`. -/
theorem one_lt_inner_of_pos (h : D.IsAdmissible) {i : ι} {x : V} (hx : 0 < D.level i x) :
    1 < ⟪x, D.pt i⟫ := by
  have h₁ : ⟪x, D.pt i⟫ ≤ ‖x‖ := by
    simpa [h.norm_pt i] using real_inner_le_norm x (D.pt i)
  have h₂ : 0 ≤ D.steep * (‖x‖ - ⟪x, D.pt i⟫) :=
    mul_nonneg h.steep_pos.le (sub_nonneg.2 h₁)
  have h₃ : 0 < D.speed * (⟪x, D.pt i⟫ - 1) := by
    unfold level at hx; linarith
  linarith [pos_of_mul_pos_right h₃ h.speed_pos.le]

omit [FiniteDimensional ℝ V] in
theorem coord_pos (h : D.IsAdmissible) (j : ℕ) : 0 < 1 + (2 * j + 1) / D.speed := by
  have := h.speed_pos
  positivity

omit [FiniteDimensional ℝ V] in
theorem inner_zeroPt (h : D.IsAdmissible) (i : ι) (j : ℕ) :
    ⟪D.zeroPt i j, D.pt i⟫ = 1 + (2 * j + 1) / D.speed := by
  rw [zeroPt, inner_smul_left, h.inner_pt_self]; simp

omit [FiniteDimensional ℝ V] in
theorem norm_zeroPt (h : D.IsAdmissible) (i : ι) (j : ℕ) :
    ‖D.zeroPt i j‖ = 1 + (2 * j + 1) / D.speed := by
  rw [zeroPt, norm_smul, h.norm_pt, mul_one, Real.norm_of_nonneg (h.coord_pos j).le]

omit [FiniteDimensional ℝ V] in
theorem level_zeroPt (h : D.IsAdmissible) (i : ι) (j : ℕ) :
    D.level i (D.zeroPt i j) = 2 * j + 1 := by
  rw [level, h.inner_zeroPt, h.norm_zeroPt]
  have := h.speed_pos.ne'
  field_simp
  ring

omit [FiniteDimensional ℝ V] in
theorem norm_zeroPt_lt_two (h : D.IsAdmissible) {i : ι} {j : ℕ} (hj : j < (D.mult i).natAbs) :
    ‖D.zeroPt i j‖ < 2 := by
  rw [h.norm_zeroPt]
  have h₁ : ((j : ℝ) + 1) ≤ (D.mult i).natAbs := by exact_mod_cast hj
  have h₂ : (2 * (j : ℝ) + 1) / D.speed < 1 := by
    rw [div_lt_one h.speed_pos]
    linarith [h.mult_le i]
  linarith

theorem starProjection_zeroPt (h : D.IsAdmissible) (i : ι) (j : ℕ) :
    (D.space i).starProjection (D.zeroPt i j) = 0 := by
  rw [zeroPt, map_smul, h.starProjection_pt, smul_zero]

/-- **The zeros of the push map** are the origin and the points `(1 + (2 j + 1) / L) • y i` with
`j < |m i|`. -/
theorem pushMap_eq_zero_iff [Fintype ι] (h : D.IsAdmissible) (x : V) :
    D.pushMap x = 0 ↔ x = 0 ∨ ∃ i, ∃ j < (D.mult i).natAbs, x = D.zeroPt i j := by
  constructor
  · intro hx
    by_cases hpos : ∃ i, 0 < D.level i x
    swap
    · push Not at hpos
      left
      rw [pushMap, Finset.sum_eq_zero fun i _ => D.term_of_nonpos (hpos i), add_zero] at hx
      exact hx
    right
    obtain ⟨i, hi⟩ := hpos
    have hτ := h.one_lt_inner_of_pos hi
    rw [h.pushMap_eq_of_pos hi, term] at hx
    set y := D.pt i with hy
    set P := (D.space i).starProjection with hPdef
    set a := (D.coeff i x).1 with ha
    set c := (D.coeff i x).2 with hc
    have hyy : ⟪y, y⟫ = 1 := h.inner_pt_self i
    have hPy : ⟪P x, y⟫ = 0 := h.inner_starProjection i x
    have hP0 : P y = 0 := h.starProjection_pt i
    have hPP : P (P x) = P x :=
      Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)
    have e₁ : a * ⟪x, y⟫ = c * ‖P x‖ ^ 2 := by
      have := congrArg (fun v => ⟪v, y⟫) hx
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left, hyy, hPy,
        inner_zero_left] at this
      linarith
    have e₂ : (a + c * ⟪x, y⟫) • P x = 0 := by
      have := congrArg P hx
      simp only [map_add, map_sub, map_smul, hP0, hPP, map_zero, smul_zero] at this
      rw [← this]
      module
    have hzero : a ^ 2 + ‖P x‖ ^ 2 * c ^ 2 = 0 := by
      rcases smul_eq_zero.1 e₂ with h₁ | h₁
      · have h₂ : a = -(c * ⟪x, y⟫) := by linarith
        have h₃ : c * (⟪x, y⟫ ^ 2 + ‖P x‖ ^ 2) = 0 := by
          rw [h₂] at e₁; linarith
        have h₄ : c = 0 := (mul_eq_zero.1 h₃).resolve_right (by positivity)
        rw [h₂, h₄]; ring
      · rw [h₁, norm_zero] at e₁ ⊢
        have : a = 0 := by
          refine (mul_eq_zero.1 (e₁.trans (by ring))).resolve_right (by linarith)
        rw [this]; ring
    obtain ⟨hr, j, hj, hg⟩ := (pushCoeff_eq_zero_iff (D.flip_sq i) _ (sq_nonneg _) _).1 hzero
    have hPx : P x = 0 := by simpa using hr
    have ha0 : a = 0 := by
      rw [hPx, norm_zero] at hzero; simpa using hzero
    have hxy : x = ⟪x, y⟫ • y := by
      rw [ha0, hPx] at hx
      simp only [norm_zero, smul_zero, add_zero] at hx
      rw [← sub_eq_zero, ← hx]
      module
    refine ⟨i, j, hj, ?_⟩
    have hn : ‖x‖ = ⟪x, y⟫ := by
      rw [hxy, norm_smul, h.norm_pt i, real_inner_smul_left, hyy, Real.norm_of_nonneg (by linarith)]
    change D.speed * (⟪x, y⟫ - 1) - D.steep * (‖x‖ - ⟪x, y⟫) = 2 * j + 1 at hg
    rw [hn, sub_self, mul_zero, sub_zero] at hg
    have hxy' : ⟪x, y⟫ = 1 + (2 * j + 1) / D.speed := by
      rw [← hg]; field_simp [h.speed_pos.ne']; ring
    rw [zeroPt, ← hxy', ← hxy]
  · rintro (rfl | ⟨i, j, hj, rfl⟩)
    · have : ∀ i, D.level i 0 ≤ 0 := fun i => by
        simp [level, h.speed_pos.le]
      simp [pushMap, D.term_of_nonpos (this _)]
    · have hpos : 0 < D.level i (D.zeroPt i j) := by rw [h.level_zeroPt]; positivity
      have hz := (pushCoeff_eq_zero_iff (D.flip_sq i) (D.level i (D.zeroPt i j)) le_rfl
        (D.mult i).natAbs).2 ⟨rfl, j, hj, h.level_zeroPt i j⟩
      have ha : (D.coeff i (D.zeroPt i j)).1 = 0 := by
        rw [coeff, h.starProjection_zeroPt, norm_zero, zero_pow two_ne_zero]
        simpa using hz
      rw [h.pushMap_eq_of_pos hpos, term, ha, h.starProjection_zeroPt, h.inner_zeroPt]
      simp [zeroPt]

theorem pushMap_ne_zero_of_norm_eq_two [Fintype ι] (h : D.IsAdmissible) {x : V} (hx : ‖x‖ = 2) :
    D.pushMap x ≠ 0 := by
  intro h₀
  rcases (h.pushMap_eq_zero_iff x).1 h₀ with rfl | ⟨i, j, hj, rfl⟩
  · simp at hx
  · exact (h.norm_zeroPt_lt_two hj).ne hx

end IsAdmissible

/-! ### Narrow cones -/

omit [FiniteDimensional ℝ V] in
/-- If `K` is large, then the cones are narrow. -/
theorem norm_sub_lt_of_level_pos {i : ι} (hy : ‖D.pt i‖ = 1) (hL : 0 < D.speed) {δ : ℝ}
    (hδ : 0 < δ) (hK : 2 * D.speed ≤ D.steep * δ ^ 2) {x : V} (hx : 0 < D.level i x) :
    ‖x - ‖x‖ • D.pt i‖ < δ * ‖x‖ := by
  have hK0 : 0 < D.steep := pos_of_mul_pos_left (by linarith) (sq_nonneg δ)
  have h₁ : ⟪x, D.pt i⟫ ≤ ‖x‖ := by simpa [hy] using real_inner_le_norm x (D.pt i)
  have h₂ : 0 ≤ D.steep * (‖x‖ - ⟪x, D.pt i⟫) := mul_nonneg hK0.le (sub_nonneg.2 h₁)
  have hx' : D.steep * (‖x‖ - ⟪x, D.pt i⟫) < D.speed * (⟪x, D.pt i⟫ - 1) := by
    unfold level at hx; linarith
  have h₃ : 1 < ⟪x, D.pt i⟫ := by
    linarith [pos_of_mul_pos_right (h₂.trans_lt hx') hL.le]
  have hn : 0 < ‖x‖ := by linarith
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  have e : ‖x - ‖x‖ • D.pt i‖ ^ 2 = 2 * ‖x‖ * (‖x‖ - ⟪x, D.pt i⟫) := by
    rw [norm_sub_sq_real, norm_smul, hy, real_inner_smul_right, norm_norm]; ring
  rw [e]
  have h₄ : D.steep * (‖x‖ - ⟪x, D.pt i⟫) < D.speed * ‖x‖ :=
    hx'.trans_le (mul_le_mul_of_nonneg_left (by linarith) hL.le)
  refine lt_of_mul_lt_mul_left (a := D.steep) ?_ hK0.le
  calc D.steep * (2 * ‖x‖ * (‖x‖ - ⟪x, D.pt i⟫))
      = 2 * ‖x‖ * (D.steep * (‖x‖ - ⟪x, D.pt i⟫)) := by ring
    _ < 2 * ‖x‖ * (D.speed * ‖x‖) := mul_lt_mul_of_pos_left h₄ (by positivity)
    _ = 2 * D.speed * ‖x‖ ^ 2 := by ring
    _ ≤ D.steep * δ ^ 2 * ‖x‖ ^ 2 := by gcongr
    _ = D.steep * (δ * ‖x‖) ^ 2 := by ring

omit [FiniteDimensional ℝ V] in
/-- If the points have distances at least `2 δ` and `K` is large, then the data are admissible. -/
theorem isAdmissible_of_separated (hpt : ∀ i, ‖D.pt i‖ = 1)
    (hspace : ∀ i, ∀ u ∈ D.space i, ⟪u, D.pt i⟫ = 0) (hL : 0 < D.speed)
    (hmult : ∀ i, 2 * ((D.mult i).natAbs : ℝ) ≤ D.speed) {δ : ℝ} (hδ : 0 < δ)
    (hK : 2 * D.speed ≤ D.steep * δ ^ 2)
    (hsep : ∀ i j, i ≠ j → 2 * δ ≤ ‖D.pt i - D.pt j‖) : D.IsAdmissible where
  norm_pt := hpt
  space_le := hspace
  speed_pos := hL
  steep_pos := pos_of_mul_pos_left (by linarith) (sq_nonneg δ)
  mult_le := hmult
  eq_of_pos i j x hi hj := by
    by_contra hij
    have h₁ := D.norm_sub_lt_of_level_pos (hpt i) hL hδ hK hi
    have h₂ := D.norm_sub_lt_of_level_pos (hpt j) hL hδ hK hj
    have h₃ : ‖x‖ * ‖D.pt i - D.pt j‖ ≤ ‖x - ‖x‖ • D.pt i‖ + ‖x - ‖x‖ • D.pt j‖ := by
      calc ‖x‖ * ‖D.pt i - D.pt j‖ = ‖(x - ‖x‖ • D.pt j) - (x - ‖x‖ • D.pt i)‖ := by
            rw [show (x - ‖x‖ • D.pt j) - (x - ‖x‖ • D.pt i) = ‖x‖ • (D.pt i - D.pt j) by module,
              norm_smul, norm_norm]
        _ ≤ _ := (norm_sub_le _ _).trans_eq (add_comm _ _)
    have h₄ := mul_le_mul_of_nonneg_left (hsep i j hij) (norm_nonneg x)
    nlinarith

end PushData

end TopComb
