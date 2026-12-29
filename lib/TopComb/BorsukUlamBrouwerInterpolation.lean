module

public import TopComb.BorsukUlamBrouwer
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Brouwer's fixed point theorem from the Borsuk–Ulam theorem by interpolation

F. E. Su, *Borsuk–Ulam implies Brouwer: a direct construction*, Amer. Math. Monthly 104 (1997),
855–859, assigns to a map `f` of the cube `[-1, 1]ⁿ` to itself a map `g` on the boundary of the cube
of one dimension more. It is `x - f x` on the top face, `x + f (-x)` on the bottom face, the sum of
`x` and the average of these two values on the equator, and linear in the last coordinate in
between. The map `g` is odd, continuous if `f` is, and its zeros are the points `(x, 1)` and
`(-x, -1)` with `f x = x`.

The cube is the unit ball of the supremum norm. The construction is carried out here for the closed
unit ball of an arbitrary real normed space `E` and the unit sphere of `E × ℝ`, whose norm is the
maximum of `‖x‖` and `|t|`. The coordinate `x k = ±1` of a point of a side face is replaced by a
functional `φ` with `‖φ‖ ≤ 1` and `φ x = 1`.

* `TopComb.BorsukUlam.interpolationMap`: the map `g`;
* `TopComb.BorsukUlam.interpolationMap_neg`: it is odd;
* `TopComb.BorsukUlam.apply_interpolationMap_top_nonneg`, `apply_interpolationMap_equator_pos`,
  `interpolationMap_ne_zero`: Lemmas 1, 2 and 3 of the paper, the first two also in coordinates
  (`coord_mul_interpolationMap_top_nonneg`, `coord_mul_interpolationMap_equator_pos`);
* `TopComb.BorsukUlam.exists_odd_map_without_zeros`: a map of the ball without fixed points gives
  an odd map without zeros;
* `TopComb.BorsukUlam.fixedPoint_of_borsukUlam_cube` and
  `TopComb.BorsukUlam.fixedPoint_of_borsukUlam`: the Borsuk–Ulam theorem in dimension `n` implies
  Brouwer's theorem in dimension `n`, for the cube and for the Euclidean ball.
-/

@[expose] public section

noncomputable section

open Metric TopComb.Examples

namespace TopComb.BorsukUlam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The value `x + ((x - f x) + (x + f (-x))) / 2` on the equator. -/
def equatorValue (f : E → E) (x : E) : E := x + (1 / 2 : ℝ) • ((x + f (-x)) + (x - f x))

/-- The map that F. E. Su, *Borsuk–Ulam implies Brouwer: a direct construction* (1997), assigns to a
map `f` of the unit ball to itself: `x - f x` for `t = 1`, `x + f (-x)` for `t = -1`, the value
`equatorValue f x` for `t = 0`, and linear in `t` between these values. -/
def interpolationMap (f : E → E) (p : E × ℝ) : E :=
  if 0 ≤ p.2 then p.2 • (p.1 - f p.1) + (1 - p.2) • equatorValue f p.1
  else (-p.2) • (p.1 + f (-p.1)) + (1 + p.2) • equatorValue f p.1

theorem interpolationMap_top (f : E → E) (x : E) : interpolationMap f (x, 1) = x - f x := by
  simp [interpolationMap]

theorem interpolationMap_bottom (f : E → E) (x : E) : interpolationMap f (x, -1) = x + f (-x) := by
  rw [interpolationMap, ite_eq_right (by norm_num)]
  simp

theorem interpolationMap_equator (f : E → E) (x : E) :
    interpolationMap f (x, 0) = equatorValue f x := by
  simp [interpolationMap]

theorem equatorValue_neg (f : E → E) (x : E) : equatorValue f (-x) = -equatorValue f x := by
  simp only [equatorValue, neg_neg]
  module

/-- A formula for the map without distinction of cases. -/
theorem interpolationMap_eq (f : E → E) (p : E × ℝ) : interpolationMap f p =
    max p.2 0 • (p.1 - f p.1) + max (-p.2) 0 • (p.1 + f (-p.1)) +
      (1 - |p.2|) • equatorValue f p.1 := by
  rw [interpolationMap]
  split_ifs with h
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, zero_smul, add_zero]
  · have h := (not_le.1 h).le
    rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_smul, zero_add,
      sub_neg_eq_add]

/-- The map is antipode-preserving. -/
theorem interpolationMap_neg (f : E → E) (p : E × ℝ) :
    interpolationMap f (-p) = -interpolationMap f p := by
  rw [interpolationMap_eq, interpolationMap_eq]
  simp only [Prod.fst_neg, Prod.snd_neg, neg_neg, abs_neg, equatorValue_neg]
  module

/-- **Lemma 1 of Su (1997)**: let `φ` be a functional with `φ x = 1` that is at most `1` in absolute
value at `f x` and `f (-x)`. Then `φ` is nonnegative at the values of the map at `(x, 1)` and
`(x, -1)`. -/
theorem apply_interpolationMap_top_nonneg {f : E → E} {φ : E →L[ℝ] ℝ} {x : E} (hx : φ x = 1)
    (h1 : |φ (f x)| ≤ 1) (h2 : |φ (f (-x))| ≤ 1) :
    0 ≤ φ (interpolationMap f (x, 1)) ∧ 0 ≤ φ (interpolationMap f (x, -1)) := by
  rw [interpolationMap_top, interpolationMap_bottom, map_sub, map_add, hx]
  constructor
  · linarith [(abs_le.1 h1).2]
  · linarith [(abs_le.1 h2).1]

/-- **Lemma 2 of Su (1997)**: under the assumptions of Lemma 1 the functional `φ` is positive at the
value of the map at the point `(x, 0)` of the equator. -/
theorem apply_interpolationMap_equator_pos {f : E → E} {φ : E →L[ℝ] ℝ} {x : E} (hx : φ x = 1)
    (h1 : |φ (f x)| ≤ 1) (h2 : |φ (f (-x))| ≤ 1) : 0 < φ (interpolationMap f (x, 0)) := by
  obtain ⟨h3, h4⟩ := apply_interpolationMap_top_nonneg hx h1 h2
  rw [interpolationMap_top] at h3
  rw [interpolationMap_bottom] at h4
  rw [interpolationMap_equator, equatorValue, map_add, map_smul, map_add, hx, smul_eq_mul]
  linarith

/-- **Lemma 1 of Su (1997)** in coordinates: if `f` maps the cube to itself and `x k = 1` or
`x k = -1` for a point `x` of the cube, the coordinate `k` of the map at `(x, 1)` and `(x, -1)` is
`0` or has the sign of `x k`. -/
theorem coord_mul_interpolationMap_top_nonneg {n : ℕ} {f : (Fin n → ℝ) → Fin n → ℝ}
    (hf : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1) {x : Fin n → ℝ} (hx : ‖x‖ ≤ 1) {k : Fin n} (hk : |x k| = 1) :
    0 ≤ x k * interpolationMap f (x, 1) k ∧ 0 ≤ x k * interpolationMap f (x, -1) k := by
  have h3 : x k * x k = 1 := by rw [← abs_mul_abs_self, hk, one_mul]
  have key : ∀ y, ‖y‖ ≤ 1 → |x k * f y k| ≤ 1 := fun y hy => by
    rw [abs_mul, hk, one_mul]
    exact (norm_le_pi_norm (f y) k).trans (hf y hy)
  exact apply_interpolationMap_top_nonneg (f := f) (x := x)
    (φ := x k • ContinuousLinearMap.proj (φ := fun _ => ℝ) k) h3 (key x hx)
    (key (-x) (by rwa [norm_neg]))

/-- **Lemma 2 of Su (1997)** in coordinates: if `f` maps the cube to itself and `x k = 1` or
`x k = -1` for a point `x` of the cube, the coordinate `k` of the map at `(x, 0)` is not `0` and has
the sign of `x k`. -/
theorem coord_mul_interpolationMap_equator_pos {n : ℕ} {f : (Fin n → ℝ) → Fin n → ℝ}
    (hf : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1) {x : Fin n → ℝ} (hx : ‖x‖ ≤ 1) {k : Fin n} (hk : |x k| = 1) :
    0 < x k * interpolationMap f (x, 0) k := by
  have h3 : x k * x k = 1 := by rw [← abs_mul_abs_self, hk, one_mul]
  have key : ∀ y, ‖y‖ ≤ 1 → |x k * f y k| ≤ 1 := fun y hy => by
    rw [abs_mul, hk, one_mul]
    exact (norm_le_pi_norm (f y) k).trans (hf y hy)
  exact apply_interpolationMap_equator_pos (f := f) (x := x)
    (φ := x k • ContinuousLinearMap.proj (φ := fun _ => ℝ) k) h3 (key x hx)
    (key (-x) (by rwa [norm_neg]))

/-- **Lemma 3 of Su (1997)**: let `f` map the closed unit ball to itself. At a point `(x, t)` of the
unit sphere of `E × ℝ` with `|t| < 1` the map is not zero. -/
theorem interpolationMap_ne_zero {f : E → E} (hf : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1) {x : E} {t : ℝ}
    (hxt : ‖(x, t)‖ = 1) (ht : |t| < 1) : interpolationMap f (x, t) ≠ 0 := by
  have hx : ‖x‖ = 1 := by
    rw [Prod.norm_def, Real.norm_eq_abs] at hxt
    rcases max_choice ‖x‖ |t| with h | h
    · rwa [h] at hxt
    · exact absurd (h.symm.trans hxt) ht.ne
  have hx0 : ‖x‖ ≠ 0 := by
    rw [hx]
    exact one_ne_zero
  obtain ⟨φ, hφ, hφx⟩ := exists_dual_vector ℝ x hx0
  have hφx : φ x = 1 := by rw [hφx, hx]; rfl
  have key : ∀ y, ‖y‖ ≤ 1 → |φ (f y)| ≤ 1 := fun y hy => by
    calc |φ (f y)| ≤ ‖φ‖ * ‖f y‖ := φ.le_opNorm (f y)
      _ ≤ 1 := by rw [hφ, one_mul]; exact hf y hy
  have h1 := key x hx.le
  have h2 := key (-x) (by rw [norm_neg, hx])
  obtain ⟨h3, h4⟩ := apply_interpolationMap_top_nonneg hφx h1 h2
  have h5 := apply_interpolationMap_equator_pos hφx h1 h2
  rw [interpolationMap_top] at h3
  rw [interpolationMap_bottom] at h4
  rw [interpolationMap_equator] at h5
  have h6 : 0 < φ (interpolationMap f (x, t)) := by
    rw [interpolationMap_eq, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    have h7 := mul_nonneg (le_max_right t 0) h3
    have h8 := mul_nonneg (le_max_right (-t) 0) h4
    have h9 := mul_pos (sub_pos.2 ht) h5
    dsimp only
    linarith
  intro h
  rw [h, map_zero] at h6
  exact lt_irrefl _ h6

/-- **The zeros of the map** (F. E. Su, *Borsuk–Ulam implies Brouwer: a direct construction*, 1997):
let `f` map the closed unit ball to itself. If the map is zero at a point `(x, t)` of the unit
sphere of `E × ℝ`, then `|t| = 1` and `t x` is a fixed point of `f`. -/
theorem fixed_of_interpolationMap_eq_zero {f : E → E} (hf : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1) {x : E}
    {t : ℝ} (hxt : ‖(x, t)‖ = 1) (h : interpolationMap f (x, t) = 0) :
    |t| = 1 ∧ f (t • x) = t • x := by
  have ht : |t| ≤ 1 := by
    rw [← hxt]
    exact le_max_right _ _
  have ht1 : |t| = 1 := le_antisymm ht (not_lt.1 fun h1 => interpolationMap_ne_zero hf hxt h1 h)
  refine ⟨ht1, ?_⟩
  rcases eq_or_eq_neg_of_abs_eq ht1 with rfl | rfl
  · rw [interpolationMap_top] at h
    rw [one_smul]
    exact (sub_eq_zero.1 h).symm
  · rw [interpolationMap_bottom] at h
    rw [neg_smul, one_smul]
    exact (neg_eq_of_add_eq_zero_right h).symm

/-- **The construction of Su (1997)**: a continuous map `f` of the closed unit ball to itself gives
a continuous odd map `g` from the unit sphere of `E × ℝ` to `E` with `g (x, 1) = x - f x`, whose
zeros are, up to sign, the points `(x, 1)` with `f x = x`. -/
theorem exists_odd_map_of_selfMap {f : closedBall (0 : E) 1 → closedBall (0 : E) 1}
    (hf : Continuous f) : ∃ g : sphere (0 : E × ℝ) 1 → E, Continuous g ∧ (∀ p, g (-p) = -g p) ∧
      (∀ (p : sphere (0 : E × ℝ) 1) (hp : p.1.1 ∈ closedBall (0 : E) 1), p.1.2 = 1 →
        g p = p.1.1 - f ⟨p.1.1, hp⟩) ∧
      ∀ p, g p = 0 → |p.1.2| = 1 ∧
        ∃ hp : p.1.2 • p.1.1 ∈ closedBall (0 : E) 1, f ⟨_, hp⟩ = ⟨p.1.2 • p.1.1, hp⟩ := by
  classical
  let F : E → E := fun x => if hx : x ∈ closedBall (0 : E) 1 then (f ⟨x, hx⟩ : E) else 0
  have hF : ∀ x, ‖x‖ ≤ 1 → ‖F x‖ ≤ 1 := fun x _ => by
    simp only [F]
    split_ifs with h
    · exact mem_closedBall_zero_iff.mp (f ⟨x, h⟩).2
    · simp
  have hmem : ∀ p : sphere (0 : E × ℝ) 1, (p : E × ℝ).1 ∈ closedBall (0 : E) 1 := fun p =>
    mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans (mem_sphere_zero_iff_norm.mp p.2).le)
  have hmem' : ∀ p : sphere (0 : E × ℝ) 1, -(p : E × ℝ).1 ∈ closedBall (0 : E) 1 := fun p => by
    rw [mem_closedBall_zero_iff, norm_neg]
    exact mem_closedBall_zero_iff.1 (hmem p)
  have hFp : ∀ p : sphere (0 : E × ℝ) 1, F (p : E × ℝ).1 = f ⟨(p : E × ℝ).1, hmem p⟩ := fun p =>
    dite_eq_left (hmem p)
  have hFp' : ∀ p : sphere (0 : E × ℝ) 1, F (-(p : E × ℝ).1) = f ⟨-(p : E × ℝ).1, hmem' p⟩ :=
    fun p => dite_eq_left (hmem' p)
  refine ⟨fun p => interpolationMap F p, ?_, fun p => interpolationMap_neg F p, ?_, ?_⟩
  · simp only [interpolationMap_eq, equatorValue, hFp, hFp']
    fun_prop
  · intro p hp hp1
    have h1 : (p : E × ℝ) = ((p : E × ℝ).1, 1) := Prod.ext rfl hp1
    have h2 : interpolationMap F p = p.1.1 - F p.1.1 :=
      (congrArg (interpolationMap F) h1).trans (interpolationMap_top F _)
    exact h2.trans (congrArg _ (hFp p))
  · intro p hp
    obtain ⟨ht, hfix⟩ := fixed_of_interpolationMap_eq_zero hF
      (x := (p : E × ℝ).1) (t := (p : E × ℝ).2) (mem_sphere_zero_iff_norm.mp p.2) hp
    have hx : (p : E × ℝ).2 • (p : E × ℝ).1 ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, ht, one_mul]
      exact mem_closedBall_zero_iff.mp (hmem p)
    exact ⟨ht, hx, Subtype.ext ((dite_eq_left hx).symm.trans hfix)⟩

/-- A continuous map of the closed unit ball to itself without fixed points gives a continuous odd
map without zeros from the unit sphere of `E × ℝ` to `E` (F. E. Su, *Borsuk–Ulam implies Brouwer: a
direct construction*, 1997). -/
theorem exists_odd_map_without_zeros {f : closedBall (0 : E) 1 → closedBall (0 : E) 1}
    (hf : Continuous f) (hfix : ∀ x, f x ≠ x) :
    ∃ g : sphere (0 : E × ℝ) 1 → E, Continuous g ∧ (∀ p, g (-p) = -g p) ∧ ∀ p, g p ≠ 0 := by
  obtain ⟨g, h1, h2, -, h3⟩ := exists_odd_map_of_selfMap hf
  exact ⟨g, h1, h2, fun p hp => by
    obtain ⟨-, h, h4⟩ := h3 p hp
    exact hfix _ h4⟩

/-- An antipodal coincidence of the odd map of Su gives a fixed point. -/
theorem exists_fixedPoint_of_odd_map
    (hBU : ∀ g : sphere (0 : E × ℝ) 1 → E, Continuous g → ∃ p, g p = g (-p))
    {f : closedBall (0 : E) 1 → closedBall (0 : E) 1} (hf : Continuous f) : ∃ x, f x = x := by
  by_contra! h
  obtain ⟨g, h1, h2, h3⟩ := exists_odd_map_without_zeros hf h
  obtain ⟨p, hp⟩ := hBU g h1
  rw [h2] at hp
  have h4 : (2 : ℝ) • g p = 0 := by
    rw [two_smul]
    nth_rewrite 2 [hp]
    exact add_neg_cancel _
  exact h3 p ((smul_eq_zero.1 h4).resolve_left two_ne_zero)

/-- If every continuous map `Sⁿ → ℝⁿ` identifies two antipodal points, the same holds for the unit
sphere of `E × ℝ` for every normed space `E` of dimension `n`. -/
theorem antipodal_coincidence_prod [FiniteDimensional ℝ E] {n : ℕ} (hn : Module.finrank ℝ E = n)
    (hBU : ∀ g : Sphere n → EuclideanSpace ℝ (Fin n), Continuous g → ∃ p, g p = g (-p))
    (g : sphere (0 : E × ℝ) 1 → E) (hg : Continuous g) : ∃ p, g p = g (-p) := by
  let L : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] E × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [hn])
  let M : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearEquiv.ofFinrankEq (by simp [hn])
  have hL : ∀ x : Sphere n, ‖L x‖ ≠ 0 := fun x => by
    rw [norm_ne_zero_iff, Ne, L.map_eq_zero_iff]
    exact ne_zero_of_mem_unit_sphere x
  let φ : Sphere n → sphere (0 : E × ℝ) 1 := fun x =>
    ⟨‖L x‖⁻¹ • L x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hL x)]⟩
  have hφ : Continuous φ := Continuous.subtype_mk
    ((Continuous.inv₀ (by fun_prop) hL).smul (by fun_prop)) _
  obtain ⟨x, hx⟩ := hBU (fun x => M (g (φ x))) (M.continuous.comp (hg.comp hφ))
  have hneg : φ (-x) = -φ x := Subtype.ext (by simp [φ])
  exact ⟨φ x, by rw [← hneg]; exact M.injective hx⟩

/-- **The Borsuk–Ulam theorem implies Brouwer's fixed point theorem** (F. E. Su, *Borsuk–Ulam
implies Brouwer: a direct construction*, Amer. Math. Monthly 104 (1997), 855–859): if every
continuous map `Sⁿ → ℝⁿ` takes the same value at two antipodal points, then every continuous map of
the closed unit ball of a normed space of dimension `n` to itself has a fixed point. For
`EuclideanSpace ℝ (Fin n)` this is the ball `Bⁿ`. -/
theorem fixedPoint_of_borsukUlam [FiniteDimensional ℝ E] {n : ℕ} (hn : Module.finrank ℝ E = n)
    (hBU : ∀ g : Sphere n → EuclideanSpace ℝ (Fin n), Continuous g → ∃ p, g p = g (-p))
    {f : closedBall (0 : E) 1 → closedBall (0 : E) 1} (hf : Continuous f) : ∃ x, f x = x :=
  exists_fixedPoint_of_odd_map (antipodal_coincidence_prod hn hBU) hf

/-- **The Borsuk–Ulam theorem implies Brouwer's fixed point theorem**, for the cube `[-1, 1]ⁿ`, the
form in which F. E. Su, *Borsuk–Ulam implies Brouwer: a direct construction* (1997), gives the
construction. -/
theorem fixedPoint_of_borsukUlam_cube {n : ℕ}
    (hBU : ∀ g : Sphere n → EuclideanSpace ℝ (Fin n), Continuous g → ∃ p, g p = g (-p))
    {f : Set.Icc (-1 : Fin n → ℝ) 1 → Set.Icc (-1 : Fin n → ℝ) 1} (hf : Continuous f) :
    ∃ x, f x = x := by
  have h : Set.Icc (-1 : Fin n → ℝ) 1 = closedBall 0 1 := by
    ext x
    simp [pi_norm_le_iff_of_nonneg, abs_le, Pi.le_def, forall_and]
  have key : ∀ s : Set (Fin n → ℝ), s = closedBall 0 1 → ∀ g : s → s, Continuous g →
      ∃ x, g x = x := by
    rintro _ rfl g hg
    exact fixedPoint_of_borsukUlam (by simp) hBU hg
  exact key _ h f hf

end TopComb.BorsukUlam
