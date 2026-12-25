module

public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import TopComb.TransformationGroups.BrieskornQuotients.RotationAction

/-!
# An invariant tube of the fixed circle of `W_{p,q}^{4n+1}`

Let `p`, `q` be relatively prime. In
`W_{p,q}^{4n+1} = {u^p + v^q + z₁² + ⋯ + z_{2n}² = 0} ∩ S^{4n+3}` the set
`U = {|z|² < |v|^q}` is an open neighbourhood of the fixed set `z = 0` of the circle, invariant
under the rotations of `z` and the roots of unity on `u`, disjoint from `{u = 0}`, and homeomorphic
to `S¹ × ℝ⁴ⁿ`; this is an invariant tube as in Bredon, *Introduction to Compact
Transformation Groups*, p. 392. With `α = e^{iπ/p}`, `(c, z) ∈ S¹ × {|z| < 1}` corresponds to the
point of the orbit of `(α c^q (1 + ∑ zₖ² / c^{pq})^{1/p}, c^p, z)` under the weighted scaling
`(t^{1/p} u, t^{1/q} v, t^{1/2} z)` that has norm `1`.

* `TopComb.RotVariety.tube`, `TopComb.RotVariety.exists_tubeHomeomorph`: the set `U` and
  the homeomorphism;
* `TopComb.RotVariety.nonempty_fixedCircle_homeomorph`: the set `z = 0` is a circle.
-/

@[expose] public section

noncomputable section

open Set Metric Topology

namespace TopComb

namespace Brieskorn

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ}

/-- The point of norm `1` in the orbit of a zero `z ≠ 0` of `∑ zᵢ^{aᵢ}` under weighted scaling. -/
def ofCone (ha : ∀ i, 0 < a i) (z : EuclideanSpace ℂ ι) (hz : z ≠ 0) (h : ∑ i, z i ^ a i = 0) :
    Brieskorn a :=
  ⟨wscale (weight a) (normTime (weight a) z) z, (normTime_spec (weight_ne_zero a ha) hz).2, by
    have h' : ∀ i, wscale (weight a) (normTime (weight a) z) z i ^ a i =
        (normTime (weight a) z : ℂ) ^ (∏ j, a j) * z i ^ a i := fun i => by
      rw [wscale_apply, mul_pow, ← pow_mul, mul_comm (weight a i), mul_weight]
    simp_rw [h', ← Finset.mul_sum, h, mul_zero]⟩

theorem ofCone_wscale (ha : ∀ i, 0 < a i) {z : EuclideanSpace ℂ ι} (hz : z ≠ 0)
    (h : ∑ i, z i ^ a i = 0) (w : Brieskorn a) {s : ℝ} (hs : 0 < s)
    (hw : wscale (weight a) s w = z) : ofCone ha z hz h = w := by
  subst hw
  have hw0 : (w : EuclideanSpace ℂ ι) ≠ 0 := fun h0 => by
    have := norm_eq_one w
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  refine Subtype.ext ?_
  change wscale _ (normTime _ _) _ = _
  rw [normTime_wscale (weight_ne_zero a ha) hw0 hs, wscale_wscale, div_mul_cancel₀ _ hs.ne',
    normTime_of_norm_eq_one (weight_ne_zero a ha) (norm_eq_one w), wscale_one]

theorem continuous_ofCone (ha : ∀ i, 0 < a i) {T : Type*} [TopologicalSpace T]
    {z : T → EuclideanSpace ℂ ι} (hc : Continuous z) (hz : ∀ t, z t ≠ 0)
    (h : ∀ t, ∑ i, z t i ^ a i = 0) : Continuous fun t => ofCone ha (z t) (hz t) (h t) :=
  ((continuous_wscale _).comp ((continuous_iff_continuousAt.2 fun t =>
    (continuousAt_normTime (weight_ne_zero a ha) (hz t)).comp hc.continuousAt).prodMk
      hc)).subtype_mk _

end Brieskorn

/-- The direction `z/|z|` of a complex number `z ≠ 0`. -/
def circlePhase (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / ‖z‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)])⟩

theorem circlePhase_mul_norm (z : ℂ) (hz : z ≠ 0) : (circlePhase z hz : ℂ) * ‖z‖ = z :=
  div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))

theorem circlePhase_eq {z : ℂ} (hz : z ≠ 0) {c : Circle} {t : ℝ} (ht : 0 < t) (h : z = t * c) :
    circlePhase z hz = c := Circle.ext (by
  change z / ‖z‖ = c
  rw [h, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 ht.ne')])

theorem continuous_circlePhase {T : Type*} [TopologicalSpace T] {f : T → ℂ} (hf : Continuous f)
    (h : ∀ t, f t ≠ 0) : Continuous fun t => circlePhase (f t) (h t) :=
  Continuous.subtype_mk (hf.div (Complex.continuous_ofReal.comp hf.norm) fun t =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h t))) _

/-- If `Aᵖ = B^q` and `q x + p y = 1`, then `c = Aˣ Bʸ` satisfies `c^q = A` and `cᵖ = B`. -/
theorem zpow_mul_zpow_pow {G : Type*} [CommGroup G] {A B : G} {p q : ℕ} (h : A ^ p = B ^ q)
    {x y : ℤ} (hxy : q * x + p * y = 1) :
    (A ^ x * B ^ y) ^ q = A ∧ (A ^ x * B ^ y) ^ p = B := by
  have hA : (A ^ p) ^ y = B ^ (q * y) := by rw [h, zpow_mul, zpow_natCast]
  have hB : (A ^ p) ^ x = B ^ (q * x) := by rw [h, zpow_mul, zpow_natCast]
  rw [← zpow_natCast A, ← zpow_mul] at hA hB
  constructor
  · rw [← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm y, ← hA, ← zpow_add,
      mul_comm x, hxy, zpow_one]
  · rw [← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm x, hB, ← zpow_add,
      mul_comm y, hxy, zpow_one]

namespace RotVariety

variable {p q n : ℕ}

/-- **The invariant tube** `U = {|z|² < |v|^q}` of the fixed circle of `W_{p,q}^{4n+1}` (Bredon,
*Introduction to Compact Transformation Groups*, p. 392). -/
def tube (p q n : ℕ) : Set (RotVariety ![p, q] n) :=
  {w | ∑ k, ‖w.fib k‖ ^ 2 < ‖w.base 1‖ ^ q}

theorem isOpen_tube : IsOpen (tube p q n) := isOpen_lt (by fun_prop) (by fun_prop)

theorem sum_add_two (w : RotVariety ![p, q] n) :
    w.base 0 ^ p + w.base 1 ^ q + ∑ k, w.fib k ^ 2 = 0 := by
  have h := w.sum_add
  rwa [Fin.sum_univ_two] at h

/-- The quotient `∑ zₖ² / v^q`. -/
def ratio (q : ℕ) (v : ℂ) (z : Fin n × Fin 2 → ℂ) : ℂ := (∑ k, z k ^ 2) / v ^ q

/-- The root `(1 + ∑ zₖ² / v^q)^{1/p}`. -/
def root (p q : ℕ) (v : ℂ) (z : Fin n × Fin 2 → ℂ) : ℂ := (1 + ratio q v z) ^ ((p : ℂ)⁻¹)

theorem root_pow (hp : p ≠ 0) (v : ℂ) (z : Fin n × Fin 2 → ℂ) :
    root p q v z ^ p = 1 + ratio q v z :=
  Complex.cpow_nat_inv_pow _ hp

theorem norm_ratio_lt {v : ℂ} {z : Fin n × Fin 2 → ℂ} (h : ∑ k, ‖z k‖ ^ 2 < ‖v‖ ^ q) :
    ‖ratio q v z‖ < 1 := by
  rw [ratio, norm_div, norm_pow, div_lt_one ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans_lt h)]
  refine (norm_sum_le _ _).trans_lt ?_
  simpa only [norm_pow] using h

theorem root_ne_zero {v : ℂ} {z : Fin n × Fin 2 → ℂ} (h : ∑ k, ‖z k‖ ^ 2 < ‖v‖ ^ q) :
    root p q v z ≠ 0 := fun h0 =>
  Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one (norm_ratio_lt h))
    ((Complex.cpow_eq_zero_iff _ _).1 h0).1

theorem continuous_root {T : Type*} [TopologicalSpace T] {v : T → ℂ} {z : T → Fin n × Fin 2 → ℂ}
    (hv : Continuous v) (hz : ∀ k, Continuous fun t => z t k)
    (h : ∀ t, ∑ k, ‖z t k‖ ^ 2 < ‖v t‖ ^ q) (h0 : ∀ t, v t ≠ 0) :
    Continuous fun t => root p q (v t) (z t) :=
  (continuous_const.add ((continuous_finsetSum _ fun k _ => (hz k).pow 2).div (hv.pow q)
    fun t => pow_ne_zero _ (h0 t))).cpow continuous_const fun t =>
      Complex.mem_slitPlane_of_norm_lt_one (norm_ratio_lt (h t))

theorem base_one_ne_zero (hq : q ≠ 0) {w : RotVariety ![p, q] n} (hw : w ∈ tube p q n) :
    w.base 1 ≠ 0 := fun h => by
  have h' : ∑ k, ‖w.fib k‖ ^ 2 < ‖w.base 1‖ ^ q := hw
  rw [h, norm_zero, zero_pow hq] at h'
  exact absurd (Finset.sum_nonneg fun k _ => sq_nonneg ‖w.fib k‖) (not_le.2 h')

/-- `u^p = -v^q (1 + ∑ zₖ² / v^q)`. -/
theorem base_zero_pow {w : RotVariety ![p, q] n} (h : w.base 1 ≠ 0) :
    w.base 0 ^ p = -(w.base 1 ^ q * (1 + ratio q (w.base 1) w.fib)) := by
  rw [ratio, mul_add, mul_one, mul_div_cancel₀ _ (pow_ne_zero _ h)]
  linear_combination w.sum_add_two

/-- **The tube is disjoint from `u = 0`.** -/
theorem base_zero_ne_zero (hp : p ≠ 0) (hq : q ≠ 0) {w : RotVariety ![p, q] n}
    (hw : w ∈ tube p q n) : w.base 0 ≠ 0 := fun h => by
  have h1 := base_zero_pow (base_one_ne_zero hq hw)
  rw [h, zero_pow hp, ← root_pow hp, eq_comm, neg_eq_zero] at h1
  exact mul_ne_zero (pow_ne_zero _ (base_one_ne_zero hq hw)) (pow_ne_zero _ (root_ne_zero hw)) h1

/-- The fixed set `z = 0` lies in the tube. -/
theorem mem_tube_of_fib_eq_zero (hp : p ≠ 0) (hq : q ≠ 0) {w : RotVariety ![p, q] n}
    (hw : ∀ k, w.fib k = 0) : w ∈ tube p q n := by
  have h1 := w.sum_add_two
  have h2 := w.norm_sq_add
  change ∑ k, ‖w.fib k‖ ^ 2 < _
  simp only [hw, Fin.sum_univ_two, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, add_zero] at h1 h2 ⊢
  refine pow_pos (norm_pos_iff.2 fun h => ?_) _
  rw [h, zero_pow hq, add_zero] at h1
  rw [h, pow_eq_zero_iff hp |>.1 h1] at h2
  simp at h2

theorem smul_mem_tube (c : Circle) {w : RotVariety ![p, q] n} (hw : w ∈ tube p q n) :
    c • w ∈ tube p q n := by
  change ∑ k, ‖rotate c w.fib k‖ ^ 2 < _
  rwa [sum_norm_rotate]

theorem roots_smul_mem_tube [NeZero (![p, q] 0)] (ζ : Roots ![p, q] n 0) {w : RotVariety ![p, q] n}
    (hw : w ∈ tube p q n) : ζ • w ∈ tube p q n := by
  change ∑ k, ‖(ζ • w).fib k‖ ^ 2 < ‖(ζ • w).base 1‖ ^ q
  simp only [fib_roots_smul, base_roots_smul, one_ne_zero, ↓reduceIte]
  exact hw

/-- The angle `α = e^{iπ/p}`, with `αᵖ = -1`. -/
def halfRoot (p : ℕ) : Circle := Circle.exp (Real.pi / p)

theorem halfRoot_pow (hp : p ≠ 0) : ((halfRoot p : ℂ)) ^ p = -1 := by
  rw [halfRoot, Circle.coe_exp, ← Complex.exp_nat_mul]
  have h : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  rw [show (p : ℂ) * (((Real.pi / p : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I by
    push_cast; field_simp, Complex.exp_pi_mul_I]

/-! ### The homeomorphism with `S¹ × ℝ⁴ⁿ` -/

/-- The point `(α c^q (1 + ∑ zₖ² / c^{pq})^{1/p}, c^p, z)`. -/
def rawPoint (p q : ℕ) (c : Circle) (z : EuclideanSpace ℂ (Fin n × Fin 2)) :
    EuclideanSpace ℂ (Fin 2 ⊕ Fin n × Fin 2) :=
  WithLp.toLp 2 (Sum.elim ![(halfRoot p * c ^ q : Circle) * root p q ((c ^ p : Circle) : ℂ) z,
    ((c ^ p : Circle) : ℂ)] z)

theorem rawPoint_ne_zero (c : Circle) (z : EuclideanSpace ℂ (Fin n × Fin 2)) :
    rawPoint p q c z ≠ 0 := fun h =>
  Circle.coe_ne_zero (c ^ p) (congrArg (fun x : EuclideanSpace ℂ (Fin 2 ⊕ Fin n × Fin 2) =>
    x (Sum.inl 1)) h)

theorem sum_rawPoint (hp : p ≠ 0) (c : Circle) (z : EuclideanSpace ℂ (Fin n × Fin 2)) :
    ∑ i, rawPoint p q c z i ^ (Sum.elim ![p, q] fun _ : Fin n × Fin 2 => 2) i = 0 := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  change ((halfRoot p * c ^ q : Circle) * root p q ((c ^ p : Circle) : ℂ) z) ^ p +
    ((c ^ p : Circle) : ℂ) ^ q + ∑ k, z k ^ 2 = 0
  have h : ((c ^ p : Circle) : ℂ) ^ q ≠ 0 := pow_ne_zero _ (Circle.coe_ne_zero _)
  have h' : ((c ^ q : Circle) : ℂ) ^ p = ((c ^ p : Circle) : ℂ) ^ q := by
    rw [Circle.coe_pow, Circle.coe_pow, ← pow_mul, ← pow_mul, mul_comm]
  rw [mul_pow, root_pow hp, Circle.coe_mul, mul_pow, halfRoot_pow hp, h', ratio]
  field_simp
  ring

theorem sum_norm_sq_lt {z : EuclideanSpace ℂ (Fin n × Fin 2)} (hz : z ∈ ball 0 1) :
    ∑ k, ‖z k‖ ^ 2 < 1 := by
  rw [← EuclideanSpace.norm_sq_eq]
  exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz) two_ne_zero

theorem sum_elim_pos (hp : p ≠ 0) (hq : q ≠ 0) (i : Fin 2 ⊕ Fin n × Fin 2) :
    0 < (Sum.elim ![p, q] fun _ : Fin n × Fin 2 => 2) i := by
  rcases i with i | i
  · fin_cases i
    exacts [Nat.pos_of_ne_zero hp, Nat.pos_of_ne_zero hq]
  · exact two_pos

/-- The weights of `u`, `v`, `zₖ`: with `N = 2p q 2²ⁿ⁻¹` they are `N/p`, `N/q`, `N/2`. -/
abbrev wt (p q n : ℕ) : Fin 2 ⊕ Fin n × Fin 2 → ℕ :=
  Brieskorn.weight (Sum.elim ![p, q] fun _ : Fin n × Fin 2 => 2)

theorem mul_wt_zero : p * wt p q n (Sum.inl 0) = q * wt p q n (Sum.inl 1) :=
  (Brieskorn.mul_weight (Sum.elim ![p, q] fun _ : Fin n × Fin 2 => 2) (Sum.inl 0)).trans
    (Brieskorn.mul_weight _ (Sum.inl 1)).symm

theorem mul_wt_two (k : Fin n × Fin 2) : 2 * wt p q n (Sum.inr k) = q * wt p q n (Sum.inl 1) :=
  (Brieskorn.mul_weight (Sum.elim ![p, q] fun _ : Fin n × Fin 2 => 2) (Sum.inr k)).trans
    (Brieskorn.mul_weight _ (Sum.inl 1)).symm

/-- The quotient `∑ zₖ² / v^q` is invariant under weighted scaling. -/
theorem ratio_scale {s : ℝ} (hs : s ≠ 0) (v : ℂ) (z : Fin n × Fin 2 → ℂ) :
    ratio q ((s : ℂ) ^ wt p q n (Sum.inl 1) * v) (fun k => (s : ℂ) ^ wt p q n (Sum.inr k) * z k) =
      ratio q v z := by
  have h : ∀ k, ((s : ℂ) ^ wt p q n (Sum.inr k) * z k) ^ 2 =
      (s : ℂ) ^ (q * wt p q n (Sum.inl 1)) * z k ^ 2 := fun k => by
    rw [mul_pow, ← pow_mul, mul_comm _ 2, mul_wt_two]
  simp only [ratio, h]
  rw [← Finset.mul_sum, mul_pow, ← pow_mul, mul_comm _ q,
    mul_div_mul_left _ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hs))]

theorem root_scale {s : ℝ} (hs : s ≠ 0) (v : ℂ) (z : Fin n × Fin 2 → ℂ) :
    root p q ((s : ℂ) ^ wt p q n (Sum.inl 1) * v) (fun k => (s : ℂ) ^ wt p q n (Sum.inr k) * z k) =
      root p q v z := by
  rw [root, ratio_scale hs, root]

/-- `√((s^{N/q} r)^q) = s^{N/2} √(r^q)`. -/
theorem sqrt_scale {s r : ℝ} (hs : 0 ≤ s) (k : Fin n × Fin 2) :
    √((s ^ wt p q n (Sum.inl 1) * r) ^ q) = s ^ wt p q n (Sum.inr k) * √(r ^ q) := by
  rw [mul_pow, ← pow_mul, mul_comm _ q, ← mul_wt_two k, mul_comm 2, pow_mul,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hs _)]

section Coordinates

variable (hp : p ≠ 0) (hq : q ≠ 0)

include hp hq in
theorem quot_ne_zero (w : tube p q n) : w.1.base 0 / root p q (w.1.base 1) w.1.fib ≠ 0 :=
  div_ne_zero (base_zero_ne_zero hp hq w.2) (root_ne_zero w.2)

/-- The direction of `u (1 + ∑ zₖ² / v^q)^{-1/p}`. -/
def dirU (w : tube p q n) : Circle :=
  circlePhase (w.1.base 0 / root p q (w.1.base 1) w.1.fib) (quot_ne_zero hp hq w)

/-- The direction of `v`. -/
def dirV (w : tube p q n) : Circle := circlePhase (w.1.base 1) (base_one_ne_zero hq w.2)

include hp hq in
theorem quot_pow (w : tube p q n) :
    (w.1.base 0 / root p q (w.1.base 1) w.1.fib) ^ p = -(w.1.base 1 ^ q) := by
  rw [div_pow, base_zero_pow (base_one_ne_zero hq w.2), root_pow hp,
    div_eq_iff (by rw [← root_pow hp]; exact pow_ne_zero _ (root_ne_zero w.2)), neg_mul]

include hp hq in
theorem norm_quot_pow (w : tube p q n) :
    ‖w.1.base 0 / root p q (w.1.base 1) w.1.fib‖ ^ p = ‖w.1.base 1‖ ^ q := by
  rw [← norm_pow, quot_pow hp hq, norm_neg, norm_pow]

theorem dirU_pow (w : tube p q n) : (dirU hp hq w * (halfRoot p)⁻¹) ^ p = dirV hq w ^ q := by
  rw [mul_pow, inv_pow, mul_inv_eq_iff_eq_mul]
  refine Circle.ext ?_
  have h1 := congrArg (· ^ p) (circlePhase_mul_norm _ (quot_ne_zero hp hq w))
  have h2 := congrArg (· ^ q) (circlePhase_mul_norm _ (base_one_ne_zero hq w.2))
  beta_reduce at h1 h2
  rw [mul_pow, quot_pow hp hq, ← Complex.ofReal_pow, norm_quot_pow hp hq, ← h2, mul_pow,
    ← Complex.ofReal_pow, ← neg_mul] at h1
  have h3 := mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (pow_ne_zero q (norm_ne_zero_iff.2
    (base_one_ne_zero hq w.2)))) h1
  rw [Circle.coe_pow, Circle.coe_mul, Circle.coe_pow, Circle.coe_pow, halfRoot_pow hp, mul_neg_one]
  exact h3

variable {x y : ℤ} (hxy : (q : ℤ) * x + p * y = 1)

/-- The coordinates `(c, z) ∈ S¹ × {|z| < 1}` of a point of the tube. -/
def toCoord (x y : ℤ) (w : tube p q n) : Circle × ball (0 : EuclideanSpace ℂ (Fin n × Fin 2)) 1 :=
  ((dirU hp hq w * (halfRoot p)⁻¹) ^ x * dirV hq w ^ y,
    ⟨WithLp.toLp 2 fun k => ((√(‖w.1.base 1‖ ^ q) : ℝ) : ℂ)⁻¹ * w.1.fib k, by
      have h : 0 < ‖w.1.base 1‖ ^ q := pow_pos (norm_pos_iff.2 (base_one_ne_zero hq w.2)) _
      rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      have h' : ∀ k, ‖((√(‖w.1.base 1‖ ^ q) : ℝ) : ℂ)⁻¹ * w.1.fib k‖ ^ 2 =
          (‖w.1.base 1‖ ^ q)⁻¹ * ‖w.1.fib k‖ ^ 2 := fun k => by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, inv_pow, Real.sq_sqrt h.le]
      simp only [h']
      rw [← Finset.mul_sum, inv_mul_lt_one₀ h]
      exact w.2⟩)

theorem continuous_toCoord : Continuous (toCoord (n := n) hp hq x y) := by
  have h0 : ∀ i, Continuous fun w : tube p q n => w.1.base i := fun i =>
    (continuous_base i).comp continuous_subtype_val
  have h1 : ∀ k, Continuous fun w : tube p q n => w.1.fib k := fun k =>
    (continuous_fib k).comp continuous_subtype_val
  have hU : Continuous (dirU (n := n) hp hq) := continuous_circlePhase ((h0 0).div
    (continuous_root (h0 1) h1 (fun w => w.2) fun w => base_one_ne_zero hq w.2)
      fun w => root_ne_zero w.2) _
  have hV : Continuous (dirV (p := p) (n := n) hq) := continuous_circlePhase (h0 1) _
  refine (((hU.mul continuous_const).zpow x).mul (hV.zpow y)).prodMk
    (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k =>
      Continuous.mul ?_ (h1 k))).subtype_mk _)
  exact (Complex.continuous_ofReal.comp ((h0 1).norm.pow q).sqrt).inv₀ fun w =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2
      (pow_pos (norm_pos_iff.2 (base_one_ne_zero hq w.2)) _))

/-- The point of the tube with the coordinates `(c, z)`. -/
def ofCoord (t : Circle × ball (0 : EuclideanSpace ℂ (Fin n × Fin 2)) 1) : tube p q n :=
  ⟨Brieskorn.ofCone (sum_elim_pos hp hq) (rawPoint p q t.1 t.2) (rawPoint_ne_zero _ _)
    (sum_rawPoint hp _ _), by
    have hs := normTime_pos (Brieskorn.weight_ne_zero _ (sum_elim_pos (n := n) hp hq))
      (rawPoint_ne_zero (p := p) (q := q) t.1 t.2.1)
    set s := normTime (wt p q n) (rawPoint p q t.1 t.2.1)
    change ∑ k, ‖(s : ℂ) ^ wt p q n (Sum.inr k) * t.2.1 k‖ ^ 2 <
      ‖(s : ℂ) ^ wt p q n (Sum.inl 1) * ((t.1 ^ p : Circle) : ℂ)‖ ^ q
    have h : ∀ k, ‖(s : ℂ) ^ wt p q n (Sum.inr k) * t.2.1 k‖ ^ 2 =
        s ^ (q * wt p q n (Sum.inl 1)) * ‖t.2.1 k‖ ^ 2 := fun k => by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_pow, ← pow_mul,
        mul_comm _ 2, mul_wt_two]
    simp only [h]
    rw [← Finset.mul_sum, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le,
      Circle.norm_coe, mul_one, ← pow_mul, mul_comm _ q]
    exact mul_lt_of_lt_one_right (pow_pos hs _) (sum_norm_sq_lt t.2.2)⟩

theorem continuous_ofCoord : Continuous (ofCoord (n := n) hp hq) := by
  refine (Brieskorn.continuous_ofCone _ ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => ?_)) _ _).subtype_mk _
  have h1 : Continuous fun t : Circle × ball (0 : EuclideanSpace ℂ (Fin n × Fin 2)) 1 =>
      ((t.1 ^ p : Circle) : ℂ) := by fun_prop
  have h2 : ∀ k, Continuous fun t : Circle × ball (0 : EuclideanSpace ℂ (Fin n × Fin 2)) 1 =>
      t.2.1 k := fun k => (continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp
        (continuous_subtype_val.comp continuous_snd))
  rcases i with i | k
  · fin_cases i
    · refine Continuous.mul (by fun_prop) (continuous_root h1 h2 (fun t => ?_)
        fun t => Circle.coe_ne_zero _)
      rw [Circle.norm_coe, one_pow]
      exact sum_norm_sq_lt t.2.2
    · exact h1
  · exact h2 k

include hxy

theorem ofCoord_toCoord (w : tube p q n) : ofCoord hp hq (toCoord hp hq x y w) = w := by
  obtain ⟨hA, hB⟩ := zpow_mul_zpow_pow (dirU_pow hp hq w) hxy
  have hv : 0 < ‖w.1.base 1‖ := norm_pos_iff.2 (base_one_ne_zero hq w.2)
  have hW : wt p q n (Sum.inl 1) ≠ 0 := Brieskorn.weight_ne_zero _ (sum_elim_pos hp hq) _
  -- the scaling that brings `v` to norm `1`
  obtain ⟨s, hs, hs1⟩ : ∃ s : ℝ, 0 < s ∧ s ^ wt p q n (Sum.inl 1) * ‖w.1.base 1‖ = 1 :=
    ⟨‖w.1.base 1‖⁻¹ ^ ((wt p q n (Sum.inl 1) : ℝ)⁻¹), Real.rpow_pos_of_pos (inv_pos.2 hv) _, by
      rw [Real.rpow_inv_natCast_pow (inv_nonneg.2 hv.le) hW, inv_mul_cancel₀ hv.ne']⟩
  have hs2 : ∀ k, s ^ wt p q n (Sum.inr k) * √(‖w.1.base 1‖ ^ q) = 1 := fun k => by
    rw [← sqrt_scale hs.le, hs1, one_pow, Real.sqrt_one]
  have hs3 : s ^ wt p q n (Sum.inl 0) * ‖w.1.base 0 / root p q (w.1.base 1) w.1.fib‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (by positivity) hp).1 ?_
    rw [mul_pow, norm_quot_pow hp hq, ← pow_mul, mul_comm _ p, mul_wt_zero, mul_comm q, pow_mul,
      ← mul_pow, hs1, one_pow]
  have e1 : (dirV hq w : ℂ) = (s : ℂ) ^ wt p q n (Sum.inl 1) * w.1.base 1 := by
    conv_rhs => rw [← circlePhase_mul_norm _ (base_one_ne_zero hq w.2)]
    rw [mul_left_comm, ← Complex.ofReal_pow, ← Complex.ofReal_mul, hs1, Complex.ofReal_one,
      mul_one]
    rfl
  have e2 : ∀ k, ((√(‖w.1.base 1‖ ^ q) : ℝ) : ℂ)⁻¹ * w.1.fib k =
      (s : ℂ) ^ wt p q n (Sum.inr k) * w.1.fib k := fun k => by
    rw [← Complex.ofReal_inv, ← eq_inv_of_mul_eq_one_left (hs2 k), Complex.ofReal_pow]
  refine Subtype.ext (Brieskorn.ofCone_wscale (sum_elim_pos hp hq)
    (rawPoint_ne_zero _ _) (sum_rawPoint hp _ _) w.1 hs (PiLp.ext fun i => ?_))
  rcases i with i | k
  · fin_cases i
    · change (s : ℂ) ^ wt p q n (Sum.inl 0) * w.1.base 0 =
        (halfRoot p * ((dirU hp hq w * (halfRoot p)⁻¹) ^ x * dirV hq w ^ y) ^ q : Circle) *
          root p q ((((dirU hp hq w * (halfRoot p)⁻¹) ^ x * dirV hq w ^ y) ^ p : Circle) : ℂ)
            fun k => ((√(‖w.1.base 1‖ ^ q) : ℝ) : ℂ)⁻¹ * w.1.fib k
      rw [hA, hB, mul_comm (halfRoot p), inv_mul_cancel_right, e1, funext e2, root_scale hs.ne']
      have h := circlePhase_mul_norm _ (quot_ne_zero hp hq w)
      rw [eq_div_iff (root_ne_zero w.2)] at h
      have h' : (s : ℂ) ^ wt p q n (Sum.inl 0) *
          (‖w.1.base 0 / root p q (w.1.base 1) w.1.fib‖ : ℝ) = 1 := by exact_mod_cast hs3
      change _ = (circlePhase _ (quot_ne_zero hp hq w) : ℂ) * _
      linear_combination (circlePhase _ (quot_ne_zero hp hq w) : ℂ) *
        root p q (w.1.base 1) w.1.fib * h' - (s : ℂ) ^ wt p q n (Sum.inl 0) * h
    · change (s : ℂ) ^ wt p q n (Sum.inl 1) * w.1.base 1 =
        (((dirU hp hq w * (halfRoot p)⁻¹) ^ x * dirV hq w ^ y) ^ p : Circle)
      rw [hB, e1]
  · exact (e2 k).symm

theorem toCoord_ofCoord (t : Circle × ball (0 : EuclideanSpace ℂ (Fin n × Fin 2)) 1) :
    toCoord hp hq x y (ofCoord hp hq t) = t := by
  have hs := normTime_pos (Brieskorn.weight_ne_zero _ (sum_elim_pos (n := n) hp hq))
    (rawPoint_ne_zero (p := p) (q := q) t.1 t.2.1)
  set s := normTime (wt p q n) (rawPoint p q t.1 t.2.1) with hsdef
  have b0 : (ofCoord hp hq t).1.base 0 = (s : ℂ) ^ wt p q n (Sum.inl 0) *
    ((halfRoot p * t.1 ^ q : Circle) * root p q ((t.1 ^ p : Circle) : ℂ) t.2.1) := rfl
  have b1 : (ofCoord hp hq t).1.base 1 =
    (s : ℂ) ^ wt p q n (Sum.inl 1) * ((t.1 ^ p : Circle) : ℂ) := rfl
  have b2 : (ofCoord hp hq t).1.fib = fun k => (s : ℂ) ^ wt p q n (Sum.inr k) * t.2.1 k := rfl
  have hV : dirV hq (ofCoord hp hq t) = t.1 ^ p :=
    circlePhase_eq _ (pow_pos hs _) (by rw [b1, Complex.ofReal_pow])
  have hr : root p q ((t.1 ^ p : Circle) : ℂ) t.2.1 ≠ 0 := root_ne_zero (by
    rw [Circle.norm_coe, one_pow]
    exact sum_norm_sq_lt t.2.2)
  have hU : dirU hp hq (ofCoord hp hq t) = halfRoot p * t.1 ^ q :=
    circlePhase_eq _ (pow_pos hs (wt p q n (Sum.inl 0))) (by
      rw [b1, b2, root_scale hs.ne', b0, ← mul_assoc, mul_div_cancel_right₀ _ hr,
        Complex.ofReal_pow])
  refine Prod.ext ?_ (Subtype.ext (PiLp.ext fun k => ?_))
  · change (dirU hp hq _ * (halfRoot p)⁻¹) ^ x * dirV hq _ ^ y = t.1
    rw [hU, hV, mul_comm (halfRoot p), mul_inv_cancel_right, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, ← zpow_add, hxy, zpow_one]
  · change ((√(‖(ofCoord hp hq t).1.base 1‖ ^ q) : ℝ) : ℂ)⁻¹ * (ofCoord hp hq t).1.fib k = t.2.1 k
    rw [b1, b2, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le,
      Circle.norm_coe, sqrt_scale hs.le k, one_pow, Real.sqrt_one, mul_one, Complex.ofReal_pow,
      inv_mul_cancel_left₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hs.ne'))]

end Coordinates

/-- **The tube is `S¹ × ℝ⁴ⁿ`** (Bredon, *Introduction to Compact Transformation Groups*, p. 392),
for relatively prime `p`, `q`. The set `z = 0` corresponds to `S¹ × 0`. -/
theorem exists_tubeHomeomorph (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p.Coprime q) :
    ∃ e : tube p q n ≃ₜ Circle × EuclideanSpace ℝ (Fin (4 * n)),
      ∀ w, (e w).2 = 0 ↔ ∀ k, w.1.fib k = 0 := by
  have hxy : (q : ℤ) * q.gcdA p + p * q.gcdB p = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hpq.symm, Nat.cast_one]
  let L : EuclideanSpace ℂ (Fin n × Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin (4 * n)) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [Brieskorn.finrank_euclideanSpace_complex, finrank_euclideanSpace_fin]; simp; ring)
  let e₀ : tube p q n ≃ₜ Circle × ball (0 : EuclideanSpace ℂ (Fin n × Fin 2)) 1 :=
    { toFun := toCoord hp hq _ _
      invFun := ofCoord hp hq
      left_inv := ofCoord_toCoord hp hq hxy
      right_inv := toCoord_ofCoord hp hq hxy
      continuous_toFun := continuous_toCoord hp hq
      continuous_invFun := continuous_ofCoord hp hq }
  refine ⟨e₀.trans ((Homeomorph.refl _).prodCongr
    (Homeomorph.unitBall.symm.trans L.toHomeomorph)), fun w => ?_⟩
  change L (Homeomorph.unitBall.symm (e₀ w).2) = 0 ↔ _
  rw [map_eq_zero_iff L L.injective, Homeomorph.symm_apply_eq, Subtype.ext_iff,
    Homeomorph.coe_unitBall_apply_zero]
  have h : ((√(‖w.1.base 1‖ ^ q) : ℝ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2
    (Real.sqrt_ne_zero'.2 (pow_pos (norm_pos_iff.2 (base_one_ne_zero hq w.2)) _)))
  refine ⟨fun h0 k => ?_, fun h0 => PiLp.ext fun k => ?_⟩
  · exact (mul_eq_zero.1
      (congrArg (fun z : EuclideanSpace ℂ (Fin n × Fin 2) => z k) h0)).resolve_left h
  · change _ * w.1.fib k = 0
    rw [h0, mul_zero]

/-- **The fixed set `z = 0` is a circle** (Bredon, *Introduction to Compact Transformation Groups*,
p. 391). -/
theorem nonempty_fixedCircle_homeomorph (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p.Coprime q) :
    Nonempty ({w : RotVariety ![p, q] n | ∀ k, w.fib k = 0} ≃ₜ Circle) := by
  obtain ⟨e, he⟩ := exists_tubeHomeomorph (n := n) hp hq hpq
  exact ⟨{
    toFun := fun w => (e ⟨w.1, mem_tube_of_fib_eq_zero hp hq w.2⟩).1
    invFun := fun c => ⟨(e.symm (c, 0)).1, (he _).1 (by rw [e.apply_symm_apply])⟩
    left_inv := fun w => by
      have h := (he ⟨w.1, mem_tube_of_fib_eq_zero hp hq w.2⟩).2 w.2
      refine Subtype.ext ?_
      change (e.symm ((e _).1, 0)).1 = _
      rw [← h, Prod.mk.eta, e.symm_apply_apply]
    right_inv := fun c => by
      change (e (e.symm (c, 0))).1 = c
      rw [e.apply_symm_apply]
    continuous_toFun := continuous_fst.comp
      (e.continuous.comp (continuous_subtype_val.subtype_mk _))
    continuous_invFun := (continuous_subtype_val.comp (e.symm.continuous.comp
      (continuous_id.prodMk continuous_const))).subtype_mk _ }⟩

end RotVariety

end TopComb
