module

public import TopComb.TransformationGroups.OrthogonalAction
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Finite groups acting on the circle: Exercise IV.3

Exercise IV.3 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 222: an action of a finite group `G` on the circle is equivalent to an orthogonal
action, and an effective one makes `G` cyclic or dihedral. Local smoothness is not needed.

The circle is `𝕋 = ℝ/ℤ` (`AddCircle 1`). Every map `f : 𝕋 → 𝕋` lifts to a map `F : ℝ → ℝ`
(`exists_addCircleLift`), and `F (x + 1) = F x + d` for an integer `d`, the degree. For an action
by homeomorphisms the degrees are `±1`, the lifts are strictly monotone, and the average
`Φ = (1/|G|) ∑_g d_g F_g` is strictly increasing with `Φ (x + 1) = Φ x + 1`, and satisfies
`Φ ∘ F_h = d_h Φ + c_h` (the lifts of `g h` and of `g ∘ h` differ by integers). So `Φ` induces a
homeomorphism `φ` of `𝕋` conjugating the action to the action by the isometries
`y ↦ d_g y + c_g` of `𝕋`.

* `TopComb.exists_circle_conj_affine`: an action of a finite group on a space homeomorphic to
  `𝕋` by homeomorphisms is conjugate to an action by the maps `y ↦ d(g) y + c(g)`, `d : G →* ℤˣ`.
* `TopComb.circleSphereHomeomorph`: `𝕋 ≅ S¹ ⊂ ℝ²`, `t ↦ (cos 2πt, sin 2πt)`.
* `TopComb.exists_orthogonal_circle`: **Exercise IV.3**, the action is equivalent to the
  restriction to `S¹` of an orthogonal action on `ℝ²`.
* `TopComb.isCyclic_or_dihedral_of_circle`: **Exercise IV.3**, an effective action makes `G`
  cyclic or dihedral.
-/

@[expose] public section

noncomputable section

open Set Function Real

namespace TopComb

/-! ### Lifts of maps of the circle -/

section Lift

/-- A continuous function `ℝ → ℝ` with integer values is constant. -/
theorem eq_of_continuous_of_forall_int {f : ℝ → ℝ} (hf : Continuous f)
    (hint : ∀ x, ∃ k : ℤ, f x = k) (x y : ℝ) : f x = f y := by
  wlog hxy : f x ≤ f y generalizing x y
  · exact (this y x (le_of_not_ge hxy)).symm
  obtain ⟨m, hm⟩ := hint x
  obtain ⟨m', hm'⟩ := hint y
  by_contra hne
  have hlt : m < m' := by
    rw [hm, hm'] at hxy hne
    exact lt_of_le_of_ne (by exact_mod_cast hxy) fun h => hne (by rw [h])
  have hmem : (m : ℝ) + 1 / 2 ∈ uIcc (f x) (f y) := by
    rw [uIcc_of_le hxy, hm, hm']
    have : (m : ℝ) + 1 ≤ m' := by exact_mod_cast hlt
    constructor <;> linarith
  obtain ⟨z, -, hz⟩ := intermediate_value_uIcc hf.continuousOn hmem
  obtain ⟨k, hk⟩ := hint z
  have h1 : (2 * k : ℝ) = 2 * m + 1 := by linarith
  have h2 : (2 * k : ℤ) = 2 * m + 1 := by exact_mod_cast h1
  omega

/-- Two reals with the same image in `ℝ/ℤ` differ by an integer. -/
theorem exists_int_eq_add_of_coe_eq {a b : ℝ} (h : (a : AddCircle (1 : ℝ)) = b) :
    ∃ k : ℤ, a = b + k := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
  refine ⟨-k, ?_⟩
  rw [zsmul_one] at hk
  push_cast
  linarith

/-- **Lifts of maps of the circle**: a map `f : ℝ/ℤ → ℝ/ℤ` lifts to a map `F : ℝ → ℝ`. -/
theorem exists_addCircleLift {f : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)} (hf : Continuous f) :
    ∃ F : ℝ → ℝ, Continuous F ∧ ∀ x : ℝ, (F x : AddCircle (1 : ℝ)) = f x := by
  obtain ⟨e₀, he₀⟩ := QuotientAddGroup.mk_surjective (f ((0 : ℝ) : AddCircle (1 : ℝ)))
  let f' : C(ℝ, AddCircle (1 : ℝ)) := ⟨fun x => f x, hf.comp continuous_quotient_mk'⟩
  obtain ⟨F, -, hF⟩ := ((AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    f' 0 e₀ he₀).exists
  exact ⟨F, F.continuous, fun x => congrFun hF x⟩

variable {f : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)} {F F' : ℝ → ℝ}

/-- **The degree of a lift**: `F (x + 1) = F x + d` for an integer `d`. -/
theorem exists_circleLift_add_one (hF : Continuous F)
    (hFf : ∀ x : ℝ, (F x : AddCircle (1 : ℝ)) = f x) : ∃ d : ℤ, ∀ x, F (x + 1) = F x + d := by
  have hint : ∀ x, ∃ k : ℤ, F (x + 1) - F x = k := fun x => by
    have h : (F (x + 1) : AddCircle (1 : ℝ)) = F x := by
      rw [hFf, hFf, AddCircle.coe_add_period]
    obtain ⟨k, hk⟩ := exists_int_eq_add_of_coe_eq h
    exact ⟨k, by linarith⟩
  obtain ⟨d, hd⟩ := hint 0
  refine ⟨d, fun x => ?_⟩
  have hc : Continuous fun x => F (x + 1) - F x := (hF.comp (continuous_add_const 1)).sub hF
  have := eq_of_continuous_of_forall_int hc hint x 0
  linarith

/-- **Lifts of the same map differ by an integer.** -/
theorem exists_circleLift_eq_add (hF : Continuous F) (hF' : Continuous F')
    (hFf : ∀ x : ℝ, (F x : AddCircle (1 : ℝ)) = f x)
    (hF'f : ∀ x : ℝ, (F' x : AddCircle (1 : ℝ)) = f x) : ∃ k : ℤ, ∀ x, F x = F' x + k := by
  have hint : ∀ x, ∃ k : ℤ, F x - F' x = k := fun x => by
    obtain ⟨k, hk⟩ := exists_int_eq_add_of_coe_eq ((hFf x).trans (hF'f x).symm)
    exact ⟨k, by linarith⟩
  obtain ⟨k, hk⟩ := hint 0
  refine ⟨k, fun x => ?_⟩
  have := eq_of_continuous_of_forall_int (hF.sub hF') hint x 0
  simp only [Pi.sub_apply] at this
  linarith

/-- `F (x + m) = F x + m d` for integers `m`. -/
theorem circleLift_add_int {d : ℤ} (hd : ∀ x, F (x + 1) = F x + d) (x : ℝ) (m : ℤ) :
    F (x + m) = F x + m * d := by
  induction m using Int.induction_on generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, hd, ih]
    ring
  | pred m ih =>
    have h := hd (x + ((-(m : ℤ) - 1 : ℤ) : ℝ))
    have h2 := ih x
    push_cast at h h2 ⊢
    rw [add_assoc, sub_add_cancel] at h
    linarith

end Lift

/-! ### Lifts of a group action on the circle -/

section Action

variable {G : Type*} [Group G] {f : G → AddCircle (1 : ℝ) → AddCircle (1 : ℝ)}
  {F : G → ℝ → ℝ} {d : G → ℤ}

/-- The lifts of `g ∘ h` and of `g h` differ by an integer. -/
theorem exists_circleLift_comp (hmul : ∀ g h y, f (g * h) y = f g (f h y))
    (hFc : ∀ g, Continuous (F g)) (hF : ∀ g x, (F g x : AddCircle (1 : ℝ)) = f g x) (g h : G) :
    ∃ k : ℤ, ∀ x, F g (F h x) = F (g * h) x + k :=
  exists_circleLift_eq_add ((hFc g).comp (hFc h)) (hFc (g * h))
    (fun x => by rw [hF g, hF h, hmul]) (hF (g * h))

variable (hmul : ∀ g h y, f (g * h) y = f g (f h y)) (hone : ∀ y, f 1 y = y)
  (hFc : ∀ g, Continuous (F g)) (hF : ∀ g x, (F g x : AddCircle (1 : ℝ)) = f g x)
  (hd : ∀ g x, F g (x + 1) = F g x + d g)
include hmul hFc hF hd

/-- The degree is multiplicative. -/
theorem circleLift_deg_mul (g h : G) : d (g * h) = d g * d h := by
  obtain ⟨k, hk⟩ := exists_circleLift_comp hmul hFc hF g h
  have h1 := hk (0 + 1)
  rw [hd h, circleLift_add_int (hd g), hk, hd (g * h)] at h1
  have h2 : ((d (g * h) : ℤ) : ℝ) = (d h * d g : ℤ) := by push_cast; linarith
  rw [mul_comm]
  exact_mod_cast h2

omit hmul in
include hone in
/-- The lift of the identity has degree one. -/
theorem circleLift_deg_one : d 1 = 1 := by
  obtain ⟨k, hk⟩ := exists_circleLift_eq_add (hFc 1) continuous_id (hF 1) fun x => (hone _).symm
  have h1 := hd 1 0
  rw [hk, hk] at h1
  have : ((d 1 : ℤ) : ℝ) = (1 : ℤ) := by push_cast; simp only [id] at h1; linarith
  exact_mod_cast this

include hone in
/-- The degrees are `±1`. -/
theorem circleLift_deg_mul_self (g : G) : d g * d g = 1 := by
  have h1 : d g * d g⁻¹ = 1 := by
    rw [← circleLift_deg_mul hmul hFc hF hd, mul_inv_cancel, circleLift_deg_one hone hFc hF hd]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h <;> rw [h] <;> rfl

omit hd in
include hone in
/-- The lifts are injective. -/
theorem circleLift_injective (g : G) : Injective (F g) := by
  obtain ⟨k, hk⟩ := exists_circleLift_comp hmul hFc hF g⁻¹ g
  obtain ⟨k', hk'⟩ := exists_circleLift_eq_add (hFc 1) continuous_id (hF 1)
    fun x => (hone _).symm
  intro x y hxy
  have h := congrArg (F g⁻¹) hxy
  rw [hk, hk, inv_mul_cancel, hk', hk'] at h
  simpa using h

include hone in
/-- `x ↦ d_g F_g x` is strictly increasing. -/
theorem strictMono_deg_mul_circleLift (g : G) : StrictMono fun x => (d g : ℝ) * F g x := by
  have hsq := circleLift_deg_mul_self hmul hone hFc hF hd g
  have h01 := hd g 0
  rw [zero_add] at h01
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hsq with h | h <;> rw [h] at h01 ⊢ <;>
    rcases (hFc g).strictMono_of_inj (circleLift_injective hmul hone hFc hF g) with hm | hm
  · simpa using hm
  · have := hm zero_lt_one
    push_cast at h01
    linarith
  · have := hm zero_lt_one
    push_cast at h01
    linarith
  · intro a b hab
    have := hm hab
    push_cast
    linarith

end Action

/-! ### The average of the lifts -/

section Average

variable {G : Type*} [Group G] [Fintype G] {f : G → AddCircle (1 : ℝ) → AddCircle (1 : ℝ)}
  {F : G → ℝ → ℝ} {d : G → ℤ}

/-- **The average of the lifts** `Φ = (1/|G|) ∑_g d_g F_g`. -/
def circleAverage (F : G → ℝ → ℝ) (d : G → ℤ) (x : ℝ) : ℝ :=
  (∑ g, (d g : ℝ) * F g x) / Fintype.card G

variable (hmul : ∀ g h y, f (g * h) y = f g (f h y)) (hone : ∀ y, f 1 y = y)
  (hFc : ∀ g, Continuous (F g)) (hF : ∀ g x, (F g x : AddCircle (1 : ℝ)) = f g x)
  (hd : ∀ g x, F g (x + 1) = F g x + d g)

omit [Group G] in
include hFc in
theorem continuous_circleAverage : Continuous (circleAverage F d) :=
  (continuous_finsetSum _ fun g _ => continuous_const.mul (hFc g)).div_const _

include hmul hone hFc hF hd in
theorem strictMono_circleAverage : StrictMono (circleAverage F d) := by
  intro x y hxy
  have hc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  refine div_lt_div_of_pos_right ?_ hc
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun g _ =>
    strictMono_deg_mul_circleLift hmul hone hFc hF hd g hxy

include hmul hone hFc hF hd in
theorem circleAverage_add_int (x : ℝ) (m : ℤ) :
    circleAverage F d (x + m) = circleAverage F d x + m := by
  have hc : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsq : ∀ g, (d g : ℝ) * d g = 1 := fun g => by
    exact_mod_cast circleLift_deg_mul_self hmul hone hFc hF hd g
  simp only [circleAverage]
  rw [div_add' _ _ _ hc, Finset.sum_congr rfl fun g _ => by
    rw [circleLift_add_int (hd g), mul_add, mul_left_comm, hsq, mul_one],
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

include hmul hone hFc hF hd in
/-- `Φ ∘ F_h = d_h Φ + c_h`. -/
theorem exists_circleAverage_comp (h : G) :
    ∃ c : ℝ, ∀ x, circleAverage F d (F h x) = d h * circleAverage F d x + c := by
  choose k hk using exists_circleLift_comp hmul hFc hF
  have hdg : ∀ g, (d g : ℝ) = d h * d (g * h) := fun g => by
    rw [circleLift_deg_mul hmul hFc hF hd]
    push_cast
    rw [mul_left_comm, ← mul_assoc, mul_assoc]
    have := circleLift_deg_mul_self hmul hone hFc hF hd h
    rw [show (d h : ℝ) * d h = 1 by exact_mod_cast this, mul_one]
  refine ⟨(∑ g, (d g : ℝ) * k g h) / Fintype.card G, fun x => ?_⟩
  simp only [circleAverage]
  rw [Finset.sum_congr rfl fun g _ => by rw [hk, mul_add], Finset.sum_add_distrib, add_div,
    mul_div_assoc']
  congr 2
  calc ∑ g, (d g : ℝ) * F (g * h) x = ∑ g, (d h : ℝ) * ((d (g * h) : ℝ) * F (g * h) x) :=
        Finset.sum_congr rfl fun g _ => by rw [hdg g, mul_assoc]
    _ = (d h : ℝ) * ∑ g, (d g : ℝ) * F g x := by
        rw [← Finset.mul_sum]
        congr 1
        exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => rfl

end Average

/-! ### The conjugating homeomorphism -/

/-- Adding an integer does not change the image in `ℝ/ℤ`. -/
theorem coe_add_int_eq (y : ℝ) (k : ℤ) : ((y + k : ℝ) : AddCircle (1 : ℝ)) = y := by
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-k, ?_⟩)
  rw [zsmul_one]
  push_cast
  ring

/-- **Finite groups acting on the circle are conjugate to groups of isometries.** Let a finite
group act on `ℝ/ℤ` by maps `f g`. Then a homeomorphism `φ` of `ℝ/ℤ` conjugates the action to the
action by the maps `y ↦ d(g) y + c(g)`, for a homomorphism `d : G → ℤˣ`. -/
theorem exists_homeomorph_circle_conj_affine {G : Type*} [Group G] [Finite G]
    {f : G → AddCircle (1 : ℝ) → AddCircle (1 : ℝ)} (hfc : ∀ g, Continuous (f g))
    (hmul : ∀ g h y, f (g * h) y = f g (f h y)) (hone : ∀ y, f 1 y = y) :
    ∃ (φ : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) (d : G →* ℤˣ) (c : G → ℝ),
      ∀ g y, φ (f g y) = ((d g : ℤ) • φ y) + (c g : AddCircle (1 : ℝ)) := by
  have := Fintype.ofFinite G
  choose F hFc hF using fun g => exists_addCircleLift (hfc g)
  choose d hd using fun g => exists_circleLift_add_one (hFc g) (hF g)
  set Φ := circleAverage F d with hΦdef
  have hΦi : ∀ x (m : ℤ), Φ (x + m) = Φ x + m := circleAverage_add_int hmul hone hFc hF hd
  have hΦm : StrictMono Φ := strictMono_circleAverage hmul hone hFc hF hd
  have hΦc : Continuous Φ := continuous_circleAverage hFc
  have hper : Periodic (fun x => (Φ x : AddCircle (1 : ℝ))) 1 := fun x => by
    have := hΦi x 1
    rw [Int.cast_one] at this
    simp only [this, AddCircle.coe_add_period]
  let φ₀ : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) := hper.lift
  have hφ₀ : ∀ x : ℝ, φ₀ x = Φ x := fun x => rfl
  have hcont : Continuous φ₀ :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 (continuous_quotient_mk'.comp hΦc)
  have hinj : Injective φ₀ := by
    intro y y' hyy'
    induction y using QuotientAddGroup.induction_on with | H x => ?_
    induction y' using QuotientAddGroup.induction_on with | H x' => ?_
    rw [hφ₀, hφ₀] at hyy'
    obtain ⟨k, hk⟩ := exists_int_eq_add_of_coe_eq hyy'
    rw [← hΦi] at hk
    rw [hΦm.injective hk]
    exact coe_add_int_eq x' k
  have hsurj : Surjective φ₀ := by
    intro y
    induction y using QuotientAddGroup.induction_on with | H t => ?_
    have h1 : Φ 1 = Φ 0 + 1 := by simpa using hΦi 0 1
    have hmem : Φ 0 + Int.fract (t - Φ 0) ∈ Icc (Φ 0) (Φ 1) := by
      rw [h1]
      exact ⟨by linarith [Int.fract_nonneg (t - Φ 0)], by linarith [Int.fract_lt_one (t - Φ 0)]⟩
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc zero_le_one hΦc.continuousOn hmem
    refine ⟨x, ?_⟩
    rw [hφ₀, hx, Int.fract, show Φ 0 + (t - Φ 0 - ⌊t - Φ 0⌋) = t + ((-⌊t - Φ 0⌋ : ℤ) : ℝ) by
      push_cast; ring]
    exact coe_add_int_eq t _
  let φ := hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ₀ ⟨hinj, hsurj⟩)
  have hsq : ∀ g, d g * d g = 1 := circleLift_deg_mul_self hmul hone hFc hF hd
  let dU : G →* ℤˣ :=
    { toFun := fun g => ⟨d g, d g, hsq g, hsq g⟩
      map_one' := Units.ext (circleLift_deg_one hone hFc hF hd)
      map_mul' := fun g h => Units.ext (circleLift_deg_mul hmul hFc hF hd g h) }
  choose c hc using exists_circleAverage_comp hmul hone hFc hF hd
  have hc' : ∀ h x, Φ (F h x) = d h * Φ x + c h := hc
  refine ⟨φ, dU, c, fun g y => ?_⟩
  induction y using QuotientAddGroup.induction_on with | H x => ?_
  change φ₀ (f g x) = (d g) • φ₀ x + (c g : AddCircle (1 : ℝ))
  rw [← hF g x, hφ₀, hφ₀, hc', ← zsmul_eq_mul]
  rfl

/-! ### The unit circle in the plane -/

/-- The point `(cos 2πt, sin 2πt)` of the unit circle `S¹ ⊂ ℝ²` for `t ∈ ℝ/ℤ`. -/
def circleSphereMap (y : AddCircle (1 : ℝ)) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨Complex.orthonormalBasisOneI.repr (AddCircle.toCircle y : ℂ), by simp⟩

theorem toCircle_coe_re (t : ℝ) :
    (AddCircle.toCircle (t : AddCircle (1 : ℝ)) : ℂ).re = cos (2 * π * t) := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one,
    show ((2 * π * t : ℝ) : ℂ) * Complex.I = ((2 * π * t : ℝ) : ℂ) * Complex.I from rfl,
    Complex.exp_ofReal_mul_I_re]

theorem toCircle_coe_im (t : ℝ) :
    (AddCircle.toCircle (t : AddCircle (1 : ℝ)) : ℂ).im = sin (2 * π * t) := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one, Complex.exp_ofReal_mul_I_im]

/-- `circleSphereMap t = (cos 2πt, sin 2πt)`. -/
theorem ofLp_circleSphereMap (t : ℝ) :
    WithLp.ofLp (circleSphereMap t : EuclideanSpace ℝ (Fin 2)) =
      ![cos (2 * π * t), sin (2 * π * t)] := by
  simp only [circleSphereMap, Complex.orthonormalBasisOneI_repr_apply, toCircle_coe_re,
    toCircle_coe_im]

theorem continuous_circleSphereMap : Continuous circleSphereMap :=
  (Complex.orthonormalBasisOneI.repr.continuous.comp
    (continuous_subtype_val.comp AddCircle.continuous_toCircle)).subtype_mk _

theorem bijective_circleSphereMap : Bijective circleSphereMap := by
  refine ⟨fun y y' h => AddCircle.injective_toCircle one_ne_zero (Subtype.ext ?_), fun v => ?_⟩
  · exact Complex.orthonormalBasisOneI.repr.injective (congrArg Subtype.val h)
  · have hv : Complex.orthonormalBasisOneI.repr.symm (v : EuclideanSpace ℝ (Fin 2)) ∈
        Submonoid.unitSphere ℂ := by
      change _ ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.1 v.2
    obtain ⟨y, hy⟩ := (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).surjective ⟨_, hv⟩
    refine ⟨y, Subtype.ext ?_⟩
    rw [AddCircle.homeomorphCircle_apply] at hy
    simp only [circleSphereMap, hy, LinearIsometryEquiv.apply_symm_apply]

/-- **The unit circle `S¹ ⊂ ℝ²` is `ℝ/ℤ`**, through `t ↦ (cos 2πt, sin 2πt)`. -/
def circleSphereHomeomorph :
    AddCircle (1 : ℝ) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  continuous_circleSphereMap.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _
    bijective_circleSphereMap)

theorem circleSphereHomeomorph_apply (y : AddCircle (1 : ℝ)) :
    circleSphereHomeomorph y = circleSphereMap y := rfl

/-! ### Rotations and reflections -/

/-- The matrix of the rotation by `θ` for `ε = 1`, and of the reflection
`(x, y) ↦ (x cos θ + y sin θ, x sin θ − y cos θ)` for `ε = -1`. -/
def rotRefl (ε : ℤ) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cos θ, -ε * sin θ; sin θ, ε * cos θ]

theorem rotRefl_mem_orthogonalGroup {ε : ℤ} (hε : ε * ε = 1) (θ : ℝ) :
    rotRefl ε θ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hε with h | h <;> subst h <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotRefl, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [sin_sq_add_cos_sq θ]

/-- `rotRefl ε (2π c)` maps `(cos 2πt, sin 2πt)` to `(cos 2π(εt + c), sin 2π(εt + c))`. -/
theorem rotRefl_mulVec_circle {ε : ℤ} (hε : ε * ε = 1) (c t : ℝ) :
    Matrix.mulVec (rotRefl ε (2 * π * c)) ![cos (2 * π * t), sin (2 * π * t)] =
      ![cos (2 * π * (ε * t + c)), sin (2 * π * (ε * t + c))] := by
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hε with h | h <;> subst h <;>
  · ext i
    fin_cases i <;>
      simp [rotRefl, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_add, cos_add, sin_add,
        mul_neg, cos_neg, sin_neg] <;> ring

/-- Two `2 × 2` matrices agreeing on the unit circle are equal. -/
theorem matrix_eq_of_mulVec_circle {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ t : ℝ, Matrix.mulVec A ![cos (2 * π * t), sin (2 * π * t)] =
      Matrix.mulVec B ![cos (2 * π * t), sin (2 * π * t)]) : A = B := by
  have h0 := h 0
  have h1 := h (1 / 4)
  rw [show 2 * π * (1 / 4) = π / 2 by ring] at h1
  simp only [mul_zero, cos_zero, sin_zero, cos_pi_div_two, sin_pi_div_two] at h0 h1
  ext i j
  fin_cases j
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h0 i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 i

/-! ### Exercise IV.3 -/

section Exercise

variable {G : Type*} [Group G] [Finite G] {X : Type*} [TopologicalSpace X] [MulAction G X]

/-- **Finite groups acting on a circle act through isometries of `ℝ/ℤ`.** For an action of a
finite group by homeomorphisms on a space `X ≅ ℝ/ℤ`, there is a homeomorphism `φ : X ≅ ℝ/ℤ`
with `φ (g x) = d(g) φ(x) + c(g)`, for a homomorphism `d : G → ℤˣ`. -/
theorem exists_circle_conj_affine (hc : ∀ g : G, Continuous fun x : X => g • x)
    (χ : X ≃ₜ AddCircle (1 : ℝ)) :
    ∃ (φ : X ≃ₜ AddCircle (1 : ℝ)) (d : G →* ℤˣ) (c : G → ℝ),
      ∀ (g : G) (x : X), φ (g • x) = ((d g : ℤ) • φ x) + (c g : AddCircle (1 : ℝ)) := by
  obtain ⟨φ, d, c, h⟩ := exists_homeomorph_circle_conj_affine
    (f := fun g y => χ (g • χ.symm y))
    (fun g => χ.continuous.comp ((hc g).comp χ.symm.continuous))
    (fun g h y => by simp [mul_smul]) (fun y => by simp)
  refine ⟨χ.trans φ, d, c, fun g x => ?_⟩
  simpa using h g (χ x)

omit [Finite G] in
/-- The translation parts satisfy `c(g h) = d(g) c(h) + c(g)` in `ℝ/ℤ`. -/
theorem circle_affine_mul {φ : X ≃ₜ AddCircle (1 : ℝ)} {d : G →* ℤˣ} {c : G → ℝ}
    (hφ : ∀ (g : G) (x : X), φ (g • x) = ((d g : ℤ) • φ x) + (c g : AddCircle (1 : ℝ)))
    (g h : G) (y : AddCircle (1 : ℝ)) :
    (d (g * h) : ℤ) • y + (c (g * h) : AddCircle (1 : ℝ)) =
      (d g : ℤ) • ((d h : ℤ) • y + (c h : AddCircle (1 : ℝ))) + (c g : AddCircle (1 : ℝ)) := by
  obtain ⟨x, rfl⟩ := φ.surjective y
  rw [← hφ, ← hφ, ← hφ, mul_smul]

theorem ofLp_circleSphereMap_affine {ε : ℤ} (hε : ε * ε = 1) (c : ℝ)
    (y : AddCircle (1 : ℝ)) :
    Matrix.mulVec (rotRefl ε (2 * π * c))
      (WithLp.ofLp (circleSphereMap y : EuclideanSpace ℝ (Fin 2))) =
      WithLp.ofLp (circleSphereMap (ε • y + (c : AddCircle (1 : ℝ))) :
        EuclideanSpace ℝ (Fin 2)) := by
  induction y using QuotientAddGroup.induction_on with | H t => ?_
  have : ε • (t : AddCircle (1 : ℝ)) + (c : AddCircle (1 : ℝ)) = ((ε * t + c : ℝ) :
      AddCircle (1 : ℝ)) := by
    rw [QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
  rw [this, ofLp_circleSphereMap, ofLp_circleSphereMap, rotRefl_mulVec_circle hε]

/-- **Exercise IV.3** (Bredon, *Introduction to Compact Transformation Groups*, Exercise IV.3,
p. 222): an action of a finite group `G` on a space `X` homeomorphic to the circle
`S¹ ⊂ ℝ²` is equivalent to the restriction to `S¹` of an orthogonal action of `G` on `ℝ²`. -/
theorem exists_orthogonal_circle [TopologicalSpace G] [ContinuousSMul G X]
    (e₀ : X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ ρ : G →* Matrix.orthogonalGroup (Fin 2) ℝ, Continuous ρ ∧
      ∃ e : X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∀ (g : G) (x : X), (e (g • x) : EuclideanSpace ℝ (Fin 2)) = orthogonalOp ρ g (e x) := by
  have : Nonempty X := ⟨e₀.symm ⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨φ, d, c, hφ⟩ := exists_circle_conj_affine (G := G) (fun g => continuous_const_smul g)
    (e₀.trans circleSphereHomeomorph.symm)
  have hsq : ∀ g, (d g : ℤ) * d g = 1 := fun g => Int.isUnit_mul_self (d g).isUnit
  set R : G → Matrix (Fin 2) (Fin 2) ℝ := fun g => rotRefl (d g) (2 * π * c g) with hR
  have hkey : ∀ g (y : AddCircle (1 : ℝ)), Matrix.mulVec (R g)
      (WithLp.ofLp (circleSphereMap y : EuclideanSpace ℝ (Fin 2))) =
      WithLp.ofLp (circleSphereMap ((d g : ℤ) • y + (c g : AddCircle (1 : ℝ))) :
        EuclideanSpace ℝ (Fin 2)) := fun g y => ofLp_circleSphereMap_affine (hsq g) (c g) y
  have hRmul : ∀ g h, R (g * h) = R g * R h := fun g h => by
    refine matrix_eq_of_mulVec_circle fun t => ?_
    rw [← Matrix.mulVec_mulVec, ← ofLp_circleSphereMap, hkey, hkey, hkey,
      circle_affine_mul hφ]
  have hR1 : R 1 = 1 := by
    refine matrix_eq_of_mulVec_circle fun t => ?_
    rw [Matrix.one_mulVec, ← ofLp_circleSphereMap, hkey]
    congr 3
    have := circle_affine_mul hφ 1 1 (t : AddCircle (1 : ℝ))
    simp only [mul_one, map_one, Units.val_one, one_smul] at this
    simpa using this
  let ρ : G →* Matrix.orthogonalGroup (Fin 2) ℝ :=
    { toFun := fun g => ⟨R g, rotRefl_mem_orthogonalGroup (hsq g) _⟩
      map_one' := Subtype.ext hR1
      map_mul' := fun g h => Subtype.ext (hRmul g h) }
  let e := φ.trans circleSphereHomeomorph
  have he : ∀ (g : G) (x : X), (e (g • x) : EuclideanSpace ℝ (Fin 2)) =
      orthogonalOp ρ g (e x) := fun g x => by
    refine WithLp.ofLp_injective 2 ?_
    simp only [e, orthogonalOp, Homeomorph.trans_apply, circleSphereHomeomorph_apply,
      Matrix.ofLp_toEuclideanCLM]
    change _ = Matrix.mulVec (R g) _
    rw [hkey, hφ]
  refine ⟨ρ, ?_, e, he⟩
  -- the columns of `ρ(g)` are `e (g • xⱼ)`
  have hcol : ∀ (j : Fin 2) (g : G), (fun i => R g i j) = WithLp.ofLp
      (e (g • φ.symm (((j : ℝ) / 4 : ℝ) : AddCircle (1 : ℝ))) : EuclideanSpace ℝ (Fin 2)) := by
    intro j g
    rw [he]
    change _ = Matrix.mulVec (R g) (WithLp.ofLp (circleSphereMap (φ (φ.symm _)) :
      EuclideanSpace ℝ (Fin 2)))
    rw [Homeomorph.apply_symm_apply, ofLp_circleSphereMap]
    funext i
    fin_cases j
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · have : 2 * π * (4 : ℝ)⁻¹ = π / 2 := by ring
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, this]
  refine continuous_induced_rng.2 (continuous_matrix fun i j => ?_)
  have hc' : Continuous fun g : G => WithLp.ofLp
      (e (g • φ.symm (((j : ℝ) / 4 : ℝ) : AddCircle (1 : ℝ))) : EuclideanSpace ℝ (Fin 2)) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_subtype_val.comp
      (e.continuous.comp (continuous_id.smul continuous_const)))
  have := (continuous_apply i).comp hc'
  refine this.congr fun g => ?_
  exact (congrFun (hcol j g) i).symm

end Exercise

/-! ### Cyclic and dihedral groups -/

section Dihedral

/-- A finite group embedded into `ℝ/ℤ` by a map `c` with `c(g h) = c(h) + c(g)` is cyclic. -/
theorem isCyclic_of_circle_translations {H : Type*} [Group H] [Finite H]
    (c : H → AddCircle (1 : ℝ)) (hc : ∀ g h, c (g * h) = c h + c g) (hinj : Injective c) :
    IsCyclic H := by
  have hc1 : c 1 = 0 := by
    have := hc 1 1
    rw [mul_one] at this
    exact (add_eq_left.1 this.symm)
  let f : H →* ℂ :=
    { toFun := fun g => (AddCircle.toCircle (c g) : ℂ)
      map_one' := by rw [hc1, AddCircle.toCircle_zero, Circle.coe_one]
      map_mul' := fun g h => by rw [hc, AddCircle.toCircle_add, Circle.coe_mul, mul_comm] }
  refine isCyclic_of_injective_ringHom f fun g h hgh => hinj ?_
  exact AddCircle.injective_toCircle one_ne_zero (Circle.coe_injective hgh)

/-- **Finite groups of isometries of `ℝ/ℤ` are cyclic or dihedral.** Let `d : G →* ℤˣ` and
`c : G → ℝ/ℤ` satisfy `c(g h) = d(g) c(h) + c(g)`, with `g ↦ (d(g), c(g))` injective (the
maps `y ↦ d(g) y + c(g)` of an effective action). Then `G` is cyclic or dihedral. -/
theorem isCyclic_or_dihedral_of_affine {G : Type*} [Group G] [Finite G] (d : G →* ℤˣ)
    (c : G → AddCircle (1 : ℝ)) (hc : ∀ g h, c (g * h) = (d g : ℤ) • c h + c g)
    (hinj : ∀ g h, d g = d h → c g = c h → g = h) :
    IsCyclic G ∨ ∃ k : ℕ, Nonempty (G ≃* DihedralGroup k) := by
  have hc1 : c 1 = 0 := by
    have := hc 1 1
    rw [mul_one, map_one, Units.val_one, one_smul] at this
    exact add_eq_left.1 this.symm
  by_cases hd : ∀ g, d g = 1
  · left
    exact isCyclic_of_circle_translations c (fun g h => by rw [hc, hd, Units.val_one, one_smul])
      fun g h hgh => hinj g h ((hd g).trans (hd h).symm) hgh
  right
  push Not at hd
  obtain ⟨r, hr⟩ := hd
  have hr' : d r = -1 := (Int.units_eq_one_or (d r)).resolve_left hr
  have hneg : ∀ y : AddCircle (1 : ℝ), ((d r : ℤ)) • y = -y := fun y => by
    rw [hr', Units.val_neg, Units.val_one, neg_one_zsmul]
  set K := d.ker
  have hK : IsCyclic K := isCyclic_of_circle_translations (fun g : K => c g)
    (fun g h => by rw [Subgroup.coe_mul, hc, (MonoidHom.mem_ker.1 g.2), Units.val_one, one_smul])
    fun g h hgh => Subtype.ext (hinj g h ((MonoidHom.mem_ker.1 g.2).trans
      (MonoidHom.mem_ker.1 h.2).symm) hgh)
  set k := Nat.card K
  let E := zmodCyclicMulEquiv hK
  set e : ZMod k → G := fun i => (E (Multiplicative.ofAdd i) : G) with he
  have he_add : ∀ i j, e (i + j) = e i * e j := fun i j => by
    simp only [he, ofAdd_add, map_mul, Subgroup.coe_mul]
  have he_neg : ∀ i, e (-i) = (e i)⁻¹ := fun i => by
    simp only [he, ofAdd_neg, map_inv, Subgroup.coe_inv]
  have he_zero : e 0 = 1 := by simp only [he, ofAdd_zero, map_one, Subgroup.coe_one]
  have heK : ∀ i, d (e i) = 1 := fun i => MonoidHom.mem_ker.1 (E _).2
  have hrr : r * r = 1 := hinj _ _ (by rw [map_mul, hr', map_one]; rfl)
    (by rw [hc, hneg, hc1, neg_add_cancel])
  have hconj : ∀ x, d x = 1 → x * r = r * x⁻¹ := fun x hx => by
    have hxi : c x⁻¹ = -c x := by
      have := hc x x⁻¹
      rw [mul_inv_cancel, hc1, hx, Units.val_one, one_smul] at this
      exact (neg_eq_of_add_eq_zero_left this.symm).symm
    refine hinj _ _ (by rw [map_mul, map_mul, hx, map_inv, hx, inv_one, one_mul, mul_one]) ?_
    rw [hc, hc, hx, Units.val_one, one_smul, hneg, hxi, neg_neg, add_comm]
  let F : DihedralGroup k → G := fun a => match a with
    | .r i => e i
    | .sr i => r * e i
  have hF : ∀ a b, F (a * b) = F a * F b := by
    rintro (i | i) (j | j)
    · change e (i + j) = e i * e j
      exact he_add i j
    · change r * e (j - i) = e i * (r * e j)
      rw [← mul_assoc, hconj _ (heK i), mul_assoc, ← he_neg, ← he_add, neg_add_eq_sub]
    · change r * e (i + j) = r * e i * e j
      rw [he_add, mul_assoc]
    · change e (j - i) = r * e i * (r * e j)
      rw [mul_assoc, ← mul_assoc (e i), hconj _ (heK i), ← mul_assoc, ← mul_assoc, hrr,
        one_mul, ← he_neg, ← he_add, neg_add_eq_sub]
  have hFinj : Injective F := by
    have hEinj : Injective e := fun i j h =>
      Multiplicative.ofAdd.injective (E.injective (Subtype.ext h))
    have hne : ∀ i j, e i ≠ r * e j := fun i j h => by
      have := congrArg d h
      rw [heK, map_mul, heK, hr', mul_one] at this
      exact absurd this (by decide)
    rintro (i | i) (j | j) h
    · exact congrArg _ (hEinj h)
    · exact absurd h (hne i j)
    · exact absurd h.symm (hne j i)
    · exact congrArg _ (hEinj (mul_left_cancel h))
  have hcard : Nat.card G ≤ Nat.card (DihedralGroup k) := by
    have hsurj : Surjective d := fun u => by
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, map_one d⟩
      · exact ⟨r, hr'⟩
    have hidx : K.index = 2 := by
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hsurj, Subgroup.card_top,
        Nat.card_eq_fintype_card, Fintype.card_units_int]
    rw [DihedralGroup.nat_card, ← K.card_mul_index, hidx, mul_comm]
  let Φ : DihedralGroup k →* G :=
    { toFun := F
      map_one' := by rw [DihedralGroup.one_def]; exact he_zero
      map_mul' := hF }
  exact ⟨k, ⟨(MulEquiv.ofBijective Φ (hFinj.bijective_of_nat_card_le hcard)).symm⟩⟩

end Dihedral

/-- **Exercise IV.3**, second part (Bredon, *Introduction to Compact Transformation Groups*,
Exercise IV.3, p. 222): if a finite group `G` acts effectively on a space homeomorphic to the
circle, then `G` is cyclic or dihedral. -/
theorem isCyclic_or_dihedral_of_circle {G : Type*} [Group G] [Finite G] {X : Type*}
    [TopologicalSpace X] [MulAction G X] [FaithfulSMul G X]
    (hc : ∀ g : G, Continuous fun x : X => g • x)
    (e₀ : X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    IsCyclic G ∨ ∃ k : ℕ, Nonempty (G ≃* DihedralGroup k) := by
  have : Nonempty X := ⟨e₀.symm ⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨φ, d, c, hφ⟩ := exists_circle_conj_affine hc (e₀.trans circleSphereHomeomorph.symm)
  refine isCyclic_or_dihedral_of_affine d (fun g => (c g : AddCircle (1 : ℝ))) (fun g h => ?_)
    fun g h hd hcg => ?_
  · simpa using circle_affine_mul hφ g h 0
  · refine FaithfulSMul.eq_of_smul_eq_smul fun x => φ.injective ?_
    rw [hφ, hφ, hd, hcg]

end TopComb
