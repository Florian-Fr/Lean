import SphericalRips.RipsCircLawAct
import SphericalRips.RipsModelHomBundle

/-!
# The marked lift of circle laws to laws on the two-sphere

Manuscript, Section `sec:marked` (*Marked lifts*). Fix the pole `e₀ ∈ S²` (the pole of
`SphericalRips.ModelHom`, fixed by the rotations `K ≅ SO(2)`) and identify the plane `e₀^⊥`
(coordinates `1, 2`) with `ℝ²`. For a lift parameter `0 ≤ a < 1` put `s = √(1 - a²)`. The marked
lift of a labeled circle law `(x, p)` with `N` labels is the law with `N + 1` labels

* label `0`: the apex `e₀`, with weight `a / (1 + a)`;
* label `i + 1`: the ring point `-a e₀ + s x_i`, with weight `p_i / (1 + a)`.

The manuscript writes `a = a_θ = c_θ / (1 + c_θ)` with `c_θ = -cos θ`. The lifted law is balanced
(`isBal_liftW`), the apex has inner product `-a` with every ring point (`inner_apexPt_ringPt`) and
two ring points have inner product `a² + (1 - a²)⟪x_i, x_j⟫ ≥ -a` as soon as `⟪x_i, x_j⟫ ≥ -α`
with `α (1 - a) ≤ a` (`LiftParam`, `liftTup_mem_bandTup`).

* `lawKey_lift`: the key of the lift is a function of the key;
* `liftB : C(Icc a₀ a₁ × BLaw 2 N α C, BLaw 3 (N + 1) α' C')`, the marked lift on law spaces,
  jointly continuous in the parameter (the parameter homotopies of the manuscript);
* `liftB_kSmul`: it is equivariant for the rotations about the pole;
* `bunLift`: the induced map `SO(3) ×_K B_N(θ) → B_{N+1}(arccos(-a))`, `[g, μ] ↦ g L(μ)`,
  again jointly continuous in the parameter.
-/

noncomputable section

open Finset Topology Set
open scoped RealInnerProductSpace

namespace SphericalRips.MarkLift

open SphericalRips.Law SphericalRips.Attach SphericalRips.CircLaw
open SphericalRips.ModelHom (K SO3 angle rotAbout rotMat Bun)

/-! ## Points -/

/-- The apex `e₀` of the marked lift. -/
def apexPt : Eu 3 := !₂[1, 0, 0]

/-- The ring point `-a e₀ + √(1 - a²) y` over `y ∈ ℝ² = e₀^⊥`. -/
def ringPt (a : ℝ) (y : Eu 2) : Eu 3 := !₂[-a, √(1 - a ^ 2) * y 0, √(1 - a ^ 2) * y 1]

theorem inner_eu3 (u v : Eu 3) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

theorem inner_eu2 (u v : Eu 2) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
  ring

theorem norm_eu3_sq (u : Eu 3) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eu3]; ring

variable {a : ℝ}

@[simp] theorem ringPt_zero (y : Eu 2) : ringPt a y 0 = -a := rfl
@[simp] theorem ringPt_one (y : Eu 2) : ringPt a y 1 = √(1 - a ^ 2) * y 0 := rfl
@[simp] theorem ringPt_two (y : Eu 2) : ringPt a y 2 = √(1 - a ^ 2) * y 1 := rfl
@[simp] theorem apexPt_zero : apexPt 0 = 1 := rfl
@[simp] theorem apexPt_one : apexPt 1 = 0 := rfl
@[simp] theorem apexPt_two : apexPt 2 = 0 := rfl

theorem inner_apexPt_ringPt (y : Eu 2) : ⟪apexPt, ringPt a y⟫ = -a := by
  rw [inner_eu3]; simp

theorem inner_ringPt_apexPt (y : Eu 2) : ⟪ringPt a y, apexPt⟫ = -a := by
  rw [real_inner_comm, inner_apexPt_ringPt]

theorem inner_ringPt (ha : a ^ 2 ≤ 1) (y y' : Eu 2) :
    ⟪ringPt a y, ringPt a y'⟫ = a ^ 2 + (1 - a ^ 2) * ⟪y, y'⟫ := by
  rw [inner_eu3, inner_eu2]
  have hs : √(1 - a ^ 2) * √(1 - a ^ 2) = 1 - a ^ 2 := Real.mul_self_sqrt (by linarith)
  simp only [ringPt_zero, ringPt_one, ringPt_two]
  linear_combination (y 0 * y' 0 + y 1 * y' 1) * hs

theorem norm_apexPt : ‖apexPt‖ = 1 := by
  have h : ‖apexPt‖ ^ 2 = 1 := by rw [norm_eu3_sq]; simp
  have := norm_nonneg apexPt
  nlinarith

theorem norm_ringPt (ha : a ^ 2 ≤ 1) {y : Eu 2} (hy : ‖y‖ = 1) : ‖ringPt a y‖ = 1 := by
  have h : ‖ringPt a y‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_ringPt ha, real_inner_self_eq_norm_sq, hy]; ring
  have := norm_nonneg (ringPt a y)
  nlinarith

theorem ringPt_ne_apexPt (y : Eu 2) (ha : 0 ≤ a) : ringPt a y ≠ apexPt := by
  intro h
  have := congrArg (fun v : Eu 3 => v 0) h
  simp only [ringPt_zero, apexPt_zero] at this
  linarith

theorem continuous_ringPt : Continuous fun q : ℝ × Eu 2 => ringPt q.1 q.2 := by
  have hs : Continuous fun q : ℝ × Eu 2 => √(1 - q.1 ^ 2) := by fun_prop
  have h0 : Continuous fun q : ℝ × Eu 2 => q.2 0 :=
    ((PiLp.continuous_apply 2 _ 0)).comp continuous_snd
  have h1 : Continuous fun q : ℝ × Eu 2 => q.2 1 :=
    ((PiLp.continuous_apply 2 _ 1)).comp continuous_snd
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_fst.neg
  · exact hs.mul h0
  · exact hs.mul h1

theorem ringPt_injective (ha : a ^ 2 < 1) : Function.Injective (ringPt a) := by
  intro y y' h
  have hs : √(1 - a ^ 2) ≠ 0 := by rw [Real.sqrt_ne_zero']; linarith
  have h1 := congrArg (fun v : Eu 3 => v 1) h
  have h2 := congrArg (fun v : Eu 3 => v 2) h
  simp only [ringPt_one, ringPt_two] at h1 h2
  ext i
  fin_cases i
  · exact mul_left_cancel₀ hs h1
  · exact mul_left_cancel₀ hs h2

/-! ## Lifted tuples and weights -/

variable {N : ℕ} {α α' : ℝ}

/-- The lifted tuple: the apex at label `0`, the ring points at the labels `i + 1`. -/
def liftTup (a : ℝ) (x : Fin N → Eu 2) : Fin (N + 1) → Eu 3 :=
  Fin.cons apexPt fun i => ringPt a (x i)

/-- The lifted weights: `a / (1 + a)` at the apex, `p_i / (1 + a)` at the ring points. -/
def liftW (a : ℝ) (p : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  Fin.cons (a / (1 + a)) fun i => p i / (1 + a)

@[simp] theorem liftTup_zero (x : Fin N → Eu 2) : liftTup a x 0 = apexPt := rfl
@[simp] theorem liftTup_succ (x : Fin N → Eu 2) (i : Fin N) :
    liftTup a x i.succ = ringPt a (x i) := rfl
@[simp] theorem liftW_zero (p : Fin N → ℝ) : liftW a p 0 = a / (1 + a) := rfl
@[simp] theorem liftW_succ (p : Fin N → ℝ) (i : Fin N) : liftW a p i.succ = p i / (1 + a) := rfl

/-- Admissible lift parameters: a ring with pair bound `-α` lifts to pair bound `-α'`. -/
structure LiftParam (α α' a : ℝ) : Prop where
  nonneg : 0 ≤ a
  lt_one : a < 1
  ring : α * (1 - a) ≤ a
  le : a ≤ α'

theorem LiftParam.sq_le (h : LiftParam α α' a) : a ^ 2 ≤ 1 := by
  nlinarith [h.nonneg, h.lt_one]

theorem LiftParam.sq_lt (h : LiftParam α α' a) : a ^ 2 < 1 := by
  nlinarith [h.nonneg, h.lt_one]

theorem liftTup_isUnit (h : LiftParam α α' a) {x : Fin N → Eu 2} (hx : IsUnit x) :
    IsUnit (liftTup a x) := by
  intro i
  cases i using Fin.cases with
  | zero => exact norm_apexPt
  | succ i => exact norm_ringPt h.sq_le (hx i)

theorem inner_liftTup_ring (h : LiftParam α α' a) {x : Fin N → Eu 2} (hx : PairBound x α)
    {i j : Fin N} (hij : i ≠ j) : -a ≤ ⟪ringPt a (x i), ringPt a (x j)⟫ := by
  rw [inner_ringPt h.sq_le]
  have h1 := hx i j hij
  have h2 : 0 ≤ 1 - a ^ 2 := by linarith [h.sq_le]
  have h3 : (1 - a ^ 2) * (-α) ≤ (1 - a ^ 2) * ⟪x i, x j⟫ := mul_le_mul_of_nonneg_left h1 h2
  nlinarith [h.ring, h.nonneg, h.lt_one]

theorem liftTup_pairBound (h : LiftParam α α' a) {x : Fin N → Eu 2} (hx : PairBound x α) :
    PairBound (liftTup a x) α' := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact absurd rfl hij
    | succ j => simp only [liftTup_zero, liftTup_succ]; rw [inner_apexPt_ringPt]; linarith [h.le]
  | succ i =>
    cases j using Fin.cases with
    | zero => simp only [liftTup_zero, liftTup_succ]; rw [inner_ringPt_apexPt]; linarith [h.le]
    | succ j =>
      simp only [liftTup_succ]
      have := inner_liftTup_ring h hx (fun e => hij (congrArg Fin.succ e))
      linarith [h.le]

theorem liftTup_mem_bandTup (h : LiftParam α α' a) {x : Fin N → Eu 2}
    (hx : x ∈ bandTup 2 (Fin N) α) : liftTup a x ∈ bandTup 3 (Fin (N + 1)) α' :=
  ⟨liftTup_isUnit h hx.1, liftTup_pairBound h hx.2⟩

theorem isBal_liftW (h : LiftParam α α' a) {x : Fin N → Eu 2} {p : Fin N → ℝ}
    (hp : IsBal x univ p) : IsBal (liftTup a x) univ (liftW a p) := by
  obtain ⟨hnn, -, hs, hz⟩ := hp
  have h1 : (0 : ℝ) < 1 + a := by linarith [h.nonneg]
  refine ⟨fun i => ?_, fun i hi => absurd (Finset.mem_univ i) hi, ?_, ?_⟩
  · cases i using Fin.cases with
    | zero => exact div_nonneg h.nonneg h1.le
    | succ i => exact div_nonneg (hnn i) h1.le
  · rw [Fin.sum_univ_succ]
    simp only [liftW_zero, liftW_succ]
    rw [← Finset.sum_div, hs]
    field_simp
    ring
  · have hk : ∀ k : Fin 2, ∑ i, p i * x i k = 0 := fun k => by
      have := congrArg (fun v : Eu 2 => v k) hz
      simpa using this
    rw [Fin.sum_univ_succ]
    simp only [liftW_zero, liftW_succ, liftTup_zero, liftTup_succ]
    ext k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.zero_apply]
    have e : ∀ c : ℝ, ∑ i, p i / (1 + a) * c = c / (1 + a) := fun c => by
      rw [← Finset.sum_mul, ← Finset.sum_div, hs]; ring
    fin_cases k
    · simp only [Fin.zero_eta, apexPt_zero, ringPt_zero]
      rw [e]; field_simp; ring
    · simp only [Fin.mk_one, apexPt_one, ringPt_one]
      calc a / (1 + a) * 0 + ∑ i, p i / (1 + a) * (√(1 - a ^ 2) * x i 0)
          = √(1 - a ^ 2) / (1 + a) * ∑ i, p i * x i 0 := by
            rw [Finset.mul_sum]; simp only [mul_zero, zero_add]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hk 0, mul_zero]
    · simp only [Fin.reduceFinMk, apexPt_two, ringPt_two]
      calc a / (1 + a) * 0 + ∑ i, p i / (1 + a) * (√(1 - a ^ 2) * x i 1)
          = √(1 - a ^ 2) / (1 + a) * ∑ i, p i * x i 1 := by
            rw [Finset.mul_sum]; simp only [mul_zero, zero_add]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hk 1, mul_zero]

/-! ## Keys -/

/-- The key of a lifted tuple, as a function of the key of the ring. -/
def liftKey (a : ℝ) (κ : Multiset (Eu 2 × ℝ)) : Multiset (Eu 3 × ℝ) :=
  (({(apexPt, a / (1 + a))} : Multiset (Eu 3 × ℝ)).filter fun b => b.2 ≠ 0) +
    κ.map fun b => (ringPt a b.1, b.2 / (1 + a))

theorem lawKey_lift (ha : 0 ≤ a) (z : (Fin N → Eu 2) × (Fin N → ℝ)) :
    lawKey (liftTup a z.1, liftW a z.2) = liftKey a (lawKey z) := by
  have h1 : (1 : ℝ) + a ≠ 0 := by linarith
  unfold lawKey liftKey
  rw [Fin.univ_val_map, List.ofFn_succ, ← Multiset.cons_coe, Multiset.filter_cons,
    Fin.univ_val_map]
  have e : (List.ofFn fun i : Fin N => ((liftTup a z.1, liftW a z.2).1 i.succ,
      (liftTup a z.1, liftW a z.2).2 i.succ)) = (List.ofFn fun i => (z.1 i, z.2 i)).map
      fun b => (ringPt a b.1, b.2 / (1 + a)) := by
    rw [List.map_ofFn]; rfl
  rw [e, ← Multiset.map_coe, Multiset.filter_map, Multiset.filter_singleton]
  congr 2
  exact Multiset.filter_congr fun b _ => by
    simp only [Function.comp_apply, ne_eq, div_eq_zero_iff, h1, or_false]

/-! ## The lift on labeled balanced tuples and on law spaces -/

section LawLift

variable {C : Finset (Eu 2) → Prop} {C' : Finset (Eu 3) → Prop} {a₀ a₁ : ℝ}

/-- Data for lifting the laws of `B'^C_N(t)` (pair bound `-α`) to `B'^{C'}_{N+1}` (pair bound
`-α'`) with lift parameters `a ∈ [a₀, a₁]`: the parameters are admissible and the lifted point
sets satisfy `C'`. -/
structure LiftData (N : ℕ) (α α' a₀ a₁ : ℝ) (C : Finset (Eu 2) → Prop)
    (C' : Finset (Eu 3) → Prop) : Prop where
  param : ∀ a ∈ Icc a₀ a₁, LiftParam α α' a
  cond : ∀ a ∈ Icc a₀ a₁, ∀ x : Fin N → Eu 2, x ∈ bandTup 2 (Fin N) α →
    C (univ.image x) → (∃ p, IsBal x univ p) → C' (univ.image (liftTup a x))

variable (hD : LiftData N α α' a₀ a₁ C C')

include hD in
theorem liftLab_mem (a : Icc a₀ a₁) (z : BalLab 2 N α C) :
    (liftTup (a : ℝ) z.1.1, liftW (a : ℝ) z.1.2) ∈ balLab 3 (N + 1) α' C' := by
  obtain ⟨hb, hC, hp⟩ := z.2
  exact ⟨liftTup_mem_bandTup (hD.param a a.2) hb, hD.cond a a.2 _ hb hC ⟨_, hp⟩,
    isBal_liftW (hD.param a a.2) hp⟩

/-- **The marked lift of labeled balanced tuples**, with its parameter. -/
def liftLab (q : Icc a₀ a₁ × BalLab 2 N α C) : BalLab 3 (N + 1) α' C' :=
  ⟨_, liftLab_mem hD q.1 q.2⟩

@[simp] theorem liftLab_fst (q : Icc a₀ a₁ × BalLab 2 N α C) :
    (liftLab hD q).1.1 = liftTup (q.1 : ℝ) q.2.1.1 := rfl

@[simp] theorem liftLab_snd (q : Icc a₀ a₁ × BalLab 2 N α C) :
    (liftLab hD q).1.2 = liftW (q.1 : ℝ) q.2.1.2 := rfl

theorem continuous_liftLab : Continuous (liftLab hD) := by
  have ha : Continuous fun q : Icc a₀ a₁ × BalLab 2 N α C => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hz : Continuous fun q : Icc a₀ a₁ × BalLab 2 N α C =>
      (q.2 : (Fin N → Eu 2) × (Fin N → ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hpos : ∀ q : Icc a₀ a₁ × BalLab 2 N α C, (1 : ℝ) + q.1 ≠ 0 := fun q => by
    linarith [(hD.param q.1 q.1.2).nonneg]
  refine Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun i => ?_)
    (continuous_pi fun i => ?_)) _
  · cases i using Fin.cases with
    | zero => simp only [liftTup_zero]; exact continuous_const
    | succ i =>
      simp only [liftTup_succ]
      exact continuous_ringPt.comp (ha.prodMk ((continuous_apply i).comp
        (continuous_fst.comp hz)))
  · cases i using Fin.cases with
    | zero =>
      simp only [liftW_zero]
      exact ha.div (continuous_const.add ha) hpos
    | succ i =>
      simp only [liftW_succ]
      exact ((continuous_apply i).comp (continuous_snd.comp hz)).div
        (continuous_const.add ha) hpos

theorem lawKey_liftLab (a : Icc a₀ a₁) (z : BalLab 2 N α C) :
    lawKey (liftLab hD (a, z)).1 = liftKey (a : ℝ) (lawKey z.1) :=
  lawKey_lift (hD.param a a.2).nonneg z.1

/-- **The marked lift on law spaces** `L_a : B'^C_N → B'^{C'}_{N+1}`, jointly continuous in the
lift parameter `a ∈ [a₀, a₁]`. -/
def liftB : C(Icc a₀ a₁ × BLaw 2 N α C, BLaw 3 (N + 1) α' C') where
  toFun q := Quotient.lift (fun z => BLaw.mk (liftLab hD (q.1, z))) (fun z z' h => by
    apply BLaw.mk_eq_mk_iff.mpr
    rw [lawKey_liftLab, lawKey_liftLab, BLaw.mk_eq_mk_iff.mp (Quotient.sound h)]) q.2
  continuous_toFun := by
    refine BLaw.isQuotientMap_mk.continuous_lift_prod_right ?_
    exact BLaw.continuous_mk.comp (continuous_liftLab hD)

@[simp] theorem liftB_mk (a : Icc a₀ a₁) (z : BalLab 2 N α C) :
    liftB hD (a, BLaw.mk z) = BLaw.mk (liftLab hD (a, z)) := rfl

end LawLift

/-! ## Equivariance for the rotations about the pole -/

section Equivariance

/-- A rotation about the pole, as an element of `SO(3)`. -/
def kS (k : K) : SOg 3 := (k : SO3)

theorem rotAbout_angle (k : K) : rotAbout (angle k) = k :=
  congrArg Subtype.val (ModelHom.circleEquivK.apply_symm_apply k)

theorem rot_rotAbout (z : Circle) (v : Eu 3) :
    rot 3 (rotAbout z : SOg 3) v = !₂[v 0, (z : ℂ).re * v 1 - (z : ℂ).im * v 2,
      (z : ℂ).im * v 1 + (z : ℂ).re * v 2] := by
  rw [rot_apply]
  ext i
  fin_cases i
  all_goals simp [ModelHom.coe_rotAbout, rotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem rot_kS_apexPt (k : K) : rot 3 (kS k) apexPt = apexPt := by
  rw [kS, ← rotAbout_angle k, rot_rotAbout]
  ext i; fin_cases i <;> simp

theorem rot_kS_ringPt (k : K) (y : Eu 2) :
    rot 3 (kS k) (ringPt a y) = ringPt a (rot 2 (kRot k) y) := by
  rw [kS, ← rotAbout_angle k, rot_rotAbout, kRot, MonoidHom.comp_apply, rot_circRot_apply]
  ext i; fin_cases i <;> simp <;> ring

variable {C : Finset (Eu 2) → Prop} {C' : Finset (Eu 3) → Prop} {a₀ a₁ : ℝ} [RotInv 2 C]
  [RotInv 3 C'] (hD : LiftData N α α' a₀ a₁ C C')

theorem liftLab_rot (a : Icc a₀ a₁) (k : K) (z : BalLab 2 N α C) :
    liftLab hD (a, rotLabC (kRot k) z) = rotLabC (kS k) (liftLab hD (a, z)) := by
  apply Subtype.ext
  refine Prod.ext (funext fun i => ?_) rfl
  cases i using Fin.cases with
  | zero => exact (rot_kS_apexPt k).symm
  | succ i => exact (rot_kS_ringPt k _).symm

/-- **The marked lift is equivariant** for the rotations about the pole. -/
theorem liftB_kSmul (a : Icc a₀ a₁) (k : K) (q : BLaw 2 N α C) :
    liftB hD (a, k • q) = rotB (kS k) (liftB hD (a, q)) := by
  induction q using BLaw.ind with
  | h z => rw [kSmul_mk, liftB_mk, liftB_mk, liftLab_rot, rotB_mk]

end Equivariance

end SphericalRips.MarkLift
