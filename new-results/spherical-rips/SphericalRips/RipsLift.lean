import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The one-layer spherical lift

For a configuration `x : ι → ℝᵐ` of unit vectors with minimum pair inner product `-a`
(`a > 0`), put `h = a/(1+a)` and `c = √(1-h²)`. The one-layer lift (a special case of
Lovász's layer construction, Mémoli–Wang §5.2; manuscript, Section `subsec:lifts`, the
lift `Λ`) is the configuration on `Option ι` in `ℝᵐ⁺¹`
```
  some i ↦ (c • xᵢ, h),      none ↦ (0, -1).
```
We prove that the lift preserves, with parameter `a ↦ h`:

* unit norms and injectivity (`lift_unit`, `lift_injective`),
* the pair bound and tightness (`lift_pairBound`, `lift_allTight`),
* rigidity of the compatible region (Lemma `lem:rigid`, inductive step:
  `lift_rigid`),
* the existence of an equilibrium stress positive at every site (Mémoli–Wang Prop. 5.4 /
  Cor. 5.5, `lift_posStressed`),
* the balanced-probability polytope, up to an explicit affine bijection
  (`balanced_lift_iff`).
-/

noncomputable section

open Finset
open scoped RealInnerProductSpace

namespace SphericalRips

/-- Euclidean space `ℝᵐ`. -/
abbrev Eu (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- Append a last coordinate: `ℝᵐ × ℝ → ℝᵐ⁺¹`. -/
def app {m : ℕ} (x : Eu m) (t : ℝ) : Eu (m + 1) := WithLp.toLp 2 (Fin.snoc (fun i => x i) t)

/-- The first `m` coordinates. -/
def init {m : ℕ} (y : Eu (m + 1)) : Eu m := WithLp.toLp 2 (fun i => y (Fin.castSucc i))

/-- The last coordinate. -/
def last {m : ℕ} (y : Eu (m + 1)) : ℝ := y (Fin.last m)

section App

variable {m : ℕ}

theorem inner_app (x y : Eu m) (s t : ℝ) : ⟪app x s, app y t⟫ = ⟪x, y⟫ + s * t := by
  simp [app, PiLp.inner_apply, Fin.sum_univ_castSucc]; ring

theorem app_init_last (y : Eu (m + 1)) : y = app (init y) (last y) := by
  ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [app, init, last]

theorem app_add (x y : Eu m) (s t : ℝ) : app x s + app y t = app (x + y) (s + t) := by
  ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [app]

theorem smul_app (r : ℝ) (x : Eu m) (s : ℝ) : r • app x s = app (r • x) (r * s) := by
  ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [app]

theorem app_zero : app (0 : Eu m) 0 = 0 := by
  ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [app]

theorem sum_app {ι : Type*} (s : Finset ι) (x : ι → Eu m) (t : ι → ℝ) :
    ∑ i ∈ s, app (x i) (t i) = app (∑ i ∈ s, x i) (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [app_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, sum_insert ha, ih, app_add]

theorem app_inj {x y : Eu m} {s t : ℝ} (h : app x s = app y t) : x = y ∧ s = t := by
  constructor
  · ext i
    have := congrArg (fun z : Eu (m + 1) => z (Fin.castSucc i)) h
    simpa [app] using this
  · have := congrArg (fun z : Eu (m + 1) => z (Fin.last m)) h
    simpa [app] using this

theorem norm_eq_one_of_sq {E : Type*} [NormedAddCommGroup E] (z : E) (h : ‖z‖ ^ 2 = 1) :
    ‖z‖ = 1 := by
  have := norm_nonneg z; nlinarith [sq_nonneg (‖z‖ - 1)]

theorem norm_app_sq (x : Eu m) (t : ℝ) : ‖app x t‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_app, real_inner_self_eq_norm_sq]; ring

end App

/-! ## Configuration predicates -/

section Predicates

variable {m : ℕ} {ι : Type*}

/-- All points are unit vectors. -/
def IsUnit (x : ι → Eu m) : Prop := ∀ i, ‖x i‖ = 1

/-- Pair bound: distinct labels have inner product at least `-a` (closed diameter `arccos(-a)`).
-/
def PairBound (x : ι → Eu m) (a : ℝ) : Prop := ∀ i j, i ≠ j → -a ≤ ⟪x i, x j⟫

/-- Every label has a tight partner (realizes the diameter). -/
def AllTight (x : ι → Eu m) (a : ℝ) : Prop := ∀ i, ∃ j, j ≠ i ∧ ⟪x i, x j⟫ = -a

/-- Compatible-region rigidity: the only unit vectors compatible with the whole configuration
at the closed bound `-a` are its own points. -/
def Rigid (x : ι → Eu m) (a : ℝ) : Prop :=
  ∀ y : Eu m, ‖y‖ = 1 → (∀ i, -a ≤ ⟪y, x i⟫) → ∃ i, y = x i

variable [Fintype ι]

/-- A (nonnegative, symmetric) equilibrium stress supported on distinct pairs at inner product
`-a`: `∑ⱼ wᵢⱼ xⱼ = (cos D) hᵢ xᵢ` with `cos D = -a` and `hᵢ = ∑ⱼ wᵢⱼ` (`eq:stress`;
(MW2), Mémoli–Wang Prop. 4.2). -/
def IsStress (x : ι → Eu m) (a : ℝ) (w : ι → ι → ℝ) : Prop :=
  (∀ i j, w i j = w j i) ∧ (∀ i j, 0 ≤ w i j) ∧
    (∀ i j, w i j ≠ 0 → i ≠ j ∧ ⟪x i, x j⟫ = -a) ∧
    ∀ i, ∑ j, w i j • x j = (-a * ∑ j, w i j) • x i

/-- The configuration carries an equilibrium stress with positive stressed degree at every site
(a positively stressed support). -/
def PosStressed (x : ι → Eu m) (a : ℝ) : Prop :=
  ∃ w, IsStress x a w ∧ ∀ i, 0 < ∑ j, w i j

/-- Balanced probability vectors: the balancing polytope `P(T)` of the manuscript. -/
def Balanced (x : ι → Eu m) (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∑ i, p i • x i = 0

end Predicates

/-! ## The lift -/

/-- The lifted configuration with height `h`. -/
def lift {m : ℕ} {ι : Type*} (h : ℝ) (x : ι → Eu m) : Option ι → Eu (m + 1)
  | none => app 0 (-1)
  | some i => app (√(1 - h ^ 2) • x i) h

section Lift

variable {m : ℕ} {ι : Type*} (h : ℝ) (x : ι → Eu m)

@[simp] theorem lift_none : lift h x none = app 0 (-1) := rfl
@[simp] theorem lift_some (i : ι) : lift h x (some i) = app (√(1 - h ^ 2) • x i) h := rfl

variable {h}

theorem inner_lift_some_some (hh : h ^ 2 ≤ 1) (i j : ι) :
    ⟪lift h x (some i), lift h x (some j)⟫ = (1 - h ^ 2) * ⟪x i, x j⟫ + h ^ 2 := by
  simp only [lift_some, inner_app, real_inner_smul_left, real_inner_smul_right]
  rw [← mul_assoc, Real.mul_self_sqrt (by linarith)]; ring

theorem inner_lift_some_none (i : ι) : ⟪lift h x (some i), lift h x none⟫ = -h := by
  simp [inner_app]

theorem inner_lift_none_some (i : ι) : ⟪lift h x none, lift h x (some i)⟫ = -h := by
  simp [inner_app]

theorem lift_unit (hh : h ^ 2 ≤ 1) (hx : IsUnit x) : IsUnit (lift h x) := by
  intro j
  apply norm_eq_one_of_sq
  cases j with
  | none => rw [lift_none, norm_app_sq]; simp
  | some i =>
    rw [lift_some, norm_app_sq, norm_smul, mul_pow, hx i, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by linarith)]
    ring

theorem lift_injective (hh0 : -1 < h) (hh1 : h < 1) (hx : Function.Injective x) :
    Function.Injective (lift h x) := by
  have hc : √(1 - h ^ 2) ≠ 0 := by
    rw [Real.sqrt_ne_zero']; nlinarith
  intro j k hjk
  cases j with
  | none =>
    cases k with
    | none => rfl
    | some k => exact absurd (app_inj hjk).2 (by linarith)
  | some j =>
    cases k with
    | none => exact absurd (app_inj hjk).2 (by linarith)
    | some k =>
      have := (app_inj hjk).1
      exact congrArg some (hx (smul_right_injective _ hc this))

/-- The lift parameter `h = a/(1+a)` satisfies `h(1+a) = a`; we use this normal form. -/
theorem lift_pairBound {a : ℝ} (ha : 0 ≤ a) (hrel : h * (1 + a) = a) (hx : PairBound x a) :
    PairBound (lift h x) h := by
  have hh0 : 0 ≤ h := by
    by_contra hneg; push Not at hneg; nlinarith
  have hh1 : h < 1 := by nlinarith
  intro j k hjk
  cases j with
  | none =>
    cases k with
    | none => exact absurd rfl hjk
    | some k => rw [inner_lift_none_some]
  | some j =>
    cases k with
    | none => rw [inner_lift_some_none]
    | some k =>
      rw [inner_lift_some_some x (by nlinarith)]
      have hjk' : j ≠ k := fun e => hjk (congrArg some e)
      have := hx j k hjk'
      have hpos : 0 ≤ 1 - h ^ 2 := by nlinarith
      -- `(1-h²)⟪⟫ + h² + h = (1-h²)(⟪⟫ + a)` because `h = (1-h) a`
      nlinarith [mul_nonneg hpos (by linarith : (0 : ℝ) ≤ ⟪x j, x k⟫ + a)]

/-- A tight pair of the base stays tight after the lift. -/
theorem inner_lift_tight {a : ℝ} (hrel : h * (1 + a) = a) (hh : h ^ 2 ≤ 1) {i j : ι}
    (hij : ⟪x i, x j⟫ = -a) : ⟪lift h x (some i), lift h x (some j)⟫ = -h := by
  rw [inner_lift_some_some x hh, hij]; linear_combination (1 + h) * hrel

theorem lift_allTight [Nonempty ι] : AllTight (lift h x) h := by
  intro j
  cases j with
  | none => exact ⟨some (Classical.arbitrary ι), by simp, inner_lift_none_some x _⟩
  | some i => exact ⟨none, by simp, inner_lift_some_none x i⟩

/-- The inductive step of the rigidity lemma (Lemma `lem:rigid`): if the base is
rigid and every base point has a tight partner, the lift is rigid. -/
theorem lift_rigid {a : ℝ} (ha : 0 < a) (hrel : h * (1 + a) = a)
    (hrig : Rigid x a) (htight : AllTight x a) : Rigid (lift h x) h := by
  have hh0 : 0 < h := by
    by_contra hneg; push Not at hneg; nlinarith
  have hh1 : h < 1 := by nlinarith
  have hsub : h = (1 - h) * a := by linear_combination hrel
  intro y hy hcomp
  rw [app_init_last y] at hy hcomp ⊢
  set v := init y
  set t := last y
  have hnorm : ‖v‖ ^ 2 + t ^ 2 = 1 := by rw [← norm_app_sq, hy, one_pow]
  have ht : t ≤ h := by
    have := hcomp none; rw [lift_none, inner_app] at this; simp at this; linarith
  by_cases hv : v = 0
  · refine ⟨none, ?_⟩
    rw [hv, norm_zero] at hnorm
    have : t = -1 := by nlinarith
    rw [hv, this, lift_none]
  have hs : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have ht1 : -1 < t := by nlinarith
  set s := ‖v‖
  set c := √(1 - h ^ 2)
  have hc2 : c ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (by nlinarith)
  have hc : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
  -- compatibility with the lifted points: `c ⟪v, xᵢ⟫ + t h ≥ -h`
  have hcomp' : ∀ i, -(h * (1 + t)) ≤ c * ⟪v, x i⟫ := by
    intro i
    have := hcomp (some i)
    rw [lift_some, inner_app, real_inner_smul_right] at this; linarith
  -- key estimate: `h (1+t) ≤ a c s`, with equality only at `t = h`
  have hs2 : s ^ 2 = 1 - t ^ 2 := by linarith
  have e : (a * c * s) ^ 2 - (h * (1 + t)) ^ 2 = h * (1 + t) * a * (2 * (h - t)) := by
    have e0 : (a * c * s) ^ 2 = a ^ 2 * c ^ 2 * s ^ 2 := by ring
    rw [e0, hc2, hs2]
    linear_combination (-(a * (1 + h) * (1 - t ^ 2)) - h * (1 + t) ^ 2) * hsub
  have hkey : h * (1 + t) ≤ a * c * s := by
    have hnn : 0 ≤ h * (1 + t) * a * (2 * (h - t)) := by
      apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
      all_goals nlinarith
    have h1 : 0 ≤ a * c * s := by positivity
    by_contra hcon; push Not at hcon
    nlinarith
  -- the normalized direction is compatible with the base at the bound `-a`
  set u := s⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hs.ne']
  have hucomp : ∀ i, -a ≤ ⟪u, x i⟫ := by
    intro i
    rw [real_inner_smul_left]
    have := hcomp' i
    rw [le_inv_mul_iff₀ hs]
    have : -(a * c * s) ≤ c * ⟪v, x i⟫ := by linarith
    nlinarith
  obtain ⟨k, hk⟩ := hrig u hu hucomp
  obtain ⟨j, -, hj⟩ := htight k
  -- tightness forces equality in the key estimate, hence `t = h`
  have hvj : ⟪v, x j⟫ = -a * s := by
    have : ⟪u, x j⟫ = -a := by rw [hk]; exact hj
    rw [real_inner_smul_left] at this
    field_simp at this; linarith
  have heq : h * (1 + t) = a * c * s := by
    have := hcomp' j; rw [hvj] at this; linarith
  have htt : t = h := by
    have e2 : h * (1 + t) * a * (2 * (h - t)) = 0 := by rw [← e, heq]; ring
    have hne : h * (1 + t) * a ≠ 0 := by
      apply mul_ne_zero; apply mul_ne_zero
      all_goals nlinarith
    rcases mul_eq_zero.mp e2 with h1 | h1
    · exact absurd h1 hne
    · linarith
  have hsc : s = c := by
    have h1 : s ^ 2 = c ^ 2 := by rw [hc2]; nlinarith
    exact (sq_eq_sq₀ hs.le hc.le).mp h1
  refine ⟨some k, ?_⟩
  rw [lift_some, htt, ← hk]
  congr 1
  change v = c • (s⁻¹ • v)
  rw [smul_smul, hsc, mul_inv_cancel₀ hc.ne', one_smul]

end Lift

/-! ## Stresses under the lift -/

section Stress

variable {m : ℕ} {ι : Type*} [Fintype ι] {h : ℝ} (x : ι → Eu m)

/-- For any stress, `∑ᵢ hᵢ xᵢ = 0` (sum the equilibrium equations). -/
theorem sum_degree_smul_eq_zero {a : ℝ} (ha : a ≠ -1) {w : ι → ι → ℝ} (hw : IsStress x a w) :
    ∑ i, (∑ j, w i j) • x i = 0 := by
  obtain ⟨hsym, -, -, heq⟩ := hw
  have h1 : ∑ i, ∑ j, w i j • x j = ∑ j, (∑ i, w j i) • x j := by
    rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
    rw [sum_smul]; exact sum_congr rfl fun i _ => by rw [hsym]
  have h2 : ∑ i, ∑ j, w i j • x j = (-a) • ∑ i, (∑ j, w i j) • x i := by
    rw [smul_sum]; exact sum_congr rfl fun i _ => by rw [heq i, smul_smul]
  rw [h1] at h2
  have h3 : (1 + a) • ∑ i, (∑ j, w i j) • x i = 0 := by
    rw [add_smul, one_smul]; nth_rewrite 1 [h2]; rw [neg_smul]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h3).resolve_left (by intro e; apply ha; linarith)

/-- The lifted stress: `w` on lifted pairs and `a hᵢ` on the pair `(some i, none)`. -/
def liftStress (a : ℝ) (w : ι → ι → ℝ) : Option ι → Option ι → ℝ
  | some i, some j => w i j
  | some i, none => a * ∑ j, w i j
  | none, some j => a * ∑ i, w j i
  | none, none => 0

/-- The lift of a positively stressed support is positively stressed (Mémoli–Wang Prop. 5.4,
Cor. 5.5: iterated layer lifts are critical configurations). -/
theorem lift_posStressed [Nonempty ι] {a : ℝ} (ha : 0 < a) (hrel : h * (1 + a) = a)
    (hx : PosStressed x a) : PosStressed (lift h x) h := by
  obtain ⟨w, ⟨hsym, hnn, hsupp, heq⟩, hdeg⟩ := hx
  have hh0 : 0 < h := by
    by_contra hneg; push Not at hneg; nlinarith
  have hh1 : h < 1 := by nlinarith
  set W := liftStress a w
  have hdeg_some : ∀ i, ∑ J, W (some i) J = (1 + a) * ∑ j, w i j := by
    intro i; rw [Fintype.sum_option]; simp [W, liftStress]; ring
  have hdeg_none : ∑ J, W none J = a * ∑ i, ∑ j, w i j := by
    rw [Fintype.sum_option]; simp [W, liftStress, mul_sum]
  have hsumx := sum_degree_smul_eq_zero x (by linarith) ⟨hsym, hnn, hsupp, heq⟩
  refine ⟨W, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro I J
    cases I <;> cases J <;> simp [W, liftStress, hsym]
  · intro I J
    cases I <;> cases J <;> simp only [W, liftStress, le_refl]
    · exact mul_nonneg ha.le (sum_nonneg fun i _ => hnn _ _)
    · exact mul_nonneg ha.le (sum_nonneg fun i _ => hnn _ _)
    · exact hnn _ _
  · intro I J hIJ
    cases I with
    | none =>
      cases J with
      | none => exact absurd rfl hIJ
      | some j => exact ⟨by simp, inner_lift_none_some x j⟩
    | some i =>
      cases J with
      | none => exact ⟨by simp, inner_lift_some_none x i⟩
      | some j =>
        obtain ⟨hij, ht⟩ := hsupp i j hIJ
        exact ⟨fun e => hij (Option.some_injective _ e),
          inner_lift_tight x hrel (by nlinarith) ht⟩
  · intro I
    cases I with
    | none =>
      rw [Fintype.sum_option, hdeg_none]
      simp only [W, liftStress, zero_smul, zero_add, lift_some, lift_none, smul_app, sum_app,
        smul_zero, smul_smul]
      congr 1
      · have : ∑ i, ((a * ∑ j, w i j) * √(1 - h ^ 2)) • x i
            = (a * √(1 - h ^ 2)) • ∑ i, (∑ j, w i j) • x i := by
          rw [smul_sum]; exact sum_congr rfl fun i _ => by rw [smul_smul]; congr 1; ring
        rw [this, hsumx, smul_zero]
      · rw [← sum_mul, ← mul_sum]; ring
    | some i =>
      rw [Fintype.sum_option, hdeg_some]
      simp only [W, liftStress, lift_some, lift_none, smul_app, sum_app, smul_zero,
        app_add, smul_smul]
      have e1 : ∑ j, (w i j * √(1 - h ^ 2)) • x j = √(1 - h ^ 2) • ∑ j, w i j • x j := by
        rw [smul_sum]; exact sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]
      rw [e1, heq i, smul_smul, zero_add, ← sum_mul]
      congr 2
      · linear_combination (√(1 - h ^ 2) * ∑ j, w i j) * hrel
      · linear_combination (∑ j, w i j) * (1 + h) * hrel
  · intro I
    cases I with
    | none =>
      rw [hdeg_none]
      have : 0 < ∑ i, ∑ j, w i j := by
        obtain ⟨i₀⟩ := ‹Nonempty ι›
        exact sum_pos' (fun i _ => (hdeg i).le) ⟨i₀, mem_univ _, hdeg i₀⟩
      positivity
    | some i => rw [hdeg_some]; have := hdeg i; positivity

end Stress

/-! ## The balanced polytope of the lift -/

section Balanced

variable {m : ℕ} {ι : Type*} [Fintype ι] {h : ℝ} (x : ι → Eu m)

/-- The affine map from balanced vectors of the base to balanced vectors of the lift. -/
def liftWeights (h : ℝ) (p : ι → ℝ) : Option ι → ℝ
  | none => h / (1 + h)
  | some i => p i / (1 + h)

/-- The zero slice of the lift is affinely isomorphic to that of the base (`subsec:lifts`):
`q` is balanced on the lift iff `q = liftWeights h p` for a balanced `p` on the base. -/
theorem balanced_lift_iff (hh0 : 0 < h) (hh1 : h < 1) (q : Option ι → ℝ) :
    Balanced (lift h x) q ↔ ∃ p, Balanced x p ∧ q = liftWeights h p := by
  have hc : √(1 - h ^ 2) ≠ 0 := by rw [Real.sqrt_ne_zero']; nlinarith
  have hsum_eq : ∀ q : Option ι → ℝ, ∑ J, q J • lift h x J =
      app (√(1 - h ^ 2) • ∑ i, q (some i) • x i) (h * ∑ i, q (some i) - q none) := by
    intro q
    rw [Fintype.sum_option]
    simp only [lift_none, lift_some, smul_app, sum_app, smul_zero, app_add, zero_add,
      smul_smul]
    congr 1
    · rw [smul_sum]; exact sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
    · rw [mul_sum]; simp only [mul_comm h]; ring
  constructor
  · rintro ⟨hnn, hs, hz⟩
    rw [hsum_eq, ← app_zero] at hz
    obtain ⟨hz1, hz2⟩ := app_inj hz
    have hx0 : ∑ i, q (some i) • x i = 0 := (smul_eq_zero.mp hz1).resolve_left hc
    rw [Fintype.sum_option] at hs
    set S := ∑ i, q (some i)
    have hS : S = 1 / (1 + h) := by field_simp; linarith
    refine ⟨fun i => (1 + h) * q (some i), ⟨fun i => by have := hnn (some i); positivity,
      ?_, ?_⟩, ?_⟩
    · rw [← mul_sum]; change (1 + h) * S = 1; rw [hS]; field_simp
    · simp_rw [← smul_smul]; rw [← smul_sum, hx0, smul_zero]
    · funext J
      cases J with
      | none =>
        simp only [liftWeights]
        have : q none = h * S := by linarith
        rw [this, hS]; field_simp
      | some i => simp only [liftWeights]; field_simp
  · rintro ⟨p, ⟨hnn, hs, hz⟩, rfl⟩
    refine ⟨fun J => ?_, ?_, ?_⟩
    · cases J with
      | none => simp only [liftWeights]; positivity
      | some i => simp only [liftWeights]; have := hnn i; positivity
    · rw [Fintype.sum_option]; simp only [liftWeights]
      rw [← sum_div, hs]; field_simp; ring
    · rw [hsum_eq, ← app_zero]
      simp only [liftWeights]
      congr 1
      · simp_rw [div_eq_mul_inv, mul_comm _ (1 + h)⁻¹, ← smul_smul]
        rw [← smul_sum, hz, smul_zero, smul_zero]
      · rw [← sum_div, hs]; field_simp; ring

end Balanced

end SphericalRips
