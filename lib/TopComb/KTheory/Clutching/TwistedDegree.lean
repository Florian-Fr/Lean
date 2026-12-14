module

public import TopComb.KTheory.Clutching.TwistedNu
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# Degree in the fibre coordinate

Atiyah–Bott, *On the periodicity theorem for complex vector bundles* (1964), §2; Atiyah,
*K-Theory*, §2.2. Let `V` be a line bundle over `X`. The circle acts on the sphere bundle `S(V)` by
rotating the fibres, and a function `F` on `S(V)` is *homogeneous of degree `k`* if
`F(x, c v) = c^k F(x, v)` for `|c| = 1`. Functions of degree `≤ d` are sums of homogeneous
functions of degrees `0, …, d`; for instance the polynomials of degree `≤ d` in `v` with
coefficients in `C(X)`. The average over the fibre rotations picks out the component of degree `0`,
so that a function `F` of degree `≤ d + 1` is `F = avg F + Σᵢ vᵢ v̄ᵢ (F - avg F)` with
coefficients `avg F` and `v̄ᵢ (F - avg F)` of degree `≤ d` that depend only on `F`.

* `TopComb.KTheory.Proj.homSub`, `TopComb.KTheory.Proj.hdeg`: homogeneous functions of degree `k`
  and functions of degree `≤ d`, with their products (`Proj.mul_mem_hdeg`) and pullbacks
  (`Proj.comp_mem_hdeg`);
* `TopComb.KTheory.Proj.avg`: the fibre average, with `Proj.avg_mem_homSub_zero` and
  `Proj.star_vfun_mul_sub_avg_mem`;
* `TopComb.KTheory.Proj.polyF_mem_hdeg`: polynomials of degree `≤ d` have degree `≤ d`;
* `TopComb.KTheory.Proj.HTame`: functions `F` whose products `F vᵢ₁ ⋯ vᵢₘ` have bounded degree,
  including the tame functions (`Proj.HTame.of_tame`);
* `TopComb.KTheory.SMap.isLin_iff`: a clutching function is linear in the fibre coordinate iff
  its entries have degree `≤ 1`.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix Complex
open scoped Real

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {N : ℕ}

namespace Proj

variable (P : Proj X N)

/-- Functions on the sphere bundle homogeneous of degree `k` in the fibre coordinate. -/
def homSub (k : ℕ) : Submodule ℂ C(P.sphereBundle, ℂ) where
  carrier := {F | ∀ (c : Circle) s, F (P.sphRot c s) = (c : ℂ) ^ k * F s}
  add_mem' {F G} hF hG c s := by
    simp only [Set.mem_ofPred_eq] at hF hG
    simp only [ContinuousMap.add_apply, hF c s, hG c s, mul_add]
  zero_mem' c s := by simp
  smul_mem' a F hF c s := by
    simp only [Set.mem_ofPred_eq] at hF
    simp only [ContinuousMap.smul_apply, hF c s, smul_eq_mul]
    ring

/-- Functions of degree `≤ d` in the fibre coordinate. -/
def hdeg (d : ℕ) : Submodule ℂ C(P.sphereBundle, ℂ) := ⨆ k : Fin (d + 1), P.homSub k

variable {P}

theorem mem_homSub {k : ℕ} {F : C(P.sphereBundle, ℂ)} :
    F ∈ P.homSub k ↔ ∀ (c : Circle) s, F (P.sphRot c s) = (c : ℂ) ^ k * F s := Iff.rfl

theorem homSub_le_hdeg {k d : ℕ} (h : k ≤ d) : P.homSub k ≤ P.hdeg d :=
  le_iSup_of_le (⟨k, by omega⟩ : Fin (d + 1)) le_rfl

theorem hdeg_mono {d e : ℕ} (h : d ≤ e) : P.hdeg d ≤ P.hdeg e :=
  iSup_le fun k => homSub_le_hdeg (by omega)

theorem homSub_mul_le (k l : ℕ) : P.homSub k * P.homSub l ≤ P.homSub (k + l) := by
  refine Submodule.mul_le.2 fun F hF G hG c s => ?_
  simp only [ContinuousMap.mul_apply, hF c s, hG c s, pow_add]
  ring

theorem hdeg_mul_le (d e : ℕ) : P.hdeg d * P.hdeg e ≤ P.hdeg (d + e) := by
  rw [hdeg, hdeg, Submodule.iSup_mul]
  refine iSup_le fun k => ?_
  rw [Submodule.mul_iSup]
  exact iSup_le fun l => (homSub_mul_le k l).trans (homSub_le_hdeg (by omega))

theorem mul_mem_hdeg {d e : ℕ} {F G : C(P.sphereBundle, ℂ)} (hF : F ∈ P.hdeg d)
    (hG : G ∈ P.hdeg e) : F * G ∈ P.hdeg (d + e) :=
  hdeg_mul_le d e (Submodule.mul_mem_mul hF hG)

theorem baseFun_mem_homSub (g : C(X, ℂ)) : P.baseFun g ∈ P.homSub 0 := fun c s => by
  simp only [baseFun_apply, sphRot_fst, pow_zero, one_mul]

theorem baseFun_mem_hdeg (g : C(X, ℂ)) (d : ℕ) : P.baseFun g ∈ P.hdeg d :=
  homSub_le_hdeg (Nat.zero_le d) (baseFun_mem_homSub g)

theorem vfun_mem_homSub (i : Fin N) : P.vfun i ∈ P.homSub 1 := fun c s => by
  rw [vfun_apply, vfun_apply, sphVec_sphRot, pow_one]
  rfl

theorem vhat_mem_hdeg (o : Option (Fin N)) : P.vhat o ∈ P.hdeg 1 := by
  cases o with
  | none => exact baseFun_mem_hdeg 1 1
  | some i => exact homSub_le_hdeg le_rfl (vfun_mem_homSub i)

theorem star_vfun_mul_mem {k : ℕ} {F : C(P.sphereBundle, ℂ)} (hF : F ∈ P.homSub (k + 1))
    (i : Fin N) : star (P.vfun i) * F ∈ P.homSub k := fun c s => by
  simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, vfun_apply, sphVec_sphRot,
    hF c s, Pi.smul_apply, smul_eq_mul, star_mul', pow_succ]
  have hc : star (c : ℂ) * (c : ℂ) = 1 := by
    rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]; simp
  linear_combination (star (sphVec s i) * (c : ℂ) ^ k * F s) * hc

theorem comp_mem_homSub (f : C(Y, X)) {k : ℕ} {F : C(P.sphereBundle, ℂ)}
    (hF : F ∈ P.homSub k) : F.comp (P.sphereMap f) ∈ (P.comp f).homSub k := fun c s =>
  hF c (P.sphereMap f s)

theorem comp_mem_hdeg (f : C(Y, X)) {d : ℕ} {F : C(P.sphereBundle, ℂ)} (hF : F ∈ P.hdeg d) :
    F.comp (P.sphereMap f) ∈ (P.comp f).hdeg d := by
  refine Submodule.iSup_induction _ (motive := fun F => F.comp (P.sphereMap f) ∈ _) hF
    (fun k F hF => homSub_le_hdeg (Nat.lt_succ_iff.1 k.isLt) (comp_mem_homSub f hF)) (zero_mem _)
    fun F G hF hG => ?_
  rw [ContinuousMap.add_comp]
  exact add_mem hF hG

/-! ### The fibre average -/

theorem continuous_sphRot_exp (s : P.sphereBundle) :
    Continuous fun θ : ℝ => P.sphRot (Circle.exp θ) s :=
  P.continuous_sphRot.comp (Circle.exp.continuous.prodMk continuous_const)

/-- The average `(2π)⁻¹ ∫ F(x, e^{iθ} v) dθ` over the fibre rotations. -/
def avg (P : Proj X N) (F : C(P.sphereBundle, ℂ)) : C(P.sphereBundle, ℂ) :=
  ⟨fun s => (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, F (P.sphRot (Circle.exp θ) s), by
    refine continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)
    exact F.continuous.comp (P.continuous_sphRot.comp
      ((Circle.exp.continuous.comp continuous_snd).prodMk continuous_fst))⟩

theorem avg_apply (F : C(P.sphereBundle, ℂ)) (s : P.sphereBundle) :
    P.avg F s = (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, F (P.sphRot (Circle.exp θ) s) := rfl

theorem intervalIntegrable_rot (F : C(P.sphereBundle, ℂ)) (s : P.sphereBundle) (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ => F (P.sphRot (Circle.exp θ) s)) MeasureTheory.volume a b :=
  (F.continuous.comp (continuous_sphRot_exp s)).intervalIntegrable a b

theorem avg_add (F G : C(P.sphereBundle, ℂ)) : P.avg (F + G) = P.avg F + P.avg G := by
  ext s
  simp only [avg_apply, ContinuousMap.add_apply]
  rw [intervalIntegral.integral_add (intervalIntegrable_rot F s _ _)
    (intervalIntegrable_rot G s _ _), mul_add]

theorem avg_zero : P.avg 0 = 0 := by
  ext s
  simp [avg_apply]

theorem avg_comp (f : C(Y, X)) (F : C(P.sphereBundle, ℂ)) :
    (P.comp f).avg (F.comp (P.sphereMap f)) = (P.avg F).comp (P.sphereMap f) := rfl

theorem integral_circle_exp_pow (k : ℕ) :
    ∫ θ in (0 : ℝ)..2 * π, ((Circle.exp θ : ℂ)) ^ (k + 1) = 0 := by
  have hc : ((k + 1 : ℕ) : ℂ) * I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k) I_ne_zero
  have e : ∀ θ : ℝ, ((Circle.exp θ : ℂ)) ^ (k + 1) = Complex.exp (((k + 1 : ℕ) : ℂ) * I * θ) :=
    fun θ => by
      rw [Circle.coe_exp, ← Complex.exp_nat_mul]
      ring_nf
  simp_rw [e]
  rw [integral_exp_mul_complex hc]
  have h1 : Complex.exp (((k + 1 : ℕ) : ℂ) * I * ((2 * π : ℝ) : ℂ)) = 1 := by
    rw [show ((k + 1 : ℕ) : ℂ) * I * ((2 * π : ℝ) : ℂ) = ((k + 1 : ℕ) : ℂ) * (2 * π * I) by
      push_cast; ring]
    exact Complex.exp_nat_mul_two_pi_mul_I _
  rw [h1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

theorem avg_of_mem_homSub_zero {F : C(P.sphereBundle, ℂ)} (hF : F ∈ P.homSub 0) :
    P.avg F = F := by
  ext s
  rw [avg_apply]
  simp_rw [hF _ s, pow_zero, one_mul]
  rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Real.two_pi_pos.ne'), one_mul]

theorem avg_of_mem_homSub_succ {k : ℕ} {F : C(P.sphereBundle, ℂ)}
    (hF : F ∈ P.homSub (k + 1)) : P.avg F = 0 := by
  ext s
  rw [avg_apply]
  simp_rw [hF _ s]
  rw [intervalIntegral.integral_mul_const, integral_circle_exp_pow]
  simp

/-- The fibre average of a function of finite degree is invariant under the rotations. -/
theorem avg_mem_homSub_zero {d : ℕ} {F : C(P.sphereBundle, ℂ)} (hF : F ∈ P.hdeg d) :
    P.avg F ∈ P.homSub 0 := by
  refine Submodule.iSup_induction _ (motive := fun F => P.avg F ∈ P.homSub 0) hF
    (fun k F hF => ?_) (by rw [avg_zero]; exact zero_mem _) fun F G hF hG => ?_
  · obtain ⟨k, hk⟩ := k
    cases k with
    | zero => rw [avg_of_mem_homSub_zero hF]; exact hF
    | succ k => rw [avg_of_mem_homSub_succ hF]; exact zero_mem _
  · rw [avg_add]; exact add_mem hF hG

theorem avg_mem_hdeg {d : ℕ} {F : C(P.sphereBundle, ℂ)} (hF : F ∈ P.hdeg d) (e : ℕ) :
    P.avg F ∈ P.hdeg e :=
  homSub_le_hdeg (Nat.zero_le e) (avg_mem_homSub_zero hF)

/-- `v̄ᵢ (F - avg F)` has degree one less than `F`. -/
theorem star_vfun_mul_sub_avg_mem {d : ℕ} {F : C(P.sphereBundle, ℂ)} (hF : F ∈ P.hdeg (d + 1))
    (i : Fin N) : star (P.vfun i) * (F - P.avg F) ∈ P.hdeg d := by
  refine Submodule.iSup_induction _ (motive := fun F => star (P.vfun i) * (F - P.avg F) ∈ _) hF
    (fun k F hF => ?_) (by rw [avg_zero, sub_zero, mul_zero]; exact zero_mem _)
    fun F G hF hG => ?_
  · obtain ⟨k, hk⟩ := k
    cases k with
    | zero => rw [avg_of_mem_homSub_zero hF, sub_self, mul_zero]; exact zero_mem _
    | succ k =>
      rw [avg_of_mem_homSub_succ hF, sub_zero]
      exact homSub_le_hdeg (by omega) (star_vfun_mul_mem hF i)
  · rw [avg_add, show F + G - (P.avg F + P.avg G) = (F - P.avg F) + (G - P.avg G) by abel,
      mul_add]
    exact add_mem hF hG

/-- Polynomials of degree `≤ d` have degree `≤ d`. -/
theorem polyF_mem_hdeg {d : ℕ} {F : C(P.sphereBundle, ℂ)} (h : P.PolyF d F) : F ∈ P.hdeg d := by
  induction d generalizing F with
  | zero =>
    obtain ⟨g, rfl⟩ := h
    exact baseFun_mem_hdeg g 0
  | succ d ih =>
    obtain ⟨fo, hfo, rfl⟩ := h
    refine sum_mem fun o _ => ?_
    exact hdeg_mono (add_comm 1 d).le (mul_mem_hdeg (vhat_mem_hdeg o) (ih (hfo o)))

theorem vprod_mem_hdeg {m : ℕ} (γ : Fin m → Fin N) : P.vprod γ ∈ P.hdeg m := by
  induction m with
  | zero =>
    have e : P.vprod γ = P.baseFun 1 := by simp [vprod, baseFun_one]
    rw [e]; exact baseFun_mem_hdeg 1 0
  | succ m ih =>
    have e : P.vprod γ = P.vfun (γ 0) * P.vprod (Fin.tail γ) := by
      rw [vprod, vprod, Fin.prod_univ_succ]; rfl
    rw [e]
    exact hdeg_mono (add_comm 1 m).le
      (mul_mem_hdeg (homSub_le_hdeg le_rfl (vfun_mem_homSub _)) (ih _))

/-! ### Functions of bounded degree after multiplication by `v` -/

/-- All products `F v_{γ 0} ⋯ v_{γ (m-1)}` have degree `≤ d` for a common `d`. -/
def HTame (P : Proj X N) (m : ℕ) (F : C(P.sphereBundle, ℂ)) : Prop :=
  ∃ d, ∀ γ : Fin m → Fin N, F * P.vprod γ ∈ P.hdeg d

theorem htame_of_mem_hdeg {d : ℕ} {F : C(P.sphereBundle, ℂ)} (hF : F ∈ P.hdeg d) (m : ℕ) :
    P.HTame m F :=
  ⟨d + m, fun γ => mul_mem_hdeg hF (vprod_mem_hdeg γ)⟩

theorem HTame.add {m : ℕ} {F G : C(P.sphereBundle, ℂ)} (hF : P.HTame m F) (hG : P.HTame m G) :
    P.HTame m (F + G) := by
  obtain ⟨d, hd⟩ := hF
  obtain ⟨e, he⟩ := hG
  exact ⟨d + e, fun γ => by
    rw [add_mul]
    exact add_mem (hdeg_mono (by omega) (hd γ)) (hdeg_mono (by omega) (he γ))⟩

theorem HTame.sub {m : ℕ} {F G : C(P.sphereBundle, ℂ)} (hF : P.HTame m F) (hG : P.HTame m G) :
    P.HTame m (F - G) := by
  obtain ⟨d, hd⟩ := hF
  obtain ⟨e, he⟩ := hG
  exact ⟨d + e, fun γ => by
    rw [sub_mul]
    exact sub_mem (hdeg_mono (by omega) (hd γ)) (hdeg_mono (by omega) (he γ))⟩

theorem HTame.sum {m : ℕ} {α : Type*} (t : Finset α) {F : α → C(P.sphereBundle, ℂ)}
    (h : ∀ a ∈ t, P.HTame m (F a)) : P.HTame m (∑ a ∈ t, F a) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact htame_of_mem_hdeg (zero_mem (P.hdeg 0)) m
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem HTame.mul_left {m e : ℕ} {F G : C(P.sphereBundle, ℂ)} (hF : P.HTame m F)
    (hG : G ∈ P.hdeg e) : P.HTame m (G * F) := by
  obtain ⟨d, hd⟩ := hF
  exact ⟨e + d, fun γ => by rw [mul_assoc]; exact mul_mem_hdeg hG (hd γ)⟩

theorem HTame.succ {m : ℕ} {F : C(P.sphereBundle, ℂ)} (h : P.HTame m F) : P.HTame (m + 1) F := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d + 1, fun γ => ?_⟩
  have e : F * P.vprod γ = F * P.vprod (Fin.tail γ) * P.vfun (γ 0) := by
    rw [vprod, vprod, Fin.prod_univ_succ]
    simp only [Fin.tail]
    ring
  rw [e]
  exact mul_mem_hdeg (hd _) (homSub_le_hdeg le_rfl (vfun_mem_homSub _))

theorem HTame.mono {m m' : ℕ} (hm : m ≤ m') {F : C(P.sphereBundle, ℂ)} (h : P.HTame m F) :
    P.HTame m' F := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem HTame.vfun_mul {m : ℕ} {F : C(P.sphereBundle, ℂ)} (h : P.HTame (m + 1) F) (i : Fin N) :
    P.HTame m (P.vfun i * F) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d, fun γ => ?_⟩
  have e : P.vfun i * F * P.vprod γ = F * P.vprod (Fin.cons i γ) := by
    rw [vprod, vprod, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring
  rw [e]
  exact hd _

theorem HTame.of_tame {m : ℕ} {F : C(P.sphereBundle, ℂ)} (h : P.Tame m F) : P.HTame m F := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, fun γ => polyF_mem_hdeg (hd γ)⟩

theorem HTame.comp {m : ℕ} {F : C(P.sphereBundle, ℂ)} (h : P.HTame m F) (f : C(Y, X)) :
    (P.comp f).HTame m (F.comp (P.sphereMap f)) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d, fun γ => ?_⟩
  rw [← vprod_comp_sphereMap, ← ContinuousMap.mul_comp]
  exact comp_mem_hdeg f (hd γ)

/-! ### Matrix functions -/

/-- A submodule of functions on the sphere bundle containing the functions on the base and
closed under multiplication by them. -/
structure BaseClosed (M : Submodule ℂ C(P.sphereBundle, ℂ)) : Prop where
  base_mul : ∀ (g : C(X, ℂ)) F, F ∈ M → P.baseFun g * F ∈ M
  base_mem : ∀ g : C(X, ℂ), P.baseFun g ∈ M

theorem baseClosed_hdeg (d : ℕ) : BaseClosed (P.hdeg d) :=
  ⟨fun g _ hF => hdeg_mono (by omega) (mul_mem_hdeg (baseFun_mem_hdeg g 0) hF),
    fun g => baseFun_mem_hdeg g d⟩

variable (P) in
/-- The functions satisfying `HTame m`. -/
def htame (m : ℕ) : Submodule ℂ C(P.sphereBundle, ℂ) where
  carrier := {F | P.HTame m F}
  add_mem' := HTame.add
  zero_mem' := htame_of_mem_hdeg (zero_mem (P.hdeg 0)) m
  smul_mem' c F hF := by
    obtain ⟨d, hd⟩ := hF
    exact ⟨d, fun γ => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c (hd γ)⟩

theorem baseClosed_htame (m : ℕ) : BaseClosed (P.htame m) :=
  ⟨fun g _ hF => HTame.mul_left hF (baseFun_mem_hdeg g 0),
    fun g => htame_of_mem_hdeg (baseFun_mem_hdeg g 0) m⟩

variable (P) in
/-- Matrix-valued functions all of whose entries are (the values of) functions in `M`. -/
def MatIn (M : Submodule ℂ C(P.sphereBundle, ℂ)) {m n : Type}
    (W : P.sphereBundle → Matrix m n ℂ) : Prop :=
  ∀ a b, ∃ G ∈ M, ∀ s, G s = W s a b

/-- Matrix functions all of whose entries have degree `≤ d`. -/
abbrev MatHDeg (P : Proj X N) (d : ℕ) {m n : Type} (W : P.sphereBundle → Matrix m n ℂ) :
    Prop :=
  P.MatIn (P.hdeg d) W

/-- Matrix functions all of whose entries satisfy `HTame m`. -/
abbrev MatHTame (P : Proj X N) (m : ℕ) {k n : Type} (W : P.sphereBundle → Matrix k n ℂ) :
    Prop :=
  P.MatIn (P.htame m) W

section MatIn

variable {M : Submodule ℂ C(P.sphereBundle, ℂ)} {m n l : Type}

theorem matIn_iff_entryFun (W : C(P.sphereBundle, Matrix m n ℂ)) :
    P.MatIn M W ↔ ∀ a b, entryFun W a b ∈ M := by
  refine ⟨fun h a b => ?_, fun h a b => ⟨_, h a b, fun _ => rfl⟩⟩
  obtain ⟨G, hG, e⟩ := h a b
  have : G = entryFun W a b := ContinuousMap.ext e
  rwa [← this]

theorem MatIn.of_eq {W W' : P.sphereBundle → Matrix m n ℂ} (h : ∀ s, W' s = W s)
    (hW : P.MatIn M W) : P.MatIn M W' := fun a b => by
  obtain ⟨G, hG, e⟩ := hW a b
  exact ⟨G, hG, fun s => by rw [e, h]⟩

theorem MatIn.add {W W₁ W₂ : P.sphereBundle → Matrix m n ℂ} (h : ∀ s, W s = W₁ s + W₂ s)
    (h₁ : P.MatIn M W₁) (h₂ : P.MatIn M W₂) : P.MatIn M W := fun a b => by
  obtain ⟨G₁, hG₁, e₁⟩ := h₁ a b
  obtain ⟨G₂, hG₂, e₂⟩ := h₂ a b
  exact ⟨G₁ + G₂, add_mem hG₁ hG₂, fun s => by simp [h, e₁, e₂]⟩

theorem MatIn.neg {W W₁ : P.sphereBundle → Matrix m n ℂ} (h : ∀ s, W s = -W₁ s)
    (h₁ : P.MatIn M W₁) : P.MatIn M W := fun a b => by
  obtain ⟨G₁, hG₁, e₁⟩ := h₁ a b
  exact ⟨-G₁, neg_mem hG₁, fun s => by simp [h, e₁]⟩

theorem MatIn.sub {W W₁ W₂ : P.sphereBundle → Matrix m n ℂ} (h : ∀ s, W s = W₁ s - W₂ s)
    (h₁ : P.MatIn M W₁) (h₂ : P.MatIn M W₂) : P.MatIn M W := fun a b => by
  obtain ⟨G₁, hG₁, e₁⟩ := h₁ a b
  obtain ⟨G₂, hG₂, e₂⟩ := h₂ a b
  exact ⟨G₁ - G₂, sub_mem hG₁ hG₂, fun s => by simp [h, e₁, e₂]⟩

theorem MatIn.base_smul (hM : BaseClosed M) (g : C(X, ℂ)) {W W₁ : P.sphereBundle → Matrix m n ℂ}
    (h : ∀ s, W s = g s.1.1 • W₁ s) (h₁ : P.MatIn M W₁) : P.MatIn M W := fun a b => by
  obtain ⟨G₁, hG₁, e₁⟩ := h₁ a b
  exact ⟨P.baseFun g * G₁, hM.base_mul g _ hG₁, fun s => by simp [h, e₁, baseFun_apply]⟩

theorem MatIn.base_mul [Fintype l] (hM : BaseClosed M) (C : C(X, Matrix m l ℂ))
    {W : P.sphereBundle → Matrix m n ℂ} {W₁ : P.sphereBundle → Matrix l n ℂ}
    (h : ∀ s, W s = C s.1.1 * W₁ s) (h₁ : P.MatIn M W₁) : P.MatIn M W := fun a b => by
  choose G hG e using h₁
  refine ⟨∑ c, P.baseFun ⟨fun x => C x a c, C.continuous.matrix_elem a c⟩ * G c b,
    sum_mem fun c _ => hM.base_mul _ _ (hG c b), fun s => ?_⟩
  simp [h, e, baseFun_apply, Matrix.mul_apply]

theorem MatIn.base (hM : BaseClosed M) (C : C(X, Matrix m n ℂ))
    {W : P.sphereBundle → Matrix m n ℂ} (h : ∀ s, W s = C s.1.1) : P.MatIn M W := fun a b =>
  ⟨P.baseFun ⟨fun x => C x a b, C.continuous.matrix_elem a b⟩, hM.base_mem _, fun s => by
    simp [h, baseFun_apply]⟩

theorem MatIn.const (hM : BaseClosed M) (C : Matrix m n ℂ) {W : P.sphereBundle → Matrix m n ℂ}
    (h : ∀ s, W s = C) : P.MatIn M W :=
  MatIn.base hM (ContinuousMap.const X C) h

theorem MatIn.fromBlocks {α β γ δ : Type} {W : P.sphereBundle → Matrix (α ⊕ β) (γ ⊕ δ) ℂ}
    {W₁ : P.sphereBundle → Matrix α γ ℂ} {W₂ : P.sphereBundle → Matrix α δ ℂ}
    {W₃ : P.sphereBundle → Matrix β γ ℂ} {W₄ : P.sphereBundle → Matrix β δ ℂ}
    (h : ∀ s, W s = Matrix.fromBlocks (W₁ s) (W₂ s) (W₃ s) (W₄ s)) (h₁ : P.MatIn M W₁)
    (h₂ : P.MatIn M W₂) (h₃ : P.MatIn M W₃) (h₄ : P.MatIn M W₄) : P.MatIn M W := by
  rintro (a | a) (b | b)
  · obtain ⟨G, hG, e⟩ := h₁ a b; exact ⟨G, hG, fun s => by simp [h, e]⟩
  · obtain ⟨G, hG, e⟩ := h₂ a b; exact ⟨G, hG, fun s => by simp [h, e]⟩
  · obtain ⟨G, hG, e⟩ := h₃ a b; exact ⟨G, hG, fun s => by simp [h, e]⟩
  · obtain ⟨G, hG, e⟩ := h₄ a b; exact ⟨G, hG, fun s => by simp [h, e]⟩

theorem MatIn.of_continuousMap (W : C(P.sphereBundle, Matrix m n ℂ))
    (h : ∀ a b, entryFun W a b ∈ M) : P.MatIn M W :=
  (matIn_iff_entryFun W).2 h

end MatIn

theorem MatHDeg.mono {d e : ℕ} (hde : d ≤ e) {m n : Type} {W : P.sphereBundle → Matrix m n ℂ}
    (h : P.MatHDeg d W) : P.MatHDeg e W := fun a b => by
  obtain ⟨G, hG, e⟩ := h a b
  exact ⟨G, hdeg_mono hde hG, e⟩

theorem MatHDeg.matHTame {d : ℕ} {m n : Type} {W : P.sphereBundle → Matrix m n ℂ}
    (h : P.MatHDeg d W) (k : ℕ) : P.MatHTame k W := fun a b => by
  obtain ⟨G, hG, e⟩ := h a b
  exact ⟨G, htame_of_mem_hdeg hG k, e⟩

theorem MatHTame.mono {k k' : ℕ} (hk : k ≤ k') {m n : Type}
    {W : P.sphereBundle → Matrix m n ℂ} (h : P.MatHTame k W) : P.MatHTame k' W := fun a b => by
  obtain ⟨G, hG, e⟩ := h a b
  exact ⟨G, HTame.mono hk hG, e⟩

theorem MatHDeg.comp {d : ℕ} {m n : Type} {W : P.sphereBundle → Matrix m n ℂ}
    (h : P.MatHDeg d W) (f : C(Y, X)) : (P.comp f).MatHDeg d fun s => W (P.sphereMap f s) :=
  fun a b => by
    obtain ⟨G, hG, e⟩ := h a b
    exact ⟨G.comp (P.sphereMap f), comp_mem_hdeg f hG, fun s => e _⟩

theorem MatHTame.comp {k : ℕ} {m n : Type} {W : P.sphereBundle → Matrix m n ℂ}
    (h : P.MatHTame k W) (f : C(Y, X)) : (P.comp f).MatHTame k fun s => W (P.sphereMap f s) :=
  fun a b => by
    obtain ⟨G, hG, e⟩ := h a b
    exact ⟨G.comp (P.sphereMap f), HTame.comp hG f, fun s => e _⟩

theorem MatHDeg.mul {d e : ℕ} {m n l : Type} [Fintype l] {W : P.sphereBundle → Matrix m n ℂ}
    {W₁ : P.sphereBundle → Matrix m l ℂ} {W₂ : P.sphereBundle → Matrix l n ℂ}
    (h : ∀ s, W s = W₁ s * W₂ s) (h₁ : P.MatHDeg d W₁) (h₂ : P.MatHDeg e W₂) :
    P.MatHDeg (d + e) W := fun a b => by
  choose G₁ hG₁ e₁ using h₁
  choose G₂ hG₂ e₂ using h₂
  refine ⟨∑ c, G₁ a c * G₂ c b, sum_mem fun c _ => mul_mem_hdeg (hG₁ a c) (hG₂ c b),
    fun s => ?_⟩
  simp [h, e₁, e₂, Matrix.mul_apply]

theorem matHDeg_vcol (κ : Type) [DecidableEq κ] {W : P.sphereBundle → Matrix (Fin N × κ) κ ℂ}
    (h : ∀ s, W s = vcol κ (sphVec s)) : P.MatHDeg 1 W := fun a b => by
  refine ⟨if a.2 = b then P.vfun a.1 else 0, ?_, fun s => ?_⟩
  · split_ifs
    · exact homSub_le_hdeg le_rfl (vfun_mem_homSub _)
    · exact zero_mem _
  · rw [h]; simp only [vcol, of_apply]; split_ifs <;> rfl

theorem MatHTame.vcol_mul {k : ℕ} {κ n : Type} [Fintype κ] [DecidableEq κ]
    {W : P.sphereBundle → Matrix (Fin N × κ) n ℂ} {W₁ : P.sphereBundle → Matrix κ n ℂ}
    (h : ∀ s, W s = vcol κ (sphVec s) * W₁ s) (h₁ : P.MatHTame (k + 1) W₁) : P.MatHTame k W :=
  fun a b => by
    obtain ⟨G, hG, e⟩ := h₁ a.2 b
    refine ⟨P.vfun a.1 * G, HTame.vfun_mul hG a.1, fun s => ?_⟩
    rw [h, TopComb.KTheory.vcol_mul, ContinuousMap.mul_apply, e]; rfl

theorem matHTame_zero_iff {k n : Type} [Finite k] [Finite n] {W : P.sphereBundle → Matrix k n ℂ} :
    P.MatHTame 0 W ↔ ∃ d, P.MatHDeg d W := by
  constructor
  · intro h
    have hd : ∀ a b, ∃ d, ∃ G ∈ P.hdeg d, ∀ s, G s = W s a b := fun a b => by
      obtain ⟨G, ⟨d, hd⟩, e⟩ := h a b
      exact ⟨d, G, by simpa [vprod] using hd Fin.elim0, e⟩
    choose d G hG e using hd
    have : Fintype k := Fintype.ofFinite k
    have : Fintype n := Fintype.ofFinite n
    refine ⟨Finset.univ.sup fun ab : k × n => d ab.1 ab.2, fun a b =>
      ⟨G a b, hdeg_mono ?_ (hG a b), e a b⟩⟩
    exact Finset.le_sup (f := fun ab : k × n => d ab.1 ab.2) (Finset.mem_univ (a, b))
  · rintro ⟨d, hd⟩
    exact hd.matHTame 0

end Proj

namespace SMap

variable {P : Proj X N} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The scalar form of linearity. -/
theorem lin_of_mem_hdeg_one {F : C(P.sphereBundle, ℂ)} (hF : F ∈ P.hdeg 1) (c : Circle)
    (s : P.sphereBundle) : F (P.sphRot c s) = (2 : ℂ)⁻¹ * (F s + F (P.sphRot (-1) s)) +
      (c : ℂ) * ((2 : ℂ)⁻¹ * (F s - F (P.sphRot (-1) s))) := by
  refine Submodule.iSup_induction _ (motive := fun F => F (P.sphRot c s) =
    (2 : ℂ)⁻¹ * (F s + F (P.sphRot (-1) s)) +
      (c : ℂ) * ((2 : ℂ)⁻¹ * (F s - F (P.sphRot (-1) s)))) hF (fun k F hF => ?_) (by simp)
    fun F G hF hG => ?_
  · obtain ⟨k, hk⟩ := k
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · rw [hF c s, hF (-1) s]; ring
    · rw [hF c s, hF (-1) s, Circle.coe_neg, Circle.coe_one]; ring
  · simp only [ContinuousMap.add_apply, hF, hG]; ring

/-- Linear clutching functions are those whose entries have degree `≤ 1`. -/
theorem isLin_iff (A : SMap P ι κ) : A.IsLin ↔ P.MatHDeg 1 A.W := by
  rw [Proj.MatHDeg, Proj.matIn_iff_entryFun]
  constructor
  · intro hA a b
    have e : entryFun A.W a b = entryFun A.wPlus a b + entryFun A.wMinus a b := by
      ext s
      have := hA 1 s
      rw [Proj.sphRot_one, Circle.coe_one, one_smul] at this
      simp [this]
    rw [e]
    refine add_mem (Proj.homSub_le_hdeg (Nat.zero_le 1) fun c s => ?_)
      (Proj.homSub_le_hdeg le_rfl fun c s => ?_)
    · simp [A.wPlus_sphRot hA]
    · simp [A.wMinus_sphRot hA]
  · intro h c s
    ext a b
    have e := lin_of_mem_hdeg_one (h a b) c s
    simp only [entryFun_apply] at e
    rw [e]
    simp [wPlus, wMinus]
    ring

end SMap

end TopComb.KTheory
