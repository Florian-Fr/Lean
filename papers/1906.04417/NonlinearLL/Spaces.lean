module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The function spaces of the nonlinear Lazarev–Lieb theorem

The functions below are representatives on `ℝ`; their topology only sees `[0,1]`.
Consequently the natural structure is a pseudometric space, with exactly the L¹
distance used in the paper. Smoothness is `ContDiffOn ℝ ∞`, not analyticity.
-/

open Set MeasureTheory
open scoped ContDiff

namespace NonlinearLL

/-- The L¹ distance of two representatives over the unit interval. -/
noncomputable def l1Dist {E : Type*} [NormedAddCommGroup E]
    (f g : ℝ → E) : ℝ := ∫ x in (0 : ℝ)..1, ‖f x - g x‖

@[simp] theorem l1Dist_self {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    l1Dist f f = 0 := by simp [l1Dist]

theorem l1Dist_comm {E : Type*} [NormedAddCommGroup E] (f g : ℝ → E) :
    l1Dist f g = l1Dist g f := by simp only [l1Dist, norm_sub_rev]

theorem l1Dist_nonneg {E : Type*} [NormedAddCommGroup E] (f g : ℝ → E) :
    0 ≤ l1Dist f g :=
  intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ => norm_nonneg _)

theorem l1Dist_congr {E : Type*} [NormedAddCommGroup E]
    {f₀ f₁ g₀ g₁ : ℝ → E} (hf : EqOn f₀ f₁ (Icc 0 1))
    (hg : EqOn g₀ g₁ (Icc 0 1)) : l1Dist f₀ g₀ = l1Dist f₁ g₁ := by
  apply intervalIntegral.integral_congr
  intro x hx
  have hx' : x ∈ Icc (0 : ℝ) 1 := by simpa using hx
  change ‖f₀ x - g₀ x‖ = ‖f₁ x - g₁ x‖
  rw [hf hx', hg hx']

theorem l1Dist_triangle {E : Type*} [NormedAddCommGroup E]
    {f g h : ℝ → E} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hh : ContinuousOn h (Icc 0 1)) :
    l1Dist f h ≤ l1Dist f g + l1Dist g h := by
  have hfg : IntervalIntegrable (fun x => ‖f x - g x‖) volume 0 1 := ((hf.sub hg).norm).intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)
  have hgh : IntervalIntegrable (fun x => ‖g x - h x‖) volume 0 1 := ((hg.sub hh).norm).intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)
  have hfh : IntervalIntegrable (fun x => ‖f x - h x‖) volume 0 1 := ((hf.sub hh).norm).intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)
  unfold l1Dist
  rw [← intervalIntegral.integral_add hfg hgh]
  exact intervalIntegral.integral_mono_on (by norm_num) hfh (hfg.add hgh)
    (fun x _ => by simpa only [dist_eq_norm] using dist_triangle (f x) (g x) (h x))

/-- Smooth circle-valued maps on the unit interval. -/
def SmoothCircleMap : Type :=
  {h : ℝ → ℂ // ContDiffOn ℝ ∞ h (Icc 0 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, ‖h x‖ = 1}

namespace SmoothCircleMap

instance : CoeFun SmoothCircleMap (fun _ => ℝ → ℂ) := ⟨Subtype.val⟩

theorem smooth (h : SmoothCircleMap) : ContDiffOn ℝ ∞ h (Icc 0 1) := h.property.1

theorem continuousOn (h : SmoothCircleMap) : ContinuousOn h (Icc 0 1) := h.smooth.continuousOn

theorem norm_eq_one (h : SmoothCircleMap) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖h x‖ = 1 := h.property.2 x hx

theorem intervalIntegrable (h : SmoothCircleMap) : IntervalIntegrable h volume 0 1 :=
  h.continuousOn.intervalIntegrable_of_Icc (by norm_num)

noncomputable instance : PseudoMetricSpace SmoothCircleMap where
  dist f g := l1Dist f g
  dist_self h := l1Dist_self h
  dist_comm f g := l1Dist_comm f g
  dist_triangle f g h := l1Dist_triangle f.continuousOn g.continuousOn h.continuousOn

theorem dist_eq (f g : SmoothCircleMap) : dist f g = l1Dist f g := rfl

instance : Neg SmoothCircleMap := ⟨fun h =>
  ⟨-h.1, h.smooth.neg, fun x hx => by simpa using h.norm_eq_one hx⟩⟩

@[simp] theorem neg_apply (h : SmoothCircleMap) (x : ℝ) : (-h) x = -h x := rfl

instance : InvolutiveNeg SmoothCircleMap where
  neg_neg h := by apply Subtype.ext; funext x; exact neg_neg (h x)

theorem isometry_neg : Isometry (Neg.neg : SmoothCircleMap → SmoothCircleMap) := by
  apply Isometry.of_dist_eq
  intro h k
  change l1Dist (-h.1) (-k.1) = l1Dist h.1 k.1
  simp only [l1Dist, Pi.neg_apply, neg_sub_neg, norm_sub_rev]

theorem continuous_neg : Continuous (Neg.neg : SmoothCircleMap → SmoothCircleMap) :=
  isometry_neg.continuous

/-- A constant circle-valued map. -/
def const (z : ℂ) (hz : ‖z‖ = 1) : SmoothCircleMap :=
  ⟨fun _ => z, contDiffOn_const, fun _ _ => hz⟩

@[simp] theorem const_apply (z : ℂ) (hz : ‖z‖ = 1) (x : ℝ) : const z hz x = z := rfl

instance : Inhabited SmoothCircleMap := ⟨const 1 (by simp)⟩

end SmoothCircleMap

/-- The `W^{1,1}` norm, with derivatives taken within the closed unit interval. -/
noncomputable def w11 (h : ℝ → ℂ) : ℝ :=
  (∫ x in (0 : ℝ)..1, ‖h x‖) + ∫ x in (0 : ℝ)..1, ‖derivWithin h (Icc 0 1) x‖

@[simp] theorem w11_neg (h : ℝ → ℂ) : w11 (-h) = w11 h := by
  simp [w11, derivWithin.neg]

@[simp] theorem w11_const (z : ℂ) : w11 (fun _ => z) = ‖z‖ := by
  simp [w11]

theorem w11_eq_one_add (h : SmoothCircleMap) :
    w11 h = 1 + ∫ x in (0 : ℝ)..1, ‖derivWithin h (Icc 0 1) x‖ := by
  unfold w11
  congr 1
  calc
    (∫ x in (0 : ℝ)..1, ‖h x‖) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      exact h.norm_eq_one (by simpa using hx)
    _ = 1 := by simp

theorem one_le_w11 (h : SmoothCircleMap) : 1 ≤ w11 h := by
  rw [w11_eq_one_add]
  exact le_add_of_nonneg_right <|
    intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ => norm_nonneg _)

/-- Smooth nondecreasing real-valued maps on `[0,1]`. -/
def SmoothMono : Type :=
  {g : ℝ → ℝ // ContDiffOn ℝ ∞ g (Icc 0 1) ∧ MonotoneOn g (Icc 0 1)}

namespace SmoothMono

instance : CoeFun SmoothMono (fun _ => ℝ → ℝ) := ⟨Subtype.val⟩

theorem smooth (g : SmoothMono) : ContDiffOn ℝ ∞ g (Icc 0 1) := g.property.1

theorem monotoneOn (g : SmoothMono) : MonotoneOn g (Icc 0 1) := g.property.2

theorem continuousOn (g : SmoothMono) : ContinuousOn g (Icc 0 1) := g.smooth.continuousOn

theorem intervalIntegrable (g : SmoothMono) : IntervalIntegrable g volume 0 1 :=
  g.continuousOn.intervalIntegrable_of_Icc (by norm_num)

noncomputable instance : PseudoMetricSpace SmoothMono where
  dist f g := l1Dist f g
  dist_self h := l1Dist_self h
  dist_comm f g := l1Dist_comm f g
  dist_triangle f g h := l1Dist_triangle f.continuousOn g.continuousOn h.continuousOn

theorem dist_eq (f g : SmoothMono) : dist f g = l1Dist f g := rfl

/-- Pointwise comparison on the unit interval. -/
instance : LE SmoothMono := ⟨fun g h => ∀ x ∈ Icc (0 : ℝ) 1, g x ≤ h x⟩

theorem le_def (g h : SmoothMono) : g ≤ h ↔ ∀ x ∈ Icc (0 : ℝ) 1, g x ≤ h x := Iff.rfl

instance : Preorder SmoothMono where
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ x hx := le_trans (h₁ x hx) (h₂ x hx)

/-- A constant nondecreasing function. -/
def const (c : ℝ) : SmoothMono := ⟨fun _ => c, contDiffOn_const, monotoneOn_const⟩

@[simp] theorem const_apply (c x : ℝ) : const c x = c := rfl

end SmoothMono

end NonlinearLL
