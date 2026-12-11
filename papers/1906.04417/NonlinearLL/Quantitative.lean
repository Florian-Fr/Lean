module

public import NonlinearLL.Main
public import NonlinearLL.InitialCircle
public import NonlinearLL.WeightedWindow
public import TopComb.MotionPlanning.Cap
public import TopComb.MotionPlanning.FirstCoordinate

@[expose] public section

/-!
# Quantitative good lifts

The induction in Section 5 has two independent extra invariants. A chosen
real-part error can be made arbitrarily small by capping the planner width.
On points with small first coordinate the phases lie in a narrower interval.
Both invariants are proved here directly from the concrete planner bounds.
-/

noncomputable section

open Set Metric Topology MeasureTheory
open scoped Classical
open TopComb.MotionPlanning
open TopComb.Examples (Sphere)

namespace NonlinearLL

/-- The sharper range condition on a band about the first-coordinate equator.
The index `k` corresponds to the sphere of dimension `k+1`. -/
def NearRange {k : ℕ} (α : Sphere (k + 1) → SmoothMono) (A B η : ℝ) : Prop :=
  ∀ x, IsPositive x.val → |x.val 0| < η →
    SmoothMono.const A ≤ α x ∧ α x ≤ SmoothMono.const (B + Real.pi * k)

theorem nearRange_next {k : ℕ}
    {D : LiftedSystem phase rho (Neg.neg : SmoothCircleMap → SmoothCircleMap)
      (fun a b : SmoothMono => a ≤ b)}
    {α : Sphere (k + 1) → SmoothMono} (h : GoodLift D (k + 1) (SmoothMono.const 0) α)
    {A B η : ℝ} (hrange : NearRange α A B η) : NearRange h.next A B η := by
  intro x hx hη
  rw [h.next_positive x hx]
  let p := projDisk x
  have hpu : IsPositive (upper p).val := upper_projDisk_positive hx
  have huη : |(upper p).val 0| < η := by simpa [p] using hη
  obtain ⟨hlo, hhi⟩ := hrange (upper p) hpu huη
  refine ⟨hlo.trans (h.extension_bounds_endpoints p).1, ?_⟩
  by_cases hp : p ∈ equator (k + 1)
  · have he : h.extension p = α (upper p) := by
      simp [GoodLift.extension, LiftedMPA.splice, hp]
    rw [he]
    apply hhi.trans
    intro t ht
    change B + Real.pi * k ≤ B + Real.pi * (k + 1 : ℕ)
    push_cast
    nlinarith [Real.pi_pos]
  · have hnp : -p ∉ equator (k + 1) := by simpa using hp
    have hnη : |(upper (-p)).val 0| < η := by simpa [p] using hη
    obtain ⟨_, hneg⟩ := hrange (upper (-p)) (upper_positive hnp) hnη
    have he : α (lower p) = rho (α (upper (-p))) := by
      have hh := h.antipodal_positive (upper (-p)) (upper_positive hnp)
      simpa only [upper_neg, neg_neg] using hh
    apply (h.extension_bounds_endpoints p).2.trans
    rw [he]
    intro t ht
    have hb := hneg t ht
    change α (upper (-p)) t ≤ B + Real.pi * k at hb
    change α (upper (-p)) t + Real.pi ≤ B + Real.pi * (k + 1 : ℕ)
    push_cast
    nlinarith

/-- A bound on a single coordinate of a Euclidean unit sphere. -/
theorem abs_sphere_coord_le_one {n : ℕ} (x : Sphere n) (i : Fin (n + 1)) :
    |x.val i| ≤ 1 := by
  have hi : ‖x.val i‖ ≤ ‖x.val‖ := PiLp.norm_apply_le x.val i
  simpa only [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp x.property] using hi

/-- A generic real-part error estimate propagates through one capped step. -/
theorem error_next_lt {k : ℕ} (error : SmoothMono → ℝ → ℝ)
    (hneg : ∀ g a, error (rho g) (-a) = error g a)
    {α : Sphere (k + 1) → SmoothMono}
    (h : GoodLift phaseSystem (k + 1) (SmoothMono.const 0) α)
    {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (herr : ∀ x, error (α x) (x.val 0) < δ / 4)
    (hplan : ∀ w, 0 < w → w ≤ c → ∀ g₀ g₁ : SmoothMono, g₀ ≤ g₁ →
      ∀ t a, |a| ≤ 1 → error (planner w g₀ g₁ t) a ≤
        error g₀ a + error g₁ a + δ / 4) :
    let hcap : GoodLift (phaseSystem.cap c hc) (k + 1) (SmoothMono.const 0) α :=
      h.changeSystem
    ∀ x, error (hcap.next x) (x.val 0) < δ := by
  dsimp only
  let hcap : GoodLift (phaseSystem.cap c hc) (k + 1) (SmoothMono.const 0) α :=
    h.changeSystem
  have hext (p : Disk (k + 1)) : error (hcap.extension p) (p.val 0) < δ := by
    by_cases hp : p ∈ equator (k + 1)
    · have he : hcap.extension p = α (upper p) := by
        simp [GoodLift.extension, LiftedMPA.splice, hp]
      rw [he]
      have hb := herr (upper p)
      rw [upper_zero] at hb
      linarith
    · have h₀ := herr (upper p)
      have h₁ := herr (lower p)
      simp only [upper_zero, lower_zero] at h₀ h₁
      have hw : 0 < min (height p) c := lt_min (height_mem_Ioc hp).1 hc
      have ha : |p.val 0| ≤ 1 := by
        simpa only [upper_zero] using abs_sphere_coord_le_one (upper p) 0
      have he := hplan (min (height p) c) hw (min_le_right _ _) (α (upper p))
        (α (lower p)) (h.vertical_order p hp) (chordTime p) (p.val 0) ha
      have hsp : hcap.extension p =
          planner (min (height p) c) (α (upper p)) (α (lower p)) (chordTime p) := by
        simp only [GoodLift.extension, LiftedMPA.splice, ite_eq_right hp, Function.comp_apply]
        rfl
      rw [hsp]
      linarith
  intro x
  by_cases hx : IsPositive x.val
  · rw [hcap.next_positive x hx]
    simpa only [projDisk_zero] using hext (projDisk x)
  · rw [hcap.next_negative x hx]
    have hb := hext (projDisk (-x))
    have he := hneg (hcap.extension (projDisk (-x))) (-x.val 0)
    simp only [neg_neg] at he
    rw [he]
    simpa only [projDisk_zero, coe_neg_sphere, PiLp.neg_apply] using hb

/-- Simultaneous induction for the small error and narrower phase range. -/
theorem exists_quantitative_goodLift (k : ℕ) {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume 0 1) {δ A B η : ℝ} (hδ : 0 < δ)
    (hrange : ∀ x : Sphere 1, IsPositive x.val → |x.val 0| < η →
      SmoothMono.const A ≤ initialCircle x ∧ initialCircle x ≤ SmoothMono.const B) :
    ∃ α : Sphere (k + 1) → SmoothMono,
      GoodLift phaseSystem (k + 1) (SmoothMono.const 0) α ∧
      (∀ x, realError f (α x) (x.val 0) < δ) ∧ NearRange α A B η := by
  induction k generalizing δ with
  | zero =>
      refine ⟨initialCircle, good_initialCircle phaseSystem, ?_, ?_⟩
      · intro x
        simpa only [realError, initialCircle_real, sub_self, abs_zero, mul_zero,
          intervalIntegral.integral_zero] using hδ
      · simpa only [NearRange, Nat.cast_zero, mul_zero, add_zero] using hrange
  | succ k ih =>
      obtain ⟨α, hα, herr, hband⟩ := ih (δ := δ / 4) (by positivity)
      obtain ⟨c, hc, hwindow⟩ := exists_windowMass_lt_of_le hf (by positivity : 0 < δ / 8)
      let hcap : GoodLift (phaseSystem.cap c hc) (k + 1) (SmoothMono.const 0) α :=
        hα.changeSystem
      have hplan : ∀ w, 0 < w → w ≤ c → ∀ g₀ g₁ : SmoothMono, g₀ ≤ g₁ →
          ∀ t a, |a| ≤ 1 → realError f (planner w g₀ g₁ t) a ≤
            realError f g₀ a + realError f g₁ a + δ / 4 := by
        intro w hw hwc g₀ g₁ hg t a ha
        have h₁ := realError_planner_le hf hw ha g₀ g₁ hg t
        have h₂ := hwindow w hw hwc (windowCenter w t)
        linarith
      refine ⟨hcap.next, hcap.good_next.changeSystem, ?_, nearRange_next hcap hband⟩
      exact error_next_lt (realError f) (realError_rho f) hα hδ hc herr hplan

/-- For every positive sphere dimension the Section 5 lift can be chosen
with arbitrarily small weighted real-part error, retaining the narrower
phase range in a prescribed first-coordinate band. -/
theorem exists_quantitative_lift (d : ℕ) (hd : 1 ≤ d) {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume 0 1) {δ A B η : ℝ} (hδ : 0 < δ)
    (hrange : ∀ x : Sphere 1, IsPositive x.val → |x.val 0| < η →
      SmoothMono.const A ≤ initialCircle x ∧ initialCircle x ≤ SmoothMono.const B) :
    ∃ α : Sphere d → SmoothMono, GoodLift phaseSystem d (SmoothMono.const 0) α ∧
      (∀ x, realError f (α x) (x.val 0) < δ) ∧
      ∀ x, IsPositive x.val → |x.val 0| < η →
        SmoothMono.const A ≤ α x ∧ α x ≤ SmoothMono.const (B + Real.pi * (d - 1 : ℕ)) := by
  cases d with
  | zero => omega
  | succ k =>
      obtain ⟨α, hα, herr, hb⟩ := exists_quantitative_goodLift k hf hδ hrange
      exact ⟨α, hα, herr, by simpa only [NearRange, Nat.add_sub_cancel] using hb⟩

end NonlinearLL
