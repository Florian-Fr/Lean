module

public import TopComb.MotionPlanning.Extension

@[expose] public section

/-!
# The lifted motion planning theorem

The good-lift induction from Theorem 3.5 of Frick--Superdock,
arXiv:1906.04417. Every step extends a sphere lift across its ball, then
uses that extension on the next upper hemisphere.
-/

noncomputable section

open Set Metric Topology
open scoped Classical
open TopComb.Examples (Sphere)

namespace TopComb.MotionPlanning

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
variable {φ : Y → Z} {ρ : Y → Y} {σ : Z → Z} {r : Y → Y → Prop}

namespace GoodLift

variable {D : LiftedSystem φ ρ σ r} {n : ℕ} {y₀ : Y} {α : Sphere n → Y}
    (h : GoodLift D n y₀ α)

/-- The lift on the next sphere, defined by the ball extension on positive
points and by its translate on negative points. -/
def next : Sphere (n + 1) → Y := fun x =>
  if IsPositive x.val then h.extension (projDisk x)
  else ρ (h.extension (projDisk (-x)))

theorem next_positive (x : Sphere (n + 1)) (hx : IsPositive x.val) :
    h.next x = h.extension (projDisk x) := by simp [next, hx]

theorem next_negative (x : Sphere (n + 1)) (hx : ¬ IsPositive x.val) :
    h.next x = ρ (h.extension (projDisk (-x))) := by simp [next, hx]

theorem next_antipodal_positive (x : Sphere (n + 1)) (hx : IsPositive x.val) :
    h.next (-x) = ρ (h.next x) := by
  rw [h.next_negative (-x) hx.not_neg, h.next_positive x hx, neg_neg]

theorem continuousOn_next_upper :
    ContinuousOn h.next {x | 0 < x.val (Fin.last (n + 1))} := by
  have hc : ContinuousOn (fun x : Sphere (n + 1) => h.extension (projDisk x))
      {x | 0 < x.val (Fin.last (n + 1))} :=
    h.continuousOn_extension.comp continuous_projDisk.continuousOn
      (fun _ hx => projDisk_not_mem_equator (ne_of_gt hx))
  exact hc.congr fun x hx => h.next_positive x (isPositive_of_last_pos hx)

theorem next_vertical_order (x : Disk (n + 1)) (hx : x ∉ equator (n + 1)) :
    r (h.next (upper x)) (h.next (lower x)) := by
  have hu := upper_positive hx
  have hlow : ¬ IsPositive (lower x).val := by
    have hn : -x ∉ equator (n + 1) := by simpa using hx
    have hh := (upper_positive hn).not_neg
    simpa only [upper_neg, coe_neg_sphere, neg_neg] using hh
  rw [h.next_positive _ hu, h.next_negative _ hlow, projDisk_neg,
    ← projDisk_upper_eq_lower x]
  apply h.extension_antipodal_le
  exact projDisk_not_mem_equator (by simpa [upper] using (height_mem_Ioc hx).1.ne')

/-- The two projected hemisphere formulas agree on their common equator. -/
theorem projected_hemispheres_agree (x : Sphere (n + 1))
    (hx : x.val (Fin.last (n + 1)) = 0) :
    φ (h.extension (projDisk x)) = σ (φ (h.extension (projDisk (-x)))) := by
  let p := projSphere x hx
  have hp : toDisk p = projDisk x := rfl
  have hnp : toDisk (-p) = projDisk (-x) := by rw [toDisk_neg, hp, projDisk_neg]
  rw [← hp, ← hnp, h.extension_toDisk, h.extension_toDisk,
    h.projected_antipodal, D.involutive_σ]

theorem continuous_projected_next : Continuous (φ ∘ h.next) := by
  let F : Sphere (n + 1) → Z := fun x => φ (h.extension (projDisk x))
  let G : Sphere (n + 1) → Z := fun x => σ (F (-x))
  have hF : Continuous F := h.continuous_projected_extension.comp continuous_projDisk
  have hG : Continuous G := D.continuous_σ.comp (hF.comp continuous_neg)
  have he : ∀ x : Sphere (n + 1), x.val (Fin.last (n + 1)) = 0 → F x = G x :=
    h.projected_hemispheres_agree
  have hc : Continuous (fun x : Sphere (n + 1) =>
      if 0 ≤ x.val (Fin.last (n + 1)) then F x else G x) :=
    hF.if_le hG continuous_const
      ((PiLp.continuous_apply _ _ _).comp continuous_subtype_val)
      (fun x hx => he x hx.symm)
  apply hc.congr
  intro x
  by_cases hp : IsPositive x.val
  · simp only [Function.comp_apply, h.next_positive x hp,
      ite_eq_left hp.last_nonneg, F]
  · rw [Function.comp_apply, h.next_negative x hp, D.equivariant]
    by_cases hx : 0 ≤ x.val (Fin.last (n + 1))
    · have hz : x.val (Fin.last (n + 1)) = 0 :=
        le_antisymm (le_of_not_gt (fun hpos => hp (isPositive_of_last_pos hpos))) hx
      simpa only [ite_eq_left hx, F, G] using he x hz
    · simp only [ite_eq_right hx, G, F]

theorem good_next : GoodLift D (n + 1) y₀ h.next where
  positive_bounds x hx := by rw [h.next_positive x hx]; exact h.extension_bounds _
  antipodal_positive := h.next_antipodal_positive
  vertical_order := h.next_vertical_order
  continuous_upper := h.continuousOn_next_upper
  continuous_projected := h.continuous_projected_next

end GoodLift

namespace LiftedSystem

variable (D : LiftedSystem φ ρ σ r)

include D

/-- The initial lift on the two-point sphere. -/
def initial (_D : LiftedSystem φ ρ σ r) (y₀ : Y) : Sphere 0 → Y := fun x =>
  if 0 ≤ x.val (Fin.last 0) then y₀ else ρ y₀

theorem continuous_initial (y₀ : Y) : Continuous (D.initial y₀) := by
  apply Continuous.if_le continuous_const continuous_const continuous_const
    ((PiLp.continuous_apply _ _ _).comp continuous_subtype_val)
  intro x hx
  exact (sphere_zero_last_ne_zero x hx.symm).elim

theorem good_initial (y₀ : Y) : GoodLift D 0 y₀ (D.initial y₀) where
  positive_bounds x hx := by
    simp only [initial, ite_eq_left hx.last_nonneg, Function.iterate_zero, id_eq]
    exact ⟨D.refl _, D.refl _⟩
  antipodal_positive x hx := by
    have hp := (sphere_zero_isPositive_iff x).mp hx
    simp only [initial, coe_neg_sphere, PiLp.neg_apply, neg_nonneg,
      ite_eq_right (not_le_of_gt hp), ite_eq_left hp.le]
  vertical_order x hx := by
    have hh := (height_mem_Ioc hx).1
    simp only [initial, upper, lower, append_last,
      ite_eq_left hh.le, neg_nonneg, ite_eq_right (not_le_of_gt hh)]
    exact D.step y₀
  continuous_upper := (D.continuous_initial y₀).continuousOn
  continuous_projected := D.continuous_φ.comp (D.continuous_initial y₀)

/-- Inductive construction of good sphere lifts. -/
theorem exists_goodLift (n : ℕ) (y₀ : Y) :
    ∃ α : Sphere n → Y, GoodLift D n y₀ α := by
  induction n with
  | zero => exact ⟨D.initial y₀, D.good_initial y₀⟩
  | succ n ih =>
      obtain ⟨α, hα⟩ := ih
      exact ⟨hα.next, hα.good_next⟩

/-- Theorem 3.5: a lifted motion planning algorithm produces equivariant maps
from spheres, with the stated bound on the lifts of positive points. -/
theorem exists_equivariant_sphere_map (n : ℕ) (y₀ : Y) :
    ∃ β : C(Sphere n, Z), (∀ x, β (-x) = σ (β x)) ∧
      ∀ x, IsPositive x.val → ∃ y, r y₀ y ∧ r y (ρ^[n] y₀) ∧ β x = φ y := by
  obtain ⟨α, hα⟩ := D.exists_goodLift n y₀
  refine ⟨⟨φ ∘ α, hα.continuous_projected⟩, hα.projected_antipodal, ?_⟩
  intro x hx
  exact ⟨α x, (hα.positive_bounds x hx).1, (hα.positive_bounds x hx).2, rfl⟩

end LiftedSystem

/-- Theorem 3.5 with the hypotheses presented in the same unbundled form as
in the paper. The `ℤ`-action can be weakened to a continuous order embedding. -/
theorem exists_equivariant_sphere_map
    (r : Y → Y → Prop) [IsPreorder Y r]
    (ρ : Y → Y) (hρ : Continuous ρ) (σ : Z → Z) (hσ : Continuous σ)
    (hσσ : Function.Involutive σ) (φ : Y → Z) (hφ : Continuous φ)
    (heq : ∀ y, φ (ρ y) = σ (φ y)) (S : LiftedMPA φ r)
    (hstep : ∀ y, r y (ρ y)) (hmono : ∀ a b, r (ρ a) (ρ b) ↔ r a b)
    (hbound : ∀ w a b t, w ∈ Ioc (0 : ℝ) 1 → r a b → t ∈ Icc (0 : ℝ) 1 →
      r a (S.s w a b t) ∧ r (S.s w a b t) b)
    (n : ℕ) (y₀ : Y) :
    ∃ β : C(Sphere n, Z), (∀ x, β (-x) = σ (β x)) ∧
      ∀ x, IsPositive x.val → ∃ y, r y₀ y ∧ r y (ρ^[n] y₀) ∧ β x = φ y := by
  exact (LiftedSystem.exists_equivariant_sphere_map
    { planner := S
      continuous_φ := hφ
      continuous_ρ := hρ
      continuous_σ := hσ
      involutive_σ := hσσ
      equivariant := heq
      refl := Std.Refl.refl
      trans := IsTrans.trans _ _ _
      step := hstep
      mono := fun {a b} hab => (hmono a b).mpr hab
      bounds := hbound } n y₀)

/-- Corollary 3.6, with an initial point explicitly supplied to exclude the
empty-space case. -/
theorem exists_equivariant_sphere_map_of_full
    (φ : Y → Z) (ρ : Y → Y) (σ : Z → Z)
    (hφ : Continuous φ) (hρ : Continuous ρ) (hσ : Continuous σ)
    (hσσ : Function.Involutive σ) (heq : ∀ y, φ (ρ y) = σ (φ y))
    (S : LiftedMPA φ (fun _ _ => True)) (n : ℕ) (y₀ : Y) :
    ∃ β : C(Sphere n, Z), ∀ x, β (-x) = σ (β x) := by
  let D : LiftedSystem φ ρ σ (fun _ _ => True) :=
    { planner := S
      continuous_φ := hφ
      continuous_ρ := hρ
      continuous_σ := hσ
      involutive_σ := hσσ
      equivariant := heq
      refl := fun _ => trivial
      trans := fun _ _ => trivial
      step := fun _ => trivial
      mono := fun _ => trivial
      bounds := fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩ }
  obtain ⟨β, hβ, _⟩ := D.exists_equivariant_sphere_map n y₀
  exact ⟨β, hβ⟩

end TopComb.MotionPlanning
