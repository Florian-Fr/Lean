module

public import TauCeti.Topology.Circle.Loop
public import TauCeti.Topology.JordanCurve.Path

@[expose] public section

/-!
# Simple closed paths

A simple closed path identifies the unit circle with its trace.
-/

namespace TopComb.Planar

open Set TauCeti
open scoped unitInterval

noncomputable section

/-- The only repetitions of a simple closed path are its identified endpoints. -/
def IsSimpleLoop {X : Type*} [TopologicalSpace X] {x : X} (γ : Path x x) : Prop :=
  ∀ ⦃s t : I⦄, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)

theorem IsSimpleLoop.isJordanCurve {X : Type*} [TopologicalSpace X] [T2Space X] {x : X}
    {γ : Path x x} (hγ : IsSimpleLoop γ) : IsJordanCurve (range γ) :=
  isJordanCurve_range_of_eq_or_eq_endpoints γ hγ

theorem IsSimpleLoop.injective_toCircle {X : Type*} [TopologicalSpace X] {x : X}
    {γ : Path x x} (hγ : IsSimpleLoop γ) : Function.Injective γ.toCircle := by
  intro u v huv
  obtain ⟨s, rfl⟩ := unitToCircle_surjective u
  obtain ⟨t, rfl⟩ := unitToCircle_surjective v
  rw [Path.toCircle_unitToCircle, Path.toCircle_unitToCircle] at huv
  rcases hγ huv with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- A simple closed path identifies the circle with its trace. -/
def IsSimpleLoop.toCircleHomeomorph {X : Type*} [TopologicalSpace X] [T2Space X] {x : X}
    {γ : Path x x} (hγ : IsSimpleLoop γ) : Circle ≃ₜ (range γ : Set X) := by
  have hr : ∀ u : Circle, γ.toCircle u ∈ range γ := by
    intro u
    obtain ⟨t, rfl⟩ := unitToCircle_surjective u
    exact ⟨t, (Path.toCircle_unitToCircle γ t).symm⟩
  let g : Circle → (range γ : Set X) := fun u => ⟨γ.toCircle u, hr u⟩
  let e : Circle ≃ (range γ : Set X) := Equiv.ofBijective g ⟨
    fun _ _ h => hγ.injective_toCircle (congrArg Subtype.val h), by
      rintro ⟨_, t, rfl⟩
      exact ⟨unitToCircle t, Subtype.ext (Path.toCircle_unitToCircle γ t)⟩⟩
  exact (show Continuous g from γ.toCircle.continuous.subtype_mk hr).homeoOfEquivCompactToT2
    (f := e)

@[simp]
theorem IsSimpleLoop.coe_toCircleHomeomorph {X : Type*} [TopologicalSpace X] [T2Space X] {x : X}
    {γ : Path x x} (hγ : IsSimpleLoop γ) (u : Circle) :
    (hγ.toCircleHomeomorph u : X) = γ.toCircle u := rfl

/-- Concatenation of injective paths meeting only at their common endpoint is injective. -/
theorem trans_injective_of_meet {X : Type*} [TopologicalSpace X] {x y z : X}
    {γ : Path x y} {η : Path y z} (hγ : Function.Injective γ) (hη : Function.Injective η)
    (hmeet : ∀ ⦃s t : I⦄, γ s = η t → s = 1 ∧ t = 0) :
    Function.Injective (γ.trans η) := by
  intro s t hst
  rw [Path.trans_apply, Path.trans_apply] at hst
  split_ifs at hst
  · have h := congrArg Subtype.val (hγ hst)
    exact Subtype.ext (show (s : ℝ) = t by linarith)
  · obtain ⟨hs, ht⟩ := hmeet hst
    have hs' : (2 : ℝ) * s = 1 := congrArg Subtype.val hs
    have ht' : (2 : ℝ) * t - 1 = 0 := congrArg Subtype.val ht
    exact Subtype.ext (show (s : ℝ) = t by linarith)
  · obtain ⟨ht, hs⟩ := hmeet hst.symm
    have ht' : (2 : ℝ) * t = 1 := congrArg Subtype.val ht
    have hs' : (2 : ℝ) * s - 1 = 0 := congrArg Subtype.val hs
    exact Subtype.ext (show (s : ℝ) = t by linarith)
  · have h := congrArg Subtype.val (hη hst)
    exact Subtype.ext (show (s : ℝ) = t by linarith)

/-- Two injective arcs from `x` to `y` and back, meeting only at the endpoints, give a simple loop. -/
theorem isSimpleLoop_trans_of_meet {X : Type*} [TopologicalSpace X] {x y : X}
    {γ : Path x y} {η : Path y x} (hγ : Function.Injective γ) (hη : Function.Injective η)
    (hmeet : ∀ ⦃s t : I⦄, γ s = η t → (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :
    IsSimpleLoop (γ.trans η) := by
  intro s t hst
  rw [Path.trans_apply, Path.trans_apply] at hst
  split_ifs at hst
  · have h := congrArg Subtype.val (hγ hst)
    exact Or.inl (Subtype.ext (show (s : ℝ) = t by linarith))
  · rcases hmeet hst with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · have hs' : (2 : ℝ) * s = 0 := congrArg Subtype.val hs
      have ht' : (2 : ℝ) * t - 1 = 1 := congrArg Subtype.val ht
      exact Or.inr (Or.inl ⟨Subtype.ext (by change (s : ℝ) = 0; linarith),
        Subtype.ext (by change (t : ℝ) = 1; linarith)⟩)
    · have hs' : (2 : ℝ) * s = 1 := congrArg Subtype.val hs
      have ht' : (2 : ℝ) * t - 1 = 0 := congrArg Subtype.val ht
      exact Or.inl (Subtype.ext (show (s : ℝ) = t by linarith))
  · rcases hmeet hst.symm with ⟨ht, hs⟩ | ⟨ht, hs⟩
    · have ht' : (2 : ℝ) * t = 0 := congrArg Subtype.val ht
      have hs' : (2 : ℝ) * s - 1 = 1 := congrArg Subtype.val hs
      exact Or.inr (Or.inr ⟨Subtype.ext (by change (s : ℝ) = 1; linarith),
        Subtype.ext (by change (t : ℝ) = 0; linarith)⟩)
    · have ht' : (2 : ℝ) * t = 1 := congrArg Subtype.val ht
      have hs' : (2 : ℝ) * s - 1 = 0 := congrArg Subtype.val hs
      exact Or.inl (Subtype.ext (show (s : ℝ) = t by linarith))
  · have h := congrArg Subtype.val (hη hst)
    exact Or.inl (Subtype.ext (show (s : ℝ) = t by linarith))

end

end TopComb.Planar
