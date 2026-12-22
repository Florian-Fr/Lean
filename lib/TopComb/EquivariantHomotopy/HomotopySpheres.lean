module

public import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead
public import PaperLib.Topology.Dimension.NobelingPontryagin

/-!
# Dimensions of homotopy spheres

In tom Dieck, *Transformation Groups*, II(10.1)–(10.3), a dimension function
takes the value n on a fixed space of homotopy type Sⁿ⁻¹. This includes the
empty fixed space and the zero-sphere. Sharpness of sphere connectivity gives
uniqueness without any hypothesis on the ambient group action.
-/

@[expose] public section

namespace TopComb.HomotopySphere

open TopologicalSpace ContinuousMap

/-- The unit sphere in dimension n, empty when n is zero. -/
abbrev Model (n : ℕ) := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- Homotopy type of an (n − 1)-sphere. -/
def HasIndex (X : Type*) [TopologicalSpace X] (n : ℕ) : Prop :=
  Nonempty (HomotopyEquiv X (Model n))

theorem empty_model : IsEmpty (Model 0) := by
  refine ⟨fun x => ?_⟩
  have he := mem_sphere_zero_iff_norm.mp x.property
  rw [Subsingleton.elim x.val 0, norm_zero] at he
  exact zero_ne_one he

theorem nonempty_model (n : ℕ) : Nonempty (Model (n + 1)) :=
  (NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin (n + 1)))
    (x := 0)).mpr zero_le_one |>.coe_sort

private theorem index_le {m n : ℕ} (e : HomotopyEquiv (Model m) (Model n)) : m ≤ n := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ m =>
    cases n with
    | zero =>
      obtain ⟨x⟩ := nonempty_model m
      exact (empty_model.false (e x)).elim
    | succ n =>
      by_contra! h
      have hh : IsNConnected n (Model (m + 1)) := by
        cases m with
        | zero => omega
        | succ m => exact (isNConnected_sphere m).mono (by omega)
      have hk := e.isNConnected_space_iff.mp hh
      cases n with
      | zero => exact not_isNConnected_zero_sphere_zero hk
      | succ n => exact not_isNConnected_succ_sphere n hk

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {m n : ℕ}

/-- Homotopy-equivalent spheres have the same dimension, including S⁻¹ and S⁰. -/
theorem index_eq (e : HomotopyEquiv (Model m) (Model n)) : m = n :=
  Nat.le_antisymm (index_le e) (index_le e.symm)

/-- A homotopy sphere has a unique index. -/
theorem HasIndex.unique (hm : HasIndex X m) (hn : HasIndex X n) : m = n :=
  index_eq (hm.some.symm.trans hn.some)

/-- Homotopy equivalence preserves the sphere index. -/
theorem HasIndex.congr (hm : HasIndex X m) (hn : HasIndex Y n)
    (e : HomotopyEquiv X Y) : m = n :=
  hm.unique ⟨e.trans hn.some⟩

/-- The index zero characterizes emptiness among homotopy spheres. -/
theorem HasIndex.zero_iff (h : HasIndex X n) : n = 0 ↔ IsEmpty X := by
  obtain ⟨e⟩ := h
  cases n with
  | zero => exact iff_of_true rfl ⟨fun x => empty_model.false (e x)⟩
  | succ n =>
    obtain ⟨x⟩ := nonempty_model n
    exact iff_of_false (Nat.succ_ne_zero n) (fun hh => hh.false (e.symm x))

/-- The dimension equality required in II(10.1)(iv), with the value bottom
for the empty space in the covering dimension convention. -/
def HasExpectedDimension (X : Type*) [TopologicalSpace X] : ℕ → Prop
  | 0 => IsEmpty X
  | n + 1 => coveringDim X = n

theorem expected_dimension (e : X ≃ₜ Model n) : HasExpectedDimension X n := by
  cases n with
  | zero => exact ⟨fun x => empty_model.false (e x)⟩
  | succ n => exact e.coveringDim_congr.trans (coveringDim_sphere n)

end TopComb.HomotopySphere
