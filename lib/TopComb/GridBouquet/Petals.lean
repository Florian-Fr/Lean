module

public import TauCeti.Topology.WedgeSum
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Petals of the rectangular grid bouquet

Each parameter interval covers its summand and identifies only the two
endpoints. The extra wedge point handles the grid with no cycles.
-/

@[expose] public section

noncomputable section

open unitInterval TauCeti Real

namespace TopComb.GridBouquet

/-- A circle for each surviving edge. -/
abbrev Bouquet (α : Type) := WedgeSum fun _ : α => (1 : Circle)

variable {α : Type}

/-- The positive parametrization of one circle. -/
def turn : C(I, Circle) :=
  ⟨fun t => Circle.exp (2 * π * (t : ℝ)),
    Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)⟩

/-- The circle traversed by a non-tree grid edge. -/
def petal (i : α) : C(I, Bouquet α) :=
  (WedgeSum.incl (fun _ : α => (1 : Circle)) i).comp turn

theorem turn_inj {s t : I} (hs : s ≠ 1) (ht : t ≠ 1) (h : turn s = turn t) : s = t := by
  have hr (v : I) (hv : v ≠ 1) : 2 * π * (v : ℝ) ∈ Set.Ico 0 (2 * π) := by
    refine ⟨mul_nonneg two_pi_pos.le v.property.1,?_⟩
    exact mul_lt_of_lt_one_right two_pi_pos
      (v.property.2.lt_of_ne (fun e => hv (Subtype.ext e)))
  have he := Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by rw [sub_zero])
    (hr s hs) (hr t ht) h
  exact Subtype.ext (mul_left_cancel₀ two_pi_pos.ne' he)

theorem turn_onto (z : Circle) : ∃ t : I, turn t = z := by
  have hu : Circle.exp '' Set.Icc 0 (2 * π) = Set.univ := by
    rw [show 2 * π = 0 + 2 * π from (zero_add _).symm,
      Circle.periodic_exp.image_Icc two_pi_pos]
    exact Circle.exp_surjective.range_eq
  obtain ⟨x,hx,rfl⟩ := hu.symm.subset (Set.mem_univ z)
  refine ⟨⟨x / (2 * π),div_nonneg hx.1 two_pi_pos.le,
    (div_le_one two_pi_pos).mpr hx.2⟩,?_⟩
  change Circle.exp (2 * π * (x / (2 * π))) = _
  rw [mul_div_cancel₀ _ two_pi_pos.ne']

theorem petal_base (i : α) (t : I) : petal i t = WedgeSum.base _ ↔ t = 0 ∨ t = 1 := by
  change WedgeSum.incl (fun _ : α => (1 : Circle)) i (turn t) = _ ↔ _
  rw [WedgeSum.incl_eq_base_iff]
  have h₀ : turn 0 = 1 := by simp [turn]
  have h₁ : turn 1 = 1 := by simp [turn]
  constructor
  · intro h
    by_cases ht : t = 1
    · exact .inr ht
    exact .inl (turn_inj ht zero_ne_one (h.trans h₀.symm))
  rintro (rfl|rfl)
  · exact h₀
  exact h₁

theorem petal_sep {i j : α} {s t : I} (h : petal i s = petal j t)
    (hn : petal i s ≠ WedgeSum.base _) : i = j ∧ s = t := by
  have hs : s ≠ 1 := fun e => hn ((petal_base _ _).mpr (.inr e))
  have ht : t ≠ 1 := fun e => hn (h.trans ((petal_base _ _).mpr (.inr e)))
  change WedgeSum.incl (fun _ : α => (1 : Circle)) i (turn s) =
    WedgeSum.incl (fun _ : α => (1 : Circle)) j (turn t) at h
  rcases WedgeSum.incl_eq_incl_iff.mp h with h|h
  · exact (hn (WedgeSum.incl_eq_base_iff.mpr h.1)).elim
  obtain ⟨hi,he⟩ := Sigma.mk.inj h
  exact ⟨hi,turn_inj hs ht (eq_of_heq he)⟩

theorem petal_onto (z : Bouquet α) :
    z = WedgeSum.base _ ∨ ∃ (i : α) (t : I), petal i t = z := by
  induction z using WedgeSum.ind with
  | base => exact .inl rfl
  | incl i y =>
    obtain ⟨t,rfl⟩ := turn_onto y
    exact .inr ⟨i,t,rfl⟩

end TopComb.GridBouquet
