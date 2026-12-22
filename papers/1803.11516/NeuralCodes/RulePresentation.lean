module

public import NeuralCodes.Rule
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype

/-!
# A group presentation for affine rules

The letters `a` and `z` record translation and a marker. There is one letter for
each state and each rule. The three families of rule relations, together with one
commutation relation for each stopping state, present a group admitting a homomorphism
to every model of the rules.
-/

@[expose] public section

namespace NeuralCodes.Counter

/-- Translation, marker, state and rule letters. -/
inductive Gen (Q E : Type)
  | a
  | z
  | q (i : Q)
  | t (e : E)
  deriving Fintype, DecidableEq

variable {Q E : Type}

local notation "F" => FreeGroup.of (α := Gen Q E)

def shiftRel (R : E → Rule Q) (e : E) : FreeGroup (Gen Q E) :=
  (F (.t e) * F .a ^ (R e).m) * (F .a ^ (R e).n * F (.t e))⁻¹

def stateRel (R : E → Rule Q) (e : E) : FreeGroup (Gen Q E) :=
  (F (.t e) * lamp (F .a) (F (.q (R e).src)) (R e).r) *
    (lamp (F .a) (F (.q (R e).dst)) (R e).s * F (.t e))⁻¹

def markRel (e : E) : FreeGroup (Gen Q E) :=
  (F (.t e) * F .z) * (F .z * F (.t e))⁻¹

def stopRel (i : Q) : FreeGroup (Gen Q E) :=
  (F (.q i) * F .z) * (F .z * F (.q i))⁻¹

/-- Relators of the affine rule presentation. -/
def rels (R : E → Rule Q) (H : Set Q) : Set (FreeGroup (Gen Q E)) :=
  Set.range (shiftRel R) ∪ Set.range (stateRel R) ∪ Set.range markRel ∪ stopRel '' H

theorem rels_finite [Finite Q] [Finite E] (R : E → Rule Q) (H : Set Q) :
    (rels R H).Finite :=
  (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union
    ((Set.toFinite H).image _)

/-- The presented group with the images of its generators. -/
def standard (R : E → Rule Q) (H : Set Q) : Model R H (PresentedGroup (rels R H)) where
  a := PresentedGroup.of .a
  z := PresentedGroup.of .z
  q i := PresentedGroup.of (.q i)
  t e := PresentedGroup.of (.t e)
  shift e := by
    have h : shiftRel R e ∈ rels R H := .inl (.inl (.inl ⟨e, rfl⟩))
    simpa only [shiftRel, map_mul, map_inv, map_pow, mul_inv_eq_one, PresentedGroup.of]
      using PresentedGroup.one_of_mem h
  state e := by
    have h : stateRel R e ∈ rels R H := .inl (.inl (.inr ⟨e, rfl⟩))
    simpa only [stateRel, lamp, map_mul, map_inv, map_zpow, mul_inv_eq_one, PresentedGroup.of]
      using PresentedGroup.one_of_mem h
  mark e := by
    have h : markRel e ∈ rels R H := .inl (.inr ⟨e, rfl⟩)
    simpa only [markRel, map_mul, map_inv, mul_inv_eq_one, PresentedGroup.of]
      using PresentedGroup.one_of_mem h
  stop i hi := by
    have h : stopRel i ∈ rels R H := .inr ⟨i, hi, rfl⟩
    simpa only [stopRel, map_mul, map_inv, mul_inv_eq_one, PresentedGroup.of]
      using PresentedGroup.one_of_mem h

variable {R : E → Rule Q} {H : Set Q} {G : Type} [Group G]

/-- Interpret the generators of the affine rule presentation in a model. -/
def Model.eval (M : Model R H G) : Gen Q E → G
  | .a => M.a
  | .z => M.z
  | .q i => M.q i
  | .t e => M.t e

private theorem Model.eval_rels (M : Model R H G) :
    ∀ r ∈ rels R H, FreeGroup.lift M.eval r = 1 := by
  rintro r (((⟨e, rfl⟩ | ⟨e, rfl⟩) | ⟨e, rfl⟩) | ⟨i, hi, rfl⟩)
  · simpa only [shiftRel, map_mul, map_pow, map_inv, FreeGroup.lift_apply_of,
      mul_inv_eq_one, eval] using M.shift e
  · simpa only [stateRel, lamp, map_mul, map_zpow, map_inv, FreeGroup.lift_apply_of,
      mul_inv_eq_one, eval] using M.state e
  · simpa only [markRel, map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one, eval]
      using M.mark e
  · simpa only [stopRel, map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one, eval]
      using M.stop i hi

/-- Every model receives a homomorphism from the standard model preserving the
translation, marker and state letters. -/
theorem represent (M : Model R H G) :
    ∃ f : PresentedGroup (rels R H) →* G,
      f (standard R H).a = M.a ∧ f (standard R H).z = M.z ∧
      ∀ i, f ((standard R H).q i) = M.q i :=
  ⟨PresentedGroup.toGroup M.eval_rels, PresentedGroup.toGroup.of M.eval_rels,
    PresentedGroup.toGroup.of M.eval_rels, fun _ => PresentedGroup.toGroup.of M.eval_rels⟩

end NeuralCodes.Counter
