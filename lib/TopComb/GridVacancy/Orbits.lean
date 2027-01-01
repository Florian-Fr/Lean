module

public import TopComb.GridVacancy.Duality

/-!
# The topological complement homeomorphism

The orbit space has the quotient topology. Compactness identifies it
with the profile image, where the complement operation is continuous.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex Finset
open scoped Classical

namespace TopComb.GridVacancy

variable {V : Type} {K : AbstractSimplicialComplex V} {α : Type} {n m : ℕ}

/-- Permuting the points of a configuration with prescribed restrictions. -/
def rel (P : (Fin n → K.Realization) → Prop) : Setoid {f // P f} where
  r x y := ∃ σ : Equiv.Perm (Fin n), ∀ i, x.val i = y.val (σ i)
  iseqv := {
    refl := fun _ => ⟨Equiv.refl _,fun _ => rfl⟩
    symm := by
      rintro _ _ ⟨e,h⟩
      exact ⟨e.symm,fun i => by rw [h,e.apply_symm_apply]⟩
    trans := by
      rintro _ _ _ ⟨e,h⟩ ⟨d,g⟩
      exact ⟨e.trans d,fun i => (h i).trans (g _)⟩ }

/-- Unordered configurations with disjoint closed carriers. -/
abbrev UD (K : AbstractSimplicialComplex V) (n : ℕ) :=
  Quotient (rel (n:=n) (K:=K) fun f => ∀ i j, i ≠ j → ∀ v,
    (f i).val v = 0 ∨ (f j).val v = 0)

/-- Record the profile of an unordered configuration. -/
def record (K : AbstractSimplicialComplex V) (n : ℕ) : UD K n → ↥(Image K n) :=
  Quotient.lift (fun x : Layout K (Fin n) => ⟨profile x,x,rfl⟩)
    (fun x y he => Subtype.ext (permute x y he.choose he.choose_spec))

theorem record_bijective : Function.Bijective (record K n) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y (fun a b he => Quotient.sound ?_)
    exact orbit a b (congrArg Subtype.val he)
  rintro ⟨_,x,rfl⟩
  exact ⟨Quotient.mk _ x,rfl⟩

variable [Fintype V]

/-- A concrete Euclidean model for unordered graph configurations. -/
def model (K : AbstractSimplicialComplex V) (n : ℕ) : UD K n ≃ₜ ↥(Image K n) := by
  letI : CompactSpace (Layout K (Fin n)) := compact
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ record_bijective)
    (continuous_quot_lift _ (continuous_profile.subtype_mk _))

/-- Proposition 3.3, on the underlying topological spaces. -/
def duality (h : Thin K) (hc : n+m = Fintype.card V) : UD K n ≃ₜ UD K m :=
  (model K n).trans ((exchange h hc).trans (model K m).symm)

end TopComb.GridVacancy
