module

public import TopComb.PersistentVolume.Volume
public import TopComb.PersistentVolume.OneNorm

/-!
# Linear programming for persistent volumes

The system here includes every constraint in Definition 2 of arXiv:1712.05103. For a pair
over the optimization field, the birth coefficient is fixed by the linear equations. The
sum of absolute values therefore attains a minimum over persistent volumes. The linear
program comes with dual certificates, also over the rational numbers.
-/

@[expose] public section

noncomputable section

open Finsupp TauCeti TauCeti.OrderedSimplicialChain
open scoped Classical

namespace TopComb.PersistentVolume.Filtration

variable {V P : Type*} [LinearOrder V] [LinearOrder P] {K : AbstractSimplicialComplex V}
  (X : Filtration K P) (F : Type*) [Field F] {q : ℕ}
  (b : K.RealizationCell q) (d : K.RealizationCell (q + 1))

/-- Row indices. Outside the open interval, fix each coefficient of the volume. Inside it,
impose a zero boundary coefficient. -/
abbrev Row :=
  {a : K.RealizationCell (q + 1) // ¬ (X.time b < X.time a ∧ X.time a < X.time d)} ⊕
  {a : K.RealizationCell q // X.time b < X.time a ∧ X.time a < X.time d}

/-- The coefficient and boundary rows of the volume constraints. -/
def equations : OrderedSimplicialChain K F (q + 1) →ₗ[F] (X.Row b d → F) where
  toFun z := Sum.elim (fun a ↦ z a.val) (fun a ↦ boundary F q z a.val)
  map_add' x y := by ext a; cases a <;> simp
  map_smul' a x := by ext j; cases j <;> simp

/-- Right hand side, one on the death simplex and zero elsewhere. -/
def rhs : X.Row b d → F := Sum.elim (fun a ↦ single d 1 a.val) 0

variable {X F b d} {z : OrderedSimplicialChain K F (q + 1)}

/-- The rows of the linear system express (10) and (11) of arXiv:1712.05103. -/
theorem equations_iff :
    X.equations F b d z = X.rhs F b d ↔ X.SatisfiesEquations b d z := by
  constructor
  · intro h
    refine ⟨⟨z - single d 1, (mem_supported' F _).2 ?_, (add_sub_cancel _ _).symm⟩, ?_⟩
    · intro a ha
      rw [Finsupp.sub_apply, sub_eq_zero]
      exact congrFun h (.inl ⟨a, ha⟩)
    · intro a ha hd
      exact congrFun h (.inr ⟨a, ha, hd⟩)
  · intro h
    ext j
    cases j with
    | inl a =>
      obtain ⟨w, hw, rfl⟩ := h.support
      change (single d (1 : F) + w) a.val = single d (1 : F) a.val
      rw [Finsupp.add_apply, (mem_supported' F _).1 hw a.val a.property, add_zero]
    | inr a => exact h.vanish _ a.property.1 a.property.2

/-- For a finite interval the linear system characterizes the persistent volumes, including
the nonzero birth coefficient of (12) of arXiv:1712.05103. -/
theorem Paired.equations_iff_isVolume (h : X.Paired F b d) :
    X.equations F b d z = X.rhs F b d ↔ X.IsVolume b d z :=
  equations_iff.trans h.isVolume_iff.symm

variable [Fintype V] [LinearOrder F] [IsStrictOrderedRing F]

/-- Any dual certificate for a feasible persistent volume proves optimality for the sum of
absolute values. -/
theorem Paired.minimal_of_certificate (h : X.Paired F b d)
    {y : X.Row b d ⊕ X.Row b d → F}
    (hy : OneNorm.Certifies (X.equations F b d) (X.rhs F b d) z y) :
    X.IsVolume b d z ∧ ∀ w : OrderedSimplicialChain K F (q + 1),
      X.IsVolume b d w → OneNorm.cost z ≤ OneNorm.cost w :=
  ⟨h.equations_iff_isVolume.1 hy.1, fun _ hw ↦ hy.minimal (h.equations_iff_isVolume.2 hw)⟩

/-- Attainment and a dual certificate for the ℓ¹ objective of Section 4.1 of
arXiv:1712.05103, with the rows of Definition 2 over the field of the pairing. -/
theorem Paired.exists_oneNorm_minimum (h : X.Paired F b d) :
    ∃ z : OrderedSimplicialChain K F (q + 1), X.IsVolume b d z ∧
      (∀ w : OrderedSimplicialChain K F (q + 1),
        X.IsVolume b d w → OneNorm.cost z ≤ OneNorm.cost w) ∧
      ∃ y, OneNorm.Certifies (X.equations F b d) (X.rhs F b d) z y := by
  obtain ⟨z₀, hz₀⟩ := h.exists_volume
  obtain ⟨z, y, hy⟩ := OneNorm.exists_certificate ⟨z₀, h.equations_iff_isVolume.2 hz₀⟩
  obtain ⟨hz, hmin⟩ := h.minimal_of_certificate hy
  exact ⟨z, hz, hmin, y, hy⟩

end TopComb.PersistentVolume.Filtration
