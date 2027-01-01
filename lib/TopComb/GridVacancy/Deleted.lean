module

public import TopComb.GridVacancy.Pairs
public import TopComb.SquareSnap.Quotient

/-!
# The deleted product and the unordered configuration space

On a finite simplicial complex a pair of distinct points can be
separated into disjoint carriers equivariantly, without subdivision.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex Finset
open scoped Classical

namespace TopComb.GridVacancy

variable {V : Type} {K : AbstractSimplicialComplex V} {α : Type} {n m : ℕ}

open unitInterval ContinuousMap TopComb.SquareSnap

/-- Unordered configurations of two distinct points. -/
abbrev UTwo (K : AbstractSimplicialComplex V) :=
  Quotient (rel (n:=2) (K:=K) Function.Injective)

variable [Fintype V]

theorem disjoint_step (x : Two K) (i j : Fin 2) (h : i ≠ j) (v : V) :
    (step x 0 i).val v = 0 ∨ (step x 0 j).val v = 0 := by
  rw [step_apply,step_apply,swap_eq h,swap_eq h.symm]
  rcases le_total ((x.val i).val v) ((x.val j).val v) with he|he
  · left
    simp [blend,absent he]
  right
  simp [blend,absent he]

/-- Normalize the disjoint parts of the two points. -/
def reducePair (K : AbstractSimplicialComplex V) :
    C(Two K, Layout K (Fin 2)) :=
  ⟨fun x => ⟨step x 0,disjoint_step x⟩,by
    apply Continuous.subtype_mk
    exact (continuous_pi step_continuous).comp (continuous_const.prodMk continuous_id)⟩

theorem step_perm (x y : Two K) (t : I) (e : Equiv.Perm (Fin 2))
    (he : ∀ i, x.val i = y.val (e i)) (i : Fin 2) :
    step x t i = step y t (e i) := by
  apply Subtype.ext
  apply Finsupp.ext
  intro v
  rw [step_apply,step_apply,he,he,swap_perm]

/-- Homotopy from separation to the original pair. -/
def motion (K : AbstractSimplicialComplex V) :
    ((includePair K).comp (reducePair K)).Homotopy (ContinuousMap.id _) where
  toFun u := ⟨step u.2 u.1,step_inj u.2 u.1⟩
  continuous_toFun := (continuous_pi step_continuous).subtype_mk _
  map_zero_left _ := rfl
  map_one_left x := Subtype.ext (funext fun i => Subtype.ext (Finsupp.ext fun v => by
    change (step x 1 i).val v = (x.val i).val v
    rw [step_apply]
    simp [blend]))

/-- Abrams comparison for two unordered particles, in simplicial coordinates. -/
def deleted (K : AbstractSimplicialComplex V) : UD K 2 ≃ₕ UTwo K where
  toFun := descend (includePair K) fun _ _ h => h
  invFun := descend (reducePair K) (by
    rintro x y ⟨e,he⟩
    exact ⟨e,step_perm x y 0 e he⟩)
  left_inv := by
    apply (show ∀ {f g : C(UD K 2,UD K 2)}, f = g → Homotopic f g from
      fun {_ _} e => e ▸ Homotopic.refl _)
    apply ContinuousMap.ext
    rintro ⟨x⟩
    exact congrArg (Quotient.mk _) (show reducePair K (includePair K x) = x from
      Subtype.ext (funext (fixed x 0)))
  right_inv := by
    refine ⟨descendMotion _ _ _ _ (motion K) ?_⟩
    rintro t x y ⟨e,he⟩
    exact ⟨e,step_perm x y t e he⟩

end TopComb.GridVacancy
