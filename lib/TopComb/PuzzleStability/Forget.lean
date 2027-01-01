module

public import TopComb.PuzzleStability.Extension

/-!
# The point space with rightmost labels

Forgetting the ordered rightmost labels is a homotopy equivalence.
The homotopy takes place over the free configuration space.
-/

@[expose] public section

noncomputable section

open Finset unitInterval ContinuousMap

namespace TopComb.PuzzleStability

variable {n w h : ℕ}

variable {m : ℕ} (l : Fin m ↪ Fin n)

theorem shift_one (p : MarkedPoints l) : shift l p 1 = p.val.val := by
  funext i
  simp [shift,segment,blend]

theorem shift_zero (p : MarkedPoints l) : shift l p 0 = extend l (forget l p) := by
  funext i
  simp [shift,segment,blend]

theorem shift_injective (p : MarkedPoints l) (t : I) : Function.Injective (shift l p t) := by
  by_cases ht : t.val = 1
  · rw [show t = 1 from Subtype.ext ht,shift_one]
    exact p.val.property
  intro x y he
  rcases labels l x with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases labels l y with ⟨j,rfl⟩|⟨j,rfl⟩
  · rcases lt_trichotomy i j with h|rfl|h
    · exact absurd (congrArg Prod.snd he.symm) ((shift_right l p t).2 i j h).ne
    · rfl
    exact absurd (congrArg Prod.snd he) ((shift_right l p t).2 j i h).ne
  · exact absurd he.symm (apart l p t ht j i)
  · exact absurd he (apart l p t ht i j)
  rw [shift_free,shift_free] at he
  exact p.val.property he

theorem shift_continuous : Continuous (fun x : I × MarkedPoints l => shift l x.2 x.1) := by
  have h₁ (i : Fin n) :
      Continuous (fun x : I × MarkedPoints l => extend l (forget l x.2) i) :=
    (continuous_apply i).comp
      ((extend_continuous l).comp ((forget l).continuous.comp continuous_snd))
  have h₂ (i : Fin n) :
      Continuous (fun x : I × MarkedPoints l => x.2.val.val i) :=
    (continuous_apply i).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have ht : Continuous (fun x : I × MarkedPoints l => x.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hs : Continuous (fun x : I × MarkedPoints l => 1 - x.1.val) := continuous_const.sub ht
  exact continuous_pi fun i =>
    ((hs.mul (h₁ i).fst).add (ht.mul (h₂ i).fst)).prodMk
      ((hs.mul (h₁ i).snd).add (ht.mul (h₂ i).snd))

/-- Proposition 2.13. Forgetting the marked positions is the forward map. -/
def forgetEquiv : MarkedPoints l ≃ₕ Points (n-m) where
  toFun := forget l
  invFun := insertMarks l
  left_inv := ⟨{
    toFun := fun ⟨t,p⟩ => ⟨⟨_,shift_injective l p t⟩,shift_right l p t⟩
    continuous_toFun := ((shift_continuous l).subtype_mk _).subtype_mk _
    map_zero_left := fun p => Subtype.ext (Subtype.ext (shift_zero l p))
    map_one_left := fun p => Subtype.ext (Subtype.ext (shift_one l p)) }⟩
  right_inv := ⟨{
    toFun := fun u => u.2
    continuous_toFun := continuous_snd
    map_zero_left := fun p => (forget_insert l p).symm
    map_one_left := fun _ => rfl }⟩

/-- Propositions 2.12 and 2.13 for square configurations. -/
def freeEquiv (hw : n ≤ w) (hh : n ≤ h) : MarkedBoard l w h ≃ₕ Points (n-m) :=
  (markedEquiv l hw hh).trans (forgetEquiv l)

end TopComb.PuzzleStability
