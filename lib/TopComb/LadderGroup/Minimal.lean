module

public import TopComb.LadderGroup.Reduction
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic

/-!
# Minimum number of generators from characters

Assignments constant on each column satisfy (16) in every commutative
group. Counting characters with values in the group of order two gives
minimality even at the two widths excluded from the RAAG theorem.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace TopComb.LadderGroup

open SquareBraids

variable {p n : ℕ} {C : Type*} [CommGroup C]

/-- Column weights indexed from zero. -/
def weight (w : Fin (n-1) → C) (_a b : ℕ) : C :=
  if h : b-1 < n-1 then w ⟨b-1,h⟩ else 1

theorem weight_unified (p : ℕ) (w : Fin (n-1) → C) : Unified p n (weight w) := by
  intro r s t u v _
  rw [mul_inv_cancel_comm]
  rfl

/-- A character specified by the weights of the preferred family. -/
def character (p : ℕ) (w : Fin (n-1) → C) : Ladder p n →* C :=
  evaluate (weight_unified p w)

theorem character_preferred (hw : n ≤ p ∨ n+3 ≤ 2*p) (w : Fin (n-1) → C)
    (i : Fin (n-1)) :
    character p w (preferred p n ⟨i.val+1,by omega,i.isLt⟩) = w i := by
  have hb := allowed_base hw (show 1 ≤ i.val+1 by omega) i.isLt
  rw [preferred,base,character,evaluate_apply _ hb,weight,Nat.add_sub_cancel,dite_eq_left i.isLt]

theorem character_injective (hw : n ≤ p ∨ n+3 ≤ 2*p) :
    Function.Injective (character (n := n) (C := C) p) := by
  intro w w' h
  funext i
  rw [← character_preferred hw w i,← character_preferred hw w' i,h]

/-- The lower bound in Proposition 6.2, for any finite generating family. -/
theorem minimum_size {ι : Type*} [Fintype ι] (hw : n ≤ p ∨ n+3 ≤ 2*p)
    (f : ι → Ladder p n) (hf : Subgroup.closure (Set.range f) = ⊤) :
    n-1 ≤ Fintype.card ι := by
  let C := Multiplicative (ZMod 2)
  let : Fintype C := Fintype.ofEquiv (ZMod 2) Multiplicative.ofAdd
  have hc : Fintype.card C = 2 :=
    (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card 2)
  let E (w : Fin (n-1) → C) (i : ι) := character p w (f i)
  have hi : Function.Injective E := by
    intro w w' he
    apply character_injective hw
    exact MonoidHom.eq_of_eqOn_dense hf (Set.forall_mem_range.mpr (congrFun he))
  have h := Fintype.card_le_of_injective E hi
  rw [Fintype.card_fun,Fintype.card_fun,hc,Fintype.card_fin] at h
  exact (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp h

/-- The preferred family has n−1 entries and no smaller generating family exists. -/
theorem minimality (hn : n+3 ≤ 2*p) :
    Subgroup.closure (Set.range (preferred p n)) = ⊤ ∧
    ∀ (m : ℕ) (f : Fin m → Ladder p n), Subgroup.closure (Set.range f) = ⊤ → n-1 ≤ m := by
  refine ⟨generation_eq hn,?_⟩
  intro m f hf
  simpa using minimum_size (Or.inr hn) f hf

end TopComb.LadderGroup
