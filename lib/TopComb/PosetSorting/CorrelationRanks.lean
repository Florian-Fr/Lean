module

public import TopComb.PosetSorting.CorrelationAvoidance

/-!
# The labels at the first two ranks

For an extension with first two elements x and y, the associated ordered pair
of minimal elements is (x,y) if y is minimal and (x,x) otherwise.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace TopComb.PosetSorting

variable {X : Type*}

/-- Minimality for a reflexive partial order. -/
def IsMin (r : X → X → Prop) (x : X) : Prop := ∀ z, r z x → z = x

variable [Fintype X] [Nonempty X] {s : X → X → Prop}

/-- The element at a given position. Its value outside the list of positions
of the ordering is arbitrary. -/
def rankAt (s : X → X → Prop) (i : ℕ) : X :=
  if h : ∃ x, position s x = i then h.choose else Classical.arbitrary X

theorem position_rankAt [IsLinearOrder X s] {i : ℕ} (hi : i ∈ Icc 1 (Fintype.card X)) :
    position s (rankAt s i) = i := by
  have hex : ∃ a, position s a = i := by
    obtain ⟨e,rfl⟩ := exists_eq_ofEquiv rfl s
    rw [mem_Icc] at hi
    let j : Fin (Fintype.card X) := ⟨i-1, by omega⟩
    exact ⟨e.symm j, by rw [position_ofEquiv,e.apply_symm_apply]; exact Nat.sub_add_cancel hi.1⟩
  simp only [rankAt, hex, ↓reduceDIte]
  exact hex.choose_spec

theorem rankAt_position [IsLinearOrder X s] (a : X) : rankAt s (position s a) = a :=
  position_injective s (position_rankAt (position_mem_Icc a))

/-- The minimal element represented by the second position. -/
def nextMin (r s : X → X → Prop) : X :=
  if IsMin r (rankAt s 2) then rankAt s 2 else rankAt s 1

theorem rankAt_one_min {r : X → X → Prop} (hs : s ∈ linearExtensions r) :
    IsMin r (rankAt s 1) := by
  obtain ⟨hs,he⟩ := mem_linearExtensions.mp hs
  intro z hz
  by_contra h
  have h1 := position_rankAt (s := s) (mem_Icc.mpr ⟨le_rfl,Fintype.card_pos⟩)
  have h2 := (mem_Icc.mp (position_mem_Icc (s := s) z)).1
  have h3 := position_add_one_le (he _ _ hz) h
  omega

theorem hits_iff_mem [IsLinearOrder X s] (A : Finset X) {i : ℕ}
    (hi : i ∈ Icc 1 (Fintype.card X)) : Hits s A i ↔ rankAt s i ∈ A := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    rwa [rankAt_position]
  · exact fun h => ⟨_,h,position_rankAt hi⟩

end TopComb.PosetSorting
