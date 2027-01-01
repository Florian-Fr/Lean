module

public import TopComb.LadderGroup.Indexed
public import TopComb.LadderGroup.TwoHoles

/-!
# Saturated slots on a ladder with two vacancies

At width k+3 and n = 2k+4 each generator has a deficit of one
in exactly one of the three intervals of blocked vertices. A pair
of deleted edges forces all five intervals to be saturated.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace TopComb.LadderGroup

open Letter

variable {k : ℕ}

/-- The marks corresponding to a, b, c and the exceptional b₁ in Figure 9. -/
def pack : Letter k → Mark (k+3) (2*k+4)
  | first => ⟨1,0,2*k+3,0,by unfold Level; omega⟩
  | a j => ⟨j.val+2,j.val,2*(k+1-j.val),j.val+1,by unfold Level; omega⟩
  | b i => ⟨i.val+2,i.val+1,2*(k-i.val)+1,i.val+1,by unfold Level; omega⟩
  | c j => ⟨j.val+2,j.val+1,2*(k+1-j.val),j.val,by unfold Level; omega⟩

/-- Read the missing vertex from the two outer intervals. -/
def unpack (z : Mark (k+3) (2*k+4)) : Letter k :=
  if h : 2 ≤ z.i ∧ z.i ≤ k+2 then
    let j : Fin (k+1) := ⟨z.i-2,by omega⟩
    if z.a < z.i-1 then a j else if z.c < z.i-1 then c j else b j
  else first

theorem unpack_pack (l : Letter k) : unpack (pack l) = l := by
  cases l <;> simp [pack,unpack] <;> omega

theorem pack_unpack (z : Mark (k+3) (2*k+4)) : pack (unpack z) = z := by
  obtain ⟨i,r,s,t,h⟩ := z
  have hh := h
  unfold Level at hh
  dsimp only [unpack]
  split
  · split
    · simp [pack]; omega
    split <;> simp [pack] <;> omega
  simp [pack]
  omega

/-- The correspondence between the alphabet of (11) and the one in (12). -/
def packing (k : ℕ) : Letter k ≃ Mark (k+3) (2*k+4) :=
  ⟨pack,unpack,unpack_pack,pack_unpack⟩

/-- Label of the outer edge, indexed from zero. -/
def outer (i : Fin (k+2)) : Letter k := Fin.cases first b i

theorem outer_mark (i : Fin (k+2)) :
    pack (outer i) = ⟨i.val+1,i.val,2*(k+1-i.val)+1,i.val,by unfold Level; omega⟩ := by
  cases i using Fin.cases with
  | zero => simp [outer,pack]; omega
  | succ j => simp [outer,pack]

theorem squares_iff {w : FreeGroup (Letter k)} :
    w ∈ squares k ↔ ∃ (i : Fin (k+2)) (j : Fin (k+1)), i.val ≤ j.val ∧
      w = squareWord (outer i) j := by
  constructor
  · rintro ⟨j,h | ⟨i,hij,h⟩⟩
    · exact ⟨0,j,Nat.zero_le _,h⟩
    exact ⟨i.succ,j,hij,h⟩
  rintro ⟨i,j,hij,rfl⟩
  refine ⟨j,?_⟩
  cases i using Fin.cases with
  | zero => exact Or.inl rfl
  | succ i => exact Or.inr ⟨i,hij,rfl⟩

theorem pair_saturated {i j r s t u v : ℕ} :
    Pairing (k+3) (2*k+4) i j r s t u v ↔
    1 ≤ i ∧ i < j ∧ j ≤ k+2 ∧ r = i-1 ∧ s = j-i-1 ∧ t = 2*(k+3-j) ∧
      u = j-i-1 ∧ v = i-1 := by
  unfold Pairing
  omega

theorem no_adjacent {i a b c : ℕ} (h : Level (k+3) (2*k+4) i a b c) :
    ¬Level (k+3) (2*k+4) (i+1) a b c := by
  unfold Level at *
  omega

theorem no_terminal {i a c : ℕ} : ¬Level (k+3) (2*k+4) i a 0 c := by
  unfold Level
  omega

end TopComb.LadderGroup
