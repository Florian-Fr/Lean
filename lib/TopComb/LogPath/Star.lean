module

public import TopComb.LogPath.Minimal

/-!
# A star with long path columns

The star of Figure 15 of arXiv:2512.08652v2 is used for Proposition 3.
For `k = n + 2`, there are `k` leaves, `k` singly supported leaf vertices,
a hub with `k` births, and `k` spokes each with two births. The two
spoke grades force the opposite ends of the hub staircase.
-/

@[expose] public section

noncomputable section

open TopComb.PathResolution
open TopComb.BigradedReduction (Grade)

namespace TopComb.LogPath.Star

/-- Index set shared by leaves, spokes and hub grades. -/
abbrev Index (n : ℕ) := Fin (n+2)
/-- Cells of the star, with the hub represented by none. -/
abbrev Cell (n : ℕ) := Option (Bool × Index n)

variable {n : ℕ}

/-- The outer vertex of a spoke. -/
def leaf (i : Index n) : Cell n := some (false,i)
/-- An edge from the hub to a leaf. -/
def spoke (i : Index n) : Cell n := some (true,i)

/-- Cell dimension, zero on the hub and leaves. -/
def dim : Cell n → ℕ
  | some (true,_) => 1
  | _ => 0

/-- Last position in the staircase of a cell. -/
def last : Cell n → ℕ
  | none => n+1
  | some (true,_) => 1
  | some (false,_) => 0

/-- Spread the two extreme coordinates away from zero. -/
def gap (n j : ℕ) : ℕ := if j = 0 then 0 else 3*(n+2)+j

/-- Birth antichain at the central vertex. -/
def hubGrade (n j : ℕ) : Grade := (gap n j,gap n (n+1-j))
/-- Single birth of the indicated leaf. -/
def leafGrade (i : Index n) : Grade := (i.val+1,n+2-i.val)
/-- First of the two incomparable births of a spoke. -/
def earlyGrade (i : Index n) : Grade := (n+3+i.val,6*(n+2)-i.val)
/-- Second of the two incomparable births of a spoke. -/
def lateGrade (i : Index n) : Grade := (5*(n+2)+i.val,2*(n+2)-i.val)

/-- Complete assignment of cell grades. -/
def grades : Cell n → ℕ → Grade
  | none,j => hubGrade n j
  | some (false,i),_ => leafGrade i
  | some (true,i),j => if j = 0 then earlyGrade i else lateGrade i

/-- Staircase data for the example. -/
def shape (n : ℕ) : Staircase (Cell n) where
  dim := dim
  last := last
  grade c j := grades c j.val
  increasing := by
    rintro (_ | ⟨(_ | _),i⟩) x y h <;>
      simp only [grades,hubGrade,gap,earlyGrade,lateGrade] <;>
      simp only [last] at x y h <;> (try split_ifs) <;> (try dsimp) <;> omega
  decreasing := by
    rintro (_ | ⟨(_ | _),i⟩) x y h <;>
      simp only [grades,hubGrade,gap,earlyGrade,lateGrade] <;>
      simp only [last] at x y h <;> (try split_ifs) <;> (try dsimp) <;> omega

/-- The vertices of a star with hub `none`. -/
def vertices : Cell n → Finset (Option (Index n))
  | none => {none}
  | some (false,i) => {some i}
  | some (true,i) => {none, some i}

/-- Codimension-one faces of the indicated cell. -/
def facets : Cell n → Finset (Cell n)
  | some (true,i) => {none,leaf i}
  | _ => ∅

/-- The cell labels give distinct nonempty simplices, closed under nonempty
faces, and the listed boundary entries are exactly their facets. -/
theorem simplicial (n : ℕ) :
    Function.Injective (vertices (n := n)) ∧
    (∀ c : Cell n, (vertices c).card = dim c + 1) ∧
    (∀ c : Cell n, ∀ v ∈ vertices c, (vertices c).card > 1 →
      ∃ f ∈ facets c, vertices f = (vertices c).erase v) ∧
    (∀ c : Cell n, ∀ f ∈ facets c, ∃ v ∈ vertices c, vertices f = (vertices c).erase v) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro (_ | ⟨(_ | _),i⟩) (_ | ⟨(_ | _),j⟩) h <;> simp [vertices] at *
    all_goals first | exact h | have hm := congrArg Finset.card h; simp at hm
    have he := congrArg (fun x => some i ∈ x) h
    simpa using he
  · rintro (_ | ⟨(_ | _),i⟩) <;> simp [vertices,dim]
  · rintro (_ | ⟨(_ | _),i⟩) v hv hc <;> simp [vertices] at hv hc
    rcases hv with rfl | rfl
    · exact ⟨leaf i,by simp [facets],by simp [vertices,leaf]⟩
    · exact ⟨none,by simp [facets],by simp [vertices,Finset.erase_insert_of_ne]⟩
  · rintro (_ | ⟨(_ | _),i⟩) f hf <;> simp [facets] at hf
    rcases hf with rfl | rfl
    · exact ⟨some i,by simp [vertices],by simp [vertices,Finset.erase_insert_of_ne]⟩
    · exact ⟨none,by simp [vertices],by simp [vertices,leaf]⟩

theorem facet_covered (c f : Cell n) (hf : f ∈ facets c) (j : Fin (last c+1)) :
    ∃ i : Fin (last f+1), grades f i.val ≤ grades c j.val := by
  rcases c with _ | ⟨(_ | _),i⟩ <;> simp [facets] at hf
  rcases hf with rfl | rfl
  · by_cases h : j.val = 0
    · refine ⟨⟨0,by simp [last]⟩,?_⟩
      simp [grades,h,hubGrade,gap,earlyGrade,Prod.le_def]
      omega
    · refine ⟨⟨n+1,by simp [last]⟩,?_⟩
      simp [grades,h,hubGrade,gap,lateGrade,Prod.le_def]
      omega
  · refine ⟨0,?_⟩
    simp [leaf,grades,leafGrade,earlyGrade,lateGrade,Prod.le_def]
    split <;> dsimp <;> omega

/-- A one-dimensional simplicial bifiltration. -/
def star (n : ℕ) : Bifiltration (Cell n) where
  shape := shape n
  faces := facets
  dimension := by
    rintro (_ | ⟨(_ | _),i⟩) f hf <;> simp [facets] at hf
    rcases hf with rfl | rfl <;> simp [Staircase.degree,shape,dim,leaf]
  filtered := facet_covered
  square x := by
    rw [expand x,map_sum,map_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    rcases c with _ | ⟨(_ | _),i⟩ <;> simp [cellularBoundary,facets,leaf]

theorem critical (n : ℕ) : Critical (star n) (n+2) := by
  rintro (_ | ⟨(_ | _),i⟩) <;> simp [star,shape,last]

theorem input_size (n : ℕ) : Nat.card (star n).shape.Gen = 4*(n+2) := by
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simp [Fintype.sum_option,Fintype.sum_prod_type,star,shape,last,Index]
  omega

end TopComb.LogPath.Star
