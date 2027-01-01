module

public import TopComb.LogPath.Star
public import TopComb.PathResolution.Resolution

/-!
# Basis labels for the path resolution of a star

Distinct births imply minimality by the parity argument. In each positive
degree the grades are pairwise incomparable.
-/

@[expose] public section

noncomputable section

open TopComb.PathResolution
open TopComb.BigradedReduction (Grade)

namespace TopComb.LogPath.Star

variable {n : ℕ}

/-- Index set of the two types of basis vectors. -/
abbrev Label (n : ℕ) := (star n).shape.Gen ⊕ (star n).shape.Rel

/-- Homological degree of a basis vector. -/
def deg : Label n → ℤ :=
  Sum.elim (star n).shape.genDegree (fun r => (star n).shape.relDegree r + 1)

/-- First grade of a basis vector. -/
def birth : Label n → Grade :=
  Sum.elim (star n).shape.birth (star n).shape.join

/-- A generator at the central vertex. -/
def hub (j : Index n) : Label n := .inl ⟨none,j⟩
/-- The generator at an outer vertex. -/
def outer (i : Index n) : Label n := .inl ⟨leaf i,0⟩
/-- First generator of a spoke. -/
def early (i : Index n) : Label n := .inl ⟨spoke i,0⟩
/-- Second generator of a spoke. -/
def late (i : Index n) : Label n := .inl ⟨spoke i,1⟩
/-- Relation between successive hub generators. -/
def link (j : Fin (n+1)) : Label n := .inr ⟨none,j⟩
/-- The relation at a spoke. -/
def top (i : Index n) : Label n := .inr ⟨spoke i,(0 : Fin 1)⟩

theorem label_cases {p : Label n → Prop}
    (hh : ∀ j, p (hub j)) (ho : ∀ i, p (outer i)) (he : ∀ i, p (early i))
    (hl : ∀ i, p (late i)) (hr : ∀ j, p (link j)) (ht : ∀ i, p (top i)) :
    ∀ x, p x := by
  rintro (⟨(_ | ⟨(_ | _),i⟩),j⟩ | ⟨(_ | ⟨(_ | _),i⟩),j⟩)
  · exact hh j
  · have hj : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [hj]
    exact ho i
  · have h2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    have hj := h2 j
    rcases hj with rfl | rfl
    · exact he i
    · exact hl i
  · exact hr j
  · exact Fin.elim0 j
  · have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [hj]
    exact ht i

@[simp] theorem deg_hub (j : Index n) : deg (hub j) = 0 := rfl
@[simp] theorem deg_outer (i : Index n) : deg (outer i) = 0 := rfl
@[simp] theorem deg_early (i : Index n) : deg (early i) = 1 := rfl
@[simp] theorem deg_late (i : Index n) : deg (late i) = 1 := rfl
@[simp] theorem deg_link (j : Fin (n+1)) : deg (link j) = 1 := rfl
@[simp] theorem deg_top (i : Index n) : deg (top i) = 2 := rfl

@[simp] theorem birth_hub (j : Index n) : birth (hub j) = hubGrade n j := rfl
@[simp] theorem birth_outer (i : Index n) : birth (outer i) = leafGrade i := rfl
@[simp] theorem birth_early (i : Index n) : birth (early i) = earlyGrade i := rfl
@[simp] theorem birth_late (i : Index n) : birth (late i) = lateGrade i := rfl

@[simp] theorem birth_link (j : Fin (n+1)) :
    birth (link j) = (3*(n+2)+j.val+1,4*(n+2)-1-j.val) := by
  change hubGrade n j.val ⊔ hubGrade n (j.val+1) = _
  simp [hubGrade,gap,Prod.sup_def]
  split_ifs <;> omega

@[simp] theorem birth_top (i : Index n) :
    birth (top i) = (5*(n+2)+i.val,6*(n+2)-i.val) := by
  change earlyGrade i ⊔ lateGrade i = _
  simp [earlyGrade,lateGrade,Prod.sup_def]
  omega

set_option maxHeartbeats 1200000 in
theorem birth_injective : Function.Injective (birth (n := n)) := by
  suffices ∀ a b : Label n, birth a = birth b → a = b from fun _ _ => this _ _
  apply label_cases <;> intro i <;> apply label_cases <;> intro j h
  all_goals
    simp [hubGrade,leafGrade,earlyGrade,lateGrade,gap] at h
    try split_ifs at h
    all_goals first | omega | congr 1; ext; omega | exact h.1.elim

theorem positive_antichain :
    ∀ a b : Label n, deg a = deg b → 0 < deg a → birth a ≤ birth b → a = b := by
  apply label_cases <;> intro i <;> apply label_cases <;> intro j d p h
  all_goals simp at d p
  all_goals
    simp [earlyGrade,lateGrade,Prod.le_def] at h
    first | omega | congr 1; ext; omega

variable (P : (star n).Selection)

/-- Labels with the given degree available at a grade. -/
def labels (i : ℤ) (s : Grade) :
    {a // s ∈ Set.Ici (Bifiltration.Selection.basisGrade (star n) i a)} ≃
    {a : Label n // deg a = i ∧ birth a ≤ s} where
  toFun
    | ⟨.inl a,h⟩ => ⟨.inl a.val,a.property,h⟩
    | ⟨.inr a,h⟩ => ⟨.inr a.val,a.property,h⟩
  invFun
    | ⟨.inl a,d,h⟩ => ⟨.inl ⟨a,d⟩,h⟩
    | ⟨.inr a,d,h⟩ => ⟨.inr ⟨a,d⟩,h⟩
  left_inv := by rintro ⟨(_ | _),h⟩ <;> rfl
  right_inv := by rintro ⟨(_ | _),h⟩ <;> rfl

theorem based : Based P.total deg (birth (n := n)) :=
  fun i s => ⟨((P.decomposition i).basis s).reindex (labels i s)⟩

theorem minimal : Fewest P.total (Nat.card (Label n)) :=
  (based P).fewest birth_injective

end TopComb.LogPath.Star
