module

public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card

/-!
# Sign vectors

A sign vector on a set `E` is a function `X : E → SignType`. This file has the operations on sign
vectors that are used for oriented matroids.

## Main definitions

* `SignVector.comp X Y`, notation `X ∘ₛ Y`: the composition, with the value `X e` where it is not
  zero and `Y e` elsewhere.
* `SignVector.sep X Y`: the separation set, the elements where `X` and `Y` have opposite signs.
* `SignVector.zeros X`: the elements where `X` is zero.
* `SignVector.Conforms X Y`, notation `X ≤ₛ Y`: the conformal order, `X e = Y e` where `X e ≠ 0`.
  This is the order of faces. It is not the pointwise order of the functions `E → SignType`.
* `SignVector.Orth X Y`, notation `X ⟂ₛ Y`: orthogonality. There is an element where the signs of
  `X` and `Y` are equal and not zero if and only if there is one where they are opposite.

## References

* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, Cambridge
  University Press, 1999.
-/

@[expose] public section

namespace TopComb

namespace SignVector

variable {E F : Type*} {X Y Z W : E → SignType} {e : E}

/-! ### Composition -/

/-- The composition of sign vectors: `X e` where it is not zero, and `Y e` elsewhere. -/
def comp (X Y : E → SignType) : E → SignType := fun e => if X e = 0 then Y e else X e

@[inherit_doc] scoped infixr:70 " ∘ₛ " => comp

theorem comp_apply (X Y : E → SignType) (e : E) : (X ∘ₛ Y) e = if X e = 0 then Y e else X e := rfl

theorem comp_of_eq_zero (h : X e = 0) : (X ∘ₛ Y) e = Y e := ite_eq_left h

theorem comp_of_ne_zero (h : X e ≠ 0) : (X ∘ₛ Y) e = X e := ite_eq_right h

@[simp]
theorem comp_zero (X : E → SignType) : X ∘ₛ 0 = X := by
  funext e; by_cases h : X e = 0 <;> simp [comp_apply, h]

@[simp]
theorem zero_comp (X : E → SignType) : 0 ∘ₛ X = X := by
  funext e; simp [comp_apply]

@[simp]
theorem comp_self (X : E → SignType) : X ∘ₛ X = X := by
  funext e; simp [comp_apply]

theorem comp_assoc (X Y Z : E → SignType) : (X ∘ₛ Y) ∘ₛ Z = X ∘ₛ Y ∘ₛ Z := by
  funext e; by_cases h : X e = 0 <;> simp [comp_apply, h]

theorem neg_comp (X Y : E → SignType) : -(X ∘ₛ Y) = (-X) ∘ₛ (-Y) := by
  funext e
  by_cases h : X e = 0 <;> simp [comp_apply, h]

theorem comp_eq_zero_iff : (X ∘ₛ Y) e = 0 ↔ X e = 0 ∧ Y e = 0 := by
  by_cases h : X e = 0 <;> simp [comp_apply, h]

theorem comp_comp (X Y : E → SignType) (f : F → E) :
    (X ∘ₛ Y) ∘ f = (X ∘ f) ∘ₛ (Y ∘ f) := rfl

/-! ### The separation set and the zero set -/

/-- The separation set: the elements where `X` and `Y` have opposite signs. -/
def sep (X Y : E → SignType) : Set E := {e | X e ≠ 0 ∧ X e = -Y e}

theorem mem_sep : e ∈ sep X Y ↔ X e ≠ 0 ∧ X e = -Y e := Iff.rfl

private theorem sep_comm_aux : ∀ a b : SignType, (a ≠ 0 ∧ a = -b) ↔ (b ≠ 0 ∧ b = -a) := by decide

theorem mem_sep_comm : e ∈ sep X Y ↔ e ∈ sep Y X := sep_comm_aux _ _

theorem sep_comm (X Y : E → SignType) : sep X Y = sep Y X := Set.ext fun _ => mem_sep_comm

@[simp]
theorem sep_neg_neg (X Y : E → SignType) : sep (-X) (-Y) = sep X Y := by
  ext e; simp [mem_sep, neg_eq_iff_eq_neg]

private theorem self_ne_neg : ∀ a : SignType, ¬(a ≠ 0 ∧ a = -a) := by decide

@[simp]
theorem sep_self (X : E → SignType) : sep X X = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => self_ne_neg _ h

/-- The zero set of a sign vector. -/
def zeros (X : E → SignType) : Set E := {e | X e = 0}

@[simp]
theorem mem_zeros : e ∈ zeros X ↔ X e = 0 := Iff.rfl

@[simp]
theorem zeros_neg (X : E → SignType) : zeros (-X) = zeros X := by
  ext e; simp

theorem zeros_comp (X Y : E → SignType) : zeros (X ∘ₛ Y) = zeros X ∩ zeros Y :=
  Set.ext fun _ => comp_eq_zero_iff

@[simp]
theorem zeros_zero : zeros (0 : E → SignType) = Set.univ := by ext; simp

theorem zeros_eq_univ_iff : zeros X = Set.univ ↔ X = 0 :=
  ⟨fun h => funext fun e => (h ▸ Set.mem_univ e : e ∈ zeros X), fun h => h ▸ zeros_zero⟩

@[simp]
theorem neg_eq_zero_iff : -X = 0 ↔ X = 0 := by
  rw [← zeros_eq_univ_iff, zeros_neg, zeros_eq_univ_iff]

theorem disjoint_sep_zeros : Disjoint (sep X Y) (zeros X) :=
  Set.disjoint_left.mpr fun _ h h' => h.1 h'

private theorem eq_of_notMem_aux : ∀ a b : SignType, ¬(a ≠ 0 ∧ a = -b) → a ≠ 0 → b ≠ 0 → a = b := by
  decide

/-- Two signs that are not zero are equal outside the separation set. -/
theorem eq_of_notMem_sep (h : e ∉ sep X Y) (hX : X e ≠ 0) (hY : Y e ≠ 0) : X e = Y e :=
  eq_of_notMem_aux _ _ h hX hY

theorem comp_eq_comp_of_notMem_sep (h : e ∉ sep X Y) : (X ∘ₛ Y) e = (Y ∘ₛ X) e := by
  by_cases h1 : X e = 0
  · by_cases h2 : Y e = 0 <;> simp [comp_apply, h1, h2]
  · by_cases h2 : Y e = 0
    · simp [comp_apply, h1, h2]
    · simp [comp_apply, h2, eq_of_notMem_sep h h1 h2]

/-! ### The conformal order -/

/-- The conformal order: `X e = Y e` where `X e` is not zero. For covectors of an oriented matroid
it is the order of the faces. -/
def Conforms (X Y : E → SignType) : Prop := ∀ e, X e ≠ 0 → X e = Y e

@[inherit_doc] scoped infix:50 " ≤ₛ " => Conforms

@[refl]
theorem Conforms.refl (X : E → SignType) : X ≤ₛ X := fun _ _ => rfl

theorem Conforms.trans (h : X ≤ₛ Y) (h' : Y ≤ₛ Z) : X ≤ₛ Z := fun e he =>
  (h e he).trans (h' e (h e he ▸ he))

theorem Conforms.zeros_subset (h : X ≤ₛ Y) : zeros Y ⊆ zeros X := fun e he => by
  by_contra h'
  exact h' ((h e h').trans he)

theorem Conforms.eq_of_zeros_subset (h : X ≤ₛ Y) (h' : zeros X ⊆ zeros Y) : X = Y := by
  funext e
  by_cases he : X e = 0
  · exact he.trans (h' he).symm
  · exact h e he

theorem Conforms.antisymm (h : X ≤ₛ Y) (h' : Y ≤ₛ X) : X = Y :=
  h.eq_of_zeros_subset h'.zeros_subset

@[simp]
theorem zero_conforms (X : E → SignType) : 0 ≤ₛ X := fun _ h => (h rfl).elim

@[simp]
theorem conforms_zero : X ≤ₛ 0 ↔ X = 0 :=
  ⟨fun h => h.antisymm (zero_conforms X), fun h => h ▸ Conforms.refl _⟩

theorem conforms_comp (X Y : E → SignType) : X ≤ₛ X ∘ₛ Y := fun _ he => (comp_of_ne_zero he).symm

theorem conforms_iff_comp_eq : X ≤ₛ Y ↔ X ∘ₛ Y = Y := by
  refine ⟨fun h => funext fun e => ?_, fun h => h ▸ conforms_comp X Y⟩
  by_cases he : X e = 0
  · exact comp_of_eq_zero he
  · exact (comp_of_ne_zero he).trans (h e he)

theorem Conforms.comp (h : X ≤ₛ Z) (h' : Y ≤ₛ Z) : X ∘ₛ Y ≤ₛ Z := fun e he => by
  by_cases hX : X e = 0
  · rw [comp_of_eq_zero hX] at he ⊢
    exact h' e he
  · rw [comp_of_ne_zero hX]
    exact h e hX

theorem Conforms.neg (h : X ≤ₛ Y) : -X ≤ₛ -Y := fun e he => by
  rw [Pi.neg_apply, Pi.neg_apply, h e fun h' => he (by rw [Pi.neg_apply, h', neg_zero])]

@[simp]
theorem neg_conforms_neg : -X ≤ₛ -Y ↔ X ≤ₛ Y :=
  ⟨fun h => by simpa using h.neg, Conforms.neg⟩

theorem Conforms.sep_eq_empty (h : X ≤ₛ Y) : sep X Y = ∅ :=
  Set.eq_empty_of_forall_notMem fun e he => self_ne_neg (X e) ⟨he.1, he.2.trans (h e he.1 ▸ rfl)⟩

/-- `X` conforms to `Y` if it vanishes where `Y` does and the two are not separated. -/
theorem conforms_of_zeros_subset (h : zeros Y ⊆ zeros X) (h' : sep X Y = ∅) : X ≤ₛ Y := fun e he =>
  eq_of_notMem_sep (h' ▸ Set.notMem_empty e) he fun hY => he (h hY)

theorem Conforms.sep_subset (h : X ≤ₛ Y) : sep X Z ⊆ sep Y Z := fun e he =>
  ⟨h e he.1 ▸ he.1, h e he.1 ▸ he.2⟩

/-! ### Orthogonality -/

/-- Orthogonality of sign vectors: there is an element where the signs are equal and not zero if and
only if there is one where they are opposite and not zero. -/
def Orth (X Y : E → SignType) : Prop := (∃ e, X e * Y e = 1) ↔ ∃ e, X e * Y e = -1

@[inherit_doc] scoped infix:50 " ⟂ₛ " => Orth

theorem Orth.symm (h : X ⟂ₛ Y) : Y ⟂ₛ X := by
  simpa only [Orth, mul_comm] using h

theorem orth_comm : X ⟂ₛ Y ↔ Y ⟂ₛ X := ⟨Orth.symm, Orth.symm⟩

theorem Orth.neg_right (h : X ⟂ₛ Y) : X ⟂ₛ -Y := by
  simpa only [Orth, Pi.neg_apply, mul_neg, neg_eq_iff_eq_neg, neg_neg] using Iff.symm h

theorem Orth.neg_left (h : X ⟂ₛ Y) : -X ⟂ₛ Y := h.symm.neg_right.symm

@[simp]
theorem zero_orth (X : E → SignType) : 0 ⟂ₛ X := by simp [Orth]

@[simp]
theorem orth_zero (X : E → SignType) : X ⟂ₛ 0 := (zero_orth X).symm

private theorem mul_aux : ∀ a : SignType, 0 ≤ a → a ≠ -1 := by decide

private theorem mul_aux' : ∀ a : SignType, a ≠ -1 → 0 ≤ a := by decide

private theorem nonneg_aux : ∀ a : SignType, 0 ≤ a → a ≠ 1 → a = 0 := by decide

/-- If all products of the signs of orthogonal sign vectors are nonnegative, they are zero. -/
theorem Orth.eq_zero_of_nonneg (h : X ⟂ₛ Y) (h' : ∀ e, 0 ≤ X e * Y e) (e : E) : X e * Y e = 0 :=
  nonneg_aux _ (h' e) fun he => by
    obtain ⟨f, hf⟩ := h.mp ⟨e, he⟩
    exact mul_aux _ (h' f) hf

/-- If `X` and `Y` are not orthogonal, then the products of the signs of `Y` and `X` or `-X` are
nonnegative and one of them is not zero. -/
theorem exists_nonneg_of_not_orth (h : ¬X ⟂ₛ Y) :
    ((∀ e, 0 ≤ X e * Y e) ∧ ∃ e, X e * Y e = 1) ∨
      (∀ e, 0 ≤ (-X) e * Y e) ∧ ∃ e, (-X) e * Y e = 1 := by
  simp only [Orth, not_iff, Pi.neg_apply, neg_mul, neg_eq_iff_eq_neg] at h ⊢
  by_cases h1 : ∃ e, X e * Y e = 1
  · refine Or.inl ⟨fun e => mul_aux' _ fun h2 => ?_, h1⟩
    exact absurd h1 (h.mpr ⟨e, h2⟩)
  · refine Or.inr ⟨fun e => mul_aux' _ fun h2 => ?_, h.mp h1⟩
    exact h1 ⟨e, by rw [neg_eq_iff_eq_neg.mp h2, neg_neg]⟩

private theorem mul_comp_aux : ∀ a b c : SignType, a * c ≠ 0 →
    (if a = 0 then b else a) * c = a * c := by decide

private theorem mul_comp_aux'' : ∀ a b c : SignType, a * c = 0 →
    (if a = 0 then b else a) * c = b * c := by decide

/-- The sign vectors orthogonal to a given one are closed under composition. -/
theorem Orth.comp (h : X ⟂ₛ Z) (h' : Y ⟂ₛ Z) : X ∘ₛ Y ⟂ₛ Z := by
  by_cases h0 : ∀ e, X e * Z e = 0
  · have h1 : ∀ e, (X ∘ₛ Y) e * Z e = Y e * Z e := fun e => mul_comp_aux'' _ _ _ (h0 e)
    simpa only [Orth, h1] using h'
  · push Not at h0
    obtain ⟨e, he⟩ := h0
    have h1 : (∃ e, X e * Z e = 1) ∧ ∃ e, X e * Z e = -1 := by
      rcases SignType.trichotomy (X e * Z e) with h2 | h2 | h2
      · exact ⟨h.mpr ⟨e, h2⟩, e, h2⟩
      · exact absurd h2 he
      · exact ⟨⟨e, h2⟩, h.mp ⟨e, h2⟩⟩
    obtain ⟨⟨a, ha⟩, b, hb⟩ := h1
    exact iff_of_true ⟨a, (mul_comp_aux _ _ _ (by rw [ha]; decide)).trans ha⟩
      ⟨b, (mul_comp_aux _ _ _ (by rw [hb]; decide)).trans hb⟩

end SignVector

end TopComb
