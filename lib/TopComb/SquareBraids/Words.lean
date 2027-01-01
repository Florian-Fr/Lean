module

public import TopComb.SquareBraids.Basis
public import Mathlib.GroupTheory.PresentedGroup

/-!
# Free words for the two generating systems

The indexing type contains precisely the integers 1 through m.
Each relator is written as the quotient of the two sides of the
corresponding commutativity equation.
-/

@[expose] public section

noncomputable section

open scoped Classical

universe u

namespace TopComb.SquareBraids

variable {A : Type u} [Group A] {m φ i j : ℕ} {g h : ℕ → A}

/-- One-based generator indices. -/
abbrev Index (m : ℕ) := {j : ℕ // 1 ≤ j ∧ j ≤ m}

/-- The free letters on the finite index set. -/
def letter (m j : ℕ) : FreeGroup (Index m) :=
  if h : 1 ≤ j ∧ j ≤ m then FreeGroup.of ⟨j,h⟩ else 1

@[simp] theorem letter_apply (x : Index m) : letter m x.val = FreeGroup.of x :=
  dite_eq_left x.property

/-- The commutator word. -/
def rel (x y : A) := x * y * (y * x)⁻¹

/-- The defining relators of G in equation (27). -/
def rawWords (φ m : ℕ) : Set (FreeGroup (Index m)) :=
  {w | ∃ i j, 1 ≤ i ∧ i < j ∧ j < m ∧ w =
    rel (letter m i) (if Special φ i j then letter m m * (letter m j)⁻¹
      else (letter m j)⁻¹ * letter m m)}

/-- The defining relators of H in equation (29). -/
def raWords (m : ℕ) : Set (FreeGroup (Index m)) :=
  {w | ∃ i j, 1 ≤ i ∧ i+2 ≤ j ∧ j ≤ m ∧ w = rel (letter m i) (letter m j)}

/-- The group G of equation (27). -/
abbrev Gens (φ m : ℕ) := PresentedGroup (rawWords φ m)

/-- Right-angled relations of Artin type on the m generators. -/
abbrev RightAngled (m : ℕ) := PresentedGroup (raWords m)

variable (F : FreeGroup (Index m) →* A)

theorem rel_iff (x y : FreeGroup (Index m)) :
    F (rel x y) = 1 ↔ Commute (F x) (F y) := by
  simp only [rel,map_mul,map_inv,mul_inv_eq_one,commute_iff_eq]

theorem raw_words_iff (hf : ∀ i, 1 ≤ i → i ≤ m → F (letter m i) = g i) :
    (∀ w ∈ rawWords φ m, F w = 1) ↔ Raw φ m g := by
  have he (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j < m) :
      F (rel (letter m i) (if Special φ i j then letter m m * (letter m j)⁻¹
        else (letter m j)⁻¹ * letter m m)) = 1 ↔
      Commute (g i) (if Special φ i j then g m * (g j)⁻¹ else (g j)⁻¹ * g m) := by
    rw [rel_iff,hf i hi (by omega)]
    split <;> rw [map_mul,map_inv,hf m (by omega) le_rfl,hf j (by omega) hj.le]
  refine ⟨fun H i j hi hij hj => (he i j hi hij hj).mp
    (H _ ⟨i,j,hi,hij,hj,rfl⟩),?_⟩
  rintro H _ ⟨i,j,hi,hij,hj,rfl⟩
  exact (he i j hi hij hj).mpr (H _ _ hi hij hj)

theorem ra_words_iff (hf : ∀ i, 1 ≤ i → i ≤ m → F (letter m i) = h i) :
    (∀ w ∈ raWords m, F w = 1) ↔ Distant m h h := by
  constructor
  · intro H i j hi hij hj
    rw [← hf i hi (by omega),← hf j (by omega) hj,← rel_iff]
    exact H _ ⟨i,j,hi,hij,hj,rfl⟩
  rintro H _ ⟨i,j,hi,hij,hj,rfl⟩
  rw [rel_iff,hf i hi (by omega),hf j (by omega) hj]
  exact H _ _ hi hij hj

theorem lift_letter (a : ℕ → A) (hi : 1 ≤ i) (hm : i ≤ m) :
    FreeGroup.lift (fun j : Index m => a j.val) (letter m i) = a i := by
  rw [letter,dite_eq_left (And.intro hi hm),FreeGroup.lift_apply_of]

end TopComb.SquareBraids
