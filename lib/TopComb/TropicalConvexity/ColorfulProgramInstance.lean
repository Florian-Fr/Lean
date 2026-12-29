module

public import Mathlib.Basic.Real.Basic
public import TopComb.TropicalConvexity.ColorfulProgram

/-!
# Tropical colorful linear programming as a decision problem

An instance of tropical colorful linear programming (`TropicalColorfulInstance`) consists of a
matrix with entries in `ℤ ∪ {-∞}`, as a list of rows, and the list of the colors of its columns. The
columns with the same color form a color class. The problem `TropicalColorfulProgramming` is the set
of the instances that have a solution with entries in `ℝ ∪ {-∞}`.

* `TropicalColorfulInstance.ofMatrix_mem_iff`: every matrix with entries in `ℤ ∪ {-∞}` and every
  partition of its columns gives an instance, which is in `TropicalColorfulProgramming` if and only
  if the tropical colorful linear program is solvable.
* `mem_tropicalColorfulProgramming_iff`: the description of the solvable instances by a set of
  selected columns, which only compares entries of the matrix.
-/

@[expose] public section

open Set

namespace TopComb.TropicalConvexity

/-- An instance of tropical colorful linear programming: the rows of a matrix with entries in
`ℤ ∪ {-∞}`, where `none` stands for `-∞`, and the colors of the columns. The number of columns is
the number of colors; missing entries of a row are `-∞`. -/
@[ext]
structure TropicalColorfulInstance where
  /-- The rows of the matrix. -/
  rows : List (List (Option ℤ))
  /-- The colors of the columns. -/
  colors : List ℕ

/-- The value of an entry in `ℝ ∪ {-∞}`. -/
def entryValue (a : Option ℤ) : WithBot ℝ := a.elim ⊥ fun z => ((z : ℝ) : WithBot ℝ)

/-- The comparison of entries. -/
def entryLE (a b : Option ℤ) : Bool := a.elim true fun x => b.elim false fun y => decide (x ≤ y)

theorem entryLE_iff {a b : Option ℤ} : entryLE a b = true ↔ entryValue a ≤ entryValue b := by
  cases a <;> cases b <;> simp [entryLE, entryValue]

theorem entryValue_ne_bot_iff {a : Option ℤ} : entryValue a ≠ ⊥ ↔ a.isSome = true := by
  cases a <;> simp [entryValue]

namespace TropicalColorfulInstance

variable (I : TropicalColorfulInstance)

/-- The entry of a row in the column `j`. -/
def entry (r : List (Option ℤ)) (j : ℕ) : Option ℤ := r.getD j none

/-- The color of the column `j`. -/
def color (j : ℕ) : ℕ := I.colors.getD j 0

/-- The matrix of an instance. -/
def matrix : Matrix (Fin I.rows.length) (Fin I.colors.length) (WithBot ℝ) :=
  Matrix.of fun i j => entryValue (entry I.rows[i] j)

/-- The instance of a matrix with entries in `ℤ ∪ {-∞}` whose columns have the given colors. -/
def ofMatrix {d n : ℕ} (A : Matrix (Fin d) (Fin n) (Option ℤ)) (color : Fin n → ℕ) :
    TropicalColorfulInstance :=
  ⟨List.ofFn fun i => List.ofFn (A i), List.ofFn color⟩

end TropicalColorfulInstance

open TropicalColorfulInstance

/-- **Tropical colorful linear programming**: the instances such that there is a vector `x` with
entries in `ℝ ∪ {-∞}` with `A ⊙ x = 0` whose support has exactly one element in each color class. -/
def TropicalColorfulProgramming : Set TropicalColorfulInstance :=
  {I | ∃ x, IsColorfulSolution I.matrix (fun j => I.color j) x}

/-- A set of columns with one column of each color that contains for every row a column where the
entry in this row is finite and the largest one of the column. -/
structure IsColorfulSelection (I : TropicalColorfulInstance) (S : Finset ℕ) : Prop where
  exists_color_eq : ∀ j ∈ List.range I.colors.length, ∃ k ∈ S, I.color k = I.color j
  injOn_color : ∀ j ∈ S, ∀ k ∈ S, I.color j = I.color k → j = k
  exists_mem : ∀ r ∈ I.rows, ∃ j ∈ S, (entry r j).isSome = true ∧
    ∀ r' ∈ I.rows, entryLE (entry r' j) (entry r j) = true

/-- **Solvable tropical colorful linear programs.** An instance is solvable if and only if there is
a set of columns with one column of each color such that for every row there is a selected column
where the entry in this row is finite and the largest one of the column. -/
theorem mem_tropicalColorfulProgramming_iff {I : TropicalColorfulInstance} :
    I ∈ TropicalColorfulProgramming ↔
      ∃ S : Finset ℕ, (∀ j ∈ S, j ∈ List.range I.colors.length) ∧ IsColorfulSelection I S := by
  classical
  rw [TropicalColorfulProgramming, mem_ofPred_eq, exists_isColorfulSolution_iff]
  constructor
  · rintro ⟨S, hS, h⟩
    have hmem : ∀ {j : ℕ}, j ∈ S.toFinset.map Fin.valEmbedding ↔ ∃ h, (⟨j, h⟩ : Fin _) ∈ S := by
      intro j
      simp only [Finset.mem_map, mem_toFinset, Fin.valEmbedding_apply]
      exact ⟨fun ⟨k, hk, h⟩ => h ▸ ⟨k.2, hk⟩, fun ⟨h, hj⟩ => ⟨_, hj, rfl⟩⟩
    refine ⟨S.toFinset.map Fin.valEmbedding, fun j hj => ?_, fun j hj => ?_, ?_, fun r hr => ?_⟩
    · exact List.mem_range.2 (hmem.1 hj).1
    · obtain ⟨k, hk⟩ := encard_eq_one.1 (hS _ ⟨⟨j, List.mem_range.1 hj⟩, rfl⟩)
      have hk' : k ∈ S ∩ (fun j : Fin _ => I.color j) ⁻¹' {I.color j} := hk ▸ mem_singleton k
      exact ⟨k, hmem.2 ⟨k.2, hk'.1⟩, hk'.2⟩
    · intro j hj k hk hjk
      obtain ⟨hj', hjS⟩ := hmem.1 hj
      obtain ⟨hk', hkS⟩ := hmem.1 hk
      obtain ⟨l, hl⟩ := encard_eq_one.1 (hS _ ⟨⟨j, hj'⟩, rfl⟩)
      have h1 : (⟨j, hj'⟩ : Fin _) ∈ ({l} : Set (Fin _)) := hl ▸ ⟨hjS, rfl⟩
      have h2 : (⟨k, hk'⟩ : Fin _) ∈ ({l} : Set (Fin _)) := hl ▸ ⟨hkS, hjk.symm⟩
      exact congrArg Fin.val (h1.trans h2.symm)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      obtain ⟨j, hjS, hj, hj'⟩ := h ⟨i, hi⟩
      refine ⟨j, hmem.2 ⟨j.2, hjS⟩, entryValue_ne_bot_iff.1 hj, fun r' hr' => ?_⟩
      obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hr'
      exact entryLE_iff.2 (hj' ⟨i', hi'⟩)
  · rintro ⟨S, hS, h1, h2, h3⟩
    refine ⟨{j | (j : ℕ) ∈ S}, ?_, fun i => ?_⟩
    · rintro _ ⟨j, rfl⟩
      obtain ⟨k, hk, hjk⟩ := h1 j (List.mem_range.2 j.2)
      refine encard_eq_one.2 ⟨⟨k, List.mem_range.1 (hS k hk)⟩, Subset.antisymm ?_ ?_⟩
      · rintro l ⟨hl, hlj⟩
        exact Fin.ext (h2 l hl k hk (Eq.trans hlj hjk.symm))
      · rintro _ rfl
        exact ⟨hk, hjk⟩
    · obtain ⟨j, hj, hj', hj''⟩ := h3 _ (List.getElem_mem i.2)
      exact ⟨⟨j, List.mem_range.1 (hS j hj)⟩, hj, entryValue_ne_bot_iff.2 hj', fun i' =>
        entryLE_iff.1 (hj'' _ (List.getElem_mem i'.2))⟩

/-- Bijections of the rows and of the columns preserve solvability. -/
private theorem IsColorfulSolution.submatrix {m n m' n' κ : Type*} [Fintype n] [Fintype n']
    {A : Matrix m n (WithBot ℝ)} {color : n → κ} {x : n → WithBot ℝ}
    (h : IsColorfulSolution A color x) (e : m' → m) (f : n' ≃ n) :
    IsColorfulSolution (A.submatrix e f) (color ∘ f) (x ∘ f) := by
  refine ⟨?_, ?_⟩
  · ext i : 1
    refine Eq.trans ?_ (congrFun h.tropicalMulVec_eq (e i))
    refine le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun j _ => ?_)
    · exact Finset.le_sup (f := fun j => A (e i) j + x j) (Finset.mem_univ (f j))
    · have h1 := Finset.le_sup (f := fun j => A (e i) (f j) + x (f j)) (Finset.mem_univ (f.symm j))
      simpa [tropicalMulVec] using h1
  · rintro _ ⟨j, rfl⟩
    have h1 := h.encard_inter_eq_one _ ⟨f j, rfl⟩
    rwa [← encard_preimage_of_bijective f.bijective] at h1

/-- **The instance of a matrix.** Let `A` be a matrix with entries in `ℤ ∪ {-∞}` and let `color` be
a map on its columns. The instance of `A` and `color` is in `TropicalColorfulProgramming` if and
only if there is a vector `x` with entries in `ℝ ∪ {-∞}` with `A ⊙ x = 0` whose support has exactly
one element in each color class. -/
theorem TropicalColorfulInstance.ofMatrix_mem_iff {d n : ℕ} (A : Matrix (Fin d) (Fin n) (Option ℤ))
    (color : Fin n → ℕ) :
    ofMatrix A color ∈ TropicalColorfulProgramming ↔
      ∃ x, IsColorfulSolution (A.map entryValue) color x := by
  have hd : (ofMatrix A color).rows.length = d := List.length_ofFn
  have hn : (ofMatrix A color).colors.length = n := List.length_ofFn
  have h1 : (ofMatrix A color).matrix =
      (A.map entryValue).submatrix (finCongr hd) (finCongr hn) := by
    ext i j : 2
    have hj : (j : ℕ) < n := j.2.trans_eq hn
    refine congrArg entryValue (a₂ := A ⟨i, i.2.trans_eq hd⟩ ⟨j, hj⟩) ?_
    have h3 : (ofMatrix A color).rows[i] = List.ofFn (A ⟨i, i.2.trans_eq hd⟩) :=
      List.getElem_ofFn _
    rw [h3, entry, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hj]
    rfl
  have h2 : (fun j : Fin _ => (ofMatrix A color).color j) = color ∘ finCongr hn := by
    ext j
    have hj : (j : ℕ) < n := j.2.trans_eq hn
    change (List.ofFn color).getD j 0 = color ⟨j, hj⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hj]
    rfl
  rw [TropicalColorfulProgramming, mem_ofPred_eq, h1, h2]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, hx.submatrix (finCongr hd.symm) (finCongr hn.symm)⟩
  · rintro ⟨x, hx⟩
    exact ⟨_, hx.submatrix (finCongr hd) (finCongr hn)⟩

end TopComb.TropicalConvexity
