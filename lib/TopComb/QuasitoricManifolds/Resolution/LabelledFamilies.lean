module

public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Truncations of labelled incidence families

A simple polytope of dimension `d` with numbered facets is described by the family of the sets
`I(v)` of the numbers of the facets through a vertex `v`; all these sets have `d` elements. A
labelling of the facets by vectors is a function on the numbers. A face is given by the set `S` of
the facets that contain it. The truncation of this face with the number `w` for the additional
facet removes the sets `I ⊇ S` from the family and adds the sets `(I ∖ {i}) ∪ {w}` for `i ∈ S`.

Here these families are studied without reference to polytopes.

## Main definitions

* `TopComb.QuasitoricManifolds.LabelledFamily U`: a finite set `ground` of numbers, a finite family
  `cells` of sets of numbers, and a label in `U` for every number.
* `TopComb.QuasitoricManifolds.LabelledFamily.truncate`: the truncation.
* `TopComb.QuasitoricManifolds.LabelledFamily.IsAdmissible`: the label of the additional facet is
  not in the span of the labels of any cell that contains `S`.
* `TopComb.QuasitoricManifolds.IsCircuit`: minimal linearly dependent sets of labels.

## Main results

* `TopComb.QuasitoricManifolds.LabelledFamily.circuits_truncate_subset`: an admissible truncation
  does not create circuits.

## References

* Dj. Baralić, R. Škrekovski, *Upper bound 2ⁿ − 1 for chromatic number of orbit polytope of a small
  cover is attained for every n ≥ 4*, arXiv:2611.31219, Section 3;
  `circuits_truncate_subset` is Lemma 3 there, for incidence families.
-/

@[expose] public section

open Finset Function

namespace TopComb.QuasitoricManifolds

/-- **A labelled incidence family**: a finite set `ground` of numbers of facets, a finite family
`cells` of sets of numbers, and labels for the numbers. For a simple polytope the cells are the
sets of the facets through the vertices. -/
structure LabelledFamily (U : Type*) where
  /-- The numbers that are in use. -/
  ground : Finset ℕ
  /-- The sets of the facets through the vertices. -/
  cells : Finset (Finset ℕ)
  /-- The labels. -/
  label : ℕ → U

namespace LabelledFamily

variable {U : Type*} {s : LabelledFamily U} {S : Finset ℕ} {w d : ℕ} {μ : U}

/-- All cells have `d` elements and consist of numbers in use. -/
def IsUniform (s : LabelledFamily U) (d : ℕ) : Prop := ∀ I ∈ s.cells, I ⊆ s.ground ∧ I.card = d

/-- **The truncation** of the face given by the set `S` of facets, with the number `w` and the label
`μ` for the additional facet. -/
def truncate (s : LabelledFamily U) (S : Finset ℕ) (w : ℕ) (μ : U) : LabelledFamily U where
  ground := insert w s.ground
  cells := {I ∈ s.cells | ¬ S ⊆ I} ∪
    {I ∈ s.cells | S ⊆ I}.biUnion fun I => S.image fun i => insert w (I.erase i)
  label := update s.label w μ

theorem mem_cells_truncate {I' : Finset ℕ} : I' ∈ (s.truncate S w μ).cells ↔
    (I' ∈ s.cells ∧ ¬ S ⊆ I') ∨ ∃ I ∈ s.cells, S ⊆ I ∧ ∃ i ∈ S, insert w (I.erase i) = I' := by
  simp [truncate, and_assoc]

theorem IsUniform.truncate (h : s.IsUniform d) (hw : w ∉ s.ground) :
    (s.truncate S w μ).IsUniform d := by
  intro I' hI'
  rcases mem_cells_truncate.1 hI' with ⟨hI, -⟩ | ⟨I, hI, hS, i, hi, rfl⟩
  · exact ⟨(h I' hI).1.trans (subset_insert _ _), (h I' hI).2⟩
  · refine ⟨insert_subset_insert _ ((erase_subset _ _).trans (h I hI).1), ?_⟩
    rw [card_insert_of_notMem fun hw' => hw ((h I hI).1 (mem_of_mem_erase hw')),
      card_erase_add_one (hS hi), (h I hI).2]

theorem label_truncate_self : (s.truncate S w μ).label w = μ := update_self ..

theorem label_truncate_of_ne {i : ℕ} (h : i ≠ w) : (s.truncate S w μ).label i = s.label i :=
  update_of_ne h ..

/-- A set that does not contain `S` stays in a cell. -/
theorem exists_subset_cell_truncate {T : Finset ℕ} (hST : ¬ S ⊆ T)
    (h : ∃ I ∈ s.cells, T ⊆ I) : ∃ I ∈ (s.truncate S w μ).cells, T ⊆ I := by
  obtain ⟨I, hI, hTI⟩ := h
  by_cases hS : S ⊆ I
  · obtain ⟨i, hi, hiT⟩ := not_subset.1 hST
    refine ⟨insert w (I.erase i), mem_cells_truncate.2 (.inr ⟨I, hI, hS, i, hi, rfl⟩),
      fun j hj => mem_insert_of_mem (mem_erase.2 ⟨by rintro rfl; exact hiT hj, hTI hj⟩)⟩
  · exact ⟨I, mem_cells_truncate.2 (.inl ⟨hI, hS⟩), hTI⟩

/-- No cell of the truncated family contains `S`. -/
theorem not_subset_of_mem_cells_truncate (hw : w ∉ S) {I' : Finset ℕ}
    (hI' : I' ∈ (s.truncate S w μ).cells) : ¬ S ⊆ I' := by
  rcases mem_cells_truncate.1 hI' with ⟨-, h⟩ | ⟨I, hI, hS, i, hi, rfl⟩
  · exact h
  · intro h
    rcases mem_insert.1 (h hi) with rfl | h'
    · exact hw hi
    · exact (notMem_erase i I) h'

/-- A set of numbers in use that lies in a cell of the truncated family lies in a cell of the
original family. -/
theorem exists_subset_cell_of_truncate {T : Finset ℕ} (hT : w ∉ T)
    (h : ∃ I ∈ (s.truncate S w μ).cells, T ⊆ I) : ∃ I ∈ s.cells, T ⊆ I := by
  obtain ⟨I', hI', hTI⟩ := h
  rcases mem_cells_truncate.1 hI' with ⟨h, -⟩ | ⟨I, hI, hS, i, hi, rfl⟩
  · exact ⟨I', h, hTI⟩
  · exact ⟨I, hI, fun j hj => mem_of_mem_erase
      (mem_of_mem_insert_of_ne (hTI hj) (by rintro rfl; exact hT hj))⟩

end LabelledFamily

variable (k : Type*) {U ι : Type*} [Field k] [AddCommGroup U] [Module k U]

/-- A **circuit** of a family of labels: a finite set of indices whose labels are linearly
dependent, such that the labels of every proper subset are linearly independent. -/
def IsCircuit (l : ι → U) (C : Finset ι) : Prop :=
  ¬ LinearIndepOn k l (C : Set ι) ∧ ∀ D ⊂ C, LinearIndepOn k l (D : Set ι)

variable {k}

theorem IsCircuit.nonempty {l : ι → U} {C : Finset ι} (h : IsCircuit k l C) : C.Nonempty := by
  rw [nonempty_iff_ne_empty]
  rintro rfl
  exact h.1 (by simp)

theorem isCircuit_congr {l l' : ι → U} {C : Finset ι} (h : ∀ i ∈ C, l i = l' i) :
    IsCircuit k l C ↔ IsCircuit k l' C := by
  have key (D : Finset ι) (hD : D ⊆ C) :
      LinearIndepOn k l (D : Set ι) ↔ LinearIndepOn k l' (D : Set ι) :=
    linearIndepOn_congr fun i hi => h i (hD hi)
  exact and_congr (not_congr (key C subset_rfl))
    (forall_congr' fun D => forall_congr' fun hD => key D hD.1)

/-- An injective renaming of the indices maps circuits to circuits. -/
theorem IsCircuit.image {κ : Type*} [DecidableEq κ] {l : ι → U} {l' : κ → U} {C : Finset ι}
    (h : IsCircuit k l C) {g : ι → κ} (hg : Set.InjOn g (C : Set ι))
    (hl : ∀ i ∈ C, l' (g i) = l i) : IsCircuit k l' (C.image g) := by
  have key {D : Finset ι} (hD : D ⊆ C) :
      LinearIndepOn k l' (D.image g : Finset κ) ↔ LinearIndepOn k l (D : Set ι) := by
    have h1 : Set.EqOn (l' ∘ g) l (D : Set ι) := fun i hi => hl i (hD hi)
    rw [coe_image, ← linearIndepOn_congr h1]
    exact ⟨fun h2 => h2.comp_of_image (hg.mono (by exact_mod_cast hD)), fun h2 => h2.image_of_comp⟩
  refine ⟨fun hi => h.1 ((key subset_rfl).1 hi), fun T hT => ?_⟩
  obtain ⟨D, hD, rfl⟩ := subset_image_iff.1 hT.1
  have hD' : D ⊆ C := by exact_mod_cast hD
  exact (key hD').2 (h.2 D ⟨hD', fun hCD => hT.2 (image_subset_image hCD)⟩)

/-- Every dependent set of labels contains a circuit. -/
theorem exists_isCircuit_subset {l : ι → U} {D : Finset ι}
    (h : ¬ LinearIndepOn k l (D : Set ι)) : ∃ C ⊆ D, IsCircuit k l C := by
  induction D using Finset.strongInduction with | _ D ih
  by_cases hD : ∃ D' ⊂ D, ¬ LinearIndepOn k l (D' : Set ι)
  · obtain ⟨D', hD', hn⟩ := hD
    obtain ⟨C, hC, hc⟩ := ih D' hD' hn
    exact ⟨C, hC.trans hD'.1, hc⟩
  · push Not at hD
    exact ⟨D, subset_rfl, h, hD⟩

/-- In a circuit every label is in the span of the other labels. -/
theorem IsCircuit.mem_span [DecidableEq ι] {l : ι → U} {C : Finset ι} (h : IsCircuit k l C)
    {i : ι} (hi : i ∈ C) : l i ∈ Submodule.span k (l '' (C.erase i : Finset ι)) := by
  by_contra hn
  refine h.1 ?_
  rw [← insert_erase hi, coe_insert]
  exact (linearIndepOn_insert (by simp)).2 ⟨h.2 _ (erase_ssubset hi), hn⟩

/-- The span of the labels of a circuit with `c` elements has dimension `c - 1`. -/
theorem IsCircuit.finrank_span [DecidableEq ι] {l : ι → U} {C : Finset ι} (h : IsCircuit k l C) :
    Module.finrank k (Submodule.span k (l '' (C : Set ι))) + 1 = C.card := by
  obtain ⟨i, hi⟩ := h.nonempty
  have h1 : Submodule.span k (l '' (C : Set ι)) =
      Submodule.span k (l '' (C.erase i : Finset ι)) := by
    refine le_antisymm (Submodule.span_le.2 ?_)
      (Submodule.span_mono (Set.image_mono (by exact_mod_cast erase_subset i C)))
    rintro _ ⟨j, hj, rfl⟩
    by_cases hij : j = i
    · subst hij
      exact h.mem_span hi
    · exact Submodule.subset_span ⟨j, mem_coe.2 (mem_erase.2 ⟨hij, mem_coe.1 hj⟩), rfl⟩
  have h2 := h.2 _ (erase_ssubset hi)
  have h3 : Set.range (fun j : (C.erase i : Finset ι) => l j) = l '' (C.erase i : Finset ι) := by
    ext x
    simp only [Set.mem_range, Subtype.exists, Set.mem_image, mem_coe, exists_prop]
  rw [h1, ← h3, finrank_span_eq_card (b := fun j : (C.erase i : Finset ι) => l j) h2,
    Fintype.card_coe, card_erase_add_one hi]

namespace LabelledFamily

variable {s : LabelledFamily U} {S C : Finset ℕ} {w d : ℕ} {μ : U}

variable (k) in
/-- The truncation is **admissible** if the label of the additional facet is not in the span of the
labels of any cell that contains `S`. -/
def IsAdmissible (s : LabelledFamily U) (S : Finset ℕ) (μ : U) : Prop :=
  ∀ I ∈ s.cells, S ⊆ I → μ ∉ Submodule.span k (s.label '' (I : Set ℕ))

variable (k) in
/-- The circuits in the cells of the family. -/
def circuits (s : LabelledFamily U) : Set (Finset ℕ) :=
  {C | (∃ I ∈ s.cells, C ⊆ I) ∧ IsCircuit k s.label C}

theorem finite_circuits (s : LabelledFamily U) : (circuits k s).Finite :=
  ((s.cells.biUnion powerset).finite_toSet).subset fun C hC => by
    obtain ⟨⟨I, hI, hCI⟩, -⟩ := hC
    exact mem_coe.2 (mem_biUnion.2 ⟨I, hI, mem_powerset.2 hCI⟩)

/-- All cells have independent labels if and only if there are no circuits. -/
theorem circuits_eq_empty_iff :
    circuits k s = ∅ ↔ ∀ I ∈ s.cells, LinearIndepOn k s.label (I : Set ℕ) := by
  refine ⟨fun h I hI => ?_, fun h => ?_⟩
  · by_contra hn
    obtain ⟨C, hCI, hC⟩ := exists_isCircuit_subset hn
    have : C ∈ circuits k s := ⟨⟨I, hI, hCI⟩, hC⟩
    rw [h] at this
    exact this
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro C ⟨⟨I, hI, hCI⟩, hC⟩
    exact hC.1 ((h I hI).mono (by exact_mod_cast hCI))

/-- At an additional vertex the label of the additional facet is not in the span of the other
labels, so this facet is in no circuit. -/
theorem notMem_of_isCircuit (ha : IsAdmissible k s S μ) {I : Finset ℕ} (hI : I ∈ s.cells)
    (hS : S ⊆ I) {i : ℕ} (hC : C ⊆ insert w (I.erase i))
    (hc : IsCircuit k (s.truncate S w μ).label C) : w ∉ C := by
  intro hwC
  have h1 := hc.mem_span hwC
  refine ha I hI hS ?_
  rw [label_truncate_self] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨j, hj, rfl⟩
  have hj' := mem_erase.1 (mem_coe.1 hj)
  have hjI : j ∈ I := mem_of_mem_erase (mem_of_mem_insert_of_ne (hC hj'.2) hj'.1)
  exact ⟨j, hjI, (label_truncate_of_ne hj'.1).symm⟩

/-- **Admissible truncations create no circuits**, for incidence families: every circuit in a cell
of the truncated family consists of numbers in use before, and it is a circuit in a cell of the
original family. -/
theorem circuits_truncate_subset (h : s.IsUniform d) (hw : w ∉ s.ground)
    (ha : IsAdmissible k s S μ) : circuits k (s.truncate S w μ) ⊆ circuits k s := by
  rintro C ⟨⟨I', hI', hC⟩, hc⟩
  have key (hwC : w ∉ C) : IsCircuit k s.label C :=
    (isCircuit_congr fun i hi => label_truncate_of_ne (by rintro rfl; exact hwC hi)).1 hc
  rcases mem_cells_truncate.1 hI' with ⟨hI, -⟩ | ⟨I, hI, hS, i, hi, rfl⟩
  · exact ⟨⟨I', hI, hC⟩, key fun hwC => hw ((h I' hI).1 (hC hwC))⟩
  · have hwC := notMem_of_isCircuit ha hI hS hC hc
    exact ⟨⟨I, hI, fun j hj => mem_of_mem_erase
      (mem_of_mem_insert_of_ne (hC hj) (by rintro rfl; exact hwC hj))⟩, key hwC⟩

end LabelledFamily

end TopComb.QuasitoricManifolds
