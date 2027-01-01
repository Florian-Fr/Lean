module

public import TopComb.GridVacancy.Reflection

/-!
# Labels for the complementary configuration

A moving particle gives a reflected particle and each unused vertex
gives a stationary particle. Their carriers are pairwise disjoint.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex Finset
open scoped Classical

namespace TopComb.GridVacancy

variable {V : Type} {K : AbstractSimplicialComplex V} {α : Type} {n m : ℕ}

/-- Labels of particles in the interior of edges. -/
abbrev Moving (x : Layout K α) := {i : α // (x.val i).val.support.card = 2}

/-- Vertices belonging to no carrier. -/
abbrev Free (x : Layout K α) := {v : V // ∀ i, (x.val i).val v = 0}

/-- A label for each particle of the dual configuration. -/
abbrev Labels (x : Layout K α) := Moving x ⊕ Free x

variable [Fintype V] (x : Layout K α)

/-- Reflect a moving particle. -/
def reverse (i : Moving x) : K.Realization :=
  (reflects (x.val i.val) i.property).choose

theorem reverse_apply (i : Moving x) (v : V) :
    (reverse x i).val v = rest (x.val i.val) v :=
  (reflects (x.val i.val) i.property).choose_spec v

theorem covered (i : Moving x) {v : V} (h : (reverse x i).val v ≠ 0) :
    (x.val i.val).val v ≠ 0 := by
  intro e
  exact h (by rw [reverse_apply]; simp [rest,e])

omit [Fintype V] in
theorem stationary {u v : V} (h : (K.vertex u).val v ≠ 0) : u = v := by
  by_contra g
  simp [g] at h

theorem separate (i : Moving x) (j : Free x) (v : V) :
    (reverse x i).val v = 0 ∨ (K.vertex j.val).val v = 0 := by
  by_contra! h
  have hv := stationary h.2
  exact covered x i h.1 (hv ▸ j.property i.val)

/-- The dual placement with its natural labels. -/
def dual : Layout K (Labels x) := by
  refine ⟨Sum.elim (reverse x) (fun j => K.vertex j.val),?_⟩
  rintro (i|i) (j|j) h v
  · by_contra! he
    exact h (congrArg Sum.inl (Subtype.ext (unique x (covered x i he.1) (covered x j he.2))))
  · exact separate x i j v
  · exact (separate x j i v).symm
  · by_contra! he
    exact h (congrArg Sum.inr (Subtype.ext ((stationary he.1).trans (stationary he.2).symm)))

end TopComb.GridVacancy
