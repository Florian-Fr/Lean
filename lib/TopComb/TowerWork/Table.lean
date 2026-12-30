module

public import TopComb.TowerWork.Visits

/-!
# Evaluating the scan using component labels

Two label lookups and a mark test suffice for each candidate. Each
accepted column marks its source component. Connectivity in the inherited
graph is enough to assign labels.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerWork

open TopComb.TowerBases TopComb.ForestResolution

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}
variable [Finite P] (A : Presentation X)

section Pass

variable {U I : Type*} (a b : U → I)

/-- Right-to-left scan, retaining the accepted rows and marked source labels. -/
def pass : List U → Set U × Set I
  | [] => (∅,∅)
  | x :: xs =>
    let r := pass xs
    if a x = b x ∨ a x ∈ r.2 then r else (insert x r.1, insert (a x) r.2)

theorem marks (xs : List U) : (pass a b xs).2 = a '' (pass a b xs).1 := by
  induction xs with
  | nil => simp [pass]
  | cons x xs ih =>
    rw [pass]
    split <;> simp only [ih, Set.image_insert_eq]

end Pass

/-- A fixed label for each component in the predecessor graph. -/
def label (s : P) (i : Option (Available A.R.toGenerators s)) :=
  ((rad (ker A.R.α) s).map ((incl A.R.α).app s).hom).mkQ
    (vertex (A.R.graded.columns.basis s) i)

theorem label_eq (s : P) (i j : Option (Available A.R.toGenerators s)) :
    label A s i = label A s j ↔ sameComponent A s i j := by
  rw [label,label,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact same_iff _ _ _ _ (inherited_span (treeRows A) (rows_span A) s) (inherited_edge A s) i j

/-- The component table and the column scan agree in any order. -/
theorem pass_eq (s : P)
    (a b : (ker A.R.α).obj s → Option (Available A.R.toGenerators s))
    (L : List ((ker A.R.α).obj s))
    (h : ∀ x ∈ L, ToRep (A.R.graded.columns.basis s) (LinearMap.ker (A.R.α.app s).hom)
      (proj A s) x (a x) (b x)) :
    (pass (label A s ∘ a) (label A s ∘ b) L).1 = greedy (rad (ker A.R.α) s) L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hs (y) (hy : y ∈ greedy (rad (ker A.R.α) s) xs) :=
      h y (List.mem_cons_of_mem _ (greedy_subset _ xs hy))
    have ht := test A s x (a x) (b x) (h x List.mem_cons_self)
      (greedy (rad (ker A.R.α) s) xs) a (fun y hy => ⟨b y,hs y hy⟩)
    specialize ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have he : (label A s ∘ a) x = (label A s ∘ b) x ∨
        (label A s ∘ a) x ∈ (pass (label A s ∘ a) (label A s ∘ b) xs).2 ↔
        (rad (ker A.R.α) s).mkQ x ∈ Submodule.span k
          ((rad (ker A.R.α) s).mkQ '' greedy (rad (ker A.R.α) s) xs) := by
      rw [marks,ih,Set.mem_image]
      refine Iff.trans (or_congr (label_eq A _ _ _) (exists_congr fun y =>
        and_congr_right fun _ => eq_comm.trans (label_eq A _ _ _))) ht.symm
    rw [pass,greedy]
    split
    · rename_i hx
      rw [ite_eq_left (he.mp hx),ih]
    · rename_i hx
      rw [ite_eq_right (mt he.mpr hx)]
      exact congrArg (insert x) ih

/-- One scan suffices, with one entry per distinct incoming column. -/
theorem marked_scan (s : P) :
    ∃ a b : (ker A.R.α).obj s → Option (Available A.R.toGenerators s),
      (pass (label A s ∘ a) (label A s ∘ b) (A.order s).dedup).1 = TowerBases.born A.R s := by
  have h (x : (ker A.R.α).obj s) :
      ∃ i j, x ∈ A.reps.candidates s → ToRep (A.R.graded.columns.basis s)
        (LinearMap.ker (A.R.α.app s).hom) (proj A s) x i j := by
    by_cases hx : x ∈ A.reps.candidates s
    · obtain ⟨i,j,he⟩ := toRep A s x hx
      exact ⟨i,j,fun _ => he⟩
    exact ⟨none,none,fun g => (hx g).elim⟩
  choose a b hab using h
  refine ⟨a,b,?_⟩
  rw [compact_scan]
  apply pass_eq
  intro x hx
  exact hab x (by rw [← A.candidates]; exact List.mem_dedup.mp hx)

end TopComb.TowerWork
