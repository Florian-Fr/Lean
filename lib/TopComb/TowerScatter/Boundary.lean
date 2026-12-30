module

public import TopComb.TowerScatter.Product

/-!
# Rows created by Boundary and by the presentation scan

The Boundary routine takes the previously selected representative of
each face of a simplex generator. Its list has one row per deleted
vertex. The presentation scan supplies one or two row labels per
relation, including edges to the graveyard.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open scoped Classical

universe u

namespace TopComb.TowerScatter

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X Y Z : Diagram P k}

variable (A : Presentation X) (B : Presentation Y)

/-- Writing a local column as a sum of at most `b` target basis elements. -/
def Short (D : Coordinate X) (E : Coordinate Y) (f : X ⟶ Y) (b : ℕ) :=
  ∀ s i, ∃ L : List (E.index s), L.length ≤ b ∧
    (L.map (E.basis s)).sum = (f.app s).hom (D.basis s i)

/-- Sparse representation of the lift obtained by the chosen local sections. -/
theorem lift_table (f : X ⟶ Y) {b : ℕ} (h : Short A.basis B.basis f b) :
    Nonempty (Table A.R.graded B.R.graded
      (liftColumn A.R.graded (A.R.α ≫ f) B.reps.sectionMap) b) := by
  have hx (i : A.R.graded.Labels) :
      ∃ L : List (Row B.R.graded (A.R.graded.birth i)), L.length ≤ b ∧
      value B.R.graded (A.R.graded.birth i) L =
        B.reps.sectionMap _ (((A.R.α ≫ f).app _).hom (initial A.R.graded i)) := by
    let s := A.R.graded.birth i
    have hi : (A.R.α.app s).hom (initial A.R.graded i) = 0 ∨
        ∃ j, (A.R.α.app s).hom (initial A.R.graded i) = A.basis.basis s j :=
      A.graphic.2.1 s ⟨i,le_rfl⟩
    rw [comp_val]
    rcases hi with he | ⟨j,he⟩
    · refine ⟨[],Nat.zero_le _,?_⟩
      rw [he,map_zero,map_zero,value_nil]
    obtain ⟨L,hL,hf⟩ := h s j
    refine ⟨L.map (B.reps.rep s),by simpa using hL,?_⟩
    rw [he,← hf,map_list_sum,value,List.map_map,List.map_map]
    congr 2
    exact funext fun a => (B.reps.section_basis s a).symm
  choose l hl he using hx
  exact ⟨⟨l,fun i => by rw [lift_initial]; exact he i,hl⟩⟩

variable [CharP k 2]

/-- Singleton and doubleton incidence columns in characteristic two. -/
theorem edge_table : Nonempty (Table A.R.rel A.R.graded A.R.p 2) := by
  have hx (i : A.R.rel.Labels) :
      ∃ L : List (Row A.R.graded (A.R.rel.birth i)), L.length ≤ 2 ∧
      value A.R.graded (A.R.rel.birth i) L = (A.R.p.app _).hom (initial A.R.rel i) := by
    have hi : Edge (A.R.graded.columns.basis (A.R.rel.birth i))
        ((A.R.p.app _).hom (initial A.R.rel i)) := A.graphic.2.2 i
    rcases hi with ⟨a,ha⟩ | ⟨a,b,_,hab⟩
    · refine ⟨[a],by simp,?_⟩
      rw [ha,value_cons,value_nil,add_zero]
    refine ⟨[a,b],by simp,?_⟩
    rw [hab,value_cons,value_cons,value_nil,add_zero,sub_eq_add_neg,
      ← neg_one_smul k,CharTwo.neg_one_eq_one,one_smul]
  choose l hl he using hx
  exact ⟨⟨l,he,hl⟩⟩

open TauCeti AbstractSimplicialComplex

variable {V : P → Type u} [∀ s, LinearOrder (V s)] (T : Tower V) (k)

/-- Deleted-vertex expansion, with one representative per face. -/
theorem boundary_short (n b : ℕ)
    (hb : ∀ s, RealizationCell (T.K s) (n+1) → n+2 ≤ b) :
    Short (simplices k T (n+1)) (simplices k T n) (T.boundary k n) b := by
  intro s i
  let c : RealizationCell (T.K s) (n+1) := i
  change ∃ L : List (RealizationCell (T.K s) n), L.length ≤ b ∧
    (L.map (Finsupp.basisSingleOne (R := k))).sum =
      OrderedSimplicialChain.boundary k n (K := T.K s) (Finsupp.single c 1)
  refine ⟨(Finset.univ : Finset (Fin (n+2))).toList.map c.face,?_,?_⟩
  · simpa using hb s c
  rw [List.map_map,Finset.sum_map_toList,OrderedSimplicialChain.boundary_single]
  simp only [Function.comp_apply,CharTwo.neg_one_eq_one,
    one_pow,one_smul]
  rfl

end TopComb.TowerScatter
