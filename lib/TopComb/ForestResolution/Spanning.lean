module

public import TopComb.ForestResolution.Selection

/-!
# Predecessor forests suffice for the incidence image

Spanning at a grade follows by induction over the Hasse diagram. For
each earlier relation, transport its expression in a predecessor forest.
This permits the algorithm to discard the other edges of that grade.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.ForestResolution

variable {P : Type u} [PartialOrder P] {k : Type} [Field k]
variable {X Y Z : Diagram P k}
open TopComb.TowerBases

namespace Forest

variable {B : Grading Y} {p : Y ⟶ X} (F : Forest B p)
variable {s t : P} {i : B.Labels}

/-- Relation labels present in the active graph at a grade. -/
def graph (s : P) := active B s (fun t _ => F.tree t)

/-- Edges not retained by the spanning forest at this grade. -/
def chords (s : P) := F.graph s \ F.tree s

theorem inherited (h : t ⋖ s) (hi : i ∈ F.tree t) : i ∈ F.graph s :=
  .inr ⟨t,h,hi⟩

variable [Finite P]

theorem present (hi : i ∈ F.graph s) : B.birth i ≤ s := by
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    rcases hi with he | ⟨t,ht,hi⟩
    · exact he.le
    exact le_trans (ih t ht.lt (F.sub t hi)) ht.le

theorem tree_present (hi : i ∈ F.tree s) : B.birth i ≤ s :=
  F.present (F.sub s hi)

theorem spans_all (hi : B.birth i ≤ s) :
    column B p s i ∈ Submodule.span k (column B p s '' F.tree s) := by
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    rcases hi.eq_or_lt with he | hl
    · exact F.spans s ⟨i,.inl he,rfl⟩
    obtain ⟨t,hit,ht⟩ := exists_le_covBy_of_lt hl
    have hs : Submodule.map (structureMap X ht.le)
        (Submodule.span k (column B p t '' F.tree t)) ≤
        Submodule.span k (column B p s '' F.tree s) := by
      rw [Submodule.map_span]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨_,⟨j,hj,rfl⟩,rfl⟩
      rw [move_column B p ht.le (F.tree_present hj)]
      exact F.spans s ⟨j,F.inherited ht hj,rfl⟩
    exact hs ⟨_,ih t ht.lt hit,move_column B p ht.le hit⟩

theorem full (s : P) :
    LinearMap.range (p.app s).hom ≤ Submodule.span k (column B p s '' F.tree s) := by
  rw [LinearMap.range_le_iff_comap]
  refine top_unique ?_
  rw [← (B.columns.basis s).span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨i,hi⟩,rfl⟩
  change B.birth i ≤ s at hi
  rw [← unit_eq B hi]
  exact F.spans_all hi

omit [Finite P] in
theorem size (A : Grading X) (s : P) : Nat.card (F.tree s) ≤ Nat.card A.Labels := by
  have := B.finite
  let _ := Fintype.ofFinite (F.tree s)
  have := A.pointwise s
  rw [Nat.card_eq_fintype_card]
  exact (F.indep s).fintype_card_le_finrank.trans (TowerSize.available A s)

end Forest

end TopComb.ForestResolution
