module

public import TopComb.TowerScatter.Boundary

/-!
# Sparse data for the two systems in Lift

The supplied tables use the same representatives as the maps in (16)
of arXiv:2505.08755. In particular, the second product uses the lift on
the intermediate generators at their own birth grades.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open scoped Classical

universe u

namespace TopComb.TowerScatter

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X Y Z : Diagram P k}

variable [Finite P] (S : Segment P k) (U : Presentation S.R) (M : Presentation S.C)
    (W : Presentation S.L) (a b : ℕ)

/-- The two generator matrices and the first relations of the middle term. -/
structure Tables where
  /-- Incoming boundary lifted on generators. -/
  incoming : Table U.R.graded M.R.graded (lifts S U M W).d a
  /-- Outgoing boundary lifted on generators. -/
  outgoing : Table M.R.graded W.R.graded (lifts S U M W).e b
  /-- Incidence matrix of the middle term. -/
  first : Table M.R.rel M.R.graded M.R.p 2

theorem of_short [CharP k 2] (hd : Short U.basis M.basis S.d a)
    (he : Short M.basis W.basis S.e b) :
    Nonempty (Tables S U M W a b) := by
  obtain ⟨D⟩ := lift_table U M S.d hd
  obtain ⟨E⟩ := lift_table M W S.e he
  obtain ⟨H⟩ := edge_table M
  exact ⟨⟨D,E,H⟩⟩

variable {S U M W a b}

namespace Tables

variable (H : Tables S U M W a b)

/-- Right-hand side used to compute the relation lift. -/
def relation : Table M.R.rel W.R.graded (M.R.p ≫ (lifts S U M W).e) (2*b) :=
  H.first.mul H.outgoing

/-- Right-hand side used to correct the composite of the generator lifts. -/
def composite : Table U.R.graded W.R.graded
    ((lifts S U M W).d ≫ (lifts S U M W).e) (a*b) :=
  H.incoming.mul H.outgoing

include H in
theorem relation_support (i : M.R.rel.Labels) :
    (rows W.R.graded (M.R.rel.birth i)
      (((M.R.p ≫ (lifts S U M W).e).app _).hom (initial M.R.rel i))).ncard ≤ 2*b :=
  H.relation.support i

include H in
theorem composite_support (i : U.R.graded.Labels) :
    (rows W.R.graded (U.R.graded.birth i)
      ((((lifts S U M W).d ≫ (lifts S U M W).e).app _).hom
        (initial U.R.graded i))).ncard ≤ a*b :=
  H.composite.support i

end Tables

open TauCeti AbstractSimplicialComplex

variable {V : P → Type u} [∀ s, LinearOrder (V s)] [∀ s, Finite (V s)]
    (T : Tower V) (k) [CharP k 2]

/-- Tables for any chain degree, using an empty list for the outgoing
boundary in degree zero. -/
theorem tower_tables (n : ℕ)
    (ha : ∀ s, RealizationCell (T.K s) (n+1) → n+2 ≤ a)
    (hb : ∀ s, RealizationCell (T.K s) n → n+1 ≤ b) :
    Nonempty (Tables (T.segment k n) (right k T n) (middle k T n) (target k T n) a b) := by
  apply of_short
  · cases n with
    | zero =>
      change Short (degree k T 1).basis (degree k T 0).basis (T.boundary k 0) a
      rw [degree_basis,degree_basis]
      exact boundary_short k T 0 a ha
    | succ m =>
      change Short (degree k T (m+2)).basis (degree k T (m+1)).basis (T.boundary k (m+1)) a
      rw [degree_basis,degree_basis]
      exact boundary_short k T (m+1) a ha
  cases n with
  | zero =>
    intro s i
    exact ⟨[],Nat.zero_le _,rfl⟩
  | succ m =>
    change Short (degree k T (m+1)).basis (degree k T m).basis (T.boundary k m) b
    rw [degree_basis,degree_basis]
    exact boundary_short k T m b hb

/-- Bounds independent of any dimension ceiling. -/
theorem by_degree (n : ℕ) :
    Nonempty (Tables (T.segment k n) (right k T n) (middle k T n) (target k T n)
      (n+2) (n+1)) :=
  tower_tables k T n (fun _ _ => le_rfl) (fun _ _ => le_rfl)

end TopComb.TowerScatter
