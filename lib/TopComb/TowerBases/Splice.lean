module

public import TopComb.TowerBases.Minimum

/-!
# Comparing with presentations that have no second term

Any projective presentation can be extended by a projective cover of its
relation kernel. The minimality comparison then applies to both original
terms independently of the chosen continuation.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerBases

variable {P : Type u} [PartialOrder P] {k : Type} [Field k]
variable {X Y Z : Diagram P k}

variable [Finite P]

/-- Select generators for the relations among the relations. -/
def continued (B : Grading Y) (p : Y ⟶ Z) : Choice (ker p) :=
  (select_columns (ker_finite p B.pointwise) (fun _ => Set.univ)
    (by intro; rw [Submodule.span_univ,sup_top_eq])).choose

/-- Splice a projective cover onto a presentation as in (8). -/
def splice (A : Generators X) (B : Grading Y) (p : Y ⟶ A.G)
    (hex : Exact p A.α) : Resolution X :=
  let C := continued B p
  ⟨A,Y,C.source,B,C.grade,p,C.aug ≫ incl p,hex,Generators.exact_ker p C.generators⟩

theorem splice_minimal (A : Generators X) (B : Grading Y) (p : Y ⟶ A.G)
    (hex : Exact p A.α) (ha : Cover A.α) (hp : ∀ s, LinearMap.ker (p.app s).hom ≤ rad Y s) :
    Minimal (splice A B p hex) := by
  refine ⟨ha.2,hp,?_⟩
  intro s x hx
  exact (continued B p).cover.2 s
    (LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp hx)))

/-- Both summand counts are minimal among all projective presentations. -/
theorem Minimal.presentation {R : Resolution X} (h : Minimal R) (A : Generators X)
    (B : Grading Y) (p : Y ⟶ A.G) (hex : Exact p A.α) :
    Nat.card R.graded.Labels ≤ Nat.card A.graded.Labels ∧
      Nat.card R.rel.Labels ≤ Nat.card B.Labels := by
  have hh := h.summands (splice A B p hex)
  exact ⟨hh.1,hh.2.1⟩

/-- Theorem 45 with the count in Definition 13, for any competing
presentation and any order used by the scan. -/
theorem scanned_minimum (k : Type) [Field k] [CharP k 2]
    {V : P → Type u} [∀ s, LinearOrder (V s)] [∀ s, Finite (V s)] (T : Tower V) (n : ℕ) :
    ∃ R : Resolution (T.chains k n), Graphic (simplices k T n) R ∧
      Scanned (simplices k T n) R ∧
      ∀ (A : Generators (T.chains k n)) {Y : Diagram P k}
        (B : Grading Y) (p : Y ⟶ A.G), Exact p A.α →
        Nat.card R.graded.Labels ≤ Nat.card A.graded.Labels ∧
        Nat.card R.rel.Labels ≤ Nat.card B.Labels := by
  obtain ⟨R,h,hs⟩ := scanned_chain k T n
  exact ⟨R,h,hs,fun A _ B p hp => h.1.presentation A B p hp⟩

end TopComb.TowerBases
