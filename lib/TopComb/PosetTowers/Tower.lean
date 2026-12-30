module

public import TopComb.PosetTowers.Representation
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap

/-!
# Projective implicit representations for simplicial towers

Definition 1 and Theorem 22 of arXiv:2505.08755. At each grade choose a
vertex order to orient the simplices. There is no order condition on a
transition, and the induced chain map kills every collapsed simplex.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules
open scoped Classical

universe u

namespace TopComb.PosetTowers

variable {P : Type u} [Preorder P] {k : Type} [Field k]

open TauCeti PreAbstractSimplicialComplex

/-- A simplicial complex at each grade and functorial simplicial maps
along the order, as in Definition 1 of arXiv:2505.08755. -/
structure Tower (V : P → Type u) [∀ s, LinearOrder (V s)] where
  /-- The complex at each grade. -/
  K : ∀ s, AbstractSimplicialComplex (V s)
  /-- The simplicial structure maps. -/
  transition : ∀ {s t}, s ≤ t → SimplicialMap (K s).toPreAbstractSimplicialComplex
    (K t).toPreAbstractSimplicialComplex
  refl : ∀ s, transition (le_refl s) = SimplicialMap.id _
  trans : ∀ {s t r} (h : s ≤ t) (g : t ≤ r),
    transition (h.trans g) = (transition g).comp (transition h)

namespace Tower

variable {V : P → Type u} [∀ s, LinearOrder (V s)] (T : Tower V)
variable (k)

/-- Simplicial chains as a persistence module. -/
def chains (n : ℕ) : Diagram P k where
  obj s := ModuleCat.of k (OrderedSimplicialChain (T.K s) k n)
  map f := ModuleCat.ofHom (OrderedSimplicialChain.map k (T.transition (leOfHom f)) n)
  map_id s := by
    change ModuleCat.ofHom (OrderedSimplicialChain.map k (T.transition (le_refl s)) n) = _
    rw [T.refl, OrderedSimplicialChain.map_id]
    rfl
  map_comp {s t r} f g := by
    change ModuleCat.ofHom (OrderedSimplicialChain.map k
      (T.transition ((leOfHom f).trans (leOfHom g))) n) = _
    rw [T.trans, OrderedSimplicialChain.map_comp]
    rfl

/-- Naturality of the simplicial boundary. -/
def boundary (n : ℕ) : T.chains k (n+1) ⟶ T.chains k n :=
  homMk _ _ (fun s => OrderedSimplicialChain.boundary (K := T.K s) k n) fun h x =>
    LinearMap.congr_fun (OrderedSimplicialChain.boundary_comp_map (R := k) (T.transition h) n) x

/-- The ordinary, unaugmented three-term chain segment in degree `n`.
In degree zero the outgoing map is zero. -/
def segment : ℕ → Segment P k
  | 0 => {
      R := T.chains k 1
      C := T.chains k 0
      L := (CategoryTheory.Functor.const P).obj (ModuleCat.of k PUnit)
      d := T.boundary k 0
      e := homMk _ _ (fun _ => 0) (by intro s t h x; simp)
      zero := fun _ _ => rfl }
  | n+1 => {
      R := T.chains k (n+2)
      C := T.chains k (n+1)
      L := T.chains k n
      d := T.boundary k (n+1)
      e := T.boundary k n
      zero := fun s x =>
        LinearMap.congr_fun (OrderedSimplicialChain.boundary_boundary (K := T.K s) k n) x }

/-- The simplicial homology of the tower in degree `n`. -/
abbrev homology (n : ℕ) : Diagram P k := (T.segment k n).homology

variable [∀ s, Finite (V s)]

theorem chains_finite (n : ℕ) : IsPointwiseFinite (T.chains k n) := by
  intro s
  let _ := Fintype.ofFinite (V s)
  change Module.Finite k (OrderedSimplicialChain (T.K s) k n)
  exact Module.Finite.of_basis Finsupp.basisSingleOne

variable [Finite P]

/-- For every simplicial tower, the block segment is defined in each degree. -/
def representation (n : ℕ) : Segment P k :=
  ((T.segment k n).blocks
    (by cases n <;> exact T.chains_finite _ _)
    (by cases n <;> exact T.chains_finite _ _)
    (by
      cases n with
      | zero =>
        intro s
        change Module.Finite k PUnit
        infer_instance
      | succ n => exact T.chains_finite _ _)).segment

/-- Theorem 22 of arXiv:2505.08755 for the simplicial chains of any
finite poset tower, including arbitrary vertex identifications. -/
theorem representation_spec (n : ℕ) :
    IsPiRep (T.segment k n) (T.representation k n) ∧
      Nonempty (Comparison (T.segment k n) (T.representation k n)) := by
  unfold representation
  exact ⟨Correction.isPiRep _, ⟨Correction.comparison _⟩⟩

theorem homology_iso (n : ℕ) :
    Nonempty ((T.representation k n).homology ≅ T.homology k n) :=
  (T.representation_spec k n).1.homology

end Tower

end TopComb.PosetTowers
