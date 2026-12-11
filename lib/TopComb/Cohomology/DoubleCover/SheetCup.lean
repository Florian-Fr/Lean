module

public import TopComb.Cohomology.DoubleCover.Class
public import TopComb.Cohomology.ModTwo.Basic
public import TopComb.Cohomology.ModTwo.CupPowers

@[expose] public section

/-!
# Cup powers of the sheet cocycle on simplices

The cup powers of a degree-one cocycle are represented by products of successive label differences
along the vertices of a simplex (`Height.DoubleCover.cup_value_on_lift`).

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/SheetCupFormula.lean`.
-/

noncomputable section
namespace TopComb.Height.DoubleCover

open CategoryTheory MonoidalCategory TauCeti Convexity
open scoped Simplicial
variable {X : Type} [TopologicalSpace X]

/-- The value at a vertex of an arbitrary singular simplex. -/
abbrev vertexAt {n : ℕ} (s : (Sing X) _⦋n⦌) (i : Fin (n+1)) : X :=
  (TopCat.of X).toSSetObjEquiv _ s (StdSimplex.single i)

theorem vertexAt_face {n k : ℕ} (s : (Sing X) _⦋n⦌) (f : ⦋k⦌ ⟶ ⦋n⦌) (i : Fin (k+1)) :
    vertexAt ((Sing X).map f.op s) i = vertexAt s (f i) := by
  rw [vertexAt,TopCat.toSSetObjEquiv_naturality_apply,StdSimplex.map_single]

/-- The product of the successive label differences along an ordered list of vertices. -/
def consecutive (n : ℕ) : (Fin (n+2) → F) → F := match n with
  | Nat.zero => fun a => a 1 - a 0
  | Nat.succ n => fun a => (a 1 - a 0) * consecutive n (fun i => a i.succ)

/-- A singular cocycle representing the positive cup powers of a degree-one cocycle. -/
def cupCycles (z : Z (Sing X)) (n : ℕ) : ↥((Cx (Sing X)).cycles (n+1)) := match n with
  | Nat.zero => z
  | Nat.succ n => TauCeti.ChainComplex.cupCycles F ((TopCat.of X).alexanderWhitneyDiagonal (λ_ R).inv)
      (λ_ R).hom 1 (n+1) (n+1+1) (by omega) z (cupCycles z n)

theorem cupCycles_class (z : Z (Sing X)) (n : ℕ) :
    (Cx (Sing X)).homologyπ (n+1) (cupCycles z n) = power (cl _ z) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [power,← ih]
    exact ((TopCat.of X).singularCup_homologyπ F (λ_ R).inv (λ_ R).hom _ _ _ _ z (cupCycles z n)).symm

abbrev cycleValue {n : ℕ} (z : (Cx (Sing X)).cycles n) (s : (Sing X) _⦋n⦌) : F :=
  valC _ n ((Cx (Sing X)).iCycles n z) s

private theorem face_map {Y : Type} [TopologicalSpace Y] (g : C(X,Y)) {n k : ℕ}
    (s : (Sing X) _⦋n⦌) (θ : ⦋k⦌ ⟶ ⦋n⦌) :
    (Sing Y).map θ.op ((singMap g).app _ s) = (singMap g).app _ ((Sing X).map θ.op s) :=
  (ConcreteCategory.congr_hom ((singMap g).naturality θ.op) s).symm

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [MulAction ℤˣ E]
variable {p : C(E,B)} (hp : IsQuotientCoveringMap p ℤˣ) (l : Label E)

/-- On a simplex with any chosen lift, the singular cup-power cocycle is the product
of the differences of the labels of consecutive lifted vertices. -/
theorem cup_value_on_lift (n : ℕ) (s : (Sing E) _⦋n+1⦌) :
    cycleValue (cupCycles (cocycle hp l) n) ((singMap p).app _ s) =
      consecutive n (fun i => l.value (vertexAt s i)) := by
  induction n with
  | zero => exact (edge_cocycle hp l _).trans (parity_lift hp l s)
  | succ n ih =>
    let front := SimplexCategory.subinterval (n := n+2) 0 1 (by omega)
    let back := SimplexCategory.subinterval (n := n+2) 1 (n+1) (by omega)
    rw [cycleValue,cupCycles,TauCeti.ChainComplex.iCycles_cupCycles]
    refine (TopCat.cochainValuesEquiv_cupCochain_alexanderWhitneyDiagonal (TopCat.of B) F
      1 (n+1) (n+2) (by omega) ((Cx (Sing B)).iCycles 1 (cocycle hp l))
      ((Cx (Sing B)).iCycles _ (cupCycles (cocycle hp l) n)) ((singMap p).app _ s)).trans ?_
    change edge (cocycle hp l) ((Sing B).map front.op ((singMap p).app _ s)) *
      cycleValue (cupCycles (cocycle hp l) n) ((Sing B).map back.op ((singMap p).app _ s)) = _
    rw [face_map,face_map,edge_cocycle,parity_lift,ih]
    change (l.value (vertexAt ((Sing E).map front.op s) 1) -
      l.value (vertexAt ((Sing E).map front.op s) 0)) *
      consecutive n (fun i => l.value (vertexAt ((Sing E).map back.op s) i)) = _
    simp only [vertexAt_face]
    rfl

end TopComb.Height.DoubleCover
