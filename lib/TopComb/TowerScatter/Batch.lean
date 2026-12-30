module

public import TopComb.TowerScatter.Evaluation

/-!
# Sharing the edge dictionary and the image records

Compute the dictionary once per Hasse edge. Process all simplex
records in one batch, retaining the image lists, survival flags and
charges. The union of surviving label sets describes the indexed
insertions into the active list.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open scoped Classical

universe u

namespace TopComb.TowerScatter

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X Y Z : Diagram P k}

open Finset TopComb.TowerEvents

universe v

namespace Events

variable {α : Type v} (D : Code P α)

/-- A single dictionary supplies every vertex substitution at the edge. -/
def batch (x y : P) (B : Finset (Finset α)) : List (Result α) × ℕ :=
  let F := fill x y D.C.toList
  let R := B.toList.map (fun σ => replace F.1 σ.toList)
  (R,1 + F.2 + (R.map fun r => 2 + r.steps).sum)

/-- The set of image keys written by the live records. -/
def keys (L : List (Result α)) : Finset (Finset α) :=
  ((L.filter (fun r => r.live)).map (fun r => r.labels.toFinset)).toFinset

omit [PartialOrder P] in
theorem batch_charge (x y : P) (B : Finset (Finset α)) :
    (batch D x y B).2 = edgeCharge D x y B := by
  simp only [batch,List.map_map,Finset.sum_map_toList]
  rfl

omit [PartialOrder P] in
theorem batch_keys (x y : P) (B : Finset (Finset α)) :
    keys (batch D x y B).1 =
      (B.filter fun σ => (update D x y σ).live).image
        (fun σ => (update D x y σ).labels.toFinset) := by
  ext τ
  simp [keys,batch,update,lookup]
  grind

variable [Finite P]

/-- A grade uses the same batch for the image labels and the operation count. -/
def collect (M : Active P α) (y : P) : Finset (Finset α) × ℕ :=
  let R := fun x => batch D x y (M x)
  (D.atGrade y ∪ (parents y).biUnion fun x => keys (R x).1,
    1 + 2 * D.S.card + ∑ x ∈ parents y, (R x).2)

theorem collect_eq (M : Active P α) (y : P) :
    collect D M y = (gather D M y,gradeCharge D M y) := by
  simp only [collect,batch_keys,batch_charge,gather,gradeCharge]

/-- Recover the vertex lists of every active simplex and measure the decoding pass. -/
def sweep : List P → Active P α × ℕ
  | [] => (fun _ => ∅,0)
  | y :: L =>
    let r := sweep L
    let q := collect D r.1 y
    (Function.update r.1 y q.1,q.2 + r.2)

theorem sweep_eq (L : List P) : sweep D L = run D L := by
  induction L with
  | nil => rfl
  | cons y L ih => simp only [sweep,ih,collect_eq,run]

end Events

end TopComb.TowerScatter
