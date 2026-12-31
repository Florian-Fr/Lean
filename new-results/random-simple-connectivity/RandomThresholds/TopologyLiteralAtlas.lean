import RandomThresholds.TopologySimpleBarycentric
import Mathlib.SetTheory.Cardinal.Finite

/-! A genuinely geometric labelled chart atlas, with actual triangular
cells, literal face labels, and a bounded lost-original set. The
structure records finite types rather than introducing a surrogate
enumeration of charts. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
open Classical

structure LiteralSphereAtlas {L A : Type} [DecidableEq L] (test : A→Finset L) where
  Index : Type
  Vertex : Index→Type
  Edge : Index→Type
  Face : Index→Type
  finiteIndex : Finite Index
  finiteVertex : ∀ i, Finite (Vertex i)
  finiteEdge : ∀ i, Finite (Edge i)
  finiteFace : ∀ i, Finite (Face i)
  cells : ∀ i, TriComplex (Vertex i) (Edge i) (Face i)
  lab : ∀ i, Vertex i→L
  original : ∀ i, Face i→Option A
  lost : Set A
  simpleEdges : ∀ i,(cells i).SimpleEdges
  simpleFaces : ∀ i,(cells i).SimpleFaces
  sphere : ∀ i, letI : DecidableEq (Vertex i) := Classical.decEq _
    (cells i).simplePrecomplex.IsCombinatorialSphere 2
  good : ∀ i f a,original i f=some a→
    letI : DecidableEq (Vertex i) := Classical.decEq _
    ((cells i).faceVertexSet f).image (lab i)=test a
  cover : ∀ a,a∉lost→∃ i f,original i f=some a

namespace LiteralSphereAtlas
variable {L A : Type} [DecidableEq L] (test : A→Finset L) (T : LiteralSphereAtlas test)

abbrev Roles := Σ i : T.Index,T.Vertex i
abbrev Facets := Σ i : T.Index,T.Face i
abbrev Aux := {u : T.Facets test // T.original u.1 u.2=none}
noncomputable def vertexCount : ℕ := Nat.card (T.Roles test)
noncomputable def faceCount : ℕ := Nat.card (T.Facets test)
noncomputable def auxCount : ℕ := Nat.card (T.Aux test)
def labelRange : Set L := Set.range (fun u : T.Roles test => T.lab u.1 u.2)

theorem auxCount_bound [Finite A] :
    T.auxCount test+Nat.card A≤T.faceCount test+Nat.card T.lost := by
  classical
  let : Finite T.Index := T.finiteIndex
  let : ∀ i,Finite (T.Face i) := T.finiteFace
  let G := {u : T.Facets test // T.original u.1 u.2≠none}
  let R := {a : A // a∉T.lost}
  let c (a : R) := Classical.choose (T.cover a.1 a.2)
  let f (a : R) := Classical.choose (Classical.choose_spec (T.cover a.1 a.2))
  have hcf (a : R) : T.original (c a) (f a)=some a.1 :=
    Classical.choose_spec (Classical.choose_spec (T.cover a.1 a.2))
  let inj (a : R) : G := ⟨⟨c a,f a⟩,by simp [hcf]⟩
  have hinj (a : R) : T.original (inj a).1.1 (inj a).1.2=some a.1 := hcf a
  have hR := Nat.card_le_card_of_injective inj (fun a b h => Subtype.ext
    (Option.some.inj ((hinj a).symm.trans ((congrArg
      (fun u : G => T.original u.1.1 u.1.2) h).trans (hinj b)))))
  have hA : Nat.card A=Nat.card R+Nat.card T.lost := by
    have h := (Nat.card_congr (Equiv.sumCompl (fun a : A => a∉T.lost))).symm
    rw [Nat.card_sum] at h
    simpa only [not_not] using h
  have hT : Nat.card (T.Facets test)=Nat.card (T.Aux test)+Nat.card G :=
    (Nat.card_congr (Equiv.sumCompl (fun u : T.Facets test => T.original u.1 u.2=none))).symm.trans Nat.card_sum
  unfold auxCount faceCount
  omega

end LiteralSphereAtlas
end RandomThresholds
