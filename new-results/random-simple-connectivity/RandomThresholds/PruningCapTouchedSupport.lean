import RandomThresholds.LocalGlobalOrderedCaps
import RandomThresholds.TopologyRealization

/-! Original labels used by an actual finite capped disk. Each
internal cap vertex records its precise cap index; no counting by
endpoint pairs or assuming an embedded image. -/
namespace RandomThresholds.Pruning
open Finset TopComb AbstractSimplicialComplex TriComplex LocalGlobal
noncomputable section
set_option linter.unusedSectionVars false

variable {ι : Type} {K : AbstractSimplicialComplex ι} {S : CapIndex K → Prop}
variable {b : ℕ} {γ : WeakDrawnCircle (multiCapComplex S) b}
variable (d : WeakDrawnDisk γ)

local instance : DecidableEq ι := Classical.decEq _
local instance : DecidableEq {c : CapIndex K // S c} := Classical.decEq _

def capOfVertex : MultiCapVertex S → Option {c : CapIndex K // S c}
  | .inl _ => none
  | .inr x => some x.1

def baseOfVertex : MultiCapVertex S → Option ι
  | .inl x => some x
  | .inr _ => none


def touchedCaps : Finset {c : CapIndex K // S c} :=
  univ.biUnion (fun v => match capOfVertex (d.vertexMap v) with
    | none => ∅
    | some c => {c})

def touchedBase : Finset ι :=
  univ.biUnion (fun v => match baseOfVertex (d.vertexMap v) with
    | none => ∅
    | some c => {c})

theorem touchedCaps_mem (v : Fin d.domain.n) (c : {c : CapIndex K // S c})
    (x : Fin (c.val.b+3) ⊕ PUnit.{1}) (h : d.vertexMap v = Sum.inr ⟨c,x⟩) :
    c ∈ touchedCaps d := by
  exact mem_biUnion.mpr ⟨v,mem_univ _,by simp [h,capOfVertex]⟩

theorem touchedBase_mem (v : Fin d.domain.n) (c : ι) (h : d.vertexMap v = Sum.inl c) :
    c ∈ touchedBase d := by
  exact mem_biUnion.mpr ⟨v,mem_univ _,by simp [h,baseOfVertex]⟩

theorem touchedCaps_card : (touchedCaps d).card ≤ d.domain.n := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _v : Fin d.domain.n, 1 := sum_le_sum (fun v _ => by
      cases d.vertexMap v <;> simp [capOfVertex])
    _ = _ := by simp

theorem touchedBase_card : (touchedBase d).card ≤ d.domain.n := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _v : Fin d.domain.n, 1 := sum_le_sum (fun v _ => by
      cases d.vertexMap v <;> simp [baseOfVertex])
    _ = _ := by simp

variable {A : Type} [DecidableEq A]

/-- Assign a finite label support to each touched ordinary cell and
each touched permitted cap. Supports of a cap do not depend on which
of its internal vertices was used. -/
def capLabelSupport (base : ι → Finset A) (cap : {c : CapIndex K // S c} → Finset A) :
    MultiCapVertex S → Finset A
  | .inl x => base x
  | .inr x => cap x.1

def touchedSupport (base : ι → Finset A) (cap : {c : CapIndex K // S c} → Finset A) :
    Finset A := univ.biUnion (capLabelSupport base cap ∘ d.vertexMap)

theorem touchedSupport_base (base : ι → Finset A)
    (cap : {c : CapIndex K // S c} → Finset A) {x} (hx : x ∈ touchedBase d) :
    base x ⊆ touchedSupport d base cap := by
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp hx
  cases H : d.vertexMap v with
  | inl y =>
    have hy : x = y := by simpa [H,baseOfVertex] using hv
    subst y
    intro a ha
    exact mem_biUnion.mpr ⟨v,mem_univ _,by simpa [capLabelSupport,H] using ha⟩
  | inr y => simp [H,baseOfVertex] at hv

theorem touchedSupport_cap (base : ι → Finset A)
    (cap : {c : CapIndex K // S c} → Finset A) {x} (hx : x ∈ touchedCaps d) :
    cap x ⊆ touchedSupport d base cap := by
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp hx
  cases H : d.vertexMap v with
  | inl y => simp [H,capOfVertex] at hv
  | inr y =>
    have hy : x = y.1 := by simpa [H,capOfVertex] using hv
    subst x
    intro a ha
    exact mem_biUnion.mpr ⟨v,mem_univ _,by simpa [capLabelSupport,H] using ha⟩

theorem touchedSupport_card (base : ι → Finset A)
    (cap : {c : CapIndex K // S c} → Finset A) (B : ℕ)
    (hb : ∀ x, x ∈ touchedBase d → (base x).card ≤ B)
    (hc : ∀ x, x ∈ touchedCaps d → (cap x).card ≤ B) :
    (touchedSupport d base cap).card ≤ d.domain.n*B := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _v : Fin d.domain.n, B := sum_le_sum (fun v _ => by
      cases H : d.vertexMap v with
      | inl x => simpa [capLabelSupport,H] using hb x (touchedBase_mem d v x H)
      | inr x => simpa [capLabelSupport,H] using hc x.1 (touchedCaps_mem d v x.1 x.2 H))
    _ = _ := by simp

#print axioms touchedSupport_card
#print axioms touchedSupport_base
#print axioms touchedSupport_cap
end
end RandomThresholds.Pruning
