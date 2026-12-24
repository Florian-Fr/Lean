module

public import TopComb.Evasive.Nonevasive
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence

/-!
# Chapter 13, Section 1: evasiveness of abstract simplicial complexes

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 13.1.2, pp. 229–230: nonevasive
complexes and NE-reductions.

An abstract simplicial complex is given by its nonempty faces. The complex without nonempty faces is
`⊥`; it is neither nonevasive nor evasive. `K ∖ {v}` is `deletion K {v}`, and `lk_K v` is
`link K {v}`. The predicate `IsNonevasive K` implies that `K` is finite and nonempty.
-/

@[expose] public section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TopComb TopComb.Nerve

namespace CombinatorialAlgebraicTopology

variable {ι κ : Type*} {X Y : PreAbstractSimplicialComplex ι}

/-- **Definition 13.6 (1)** (p. 229). A complex `X` is nonevasive if and only if it is a point or
there is a vertex `v` of `X` such that both `X ∖ {v}` and `lk_X v` are nonevasive. -/
theorem definition_13_6_1 [DecidableEq ι] : IsNonevasive X ↔ (∃ v, X = point v) ∨
    ∃ v, ({v} : Finset ι) ∈ X ∧ IsNonevasive (deletion X {v}) ∧ IsNonevasive (link X {v}) :=
  isNonevasive_iff

/-- **Definition 13.6 (1)** (p. 229): nonevasive complexes are finite and nonempty. -/
theorem definition_13_6_1_finite (h : IsNonevasive X) : X.faces.Finite ∧ X ≠ ⊥ := by
  classical
  exact ⟨h.finite_faces, h.ne_bot⟩

/-- **Definition 13.6 (1)** (p. 229), the last sentence: a finite nonempty complex is evasive if it
is not nonevasive. -/
theorem definition_13_6_1_evasive (hX : X.faces.Finite) (hne : X ≠ ⊥) :
    IsEvasive X ↔ ¬ IsNonevasive X :=
  ⟨fun h => h.2.2, fun h => ⟨hX, hne, h⟩⟩

/-- **Definition 13.6 (2)** (p. 229). `X` NE-reduces to `Y` if and only if there is a sequence
`X = A₀ ⊃ A₁ ⊃ ⋯ ⊃ A_t = Y` such that `A_{i+1} = A_i ∖ {x_i}` for a vertex `x_i` of `A_i` with
nonevasive link in `A_i`. -/
theorem definition_13_6_2 [DecidableEq ι] : NEReducesTo X Y ↔
    ∃ (t : ℕ) (A : ℕ → PreAbstractSimplicialComplex ι), A 0 = X ∧ A t = Y ∧
      ∀ i < t, ∃ x, ({x} : Finset ι) ∈ A i ∧ A (i + 1) = deletion (A i) {x} ∧
        IsNonevasive (link (A i) {x}) := by
  constructor
  · intro h
    induction h using NEReducesTo.head_induction with
    | refl => exact ⟨0, fun _ => Y, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | head X v hv _ ih =>
      obtain ⟨t, A, h₀, ht, hA⟩ := ih
      refine ⟨t + 1, fun i => i.casesOn X A, rfl, ht, fun i hi => ?_⟩
      cases i with
      | zero => exact ⟨v, hv.singleton_mem, h₀, hv⟩
      | succ i => exact hA i (Nat.lt_of_succ_lt_succ hi)
  · rintro ⟨t, A, rfl, rfl, hA⟩
    induction t with
    | zero => exact .refl _
    | succ t ih =>
      obtain ⟨x, -, he, hx⟩ := hA t t.lt_succ_self
      refine (ih fun i hi => hA i (hi.trans t.lt_succ_self)).trans ?_
      rw [he]
      exact .deletion hx

/-- **Proposition 13.7 (1)** (p. 229). If `X₁` NE-reduces to `X₂` and `Y` is a finite complex, then
the join `X₁ * Y` NE-reduces to `X₂ * Y`. -/
theorem proposition_13_7_1 {X₁ X₂ : PreAbstractSimplicialComplex ι}
    {Y : PreAbstractSimplicialComplex κ} (h : NEReducesTo X₁ X₂) (hY : Y.faces.Finite) :
    NEReducesTo (PreAbstractSimplicialComplex.join X₁ Y)
      (PreAbstractSimplicialComplex.join X₂ Y) :=
  h.join hY

/-- **Proposition 13.7 (1)** (p. 229), the second sentence: a cone over a finite complex is
nonevasive. -/
theorem proposition_13_7_1_cone (hX : X.faces.Finite) :
    IsNonevasive (PreAbstractSimplicialComplex.cone X) :=
  isNonevasive_cone hX

/-- **Proposition 13.7 (1)** (p. 229), the second sentence for a complex that is a cone with one of
its vertices as apex. -/
theorem proposition_13_7_1_isCone [DecidableEq ι] {c : ι} (h : IsCone X c)
    (hX : X.faces.Finite) : IsNonevasive X :=
  .of_isCone h hX

/-- **Proposition 13.7 (2)** (p. 229). If `X` NE-reduces to `Y`, there is a sequence of elementary
collapses from `X` to `Y`. -/
theorem proposition_13_7_2 (h : NEReducesTo X Y) : CollapsesTo X Y :=
  h.collapsesTo

/-- **Proposition 13.7 (2)** (p. 229), the second clause: if `X` NE-reduces to `Y`, the polyhedron
of `Y` is a strong deformation retract of that of `X`. The polyhedra are taken in the realization of
a complex `A ≥ X`, for example the full simplex on all vertices. -/
theorem proposition_13_7_2_retraction (h : NEReducesTo X Y) {A : AbstractSimplicialComplex ι}
    (hX : X ≤ A.toPreAbstractSimplicialComplex) :
    let P : Set (Realization A) := {x | x.1.support ∈ X}
    let Q : Set (Realization A) := {x | x.1.support ∈ Y}
    let i : C(Q, P) := ContinuousMap.inclusion fun _ hx => h.le hx
    ∃ r : C(P, Q), Function.LeftInverse r i ∧
      (ContinuousMap.id P).HomotopicRel (i.comp r) (Set.range i) :=
  h.collapsesTo.exists_strong_deformation_retraction hX

/-- The first step in the proof of **Proposition 13.7 (2)** (p. 230): nonevasive complexes are
collapsible. -/
theorem proposition_13_7_2_collapsible (h : IsNonevasive X) : Collapsible X := by
  classical
  exact h.collapsible

/-- **Proposition 13.7 (3)** (p. 229). If `X` NE-reduces to `Y`, then `X` and `Y` have the same
Euler characteristic. -/
theorem proposition_13_7_3 (h : NEReducesTo X Y) : X.eulerChar = Y.eulerChar :=
  h.eulerChar_eq

/-- **Proposition 13.7 (3)** (p. 229), the second sentence: the reduced Euler characteristic of a
nonevasive complex is `0`. -/
theorem proposition_13_7_3_nonevasive (h : IsNonevasive X) : X.reducedEulerChar = 0 :=
  h.reducedEulerChar_eq_zero

end CombinatorialAlgebraicTopology
