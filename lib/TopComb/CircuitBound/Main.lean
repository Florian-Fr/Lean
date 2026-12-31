module

public import TopComb.ProductCircuits.Circuit
import Mathlib.Data.Matrix.Basis

/-!
# A quadratic lower bound on scalar gates

A gate may be shared by arbitrarily many branches. Each output function
that is neither an input wire nor constant still requires at least one
gate producing that function. The entries of the full square product are
distinct functions of the two matrices, over every field.
-/

@[expose] public section

open Matrix TopComb.StrassenProduct TopComb.ProductCircuits
open scoped Classical

namespace TopComb.CircuitBound

variable {k X : Type} [Field k] {n c : ℕ}

/-- A finite set of gate values covers all new nonconstant outputs. -/
theorem cover {S T : Set (X → k)} (h : Circuit S T c) :
    ∃ F : Finset (X → k), F.card ≤ c ∧
      ∀ f ∈ T, f ∈ S ∨ (∃ z, f = fun _ => z) ∨ f ∈ F := by
  induction h with
  | read h => exact ⟨∅,le_rfl,fun _ hf => .inl (h hf)⟩
  | constant z =>
    refine ⟨∅,le_rfl,?_⟩
    rintro _ rfl
    exact .inr (.inl ⟨z,rfl⟩)
  | @add _ f g _ _ =>
    exact ⟨{f + g},le_rfl,fun _ hf => .inr (.inr (Finset.mem_singleton.mpr hf))⟩
  | @sub _ f g _ _ =>
    exact ⟨{f - g},le_rfl,fun _ hf => .inr (.inr (Finset.mem_singleton.mpr hf))⟩
  | @mul _ f g _ _ =>
    exact ⟨{f * g},le_rfl,fun _ hf => .inr (.inr (Finset.mem_singleton.mpr hf))⟩
  | pair _ _ ih jh =>
    obtain ⟨F,ha,hF⟩ := ih
    obtain ⟨G,hb,hG⟩ := jh
    refine ⟨F ∪ G,(Finset.card_union_le _ _).trans (Nat.add_le_add ha hb),?_⟩
    rintro f (hf|hf)
    · exact (hF f hf).imp_right (Or.imp_right (Finset.mem_union_left G))
    exact (hG f hf).imp_right (Or.imp_right (Finset.mem_union_right F))
  | seq _ _ ih jh =>
    obtain ⟨F,ha,hF⟩ := ih
    obtain ⟨G,hb,hG⟩ := jh
    refine ⟨F ∪ G,(Finset.card_union_le _ _).trans (Nat.add_le_add ha hb),?_⟩
    intro f hf
    rcases hG f hf with hi | hc | hg
    · exact (hF f hi).imp_right (Or.imp_right (Finset.mem_union_left G))
    · exact .inr (.inl hc)
    exact .inr (.inr (Finset.mem_union_right _ hg))

/-- A product entry as a scalar function of two independent matrices. -/
def entry (k : Type) [Field k] (p : Fin n × Fin n) (x : Tile k n × Tile k n) : k :=
  (x.1 * x.2) p.1 p.2

theorem distinct : Function.Injective (entry k (n := n)) := by
  intro p q he
  by_contra hn
  have h : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun e => hn (Prod.ext e.1 e.2)
  have heq := congrFun he (Matrix.single p.1 p.2 1,1)
  simp [entry,h] at heq

theorem fresh (p : Fin n × Fin n) :
    entry k p ∉ wires Prod.fst ∪ wires Prod.snd := by
  rintro (⟨q,hq⟩|⟨q,hq⟩)
  · have he := congrFun hq (Matrix.single q.1 q.2 1,0)
    simp [entry] at he
  have he := congrFun hq (0,Matrix.single q.1 q.2 1)
  simp [entry] at he

theorem varies (p : Fin n × Fin n) : ¬∃ z, entry k p = fun _ => z := by
  rintro ⟨z,hz⟩
  have he := (congrFun hz (0,0)).trans (congrFun hz (Matrix.single p.1 p.2 1,1)).symm
  simp [entry] at he

/-- Any arithmetic circuit with independent matrix inputs computing
their full product uses at least one gate per output coordinate. -/
theorem lower (h : Circuit (wires (Prod.fst : Tile k n × Tile k n → _) ∪ wires Prod.snd)
    (wires (fun p => p.1 * p.2)) c) : n^2 ≤ c := by
  obtain ⟨F,hc,hF⟩ := cover h
  have hs : Finset.univ.image (entry k (n := n)) ⊆ F := by
    intro f hf
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hf
    exact ((hF (entry k p) ⟨p,rfl⟩).resolve_left (fresh p)).resolve_left (varies p)
  have he := (Finset.card_le_card hs).trans hc
  simpa only [Finset.card_image_of_injective _ distinct,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,pow_two] using he

end TopComb.CircuitBound
