module

public import PaperLib.AlgebraicTopology.SimplicialComplex.OrderComplexHomotopy
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic

/-!
# Order complexes: antitone maps, contractibility, ordinal sums

General facts about order complexes of posets, used for the neighbourhood complex
(`Nerve/NeighborhoodComplex.lean`).

* `TopComb.Nerve.realizationMap_orderComplexMapOfAntitone_comp`: antitone maps that are inverse
  to each other induce inverse maps of realizations;
* `TopComb.Nerve.contractibleSpace_realization_orderComplex_of_forall_le`: a poset with an element
  above all others has a contractible order complex (the element form of PaperLib's
  `contractibleSpace_realization_orderComplex_of_orderTop`);
* `TopComb.Nerve.contractibleSpace_realization_orderComplex_of_zigzag'`: a zigzag
  `id ≤ f₁ ≥ f₂ ≤ const` of monotone self-maps makes the order complex contractible (PaperLib's
  `contractibleSpace_realization_orderComplex_of_zigzag` has the reversed inequalities);
* `TopComb.Nerve.orderComplex_sumLex`: the order complex of an ordinal sum `α ⊕ₗ β` is the join
  of the order complexes.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.Nerve

section OrderComplex

variable {P : Type*} [PartialOrder P]

/-- Antitone maps `f : P → Q` and `g : Q → P` with `g ∘ f = id` induce maps of the realizations of
the order complexes with `|g| ∘ |f| = id`. -/
theorem realizationMap_orderComplexMapOfAntitone_comp {Q : Type*} [PartialOrder Q] [DecidableEq P]
    [DecidableEq Q] (f : P → Q) (hf : Antitone f) (g : Q → P) (hg : Antitone g)
    (hgf : ∀ p, g (f p) = p) (x : (orderComplex P).Realization) :
    (PaperLib.AbstractSimplicialComplex.orderComplexMapOfAntitone g hg).realizationMap
      ((PaperLib.AbstractSimplicialComplex.orderComplexMapOfAntitone f hf).realizationMap x) =
      x := by
  have h := congrArg (fun φ => PreAbstractSimplicialComplex.SimplicialMap.realizationMap φ x)
    (PaperLib.AbstractSimplicialComplex.orderComplexMapOfAntitone_comp_orderComplexMapOfAntitone
      g hg f hf)
  simp only [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp,
    ContinuousMap.comp_apply] at h
  rw [h]
  have hid : (⟨g ∘ f, hg.comp hf⟩ : P →o P) = OrderHom.id := OrderHom.ext _ _ (funext hgf)
  rw [hid, orderComplexMap_id, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id]
  rfl

/-- A poset with an element above all others has a contractible order complex. -/
theorem contractibleSpace_realization_orderComplex_of_forall_le (p₀ : P) (h : ∀ p, p ≤ p₀) :
    ContractibleSpace (orderComplex P).Realization :=
  letI : OrderTop P := { top := p₀, le_top := h }
  PaperLib.AbstractSimplicialComplex.contractibleSpace_realization_orderComplex_of_orderTop

/-- A zigzag `id ≤ f₁ ≥ f₂ ≤ const` of monotone self-maps makes the order complex contractible
(Quillen's monotone homotopy lemma, three times). -/
theorem contractibleSpace_realization_orderComplex_of_zigzag' (f₁ f₂ : P →o P) (p₀ : P)
    (h₁ : OrderHom.id ≤ f₁) (h₂ : f₂ ≤ f₁) (h₃ : f₂ ≤ OrderHom.const P p₀) :
    ContractibleSpace (orderComplex P).Realization := by
  classical
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨vertex (orderComplex P) p₀, ?_⟩
  have hid : ContinuousMap.id (orderComplex P).Realization =
      (orderComplexMap (OrderHom.id : P →o P)).realizationMap := by
    rw [orderComplexMap_id, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id]
  have hconst : (orderComplexMap (OrderHom.const P p₀)).realizationMap =
      ContinuousMap.const (orderComplex P).Realization (vertex (orderComplex P) p₀) := by
    ext x p
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_orderComplexMap,
      ContinuousMap.const_apply, vertex_val]
    change Finsupp.mapDomain (fun _ : P ↦ p₀) x.1 p = Finsupp.single p₀ (1 : ℝ) p
    rw [Finsupp.mapDomain, Finsupp.sum, Finset.sum_apply']
    simp only [Finsupp.single_apply]
    by_cases hp : p₀ = p
    · subst hp
      simp only [ite_true]
      exact Realization.sum_eq_one _ x
    · simp [hp]
  rw [hid, ← hconst]
  exact ((PaperLib.AbstractSimplicialComplex.orderComplexMap_homotopic_of_le h₁).trans
    (PaperLib.AbstractSimplicialComplex.orderComplexMap_homotopic_of_le h₂).symm).trans
    (PaperLib.AbstractSimplicialComplex.orderComplexMap_homotopic_of_le h₃)

variable {α β : Type*} [Preorder α] [Preorder β]

/-- **The order complex of an ordinal sum is the join of the order complexes.** -/
theorem orderComplex_sumLex :
    (orderComplex (α ⊕ₗ β) : AbstractSimplicialComplex (α ⊕ β)) =
      (orderComplex α).join (orderComplex β) := by
  classical
  ext σ
  refine (mem_orderComplex_iff' (P := α ⊕ₗ β)).trans (Iff.trans ?_
    (AbstractSimplicialComplex.mem_join_iff (σ := (σ : Finset (α ⊕ β)))).symm)
  refine ⟨fun ⟨hne, h⟩ => ⟨hne, ?_, ?_⟩, fun ⟨hne, hl, hr⟩ => ⟨hne, ?_⟩⟩
  · rcases σ.toLeft.eq_empty_or_nonempty with h' | h'
    · exact Or.inl h'
    refine Or.inr (mem_orderComplex_iff'.2 ⟨h', fun p hp q hq => ?_⟩)
    exact (h _ (Finset.mem_toLeft.1 hp) _ (Finset.mem_toLeft.1 hq)).imp
      Sum.Lex.inl_le_inl_iff.1 Sum.Lex.inl_le_inl_iff.1
  · rcases σ.toRight.eq_empty_or_nonempty with h' | h'
    · exact Or.inl h'
    refine Or.inr (mem_orderComplex_iff'.2 ⟨h', fun p hp q hq => ?_⟩)
    exact (h _ (Finset.mem_toRight.1 hp) _ (Finset.mem_toRight.1 hq)).imp
      Sum.Lex.inr_le_inr_iff.1 Sum.Lex.inr_le_inr_iff.1
  · rintro (p | p) hp (q | q) hq
    · rcases hl with hl | hl
      · exact absurd (Finset.mem_toLeft.2 hp) (hl ▸ Finset.notMem_empty p)
      · exact (le_or_le_of_mem_orderComplex hl (Finset.mem_toLeft.2 hp)
          (Finset.mem_toLeft.2 hq)).imp Sum.Lex.inl_le_inl_iff.2 Sum.Lex.inl_le_inl_iff.2
    · exact Or.inl (Sum.Lex.inl_le_inr p q)
    · exact Or.inr (Sum.Lex.inl_le_inr q p)
    · rcases hr with hr | hr
      · exact absurd (Finset.mem_toRight.2 hp) (hr ▸ Finset.notMem_empty p)
      · exact (le_or_le_of_mem_orderComplex hr (Finset.mem_toRight.2 hp)
          (Finset.mem_toRight.2 hq)).imp Sum.Lex.inr_le_inr_iff.2 Sum.Lex.inr_le_inr_iff.2

end OrderComplex

end TopComb.Nerve
