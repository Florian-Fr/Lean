module

public import TopComb.SimplicialTopology.ConesAndSuspensions
public import TopComb.SimplicialTopology.OrderComplexProducts

/-!
# Section 9: joins and products of partially ordered sets

A. Björner, *Topological methods*, items 9.5–9.8, p. 1845.
-/

@[expose] public section

open TauCeti.AbstractSimplicialComplex (orderComplex mem_orderComplex_iff)
open TopComb TopComb.SimplicialTopology

namespace TopologicalMethods

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- **9.5** (p. 1845), the ordinal sum `P * Q`: every element of `P` is less than every element of
`Q`, and the orders of `P` and `Q` are kept. -/
theorem item_9_5_ordinal_sum :
    (∀ (p : P) (q : Q), (Sum.inlₗ p : P ⊕ₗ Q) < Sum.inrₗ q) ∧
      (∀ p p' : P, (Sum.inlₗ p : P ⊕ₗ Q) ≤ Sum.inlₗ p' ↔ p ≤ p') ∧
        ∀ q q' : Q, (Sum.inrₗ q : P ⊕ₗ Q) ≤ Sum.inrₗ q' ↔ q ≤ q' :=
  ⟨fun p q => Sum.Lex.inl_lt_inr p q, fun _ _ => Sum.Lex.inl_le_inl_iff,
    fun _ _ => Sum.Lex.inr_le_inr_iff⟩

/-- **9.5** (p. 1845): the order complex of the ordinal sum `P * Q` is the join of the order
complexes of `P` and `Q`. -/
theorem item_9_5_order_complex (σ : Finset (P ⊕ Q)) :
    σ.map (toLex : P ⊕ Q ≃ P ⊕ₗ Q) ∈ orderComplex (P ⊕ₗ Q) ↔
      σ ∈ (orderComplex P).join (orderComplex Q) :=
  map_toLex_mem_orderComplex_iff P Q σ

/-- **(9.6)** (p. 1845): `‖P × Q‖` is homeomorphic to `‖P‖ × ‖Q‖`, where one of the two spaces is
locally compact, for instance because one of the order complexes is locally finite. The
homeomorphism is given by the two projections: the coordinate of its first component at `p` is the
sum of the coordinates at the pairs `(p, q)`, and similarly for the second component. -/
theorem formula_9_6 (h : LocallyCompactSpace (orderComplex P).Realization ∨
      LocallyCompactSpace (orderComplex Q).Realization) :
    ∃ e : (orderComplex (P × Q)).Realization ≃ₜ
      (orderComplex P).Realization × (orderComplex Q).Realization, ∀ x,
        (e x).1.1 = Finsupp.mapDomain Prod.fst x.1 ∧
          (e x).2.1 = Finsupp.mapDomain Prod.snd x.1 := by
  classical
  rcases h with h | h
  · exact ⟨orderComplexProdHomeomorphOfLocallyCompact P Q, fun x =>
      ⟨Nerve.orderComplexProdMap_fst x, Nerve.orderComplexProdMap_snd x⟩⟩
  · have hs (σ : Finset (P × Q)) :
        σ.map (Equiv.prodComm P Q).toEmbedding ∈ orderComplex (Q × P) ↔
          σ ∈ orderComplex (P × Q) := by
      rw [mem_orderComplex_iff, mem_orderComplex_iff, Finset.map_nonempty, Finset.coe_map]
      refine and_congr_right fun _ => ⟨fun h a ha b hb hab => ?_, ?_⟩
      · exact (h (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb) fun he =>
          hab ((Equiv.prodComm P Q).injective he)).imp Prod.swap_le_swap.1 Prod.swap_le_swap.1
      · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        exact (h ha hb fun he => hab (by rw [he])).imp Prod.swap_le_swap.2 Prod.swap_le_swap.2
    have hval (x : (orderComplex (P × Q)).Realization) :
        (realizationHomeomorphOfEquiv (Equiv.prodComm P Q) hs x).1 =
          Finsupp.mapDomain (Equiv.prodComm P Q) x.1 := by
      ext v
      obtain ⟨u, rfl⟩ := (Equiv.prodComm P Q).surjective v
      rw [realizationHomeomorphOfEquiv_apply,
        Finsupp.mapDomain_apply_of_injective (Equiv.injective _)]
    refine ⟨(realizationHomeomorphOfEquiv (Equiv.prodComm P Q) hs).trans
      ((orderComplexProdHomeomorphOfLocallyCompact Q P).trans (Homeomorph.prodComm _ _)),
      fun x => ⟨?_, ?_⟩⟩
    · refine (Nerve.orderComplexProdMap_snd _).trans ?_
      refine (congrArg _ (hval x)).trans ?_
      rw [← Finsupp.mapDomain_comp]
      rfl
    · refine (Nerve.orderComplexProdMap_fst _).trans ?_
      refine (congrArg _ (hval x)).trans ?_
      rw [← Finsupp.mapDomain_comp]
      rfl

/-- **(9.7)** (p. 1845), in terms of the join of complexes: the space of the elements of `P × Q`
above `(x, y)` is homeomorphic to the space of the join of the order complexes of `P_{> x}` and
`Q_{> y}`. This holds for all posets. -/
theorem formula_9_7_complexes (x : P) (y : Q) :
    Nonempty ((orderComplex (Set.Ioi (x, y))).Realization ≃ₜ
      ((orderComplex (Set.Ioi x)).join (orderComplex (Set.Ioi y))).Realization) :=
  ⟨prodIoiHomeomorph x y⟩

/-- **(9.7)** (p. 1845): `‖(P × Q)_{> (x, y)}‖` is homeomorphic to `‖P_{> x}‖ * ‖Q_{> y}‖`. The sets
`P_{> x}` and `Q_{> y}` are nonempty, and one of their spaces is locally compact. -/
theorem formula_9_7 (x : P) (y : Q) (hx : (Set.Ioi x).Nonempty) (hy : (Set.Ioi y).Nonempty)
    (h : LocallyCompactSpace (orderComplex (Set.Ioi x)).Realization ∨
      LocallyCompactSpace (orderComplex (Set.Ioi y)).Realization) :
    Nonempty ((orderComplex (Set.Ioi (x, y))).Realization ≃ₜ
      QuotientJoin (orderComplex (Set.Ioi x)).Realization
        (orderComplex (Set.Ioi y)).Realization) := by
  have := hx.to_subtype
  have := hy.to_subtype
  obtain ⟨e⟩ := formula_9_7_complexes x y
  rcases h with h | h
  · exact ⟨e.trans (joinRealizationHomeomorph _ _).symm⟩
  · exact ⟨e.trans (joinRealizationHomeomorphRight _ _).symm⟩

/-- **(9.8)** (p. 1845), in terms of the join of complexes: for `x < x'` and `y < y'` the space of
the open interval `((x, y), (x', y'))` of `P × Q` is homeomorphic to the space of the suspension
of the join of the order complexes of `(x, x')` and `(y, y')`. This holds for all posets. -/
theorem formula_9_8_complexes {x x' : P} {y y' : Q} (hx : x < x') (hy : y < y') :
    Nonempty ((orderComplex (Set.Ioo (x, y) (x', y'))).Realization ≃ₜ
      (((orderComplex (Set.Ioo x x')).join (orderComplex (Set.Ioo y y'))).join
        (⊥ : AbstractSimplicialComplex (Fin 2))).Realization) :=
  ⟨prodIooHomeomorph hx hy⟩

/-- **(9.8)** (p. 1845): for `x < x'` and `y < y'` the space `‖((x, y), (x', y'))‖` is homeomorphic
to the suspension of `‖(x, x')‖ * ‖(y, y')‖`. The two open intervals are nonempty, and one of their
spaces is locally compact. -/
theorem formula_9_8 {x x' : P} {y y' : Q} (hx : x < x') (hy : y < y')
    (hP : (Set.Ioo x x').Nonempty) (hQ : (Set.Ioo y y').Nonempty)
    (h : LocallyCompactSpace (orderComplex (Set.Ioo x x')).Realization ∨
      LocallyCompactSpace (orderComplex (Set.Ioo y y')).Realization) :
    Nonempty ((orderComplex (Set.Ioo (x, y) (x', y'))).Realization ≃ₜ
      TauCeti.UnreducedSuspension (QuotientJoin (orderComplex (Set.Ioo x x')).Realization
        (orderComplex (Set.Ioo y y')).Realization)) := by
  have := hP.to_subtype
  have := hQ.to_subtype
  obtain ⟨e⟩ := formula_9_8_complexes hx hy
  have e₁ := e.trans (suspensionRealizationHomeomorph _)
  have key (e₂ : ((orderComplex (Set.Ioo x x')).join (orderComplex (Set.Ioo y y'))).Realization ≃ₜ
      QuotientJoin (orderComplex (Set.Ioo x x')).Realization
        (orderComplex (Set.Ioo y y')).Realization) := e₁.trans
    ((suspensionHomeomorph _).trans ((QuotientJoin.congr e₂ (Homeomorph.refl _)).trans
      (suspensionHomeomorph _).symm))
  rcases h with h | h
  · exact ⟨key (joinRealizationHomeomorph _ _).symm⟩
  · exact ⟨key (joinRealizationHomeomorphRight _ _).symm⟩

end TopologicalMethods
