module

public import TopComb.Nerve.UpperFiber
public import TopComb.PosetFibers.WedgeSuspension

/-!
# The proper part of a product of bounded posets

Let `P` and `Q` be finite posets with least and greatest elements `0 ≠ 1`. The order complex of
`(P × Q) ∖ {0, 1}` is homotopy equivalent to the suspension of the join of the order complexes of
`P ∖ {0, 1}` and `Q ∖ {0, 1}`.

* `TopComb.nonempty_homotopyEquiv_suspension_join_prod`: the theorem.

It follows from the general homotopy complementation formula
(`TopComb.nonempty_homotopyEquiv_onePointWedge_of_isAntichain`) with the antichain that consists of
the element `(0, 1)`. The two spaces are homeomorphic by a theorem of J. W. Walker, *Canonical
homeomorphisms of posets*, European J. Combin. 9 (1988), 97–107. For the elements different from `0`
see
`TopComb.SubgroupComplexes.nonempty_homotopyEquiv_join_of_orderBot`. -/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  TauCeti.AbstractSimplicialComplex TopComb.Nerve
open scoped ContinuousMap

universe u

namespace TopComb

/-- The order complex of a subset. -/
local notation "Δ[" S "]" => fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
  (orderComplex _)) S

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] [BoundedOrder P] [BoundedOrder Q]
  [Nontrivial P] [Nontrivial Q]

/-- The elements of the proper part of `P × Q` with first coordinate different from `0`. -/
private def firstPos (P Q : Type u) [PartialOrder P] [PartialOrder Q] [BoundedOrder P]
    [BoundedOrder Q] : Set (P × Q) :=
  {x | x.1 ≠ ⊥ ∧ x ≠ ⊤}

/-- The elements of the proper part of `P × Q` different from `(0, 1)`. -/
private def properDiff (P Q : Type u) [PartialOrder P] [PartialOrder Q] [BoundedOrder P]
    [BoundedOrder Q] : Set (P × Q) :=
  {x | x ≠ ⊥ ∧ x ≠ ⊤} \ {(⊥, ⊤)}

omit [Nontrivial Q] in
/-- For `b ≠ 1`, the elements above `(0, b)` with first coordinate different from `0` have a
contractible order complex. -/
private theorem contractibleSpace_firstPos_ge {b : Q} (hb : b ≠ ⊤) :
    ContractibleSpace (Realization (orderComplex {x : firstPos P Q // ((⊥ : P), b) ≤ x.1})) := by
  let f₂ : {x : firstPos P Q // ((⊥ : P), b) ≤ x.1} →o {x : firstPos P Q // ((⊥ : P), b) ≤ x.1} :=
    { toFun := fun x => ⟨⟨(x.1.1.1, b), x.1.2.1, fun h => hb (Prod.ext_iff.1 h).2⟩, bot_le, le_rfl⟩
      monotone' := fun x y h => ⟨(show x.1.1 ≤ y.1.1 from h).1, le_rfl⟩ }
  exact contractibleSpace_realization_orderComplex_of_zigzag' OrderHom.id f₂
    ⟨⟨(⊤, b), top_ne_bot, fun h => hb (Prod.ext_iff.1 h).2⟩, bot_le, le_rfl⟩ le_rfl
    (fun x => ⟨le_rfl, x.2.2⟩) fun x => ⟨le_top, le_rfl⟩

private theorem contractibleSpace_properDiff [Finite P] [Finite Q] :
    ContractibleSpace (Realization (orderComplex (properDiff P Q))) := by
  classical
  let f : firstPos P Q →o properDiff P Q :=
    { toFun := fun x => ⟨x.1, ⟨fun h => x.2.1 (Prod.ext_iff.1 h).1, x.2.2⟩, fun h =>
        x.2.1 (Prod.ext_iff.1 (Set.mem_singleton_iff.1 h)).1⟩
      monotone' := fun _ _ h => h }
  obtain ⟨e, -⟩ := exists_homotopyEquiv_orderComplexMap_of_ge f fun y => by
    by_cases hy : y.1.1 = ⊥
    · have hb : y.1.2 ≠ ⊤ := fun h => y.2.2 (Prod.ext hy h)
      have h : ((⊥ : P), y.1.2) = y.1 := Prod.ext hy.symm rfl
      have := contractibleSpace_firstPos_ge (P := P) hb
      rw [h] at this
      exact this
    · let : OrderBot {x : firstPos P Q // y ≤ f x} :=
        { bot := ⟨⟨y.1, hy, y.2.1.2⟩, le_rfl⟩
          bot_le := fun x => x.2 }
      exact
        PaperLib.AbstractSimplicialComplex.contractibleSpace_realization_orderComplex_of_orderBot
  have h : ContractibleSpace (Realization (orderComplex (firstPos P Q))) := by
    have := contractibleSpace_firstPos_ge (P := P) (Q := Q) (b := ⊥) bot_ne_top
    let i : {x : firstPos P Q // ((⊥ : P), (⊥ : Q)) ≤ x.1} ≃o firstPos P Q :=
      { toFun := fun x => x.1
        invFun := fun x => ⟨x, bot_le, bot_le⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact (orderComplexHomeomorphOfOrderIso i).symm.contractibleSpace
  exact e.symm.contractibleSpace

variable [Finite P] [Finite Q] [DecidableEq P] [DecidableEq Q]

/-- **The proper part of a product.** Let `P` and `Q` be finite posets with least and greatest
elements `0 ≠ 1`. The order complex of `(P × Q) ∖ {0, 1}` is homotopy equivalent to the suspension
of the join of the order complexes of `P ∖ {0, 1}` and `Q ∖ {0, 1}`. (The spaces are homeomorphic,
see J. W. Walker, *Canonical homeomorphisms of posets*.) -/
theorem nonempty_homotopyEquiv_suspension_join_prod :
    Nonempty (Poly Δ[{x : P × Q | x ≠ ⊥ ∧ x ≠ ⊤}] ≃ₕ
      Poly (suspension ((Δ[Set.Ioo (⊥ : P) ⊤]).join Δ[Set.Ioo (⊥ : Q) ⊤]))) := by
  set S : Set (P × Q) := {x | x ≠ ⊥ ∧ x ≠ ⊤} with hS
  have hc : ContractibleSpace (Poly Δ[S \ {((⊥ : P), (⊤ : Q))}]) := by
    have := contractibleSpace_properDiff (P := P) (Q := Q)
    have h := (orderComplexHomeomorph (OrderEmbedding.subtype (· ∈ properDiff P Q))).symm
    rw [show Set.range (OrderEmbedding.subtype (· ∈ properDiff P Q)) = properDiff P Q from
      Subtype.range_coe] at h
    exact h.contractibleSpace
  have hmem : ((⊥ : P), (⊤ : Q)) ∈ S :=
    ⟨fun h => top_ne_bot (Prod.ext_iff.1 h).2, fun h => bot_ne_top (Prod.ext_iff.1 h).1⟩
  obtain ⟨e⟩ := nonempty_homotopyEquiv_onePointWedge_of_isAntichain (S := S)
    (F := {((⊥ : P), (⊤ : Q))}) (Set.singleton_subset_iff.2 hmem) IsAntichain.singleton
  obtain ⟨e₁⟩ := nonempty_homeomorph_onePointWedge_of_unique.{u}
    (fun y : ({((⊥ : P), (⊤ : Q))} : Set (P × Q)) =>
      suspension ((Δ[S ∩ Set.Iio y.1]).join Δ[S ∩ Set.Ioi y.1])) (fun _ => Sum.inr true)
    (PreAbstractSimplicialComplex.mem_join_iff.2 ⟨Finset.singleton_nonempty _,
      Or.inl (by ext; simp), Or.inr (by
        rw [show ({Sum.inr true} : Finset (((P × Q) ⊕ (P × Q)) ⊕ Bool)).toRight = {true} by
          ext; simp]
        exact mem_sphereZero.2 (Or.inr rfl))⟩)
  let i : Q ↪o P × Q := OrderEmbedding.ofMapLEIff (fun b => (⊥, b)) fun a b =>
    ⟨fun h => h.2, fun h => ⟨le_rfl, h⟩⟩
  let j : P ↪o P × Q := OrderEmbedding.ofMapLEIff (fun a => (a, ⊤)) fun a b =>
    ⟨fun h => h.1, fun h => ⟨h, le_rfl⟩⟩
  have h₁ : S ∩ Set.Iio ((⊥ : P), (⊤ : Q)) = i '' Set.Ioo ⊥ ⊤ := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨h, h'⟩
      replace h' : (a, b) < ((⊥ : P), (⊤ : Q)) := h'
      have ha : a = ⊥ := le_bot_iff.1 (Prod.mk_le_mk.1 (le_of_lt h')).1
      subst ha
      exact ⟨b, ⟨bot_lt_iff_ne_bot.2 fun hb => h.1 (Prod.ext rfl hb),
        lt_top_iff_ne_top.2 fun hb => ne_of_lt h' (Prod.ext rfl hb)⟩, rfl⟩
    · rintro ⟨b, hb, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      exact ⟨⟨fun h => hb.1.ne' (Prod.ext_iff.1 h).2, fun h => hb.2.ne (Prod.ext_iff.1 h).2⟩,
        show ((⊥ : P), b) < (⊥, ⊤) from lt_of_le_of_ne (Prod.mk_le_mk.2 ⟨le_rfl, le_top⟩)
          fun h => hb.2.ne (Prod.ext_iff.1 h).2⟩
  have h₂ : S ∩ Set.Ioi ((⊥ : P), (⊤ : Q)) = j '' Set.Ioo ⊥ ⊤ := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨h, h'⟩
      replace h' : ((⊥ : P), (⊤ : Q)) < (a, b) := h'
      have hb : b = ⊤ := top_le_iff.1 (Prod.mk_le_mk.1 (le_of_lt h')).2
      subst hb
      exact ⟨a, ⟨bot_lt_iff_ne_bot.2 fun ha => ne_of_gt h' (Prod.ext ha rfl),
        lt_top_iff_ne_top.2 fun ha => h.2 (Prod.ext ha rfl)⟩, rfl⟩
    · rintro ⟨a, ha, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      exact ⟨⟨fun h => ha.1.ne' (Prod.ext_iff.1 h).1, fun h => ha.2.ne (Prod.ext_iff.1 h).1⟩,
        show ((⊥ : P), (⊤ : Q)) < (a, ⊤) from lt_of_le_of_ne (Prod.mk_le_mk.2 ⟨bot_le, le_rfl⟩)
          fun h => ha.1.ne (Prod.ext_iff.1 h).1⟩
  have h₃ : ((suspension ((Δ[Set.Ioo (⊥ : P) ⊤]).join Δ[Set.Ioo (⊥ : Q) ⊤])).map
      ((Equiv.sumComm P Q).toEmbedding.sumMap (Function.Embedding.refl Bool))).map
        ((i.toEmbedding.sumMap j.toEmbedding).sumMap (Function.Embedding.refl Bool)) =
      suspension ((Δ[S ∩ Set.Iio ((⊥ : P), (⊤ : Q))]).join Δ[S ∩ Set.Ioi ((⊥ : P), (⊤ : Q))]) := by
    rw [map_suspension, map_suspension, h₁, h₂, ← map_fullSub_orderComplex_image,
      ← map_fullSub_orderComplex_image]
    refine congrArg suspension ?_
    refine Eq.trans ?_ (map_join_sumMap _ _ _ _)
    exact congrArg (fun K =>
      PreAbstractSimplicialComplex.map K (i.toEmbedding.sumMap j.toEmbedding))
      (map_join_comm _ _)
  exact ⟨e.trans (e₁.symm.toHomotopyEquiv.trans ((congrHomeomorph h₃).symm.trans
    ((relabelHomeomorph _ _).symm.trans (relabelHomeomorph _ _).symm)).toHomotopyEquiv)⟩

end TopComb
