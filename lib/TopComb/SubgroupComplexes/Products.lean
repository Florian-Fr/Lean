module

public import TopComb.Nerve.RelationFibers
public import TopComb.SubgroupComplexes.PSubgroups

/-!
# The posets of `p`-subgroups of a product of groups

* `TopComb.nonempty_homotopyEquiv_join_of_orderBot`: for posets `P` and `Q` with least elements the
  order complex of `(P × Q) ∖ {⊥}` is homotopy equivalent to the join of the order complexes of
  `P ∖ {⊥}` and `Q ∖ {⊥}`. The posets may be infinite. (The two spaces are homeomorphic for finite
  posets; see D. Quillen, 1978, and J. W. Walker, 1988.)
* `TopComb.SubgroupComplexes.nonempty_homotopyEquiv_elementaryPSubgroupPoset_prod`,
  `TopComb.SubgroupComplexes.nonempty_homotopyEquiv_pSubgroupPoset_prod`: **`A_p(G × H)` is
  homotopy equivalent to the join of `A_p(G)` and `A_p(H)`**, and `S_p(G × H)` to the join of
  `S_p(G)` and `S_p(H)`.

## References

* D. Quillen, *Homotopy properties of the poset of nontrivial `p`-subgroups of a group*, Adv. Math.
  28 (1978), 101–128.
* J. W. Walker, *Canonical homeomorphisms of posets*, European J. Combin. 9 (1988), 97–107.
-/

@[expose] public section

open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open scoped ContinuousMap Pointwise

namespace TopComb

/-! ### Products of posets with a least element -/

section Join

universe u v

variable {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q] [OrderBot P] [OrderBot Q]

/-- A finite chain of elements different from `⊥` has a least upper bound in `P`, which is different
from `⊥` if the chain is not empty. -/
theorem exists_isLUB_of_chain (s : Finset {x : P // x ≠ ⊥})
    (hs : s = ∅ ∨ s ∈ orderComplex {x : P // x ≠ ⊥}) :
    ∃ m : P, (∀ a ∈ s, a.1 ≤ m) ∧ (∀ m', (∀ a ∈ s, a.1 ≤ m') → m ≤ m') ∧
      (s.Nonempty → m ≠ ⊥) := by
  rcases hs with rfl | hs
  · exact ⟨⊥, by simp, fun _ _ => bot_le, by simp⟩
  · rw [mem_orderComplex_iff] at hs
    obtain ⟨m, hm, h⟩ := IsChain.exists_isGreatest hs.2 s.finite_toSet hs.1
    exact ⟨m.1, fun a ha => h ha, fun m' h' => h' m hm, fun _ => m.2⟩

/-- **Joins and products.** For posets `P` and `Q` with least elements the order complex of the
poset `(P × Q) ∖ {⊥}` is homotopy equivalent to the join of the order complexes of `P ∖ {⊥}` and
`Q ∖ {⊥}`. -/
theorem nonempty_homotopyEquiv_join_of_orderBot :
    Nonempty (((orderComplex {x : P // x ≠ ⊥}).join (orderComplex {y : Q // y ≠ ⊥})).Realization ≃ₕ
      (orderComplex {z : P × Q // z ≠ ⊥}).Realization) := by
  classical
  set K := (orderComplex {x : P // x ≠ ⊥}).join (orderComplex {y : Q // y ≠ ⊥})
  let R : Face K.toPreAbstractSimplicialComplex → {z : P × Q // z ≠ ⊥}ᵒᵈ → Prop := fun τ z =>
    (∀ a ∈ τ.1.toLeft, a.1 ≤ z.ofDual.1.1) ∧ ∀ b ∈ τ.1.toRight, b.1 ≤ z.ofDual.1.2
  suffices h : Nonempty ((orderComplex (Face K.toPreAbstractSimplicialComplex)).Realization ≃ₕ
      (orderComplex {z : P × Q // z ≠ ⊥}ᵒᵈ).Realization) by
    obtain ⟨e⟩ := h
    exact ⟨(barycentricSubdivisionRealizationHomeomorph K).symm.toHomotopyEquiv.trans
      (e.trans (Nerve.orderComplexDualHomeomorph _).symm.toHomotopyEquiv)⟩
  refine Nerve.nonempty_homotopyEquiv_of_relation (R := R) ?_ ?_ ?_
  · intro τ τ' z z' hτ hz h
    have hz : z.ofDual.1 ≤ z'.ofDual.1 := hz
    exact ⟨fun a ha => (h.1 a (Finset.toLeft_subset_toLeft hτ ha)).trans hz.1,
      fun b hb => (h.2 b (Finset.toRight_subset_toRight hτ hb)).trans hz.2⟩
  · intro τ
    obtain ⟨hne, hl, hr⟩ := AbstractSimplicialComplex.mem_join_iff.1 τ.2
    obtain ⟨m, hm, hm', hm₀⟩ := exists_isLUB_of_chain _ hl
    obtain ⟨n, hn, hn', hn₀⟩ := exists_isLUB_of_chain _ hr
    have h₀ : (m, n) ≠ (⊥ : P × Q) := fun h => by
      obtain ⟨x | x, hx⟩ := hne
      · exact hm₀ ⟨x, Finset.mem_toLeft.2 hx⟩ (congrArg Prod.fst h)
      · exact hn₀ ⟨x, Finset.mem_toRight.2 hx⟩ (congrArg Prod.snd h)
    exact Nerve.contractibleSpace_realization_orderComplex_of_forall_le
      ⟨OrderDual.toDual ⟨(m, n), h₀⟩, hm, hn⟩ fun z => ⟨hm' _ z.2.1, hn' _ z.2.2⟩
  · intro z
    let S : Set ({x : P // x ≠ ⊥} ⊕ {y : Q // y ≠ ⊥}) :=
      {v | Sum.elim (fun a => a.1 ≤ z.ofDual.1.1) (fun b => b.1 ≤ z.ofDual.1.2) v}
    have key : ContractibleSpace (Nerve.Poly (Nerve.fullSub K.toPreAbstractSimplicialComplex S)) := by
      have hz : z.ofDual.1.1 ≠ ⊥ ∨ z.ofDual.1.2 ≠ ⊥ := by
        by_contra h
        push Not at h
        exact z.ofDual.2 (Prod.ext h.1 h.2)
      rcases hz with hz | hz
      · refine Nerve.contractibleSpace_poly_top_of_isCone (v := Sum.inl ⟨_, hz⟩)
          ⟨⟨K.singleton_mem _, by simp [S]⟩, fun σ hσ => ⟨?_, ?_⟩⟩
        · obtain ⟨hne, hl, hr⟩ := AbstractSimplicialComplex.mem_join_iff.1 hσ.1
          refine AbstractSimplicialComplex.mem_join_iff.2 ⟨Finset.insert_nonempty _ _, .inr ?_, ?_⟩
          · rw [Finset.toLeft_insert_inl, mem_orderComplex_iff]
            refine ⟨Finset.insert_nonempty _ _, ?_⟩
            rw [Finset.coe_insert]
            refine IsChain.insert ?_ fun a ha _ => .inr (hσ.2 (Finset.mem_toLeft.1 ha))
            rcases hl with hl | hl
            · rw [hl, Finset.coe_empty]
              exact IsChain.empty
            · exact (mem_orderComplex_iff.1 hl).2
          · rwa [Finset.toRight_insert_inl]
        · rw [Finset.coe_insert]
          exact Set.insert_subset (by simp [S]) hσ.2
      · refine Nerve.contractibleSpace_poly_top_of_isCone (v := Sum.inr ⟨_, hz⟩)
          ⟨⟨K.singleton_mem _, by simp [S]⟩, fun σ hσ => ⟨?_, ?_⟩⟩
        · obtain ⟨hne, hl, hr⟩ := AbstractSimplicialComplex.mem_join_iff.1 hσ.1
          refine AbstractSimplicialComplex.mem_join_iff.2 ⟨Finset.insert_nonempty _ _, ?_, .inr ?_⟩
          · rwa [Finset.toLeft_insert_inr]
          · rw [Finset.toRight_insert_inr, mem_orderComplex_iff]
            refine ⟨Finset.insert_nonempty _ _, ?_⟩
            rw [Finset.coe_insert]
            refine IsChain.insert ?_ fun a ha _ => .inr (hσ.2 (Finset.mem_toRight.1 ha))
            rcases hr with hr | hr
            · rw [hr, Finset.coe_empty]
              exact IsChain.empty
            · exact (mem_orderComplex_iff.1 hr).2
        · rw [Finset.coe_insert]
          exact Set.insert_subset (by simp [S]) hσ.2
    let o : {τ : Face K.toPreAbstractSimplicialComplex // R τ z} ≃o
        Face (Nerve.fullSub K.toPreAbstractSimplicialComplex S) :=
      { toFun := fun τ => ⟨τ.1.1, τ.1.2, by
          rintro (a | b) h
          · exact τ.2.1 a (Finset.mem_toLeft.2 h)
          · exact τ.2.2 b (Finset.mem_toRight.2 h)⟩
        invFun := fun τ => ⟨⟨τ.1, τ.2.1⟩, fun a ha => τ.2.2 (Finset.mem_toLeft.1 ha),
          fun b hb => τ.2.2 (Finset.mem_toRight.1 hb)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact ((Nerve.orderComplexHomeomorphOfOrderIso o).trans
      (Nerve.orderComplexFaceHomeomorph _)).contractibleSpace

/-- Isomorphisms of posets induce a homeomorphism of the joins of the order complexes. -/
theorem nonempty_homeomorph_join_orderComplex {P P' Q Q' : Type*} [PartialOrder P] [PartialOrder P']
    [PartialOrder Q] [PartialOrder Q'] (e : P ≃o P') (f : Q ≃o Q') :
    Nonempty (((orderComplex P).join (orderComplex Q)).Realization ≃ₜ
      ((orderComplex P').join (orderComplex Q')).Realization) := by
  classical
  refine ⟨(Nerve.realizationHomeomorph _).trans (((Nerve.relabelHomeomorph _
    (Function.Embedding.sumMap e.toEquiv.toEmbedding f.toEquiv.toEmbedding)).trans
      (Nerve.congrHomeomorph ?_)).trans (Nerve.realizationHomeomorph _).symm)⟩
  have h := PreAbstractSimplicialComplex.map_join (K := (orderComplex P).toPreAbstractSimplicialComplex)
    (L := (orderComplex Q).toPreAbstractSimplicialComplex) e f
  rw [Nerve.map_orderIso_orderComplex, Nerve.map_orderIso_orderComplex] at h
  rw [join_toPreAbstractSimplicialComplex, join_toPreAbstractSimplicialComplex]
  exact h

end Join

/-! ### Subgroups of products -/

namespace SubgroupComplexes

variable {p : ℕ} {G H : Type*} [Group G] [Group H]

/-- Let `S`, `T` and `U` be properties of the subgroups of `G`, `H` and `G × H` that hold for the
trivial subgroups, such that `U (A × B)` holds if `S A` and `T B` hold, and `U E` implies that `S`
and `T` hold for the projections of `E`. If the subgroups with the properties `S` and `T` are finite,
then the poset of the nontrivial subgroups with the property `U` is homotopy equivalent to the join
of the posets of the nontrivial subgroups with the properties `S` and `T`. -/
theorem nonempty_homotopyEquiv_join_prod {S : Subgroup G → Prop} {T : Subgroup H → Prop}
    {U : Subgroup (G × H) → Prop} (hS : S ⊥) (hT : T ⊥)
    (hprod : ∀ A B, S A → T B → U (A.prod B))
    (hfst : ∀ E, U E → S (E.map (MonoidHom.fst G H)))
    (hsnd : ∀ E, U E → T (E.map (MonoidHom.snd G H)))
    (hSfin : ∀ A, S A → Finite A) (hTfin : ∀ B, T B → Finite B) :
    Nonempty ((orderComplex {E : Subgroup (G × H) // E ≠ ⊥ ∧ U E}).Realization ≃ₕ
      ((orderComplex {A : Subgroup G // A ≠ ⊥ ∧ S A}).join
        (orderComplex {B : Subgroup H // B ≠ ⊥ ∧ T B})).Realization) := by
  classical
  let _ : OrderBot {A : Subgroup G // S A} := { bot := ⟨⊥, hS⟩, bot_le := fun A => bot_le (a := A.1) }
  let _ : OrderBot {B : Subgroup H // T B} := { bot := ⟨⊥, hT⟩, bot_le := fun B => bot_le (a := B.1) }
  let J := {z : {A : Subgroup G // S A} × {B : Subgroup H // T B} // z ≠ ⊥}
  have hbot (E : Subgroup (G × H)) (h₁ : E.map (MonoidHom.fst G H) = ⊥)
      (h₂ : E.map (MonoidHom.snd G H) = ⊥) : E = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 fun x hx => Prod.ext ?_ ?_
    · exact Subgroup.mem_bot.1 (h₁ ▸ Subgroup.mem_map_of_mem (MonoidHom.fst G H) hx)
    · exact Subgroup.mem_bot.1 (h₂ ▸ Subgroup.mem_map_of_mem (MonoidHom.snd G H) hx)
  let f : {E : Subgroup (G × H) // E ≠ ⊥ ∧ U E} →o J :=
    { toFun := fun E => ⟨(⟨_, hfst E.1 E.2.2⟩, ⟨_, hsnd E.1 E.2.2⟩), fun h => E.2.1 (hbot E.1
        (congrArg (fun z : {A : Subgroup G // S A} × {B : Subgroup H // T B} => z.1.1) h)
        (congrArg (fun z : {A : Subgroup G // S A} × {B : Subgroup H // T B} => z.2.1) h))⟩
      monotone' := fun E F h => ⟨Subgroup.map_mono h, Subgroup.map_mono h⟩ }
  have hle (E : Subgroup (G × H)) (A : Subgroup G) (B : Subgroup H) : E ≤ A.prod B ↔
      E.map (MonoidHom.fst G H) ≤ A ∧ E.map (MonoidHom.snd G H) ≤ B := Subgroup.le_prod_iff
  have hIic (A : {A : Subgroup G // S A}) : (Set.Iic A).Finite := by
    have := hSfin A.1 A.2
    exact .of_finite_image (f := fun B : {A : Subgroup G // S A} => (B.1 : Set G))
      ((A.1 : Set G).toFinite.powerset.subset (by rintro _ ⟨B, hB, rfl⟩; exact hB))
      fun _ _ _ _ h => Subtype.ext (SetLike.coe_injective h)
  have hIic' (A : {B : Subgroup H // T B}) : (Set.Iic A).Finite := by
    have := hTfin A.1 A.2
    exact .of_finite_image (f := fun B : {A : Subgroup H // T A} => (B.1 : Set H))
      ((A.1 : Set H).toFinite.powerset.subset (by rintro _ ⟨B, hB, rfl⟩; exact hB))
      fun _ _ _ _ h => Subtype.ext (SetLike.coe_injective h)
  obtain ⟨e, -⟩ := Nerve.exists_homotopyEquiv_orderComplexMap_of_finite_Iic (Q := J) (fun z =>
    .of_finite_image (f := Subtype.val) (((hIic z.1.1).prod (hIic' z.1.2)).subset (by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨hw.1, hw.2⟩)) Subtype.val_injective.injOn) f fun z => by
    have hz : z.1.1.1.prod z.1.2.1 ≠ ⊥ := fun h => z.2 (by
      rw [Subgroup.prod_eq_bot_iff] at h
      exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
    refine Nerve.contractibleSpace_realization_orderComplex_of_forall_le
      ⟨⟨z.1.1.1.prod z.1.2.1, hz, hprod _ _ z.1.1.2 z.1.2.2⟩, ((hle _ _ _).1 le_rfl :)⟩
        fun E => (hle _ _ _).2 E.2
  obtain ⟨e'⟩ := nonempty_homotopyEquiv_join_of_orderBot (P := {A : Subgroup G // S A})
    (Q := {B : Subgroup H // T B})
  let o₁ : {A : {A : Subgroup G // S A} // A ≠ ⊥} ≃o {A : Subgroup G // A ≠ ⊥ ∧ S A} :=
    { toFun := fun A => ⟨A.1.1, fun h => A.2 (Subtype.ext h), A.1.2⟩
      invFun := fun A => ⟨⟨A.1, A.2.2⟩, fun h => A.2.1 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  let o₂ : {A : {A : Subgroup H // T A} // A ≠ ⊥} ≃o {A : Subgroup H // A ≠ ⊥ ∧ T A} :=
    { toFun := fun A => ⟨A.1.1, fun h => A.2 (Subtype.ext h), A.1.2⟩
      invFun := fun A => ⟨⟨A.1, A.2.2⟩, fun h => A.2.1 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  obtain ⟨e''⟩ := nonempty_homeomorph_join_orderComplex o₁ o₂
  exact ⟨e.trans (e'.symm.trans e''.toHomotopyEquiv)⟩

theorem exists_natCard_map_eq_pow [Fact p.Prime] {K : Type*} [Group K] (φ : G →* K) {P : Subgroup G}
    (h : ∃ n, Nat.card P = p ^ n) : ∃ n, Nat.card (P.map φ) = p ^ n := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 (hn ▸ P.card_map_dvd φ)
  exact ⟨m, hm⟩

theorem exists_natCard_prod_eq_pow {A : Subgroup G} {B : Subgroup H}
    (hA : ∃ n, Nat.card A = p ^ n) (hB : ∃ n, Nat.card B = p ^ n) :
    ∃ n, Nat.card (A.prod B) = p ^ n := by
  obtain ⟨m, hm⟩ := hA
  obtain ⟨n, hn⟩ := hB
  exact ⟨m + n, by rw [Nat.card_congr (A.prodEquiv B).toEquiv, Nat.card_prod, hm, hn, pow_add]⟩

theorem _root_.TopComb.IsElementaryAbelianSubgroup.map {K : Type*} [Group K] (φ : G →* K)
    {E : Subgroup G} (hE : IsElementaryAbelianSubgroup p E) :
    IsElementaryAbelianSubgroup p (E.map φ) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, hE.1 x hx y hy, map_mul]
  · rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow, hE.2 x hx, map_one]

variable (p G H) [Fact p.Prime]

/-- **Quillen's theorem on products** for the posets of the nontrivial `p`-subgroups: `S_p(G × H)`
is homotopy equivalent to the join of `S_p(G)` and `S_p(H)`. The groups may be infinite. -/
theorem nonempty_homotopyEquiv_pSubgroupPoset_prod :
    Nonempty ((orderComplex (PSubgroupPoset p (G × H))).Realization ≃ₕ
      ((orderComplex (PSubgroupPoset p G)).join (orderComplex (PSubgroupPoset p H))).Realization) :=
  nonempty_homotopyEquiv_join_prod ⟨0, by simp⟩ ⟨0, by simp⟩
    (fun _ _ => exists_natCard_prod_eq_pow) (fun _ => exists_natCard_map_eq_pow _)
    (fun _ => exists_natCard_map_eq_pow _) (fun _ => finite_of_natCard_eq_pow)
    fun _ => finite_of_natCard_eq_pow

/-- **Quillen's theorem on products** (D. Quillen, *Homotopy properties of the poset of nontrivial
`p`-subgroups of a group*, 1978): the poset `A_p(G × H)` of the nontrivial elementary
abelian `p`-subgroups is homotopy equivalent to the join of `A_p(G)` and `A_p(H)`. The groups may be
infinite. -/
theorem nonempty_homotopyEquiv_elementaryPSubgroupPoset_prod :
    Nonempty ((orderComplex (ElementaryPSubgroupPoset p (G × H))).Realization ≃ₕ
      ((orderComplex (ElementaryPSubgroupPoset p G)).join
        (orderComplex (ElementaryPSubgroupPoset p H))).Realization) :=
  nonempty_homotopyEquiv_join_prod
    ⟨⟨0, by simp⟩, by simp [IsElementaryAbelianSubgroup]⟩
    ⟨⟨0, by simp⟩, by simp [IsElementaryAbelianSubgroup]⟩
    (fun A B hA hB => ⟨exists_natCard_prod_eq_pow hA.1 hB.1,
      fun x hx y hy => Prod.ext (hA.2.1 _ hx.1 _ hy.1) (hB.2.1 _ hx.2 _ hy.2),
      fun x hx => Prod.ext (hA.2.2 _ hx.1) (hB.2.2 _ hx.2)⟩)
    (fun _ h => ⟨exists_natCard_map_eq_pow _ h.1, h.2.map _⟩)
    (fun _ h => ⟨exists_natCard_map_eq_pow _ h.1, h.2.map _⟩)
    (fun _ h => finite_of_natCard_eq_pow h.1) fun _ h => finite_of_natCard_eq_pow h.1

end SubgroupComplexes

end TopComb
