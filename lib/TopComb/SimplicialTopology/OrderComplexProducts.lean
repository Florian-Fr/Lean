module

public import TopComb.Nerve.OrderComplexProduct
public import TopComb.Nerve.FiberLemma
public import TopComb.Nerve.NerveLemma
public import TopComb.AcyclicCat.ProductSuspension
public import TopComb.Trisp.OfComplex
public import TopComb.SimplicialTopology.JoinRealization
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction
import TopComb.CohenMacaulay.Poset

/-!
# Order complexes of products of partially ordered sets

* `orderComplexProdHomeomorphOfLocallyCompact`: the projections induce a homeomorphism from the
  order complex of `P × Q` to the product of the order complexes of `P` and `Q`, if the realization
  of the order complex of `P` is locally compact, for example if every element of `P` is comparable
  to finitely many elements. For finite posets this is
  `TopComb.Nerve.orderComplexProdHomeomorph`.
* `sumLexJoinHomeomorph`: the order complex of the ordinal sum `P ⊕ₗ Q` is the join of the order
  complexes of `P` and `Q`.
* `prodIoiHomeomorph`: the order complex of the elements of `P × Q` above `(x, y)` is homeomorphic
  to the join of the order complexes of the elements of `P` above `x` and of the elements of `Q`
  above `y`.
* `prodIooHomeomorph`: for `x < x'` and `y < y'` the order complex of the open interval between
  `(x, y)` and `(x', y')` is homeomorphic to the suspension of the join of the order complexes of
  the open intervals `(x, x')` and `(y, y')`.

In the last three statements the posets are arbitrary, and the join and the suspension are those of
simplicial complexes. They follow from the subdivisions of nerves in
`TopComb.AcyclicCat.ProductLink` and `TopComb.AcyclicCat.ProductSuspension`.

## References

* J. W. Walker, *Canonical homeomorphisms of posets*, European J. Combin. 9 (1988), 97–107.
* A. Björner, *Topological methods*, Handbook of Combinatorics, 1995, displays (9.6)–(9.8).
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex Topology CategoryTheory
open TopComb.AcyclicCat TopComb.Nerve
open TauCeti.SetLike (Face)
open scoped CategoryTheory.Join Simplicial

universe u u' v

namespace TopComb.SimplicialTopology

/-! ### Products -/

section Product

open scoped Classical

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- The inverse of the bijection from the order complex of `P × Q` to the product of the order
complexes is continuous if the order complex of `P` is locally compact. -/
theorem continuous_orderComplexProdMap_symm [LocallyCompactSpace (orderComplex P).Realization] :
    Continuous (Equiv.ofBijective _ (orderComplexProdMap_bijective_of_poset (P := P) (Q := Q))).symm
      := by
  set e := Equiv.ofBijective _ (orderComplexProdMap_bijective_of_poset (P := P) (Q := Q)) with he
  have key : ∀ (τ : Face (orderComplex Q)) (σ : Face (orderComplex P)),
      Continuous fun q : StandardSimplex τ.1 × StandardSimplex σ.1 =>
        e.symm (faceInclusion _ σ q.2, faceInclusion _ τ q.1) := by
    intro τ σ
    have hcomp : ∀ q : StandardSimplex τ.1 × StandardSimplex σ.1,
        orderComplexProdMap (e.symm (faceInclusion _ σ q.2, faceInclusion _ τ q.1)) =
          (faceInclusion _ σ q.2, faceInclusion _ τ q.1) := fun q =>
      Equiv.ofBijective_apply_symm_apply _ _ _
    refine continuous_of_comp_injective orderComplexProdMap.continuous
      (orderComplexProdMap_bijective_of_poset (P := P) (Q := Q)).1
      (isCompact_setOf_support_subset (K := orderComplex (P × Q)) (σ.1 ×ˢ τ.1)) (fun q => ?_) ?_
    · intro z hz
      have h0 := Realization.nonneg _ (e.symm (faceInclusion _ σ q.2, faceInclusion _ τ q.1))
      have h1 := congrArg (fun w => w.1.1) (hcomp q)
      have h2 := congrArg (fun w => w.2.1) (hcomp q)
      simp only [orderComplexProdMap_fst, orderComplexProdMap_snd, faceInclusion_val] at h1 h2
      refine Finset.mem_product.2 ⟨StandardSimplex.support_subset q.2 ?_,
        StandardSimplex.support_subset q.1 ?_⟩
      · rw [← h1, Finsupp.support_mapDomain_of_nonneg h0]
        exact Finset.mem_image_of_mem _ hz
      · rw [← h2, Finsupp.support_mapDomain_of_nonneg h0]
        exact Finset.mem_image_of_mem _ hz
    · refine Continuous.congr ?_ fun q => (hcomp q).symm
      exact ((continuous_faceInclusion _ σ).comp continuous_snd).prodMk
        ((continuous_faceInclusion _ τ).comp continuous_fst)
  refine continuous_prod_iff_faceInclusion.2 fun τ => ?_
  have h : Continuous fun q : StandardSimplex τ.1 × (orderComplex P).Realization =>
      e.symm (q.2, faceInclusion _ τ q.1) := continuous_prod_iff_faceInclusion.2 fun σ => key τ σ
  exact h.comp continuous_swap

/-- **The order complex of a product.** If the realization of the order complex of `P` is locally
compact, then the realization of the order complex of `P × Q` is homeomorphic to the product of the
realizations of the order complexes of `P` and `Q`. -/
def orderComplexProdHomeomorphOfLocallyCompact (P Q : Type*) [PartialOrder P] [PartialOrder Q]
    [LocallyCompactSpace (orderComplex P).Realization] :
    (orderComplex (P × Q)).Realization ≃ₜ
      (orderComplex P).Realization × (orderComplex Q).Realization where
  toEquiv := Equiv.ofBijective _ orderComplexProdMap_bijective_of_poset
  continuous_toFun := orderComplexProdMap.continuous
  continuous_invFun := continuous_orderComplexProdMap_symm

@[simp] theorem orderComplexProdHomeomorphOfLocallyCompact_apply
    [LocallyCompactSpace (orderComplex P).Realization] (z : (orderComplex (P × Q)).Realization) :
    orderComplexProdHomeomorphOfLocallyCompact P Q z = orderComplexProdMap z := rfl

end Product

/-! ### Ordinal sums -/

section OrdinalSum

variable (P Q : Type*) [PartialOrder P] [PartialOrder Q]

/-- A nonempty finite set of elements of the ordinal sum is a chain if and only if it is a face of
the join of the order complexes. -/
theorem map_toLex_mem_orderComplex_iff (σ : Finset (P ⊕ Q)) :
    σ.map (toLex : P ⊕ Q ≃ P ⊕ₗ Q) ∈ orderComplex (P ⊕ₗ Q) ↔
      σ ∈ (orderComplex P).join (orderComplex Q) := by
  classical
  have h := map_join_orderComplex_sumLex (P := P) (Q := Q)
  rw [← AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, ← h, Finset.map_eq_image,
    PreAbstractSimplicialComplex.mem_map_iff,
    ← AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.join_toPreAbstractSimplicialComplex]
  constructor
  · rintro ⟨τ, hτ, he⟩
    rw [← Finset.image_injective toLex.injective he]
    exact hτ
  · exact fun h => ⟨σ, h, rfl⟩

/-- A finite set is a chain of the opposite order if and only if it is a chain. -/
theorem map_toDual_mem_orderComplex_iff (σ : Finset P) :
    σ.map (OrderDual.toDual : P ≃ Pᵒᵈ) ∈ orderComplex Pᵒᵈ ↔ σ ∈ orderComplex P := by
  rw [mem_orderComplex_iff, mem_orderComplex_iff, Finset.map_nonempty]
  refine and_congr_right fun _ => ⟨fun h a ha b hb hab => ?_, fun h => ?_⟩
  · exact (h (Finset.mem_coe.2 (Finset.mem_map_of_mem _ ha))
      (Finset.mem_coe.2 (Finset.mem_map_of_mem _ hb)) fun he => hab he).symm
  · rintro a ha b hb hab
    obtain ⟨a, ha', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
    obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
    exact (h (Finset.mem_coe.2 ha') (Finset.mem_coe.2 hb') fun he => hab (congrArg _ he)).symm

/-- **Ordinal sums.** The realization of the join of the order complexes of `P` and `Q` is
homeomorphic to the realization of the order complex of the ordinal sum. -/
def sumLexJoinHomeomorph :
    ((orderComplex P).join (orderComplex Q)).Realization ≃ₜ
      (orderComplex (P ⊕ₗ Q)).Realization :=
  realizationHomeomorphOfEquiv toLex (map_toLex_mem_orderComplex_iff P Q)

/-- The order complexes of a poset and of its opposite have homeomorphic realizations. -/
def orderDualRealizationHomeomorph :
    (orderComplex P).Realization ≃ₜ (orderComplex Pᵒᵈ).Realization :=
  realizationHomeomorphOfEquiv OrderDual.toDual (map_toDual_mem_orderComplex_iff P)

end OrdinalSum

/-! ### Upper sets and intervals of products -/

section Categories

/-- A category with at most one arrow between any two objects is equivalent to a partially ordered
set if the objects correspond to the elements and the arrows to the relations. -/
def equivalenceOfPoset {C : Type*} [Category* C] [Quiver.IsThin C] {R : Type*} [PartialOrder R]
    (f : C → R) (g : R → C) (hf : ∀ {c d : C}, (c ⟶ d) → f c ≤ f d)
    (hg : ∀ {a b : R}, a ≤ b → (g a ⟶ g b)) (hfg : ∀ r, f (g r) = r) (hgf : ∀ c, g (f c) = c) :
    C ≌ R where
  functor := { obj := f, map := fun h => homOfLE (hf h) }
  inverse := { obj := g, map := fun h => hg (leOfHom h) }
  unitIso := NatIso.ofComponents (fun c => eqToIso (hgf c).symm) fun _ => Subsingleton.elim _ _
  counitIso := NatIso.ofComponents (fun r => eqToIso (hfg r)) fun _ => Subsingleton.elim _ _

instance {C : Type*} [Category* C] [Quiver.IsThin C] (S : Set C) :
    Quiver.IsThin (Deletion C S) := fun _ _ =>
  ⟨fun _ _ => ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩

instance {C D : Type*} [Category* C] [Category* D] [Quiver.IsThin C] [Quiver.IsThin D] :
    Quiver.IsThin (C × D) := fun _ _ =>
  ⟨fun _ _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

instance {C D : Type*} [Category* C] [Category* D] [Quiver.IsThin C] [Quiver.IsThin D] :
    Quiver.IsThin (C ⋆ D) := by
  rintro (c | c) (d | d)
  · exact ⟨fun f g => congrArg ULift.up (Subsingleton.elim (α := (c ⟶ d)) f.down g.down)⟩
  · exact inferInstance
  · exact ⟨fun f => (Join.false_of_right_to_left f).elim⟩
  · exact ⟨fun f g => congrArg ULift.up (Subsingleton.elim (α := (c ⟶ d)) f.down g.down)⟩

/-- The stack of two partially ordered sets, as categories, is the ordinal sum. -/
def joinEquivalenceSumLex {C D : Type*} [Category* C] [Category* D] [Quiver.IsThin C]
    [Quiver.IsThin D] {R S : Type*} [PartialOrder R] [PartialOrder S] (e : C ≌ R) (e' : D ≌ S)
    (he : ∀ c, e.inverse.obj (e.functor.obj c) = c)
    (he' : ∀ c, e'.inverse.obj (e'.functor.obj c) = c) :
    C ⋆ D ≌ R ⊕ₗ S :=
  equivalenceOfPoset
    (fun z => match z with
      | .left c => Sum.inlₗ (e.functor.obj c)
      | .right d => Sum.inrₗ (e'.functor.obj d))
    (fun z => match ofLex z with
      | .inl r => .left (e.inverse.obj r)
      | .inr s => .right (e'.inverse.obj s))
    (fun {c d} f => by
      induction f using Join.homInduction with
      | left x y f => exact Sum.Lex.inl_le_inl_iff.2 (leOfHom (e.functor.map f))
      | right x y f => exact Sum.Lex.inr_le_inr_iff.2 (leOfHom (e'.functor.map f))
      | edge x y => exact Sum.Lex.inl_le_inr _ _)
    (fun {a b} h => Nonempty.some (by
      induction a using Lex.rec with | _ a => ?_
      induction b using Lex.rec with | _ b => ?_
      rcases a with a | a <;> rcases b with b | b
      · exact ⟨(Join.inclLeft C D).map (e.inverse.map (homOfLE (Sum.Lex.inl_le_inl_iff.1 h)))⟩
      · exact ⟨Join.edge _ _⟩
      · exact (Sum.Lex.not_inr_le_inl h).elim
      · exact ⟨(Join.inclRight C D).map (e'.inverse.map (homOfLE (Sum.Lex.inr_le_inr_iff.1 h)))⟩))
    (fun r => by
      induction r using Lex.rec with | _ a => ?_
      rcases a with a | a
      · exact congrArg Sum.inlₗ ((leOfHom (e.counitIso.hom.app a)).antisymm
          (leOfHom (e.counitIso.inv.app a)))
      · exact congrArg Sum.inrₗ ((leOfHom (e'.counitIso.hom.app a)).antisymm
          (leOfHom (e'.counitIso.inv.app a))))
    (fun c => by
      rcases c with c | c
      · exact congrArg Join.left (he c)
      · exact congrArg Join.right (he' c))

variable {P : Type u} {Q : Type u'} [PartialOrder P] [PartialOrder Q]

/-- An element of a set that is a greatest element is a terminal object of the category. -/
def isTerminalOfForallLe {R : Type*} [Preorder R] {t : R} (ht : ∀ r, r ≤ t) :
    Limits.IsTerminal t :=
  Limits.IsTerminal.ofUniqueHom (fun r => homOfLE (ht r)) fun _ _ => Subsingleton.elim _ _

/-- An element of a set that is a least element is an initial object of the category. -/
def isInitialOfForallLe {R : Type*} [Preorder R] {t : R} (ht : ∀ r, t ≤ r) :
    Limits.IsInitial t :=
  Limits.IsInitial.ofUniqueHom (fun r => homOfLE (ht r)) fun _ _ => Subsingleton.elim _ _

/-- The opposite of the elements above or equal to `x`, without `x`, are the elements above `x`. -/
def deletionIciEquivalence (x : P) :
    Deletion (Set.Ici x)ᵒᵈ {OrderDual.toDual ⟨x, Set.self_mem_Ici⟩} ≌ (Set.Ioi x)ᵒᵈ :=
  equivalenceOfPoset
    (fun d => OrderDual.toDual ⟨(OrderDual.ofDual d.1).1,
      lt_of_le_of_ne (OrderDual.ofDual d.1).2 fun h => d.2 (OrderDual.ofDual.injective
        (Subtype.ext h.symm))⟩)
    (fun p => ⟨OrderDual.toDual ⟨(OrderDual.ofDual p).1, (OrderDual.ofDual p).2.le⟩, fun h =>
      (OrderDual.ofDual p).2.ne' (congrArg (fun d => (OrderDual.ofDual d).1) h)⟩)
    (fun f => leOfHom f.hom) (fun h => ⟨homOfLE h⟩) (fun _ => rfl) fun _ => rfl

/-- The pairs of elements above or equal to `x` and `y`, other than `(x, y)`, are the elements of
the product above `(x, y)`. -/
def deletionProdIciEquivalence (x : P) (y : Q) :
    Deletion ((Set.Ici x)ᵒᵈ × (Set.Ici y)ᵒᵈ) {(OrderDual.toDual ⟨x, Set.self_mem_Ici⟩,
      OrderDual.toDual ⟨y, Set.self_mem_Ici⟩)} ≌ (Set.Ioi (x, y))ᵒᵈ :=
  equivalenceOfPoset
    (fun d => OrderDual.toDual ⟨((OrderDual.ofDual d.1.1).1, (OrderDual.ofDual d.1.2).1),
      lt_of_le_of_ne (Prod.mk_le_mk.2 ⟨(OrderDual.ofDual d.1.1).2, (OrderDual.ofDual d.1.2).2⟩)
        fun h => d.2
        (Prod.ext (OrderDual.ofDual.injective (Subtype.ext (congrArg Prod.fst h).symm))
          (OrderDual.ofDual.injective (Subtype.ext (congrArg Prod.snd h).symm)))⟩)
    (fun p => ⟨(OrderDual.toDual ⟨(OrderDual.ofDual p).1.1,
        (Prod.le_def.1 (Set.mem_Ioi.1 (OrderDual.ofDual p).2).le).1⟩,
      OrderDual.toDual ⟨(OrderDual.ofDual p).1.2,
        (Prod.le_def.1 (Set.mem_Ioi.1 (OrderDual.ofDual p).2).le).2⟩), fun h => by
      have h1 : (OrderDual.ofDual p).1.1 = x :=
        congrArg (fun d : (Set.Ici x)ᵒᵈ × (Set.Ici y)ᵒᵈ => (OrderDual.ofDual d.1).1) h
      have h2 : (OrderDual.ofDual p).1.2 = y :=
        congrArg (fun d : (Set.Ici x)ᵒᵈ × (Set.Ici y)ᵒᵈ => (OrderDual.ofDual d.2).1) h
      exact (Set.mem_Ioi.1 (OrderDual.ofDual p).2).ne' (Prod.ext h1 h2)⟩)
    (fun f => ⟨leOfHom f.hom.1, leOfHom f.hom.2⟩) (fun h => ⟨(homOfLE h.1, homOfLE h.2)⟩)
    (fun _ => rfl) fun _ => rfl

/-- **Upper sets of products.** The realization of the order complex of the elements of `P × Q`
above `(x, y)` is homeomorphic to the realization of the join of the order complexes of the
elements of `P` above `x` and of the elements of `Q` above `y`. -/
def prodIoiHomeomorph (x : P) (y : Q) :
    (orderComplex (Set.Ioi (x, y))).Realization ≃ₜ
      ((orderComplex (Set.Ioi x)).join (orderComplex (Set.Ioi y))).Realization :=
  (orderDualRealizationHomeomorph _).trans <|
    (posetNerveRealizationHomeomorph _).symm.trans <|
    (nerveRealizationHomeomorph (deletionProdIciEquivalence x y)).symm.trans <|
    (productLinkHomeomorph (isTerminalOfForallLe fun r => (OrderDual.ofDual r).2)
      (isTerminalOfForallLe fun r => (OrderDual.ofDual r).2)).trans <|
    (nerveRealizationHomeomorph (joinEquivalenceSumLex (deletionIciEquivalence x)
      (deletionIciEquivalence y) (fun _ => rfl) fun _ => rfl)).trans <|
    (posetNerveRealizationHomeomorph _).trans <|
    (sumLexJoinHomeomorph _ _).symm.trans
      (joinRelabelHomeomorph OrderDual.toDual OrderDual.toDual (map_toDual_mem_orderComplex_iff _)
        (map_toDual_mem_orderComplex_iff _)).symm

/-- The two-element antichain. -/
def TwoPointPoset : Type := Fin 2
deriving Fintype, DecidableEq

instance : PartialOrder TwoPointPoset where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

/-- The elements of the two-element antichain. -/
def twoPointEquiv : Fin 2 ≃ TwoPointPoset := Equiv.refl _

theorem map_mem_orderComplex_twoPointPoset_iff (σ : Finset (Fin 2)) :
    σ.map twoPointEquiv ∈ orderComplex TwoPointPoset ↔
      σ ∈ (⊥ : AbstractSimplicialComplex (Fin 2)) := by
  rw [mem_orderComplex_iff, Finset.map_nonempty]
  constructor
  · rintro ⟨⟨a, ha⟩, h⟩
    refine TauCeti.AbstractSimplicialComplex.mem_bot.2 ⟨a, ?_⟩
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb => ?_⟩
    by_contra hab
    exact (h (Finset.mem_coe.2 (Finset.mem_map_of_mem _ hb))
      (Finset.mem_coe.2 (Finset.mem_map_of_mem _ ha)) hab).elim hab fun h => hab h.symm
  · intro h
    obtain ⟨a, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.1 h
    exact ⟨⟨a, by simp⟩, by simp⟩

/-- The discrete category with two objects is the two-element antichain. -/
def discreteEquivalence : Discrete (Fin 2) ≌ TwoPointPoset :=
  equivalenceOfPoset (fun d => d.as) (fun a => ⟨a⟩) (fun f => Discrete.eq_of_hom f)
    (fun h => Discrete.eqToHom h) (fun _ => rfl) fun _ => rfl

variable {x x' : P} {y y' : Q}

/-- The closed interval without its endpoints is the open interval. -/
def deletionIccEquivalence (h : x < x') :
    Deletion (Set.Icc x x') {⟨x, Set.left_mem_Icc.2 h.le⟩, ⟨x', Set.right_mem_Icc.2 h.le⟩} ≌
      Set.Ioo x x' :=
  equivalenceOfPoset
    (fun d => ⟨d.1.1, lt_of_le_of_ne d.1.2.1 fun h => d.2 (Or.inl (Subtype.ext h.symm)),
      lt_of_le_of_ne d.1.2.2 fun h => d.2 (Or.inr (Subtype.ext h))⟩)
    (fun p => ⟨⟨p.1, p.2.1.le, p.2.2.le⟩, by
      rintro (h | h)
      · exact p.2.1.ne' (congrArg Subtype.val h)
      · exact p.2.2.ne (congrArg Subtype.val h)⟩)
    (fun f => leOfHom f.hom) (fun h => ⟨homOfLE h⟩) (fun _ => rfl) fun _ => rfl

/-- The product of two closed intervals without the pairs of the lower and of the upper endpoints
is the open interval of the product. -/
def deletionProdIccEquivalence (h : x < x') (h' : y < y') :
    Deletion (Set.Icc x x' × Set.Icc y y')
      {(⟨x, Set.left_mem_Icc.2 h.le⟩, ⟨y, Set.left_mem_Icc.2 h'.le⟩),
        (⟨x', Set.right_mem_Icc.2 h.le⟩, ⟨y', Set.right_mem_Icc.2 h'.le⟩)} ≌
      Set.Ioo (x, y) (x', y') :=
  equivalenceOfPoset
    (fun d => ⟨(d.1.1.1, d.1.2.1),
      lt_of_le_of_ne (Prod.mk_le_mk.2 ⟨d.1.1.2.1, d.1.2.2.1⟩) fun h => d.2 (Or.inl (Prod.ext
        (Subtype.ext (congrArg Prod.fst h).symm) (Subtype.ext (congrArg Prod.snd h).symm))),
      lt_of_le_of_ne (Prod.mk_le_mk.2 ⟨d.1.1.2.2, d.1.2.2.2⟩) fun h => d.2 (Or.inr (Prod.ext
        (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))))⟩)
    (fun p => ⟨(⟨p.1.1, (Prod.le_def.1 p.2.1.le).1, (Prod.le_def.1 p.2.2.le).1⟩,
      ⟨p.1.2, (Prod.le_def.1 p.2.1.le).2, (Prod.le_def.1 p.2.2.le).2⟩), by
      rintro (h | h)
      · exact p.2.1.ne' (Prod.ext (congrArg (fun d => d.1.1) h) (congrArg (fun d => d.2.1) h))
      · exact p.2.2.ne (Prod.ext (congrArg (fun d => d.1.1) h) (congrArg (fun d => d.2.1) h))⟩)
    (fun f => Prod.mk_le_mk.2 ⟨leOfHom f.hom.1, leOfHom f.hom.2⟩)
    (fun h => ⟨(homOfLE (Prod.le_def.1 h).1, homOfLE (Prod.le_def.1 h).2)⟩)
    (fun _ => rfl) fun _ => rfl

/-- **Open intervals of products.** If `x < x'` and `y < y'`, then the realization of the order
complex of the open interval between `(x, y)` and `(x', y')` in `P × Q` is homeomorphic to the
realization of the suspension of the join of the order complexes of the open intervals `(x, x')`
and `(y, y')`. The suspension is the join with the complex with two vertices and no edge. -/
def prodIooHomeomorph (h : x < x') (h' : y < y') :
    (orderComplex (Set.Ioo (x, y) (x', y'))).Realization ≃ₜ
      (((orderComplex (Set.Ioo x x')).join (orderComplex (Set.Ioo y y'))).join
        (⊥ : AbstractSimplicialComplex (Fin 2))).Realization :=
  (posetNerveRealizationHomeomorph _).symm.trans <|
    (nerveRealizationHomeomorph (deletionProdIccEquivalence h h')).symm.trans <|
    (productSuspensionHomeomorph (isInitialOfForallLe fun r => r.2.1)
      (isTerminalOfForallLe fun r => r.2.2) (isInitialOfForallLe fun r => r.2.1)
      (isTerminalOfForallLe fun r => r.2.2) (fun he => h.ne (congrArg Subtype.val he))
      fun he => h'.ne (congrArg Subtype.val he)).trans <|
    (nerveRealizationHomeomorph (joinEquivalenceSumLex
      (joinEquivalenceSumLex (deletionIccEquivalence h) (deletionIccEquivalence h')
        (fun _ => rfl) fun _ => rfl) discreteEquivalence
      (fun c => by rcases c with c | c <;> rfl) fun _ => rfl)).trans <|
    (posetNerveRealizationHomeomorph _).trans <|
    (sumLexJoinHomeomorph _ _).symm.trans
      (joinRelabelHomeomorph toLex twoPointEquiv
        (map_toLex_mem_orderComplex_iff _ _) map_mem_orderComplex_twoPointPoset_iff).symm

end Categories

end TopComb.SimplicialTopology
