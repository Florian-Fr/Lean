module

public import TopComb.EquivariantComparison.FreePosetMap
public import TopComb.EquivariantComparison.GMap
public import TopComb.Nerve.LowerFiniteFiber
public import TopComb.Nerve.RetractionCollapse

/-!
# The equivariant fiber lemma for posets

Let a group `G` act on a poset `P` by order automorphisms. The realization of the order complex of
`P` is a `G`-space, and the points fixed by a subgroup `H` form the realization of the order complex
of the poset `P ^ H` of the fixed elements. By the equivariant Whitehead theorem a monotone
equivariant map `f : P → Q` induces an equivariant homotopy equivalence if and only if the maps
`P ^ H → Q ^ H` induce homotopy equivalences. The fiber lemma then gives the equivariant fiber
lemma of J. Thévenaz and P. J. Webb.

The action is assumed to satisfy `g • p ≤ p → g • p = p`, which holds if `G` is finite
(`TopComb.smul_eq_of_smul_le_of_finite`) or if every element of `P` has only finitely many elements
below it (`TopComb.smul_eq_of_smul_le_of_finite_Iic`).

* `TopComb.fixedPointsOrderHom f hf H`: the map `P ^ H → Q ^ H`.
* `TopComb.exists_equivariantHomotopyEquiv_orderComplexMap`: `f` induces an equivariant homotopy
  equivalence if the maps `P ^ H → Q ^ H` induce homotopy equivalences.
* `TopComb.exists_equivariantHomotopyEquiv_of_fixed_fiber_le`,
  `TopComb.exists_equivariantHomotopyEquiv_of_fixed_fiber_ge`: **the equivariant fiber lemma.** It
  is enough that for all `q : Q` and all subgroups `H` that fix `q` the poset of the elements
  `p : P ^ H` with `f p ≤ q` (or `q ≤ f p`) is contractible.
* `TopComb.exists_equivariantHomotopyEquiv_orderEmbedding`: if for all `x : Q` outside `P` and all
  subgroups `H` that fix `x` the poset of the fixed elements above `x` is contractible, then the
  inclusion of `P` into `Q` is an equivariant homotopy equivalence.
* `TopComb.IsEquivariantlyContractible G P`: the posets `P ^ H` are contractible. The order complex
  is then equivariantly homotopy equivalent to a point
  (`TopComb.IsEquivariantlyContractible.exists_equivariantHomotopyEquiv`).

## References

* J. Thévenaz and P. J. Webb, *Homotopy equivalence of posets with a group action*, J. Combin.
  Theory Ser. A 56 (1991), 173–181.
* D. Quillen, *Homotopy properties of the poset of nontrivial `p`-subgroups of a group*, Adv. Math.
  28 (1978), 101–128.
-/

@[expose] public section

open Set Topology AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  isSimplicialAction_orderComplex_of_covariant

universe u v

variable {G : Type*} [Group G] {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
  [MulAction G P] [MulAction G Q]

/-! ### Actions without strict comparisons in the orbits -/

section Regular

variable [CovariantClass G P (· • ·) (· ≤ ·)]

/-- If a finite group acts by order automorphisms, then `g • p` is never strictly below `p`. -/
theorem smul_eq_of_smul_le_of_finite [Finite G] (g : G) (p : P) (h : g • p ≤ p) : g • p = p := by
  have key : ∀ n : ℕ, g ^ (n + 1) • p ≤ g • p := by
    intro n
    induction n with
    | zero => rw [zero_add, pow_one]
    | succ n ih =>
      rw [pow_succ', mul_smul]
      exact smul_le_smul_of_covariant g (ih.trans h)
  refine le_antisymm h ?_
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite g)
  have := key (n - 1)
  rwa [Nat.sub_add_cancel hn, h1, one_smul] at this

/-- If a group acts by order automorphisms on a poset in which every element has only finitely many
elements below it, then `g • p` is never strictly below `p`. -/
theorem smul_eq_of_smul_le_of_finite_Iic (hP : ∀ p : P, (Iic p).Finite) (g : G) (p : P)
    (h : g • p ≤ p) : g • p = p := by
  have hmaps : (g • · : P → P) '' Iic p ⊆ Iic p := by
    rintro _ ⟨x, hx, rfl⟩
    exact (smul_le_smul_of_covariant g hx).trans h
  have heq := (hP p).eq_of_subset_of_encard_le' hmaps
    ((MulAction.injective g).encard_image _).ge
  obtain ⟨x, hx, hxp⟩ : p ∈ (g • · : P → P) '' Iic p := by
    rw [heq]
    exact self_mem_Iic
  exact le_antisymm h (hxp.ge.trans (smul_le_smul_of_covariant g hx))

/-- If `g • p` is never strictly below `p`, a group element that maps a finite chain to itself fixes
its elements. -/
theorem smul_eq_of_map_eq_orderComplex (hP : ∀ (g : G) (p : P), g • p ≤ p → g • p = p) (g : G)
    {c : Finset P} (hc : c ∈ orderComplex P)
    (h : c.map ⟨(g • ·), MulAction.injective g⟩ = c) (p : P) (hp : p ∈ c) : g • p = p := by
  rw [mem_orderComplex_iff] at hc
  have hgp : g • p ∈ c := by
    rw [← h]
    exact Finset.mem_map_of_mem _ hp
  rcases hc.2.total hgp hp with hle | hle
  · exact hP g p hle
  · have := smul_le_smul_of_covariant g⁻¹ hle
    rw [inv_smul_smul] at this
    exact (inv_smul_eq_iff.1 (hP g⁻¹ p this)).symm

/-- If `g • p` is never strictly below `p`, then the points of the realization of the order complex
that are fixed by a subgroup `H` are the points whose support consists of fixed elements. -/
theorem mem_fixedPoints_orderComplex_iff (hP : ∀ (g : G) (p : P), g • p ≤ p → g • p = p)
    (H : Subgroup G) (x : (orderComplex P).Realization) :
    x ∈ MulAction.fixedPoints H (orderComplex P).Realization ↔
      (x.1.support : Set P) ⊆ MulAction.fixedPoints H P := by
  constructor
  · intro hx p hp g
    refine smul_eq_of_map_eq_orderComplex hP g.1 (support_mem _ x) ?_ p hp
    rw [← support_smul_realization]
    exact congrArg (fun z : (orderComplex P).Realization => z.1.support) (hx g)
  · intro hx g
    refine Subtype.ext ?_
    change (g.1 • x).1 = x.1
    rw [realizationMulAction_smul_val]
    exact (Finsupp.mapDomain_congr fun v hv => hx hv g).trans Finsupp.mapDomain_id

/-- **The fixed points of the order complex** of a poset `P` under a subgroup `H` form the
realization of the order complex of the poset of the fixed elements. -/
noncomputable def fixedPointsOrderComplexHomeomorph [DecidableEq P]
    (hP : ∀ (g : G) (p : P), g • p ≤ p → g • p = p) (H : Subgroup G) :
    (orderComplex (MulAction.fixedPoints H P)).Realization ≃ₜ
      MulAction.fixedPoints H (orderComplex P).Realization :=
  (Nerve.isClosedEmbedding_orderComplexMap_subtype
    (MulAction.fixedPoints H P)).1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (Set.ext
      fun x => ((Nerve.isClosedEmbedding_orderComplexMap_subtype _).2 x).trans
        (mem_fixedPoints_orderComplex_iff hP H x).symm))

theorem coe_fixedPointsOrderComplexHomeomorph [DecidableEq P]
    (hP : ∀ (g : G) (p : P), g • p ≤ p → g • p = p) (H : Subgroup G)
    (x : (orderComplex (MulAction.fixedPoints H P)).Realization) :
    (fixedPointsOrderComplexHomeomorph hP H x : (orderComplex P).Realization) =
      (orderComplexMap (OrderHom.Subtype.val (· ∈ MulAction.fixedPoints H P))).realizationMap x :=
  rfl

end Regular

/-! ### The equivariant fiber lemma -/

/-- The map `P ^ H → Q ^ H` of the posets of the fixed elements that is induced by an equivariant
monotone map. -/
def fixedPointsOrderHom (f : P →o Q) (hf : ∀ (g : G) (p : P), f (g • p) = g • f p)
    (H : Subgroup G) : MulAction.fixedPoints H P →o MulAction.fixedPoints H Q where
  toFun p := ⟨f p.1, fun g => (hf g.1 p.1).symm.trans (congrArg f (p.2 g))⟩
  monotone' _ _ h := f.monotone h

@[simp] theorem coe_fixedPointsOrderHom (f : P →o Q) (hf : ∀ (g : G) (p : P), f (g • p) = g • f p)
    (H : Subgroup G) (p : MulAction.fixedPoints H P) :
    (fixedPointsOrderHom f hf H p : Q) = f p := rfl

variable [CovariantClass G P (· • ·) (· ≤ ·)] [CovariantClass G Q (· • ·) (· ≤ ·)]

/-- The map of the realizations of the order complexes that is induced by an equivariant monotone
map is equivariant. -/
noncomputable def orderComplexEquivariantMap [DecidableEq Q] (f : P →o Q)
    (hf : ∀ (g : G) (p : P), f (g • p) = g • f p) :
    EquivariantMap G (orderComplex P).Realization (orderComplex Q).Realization where
  toContinuousMap := (orderComplexMap f).realizationMap
  map_smul' := fun g x => SimplicialJoin.realizationMap_smul _ _ (orderComplexMap f)
    (fun g p => by rw [orderComplexMap_apply, orderComplexMap_apply, hf]) g x

/-- **Equivariant homotopy equivalences of posets.** An equivariant monotone map `f : P → Q` such
that the maps `P ^ H → Q ^ H` of the posets of the fixed elements induce homotopy equivalences for
all subgroups `H` induces an equivariant homotopy equivalence of the order complexes. -/
theorem exists_equivariantHomotopyEquiv_orderComplexMap [DecidableEq Q]
    (hP : ∀ (g : G) (p : P), g • p ≤ p → g • p = p)
    (hQ : ∀ (g : G) (q : Q), g • q ≤ q → g • q = q) (f : P →o Q)
    (hf : ∀ (g : G) (p : P), f (g • p) = g • f p)
    (h : ∀ H : Subgroup G, ∃ e : (orderComplex (MulAction.fixedPoints H P)).Realization ≃ₕ
      (orderComplex (MulAction.fixedPoints H Q)).Realization,
        ⇑e.toFun = (orderComplexMap (fixedPointsOrderHom f hf H)).realizationMap) :
    ∃ e : EquivariantHomotopyEquiv G (orderComplex P).Realization (orderComplex Q).Realization,
      e.toFun = orderComplexEquivariantMap f hf := by
  classical
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have := (orderComplex P).continuousConstSMul_realization G
  have := (orderComplex Q).continuousConstSMul_realization G
  have : ContinuousSMul G (orderComplex P).Realization :=
    ⟨continuous_prod_of_discrete_left.2 fun g => continuous_const_smul g⟩
  have : ContinuousSMul G (orderComplex Q).Realization :=
    ⟨continuous_prod_of_discrete_left.2 fun g => continuous_const_smul g⟩
  obtain ⟨X⟩ := nonempty_gCWComplex_realization (orderComplex P) G fun g _ hσ hg =>
    smul_eq_of_map_eq_orderComplex hP g hσ hg
  obtain ⟨Y⟩ := nonempty_gCWComplex_realization (orderComplex Q) G fun g _ hσ hg =>
    smul_eq_of_map_eq_orderComplex hQ g hσ hg
  refine X.exists_equivariantHomotopyEquiv Y _ fun H _ => ?_
  obtain ⟨e, he⟩ := h H
  refine ⟨((fixedPointsOrderComplexHomeomorph hP H).symm.toHomotopyEquiv.trans e).trans
    (fixedPointsOrderComplexHomeomorph hQ H).toHomotopyEquiv, ContinuousMap.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := (fixedPointsOrderComplexHomeomorph hP H).surjective y
  refine Subtype.ext ?_
  change (fixedPointsOrderComplexHomeomorph hQ H (e.toFun
    ((fixedPointsOrderComplexHomeomorph hP H).symm (fixedPointsOrderComplexHomeomorph hP H x)))).1 =
      (orderComplexMap f).realizationMap (fixedPointsOrderComplexHomeomorph hP H x).1
  rw [Homeomorph.symm_apply_apply, he, coe_fixedPointsOrderComplexHomeomorph,
    coe_fixedPointsOrderComplexHomeomorph]
  have key : ((orderComplexMap (OrderHom.Subtype.val (· ∈ MulAction.fixedPoints H Q))).comp
      (orderComplexMap (fixedPointsOrderHom f hf H))) = (orderComplexMap f).comp
        (orderComplexMap (OrderHom.Subtype.val (· ∈ MulAction.fixedPoints H P))) := by
    rw [← orderComplexMap_comp, ← orderComplexMap_comp]
    rfl
  have := congrArg (fun φ => PreAbstractSimplicialComplex.SimplicialMap.realizationMap φ x) key
  simpa only [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp,
    ContinuousMap.comp_apply] using this

/-- **The equivariant fiber lemma for lower fibers** (J. Thévenaz and P. J. Webb, *Homotopy
equivalence of posets with a group action*, 1991). Let `f : P → Q` be an equivariant monotone map,
where every element of `Q` has only finitely many elements below it. If for all `q : Q` and all
subgroups `H` that fix `q` the poset of the elements `p` of `P` that are fixed by `H` and satisfy
`f p ≤ q` is contractible, then `f` induces an equivariant homotopy equivalence. -/
theorem exists_equivariantHomotopyEquiv_of_fixed_fiber_le [DecidableEq Q]
    (hP : ∀ (g : G) (p : P), g • p ≤ p → g • p = p) (hQ : ∀ q : Q, (Iic q).Finite) (f : P →o Q)
    (hf : ∀ (g : G) (p : P), f (g • p) = g • f p)
    (hc : ∀ (H : Subgroup G) (q : Q), q ∈ MulAction.fixedPoints H Q → ContractibleSpace
      (orderComplex {p : P // p ∈ MulAction.fixedPoints H P ∧ f p ≤ q}).Realization) :
    ∃ e : EquivariantHomotopyEquiv G (orderComplex P).Realization (orderComplex Q).Realization,
      e.toFun = orderComplexEquivariantMap f hf := by
  classical
  refine exists_equivariantHomotopyEquiv_orderComplexMap hP
    (smul_eq_of_smul_le_of_finite_Iic hQ) f hf fun H => ?_
  refine Nerve.exists_homotopyEquiv_orderComplexMap_of_finite_Iic
    (fun q => .of_finite_image ((hQ q.1).subset (by rintro _ ⟨x, hx, rfl⟩; exact hx))
      Subtype.val_injective.injOn) _ fun q => ?_
  have := hc H q.1 q.2
  exact (Nerve.orderComplexHomeomorphOfOrderIso
    (X := {p : MulAction.fixedPoints H P // fixedPointsOrderHom f hf H p ≤ q})
    (Y := {p : P // p ∈ MulAction.fixedPoints H P ∧ f p ≤ q.1})
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }).contractibleSpace

/-- **The equivariant fiber lemma for upper fibers** (J. Thévenaz and P. J. Webb, *Homotopy
equivalence of posets with a group action*, 1991). Let `f : P → Q` be an equivariant monotone map to
a finite poset. If for all `q : Q` and all subgroups `H` that fix `q` the poset of the elements `p`
of `P` that are fixed by `H` and satisfy `q ≤ f p` is contractible, then `f` induces an equivariant
homotopy equivalence. -/
theorem exists_equivariantHomotopyEquiv_of_fixed_fiber_ge [DecidableEq Q] [Finite Q]
    (hP : ∀ (g : G) (p : P), g • p ≤ p → g • p = p) (f : P →o Q)
    (hf : ∀ (g : G) (p : P), f (g • p) = g • f p)
    (hc : ∀ (H : Subgroup G) (q : Q), q ∈ MulAction.fixedPoints H Q → ContractibleSpace
      (orderComplex {p : P // p ∈ MulAction.fixedPoints H P ∧ q ≤ f p}).Realization) :
    ∃ e : EquivariantHomotopyEquiv G (orderComplex P).Realization (orderComplex Q).Realization,
      e.toFun = orderComplexEquivariantMap f hf := by
  classical
  refine exists_equivariantHomotopyEquiv_orderComplexMap hP
    (smul_eq_of_smul_le_of_finite_Iic fun _ => toFinite _) f hf fun H => ?_
  obtain ⟨e, he⟩ := Nerve.exists_homotopyEquiv_orderComplexMap_of_ge
    (fixedPointsOrderHom f hf H) fun q => by
      have := hc H q.1 q.2
      exact (Nerve.orderComplexHomeomorphOfOrderIso
        (X := {p : MulAction.fixedPoints H P // q ≤ fixedPointsOrderHom f hf H p})
        (Y := {p : P // p ∈ MulAction.fixedPoints H P ∧ q.1 ≤ f p})
        { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
          invFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }).contractibleSpace
  exact ⟨e, congrArg _ he⟩

/-! ### Subsets of posets -/

omit [CovariantClass G P (· • ·) (· ≤ ·)] [CovariantClass G Q (· • ·) (· ≤ ·)] [MulAction G P]
  [MulAction G Q] [Group G] in
/-- An isomorphism of posets induces a homotopy equivalence. -/
theorem exists_homotopyEquiv_orderComplexMap_orderIso [DecidableEq P] [DecidableEq Q]
    (e : P ≃o Q) : ∃ e' : (orderComplex P).Realization ≃ₕ (orderComplex Q).Realization,
      ⇑e'.toFun = (orderComplexMap (e : P →o Q)).realizationMap :=
  ⟨{ toFun := (orderComplexMap (e : P →o Q)).realizationMap
     invFun := (orderComplexMap (e.symm : Q →o P)).realizationMap
     left_inv := by
       have h := Nerve.realizationMap_comp_of_leftInverse (e := e.toOrderEmbedding)
         (ρ := (e.symm : Q →o P)) e.symm_apply_apply
       exact h ▸ .refl _
     right_inv := by
       have h := Nerve.realizationMap_comp_of_leftInverse (e := e.symm.toOrderEmbedding)
         (ρ := (e : P →o Q)) e.apply_symm_apply
       exact h ▸ .refl _ }, rfl⟩

/-- **Removing elements with contractible upper intervals.** Let `S` be a subset of a finite poset
such that for all `x ∉ S` the poset of the elements greater than `x` is contractible. Then the
inclusion of `S` induces a homotopy equivalence. -/
theorem exists_homotopyEquiv_orderComplexMap_subtype [Finite P] [DecidableEq P] (S : Set P)
    (hS : ∀ x ∉ S, ContractibleSpace (orderComplex {y : P // x < y}).Realization) :
    ∃ e : (orderComplex S).Realization ≃ₕ (orderComplex P).Realization,
      ⇑e.toFun = (orderComplexMap (OrderHom.Subtype.val (· ∈ S))).realizationMap := by
  classical
  induction hn : Nat.card P using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  obtain ⟨e, he⟩ := Nerve.exists_homotopyEquiv_orderComplexMap_of_ge
    (OrderHom.Subtype.val (· ∈ S)) fun x => by
      by_cases hx : x ∈ S
      · let _ : OrderBot {y : {y // y ∈ S} // x ≤ OrderHom.Subtype.val (· ∈ S) y} :=
          { bot := ⟨⟨x, hx⟩, le_rfl⟩, bot_le := fun y => y.2 }
        exact PaperLib.AbstractSimplicialComplex.contractibleSpace_realization_orderComplex_of_orderBot
      · have := hS x hx
        obtain ⟨e, -⟩ := ih (Nat.card {y : P // x < y})
          (hn ▸ Finite.card_subtype_lt (x := x) (lt_irrefl x)) {y : {y : P // x < y} | y.1 ∈ S}
          (fun y hy => by
            have := hS y.1 hy
            exact (Nerve.orderComplexHomeomorphOfOrderIso
              (X := {z : P // y.1 < z}) (Y := {z : {z : P // x < z} // y < z})
              { toFun := fun z => ⟨⟨z.1, y.2.trans z.2⟩, z.2⟩
                invFun := fun z => ⟨z.1.1, z.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                map_rel_iff' := Iff.rfl }).symm.contractibleSpace) rfl
        have := e.contractibleSpace
        exact (Nerve.orderComplexHomeomorphOfOrderIso
          (Y := {y : {y : P // x < y} | y.1 ∈ S})
          (X := {y : {y // y ∈ S} // x ≤ OrderHom.Subtype.val (· ∈ S) y})
          { toFun := fun y => ⟨⟨y.1.1, lt_of_le_of_ne y.2 fun h => hx (h ▸ y.1.2)⟩, y.1.2⟩
            invFun := fun y => ⟨⟨y.1.1, y.2⟩, y.1.2.le⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }).contractibleSpace
  exact ⟨e, congrArg _ he⟩

omit [CovariantClass G P (· • ·) (· ≤ ·)] [CovariantClass G Q (· • ·) (· ≤ ·)] [MulAction G P]
  [MulAction G Q] [Group G] in
/-- The form of `TopComb.exists_homotopyEquiv_orderComplexMap_subtype` for order embeddings. -/
theorem exists_homotopyEquiv_orderComplexMap_orderEmbedding [Finite Q] [DecidableEq Q]
    (i : P ↪o Q) (hi : ∀ x ∉ range i, ContractibleSpace (orderComplex {y : Q // x < y}).Realization) :
    ∃ e : (orderComplex P).Realization ≃ₕ (orderComplex Q).Realization,
      ⇑e.toFun = (orderComplexMap (i : P →o Q)).realizationMap := by
  classical
  obtain ⟨e, he⟩ := exists_homotopyEquiv_orderComplexMap_subtype (range i) hi
  obtain ⟨e', he'⟩ := exists_homotopyEquiv_orderComplexMap_orderIso i.orderIso
  refine ⟨e'.trans e, ?_⟩
  change ⇑e.toFun ∘ ⇑e'.toFun = _
  rw [he, he', ← ContinuousMap.coe_comp,
    ← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp, ← orderComplexMap_comp]
  rfl

/-- **Removing elements with contractible upper intervals, equivariant form.** Let `i` be an
equivariant embedding of a poset into a finite poset `Q`. If for all `x` that are not in the image
and all subgroups `H` that fix `x` the poset of the elements fixed by `H` and greater than `x` is
contractible, then `i` induces an equivariant homotopy equivalence. -/
theorem exists_equivariantHomotopyEquiv_orderEmbedding [Finite Q] [DecidableEq Q] (i : P ↪o Q)
    (hiG : ∀ (g : G) (p : P), i (g • p) = g • i p)
    (hi : ∀ (H : Subgroup G), ∀ x ∉ range i, x ∈ MulAction.fixedPoints H Q → ContractibleSpace
      (orderComplex {y : Q // y ∈ MulAction.fixedPoints H Q ∧ x < y}).Realization) :
    ∃ e : EquivariantHomotopyEquiv G (orderComplex P).Realization (orderComplex Q).Realization,
      e.toFun = orderComplexEquivariantMap (i : P →o Q) hiG := by
  classical
  have : Finite P := .of_injective i i.injective
  refine exists_equivariantHomotopyEquiv_orderComplexMap
    (smul_eq_of_smul_le_of_finite_Iic fun _ => toFinite _)
    (smul_eq_of_smul_le_of_finite_Iic fun _ => toFinite _) _ hiG fun H => ?_
  let i' : MulAction.fixedPoints H P ↪o MulAction.fixedPoints H Q :=
    .ofMapLEIff (fixedPointsOrderHom (i : P →o Q) hiG H) fun _ _ => i.le_iff_le
  refine exists_homotopyEquiv_orderComplexMap_orderEmbedding i' fun x hx => ?_
  have := hi H x.1 (fun ⟨p, hp⟩ => hx ⟨⟨p, fun g => i.injective (by
    have := x.2 g
    rw [← hp] at this
    exact (hiG g.1 p).trans this)⟩, Subtype.ext hp⟩) x.2
  exact (Nerve.orderComplexHomeomorphOfOrderIso
    (Y := {y : Q // y ∈ MulAction.fixedPoints H Q ∧ x.1 < y})
    (X := {y : MulAction.fixedPoints H Q // x < y})
    { toFun := fun y => ⟨y.1.1, y.1.2, y.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }).contractibleSpace

open TauCeti.SetLike in
attribute [local instance] faceMulActionPre covariantClass_face in
/-- The realization of a complex `K` with a simplicial action is equivariantly homotopy equivalent to
the realization of the order complex of the face poset of `K`, the barycentric subdivision. -/
noncomputable def equivariantHomotopyEquivFace {V : Type*} [MulAction G V]
    (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G] :
    EquivariantHomotopyEquiv G K.Realization
      (orderComplex (Face K.toPreAbstractSimplicialComplex)).Realization :=
  let h : (orderComplex (Face K.toPreAbstractSimplicialComplex)).Realization ≃ₜ K.Realization :=
    barycentricSubdivisionRealizationHomeomorph K
  EquivariantHomotopyEquiv.ofEquivariantHomeomorph ⟨h.symm, fun g x =>
    barycentricSubdivisionRealizationHomeomorph_symm_smul K g x⟩

/-! ### Equivariantly contractible posets -/

section Point

variable (G) in
/-- A poset with an action of `G` is **equivariantly contractible** if for all subgroups `H` the
poset of the elements fixed by `H` is contractible. By
`TopComb.exists_equivariantHomotopyEquiv_punit` this means that the order complex is equivariantly
homotopy equivalent to a point. -/
def IsEquivariantlyContractible (P : Type*) [PartialOrder P] [MulAction G P] : Prop :=
  ∀ H : Subgroup G, ContractibleSpace (orderComplex (MulAction.fixedPoints H P)).Realization

omit [CovariantClass G P (· • ·) (· ≤ ·)] in
/-- **Equivariant zigzags.** If there are equivariant monotone maps `f₁`, `f₂` and a fixed element
`p₀` with `p ≤ f₁ p ≥ f₂ p ≤ p₀`, then the poset is equivariantly contractible. -/
theorem isEquivariantlyContractible_of_zigzag (f₁ f₂ : P →o P) (p₀ : P)
    (hf₁ : ∀ (g : G) (p : P), f₁ (g • p) = g • f₁ p)
    (hf₂ : ∀ (g : G) (p : P), f₂ (g • p) = g • f₂ p) (hp₀ : ∀ g : G, g • p₀ = p₀)
    (h₁ : ∀ p, p ≤ f₁ p) (h₂ : ∀ p, f₂ p ≤ f₁ p) (h₃ : ∀ p, f₂ p ≤ p₀) :
    IsEquivariantlyContractible G P := fun H =>
  Nerve.contractibleSpace_realization_orderComplex_of_zigzag' (fixedPointsOrderHom f₁ hf₁ H)
    (fixedPointsOrderHom f₂ hf₂ H) ⟨p₀, fun g => hp₀ g⟩ (fun p => h₁ p.1) (fun p => h₂ p.1)
    fun p => h₃ p.1

omit [CovariantClass G P (· • ·) (· ≤ ·)] in
/-- An equivariantly contractible poset has an element that is fixed by the group. -/
theorem IsEquivariantlyContractible.exists_fixed (h : IsEquivariantlyContractible G P) :
    ∃ p : P, ∀ g : G, g • p = p := by
  have := h ⊤
  obtain ⟨x⟩ : Nonempty (orderComplex (MulAction.fixedPoints (⊤ : Subgroup G) P)).Realization :=
    inferInstance
  obtain ⟨p, -⟩ := (support_mem _ x) |> mem_orderComplex_iff.1 |>.1
  exact ⟨p.1, fun g => p.2 ⟨g, Subgroup.mem_top g⟩⟩

omit [CovariantClass G P (· • ·) (· ≤ ·)] in
theorem IsEquivariantlyContractible.contractibleSpace (h : IsEquivariantlyContractible G P) :
    ContractibleSpace (orderComplex P).Realization := by
  classical
  have := h ⊥
  exact (Nerve.orderComplexHomeomorphOfOrderIso
    (X := P) (Y := MulAction.fixedPoints (⊥ : Subgroup G) P)
    { toFun := fun p => ⟨p, fun g => by
        rw [Subgroup.smul_def, Subgroup.mem_bot.1 g.2, one_smul]⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }).contractibleSpace

/-- The trivial action on a point. -/
@[instance_reducible]
def trivialMulActionPUnit (G : Type*) [Group G] : MulAction G PUnit.{u + 1} where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] trivialMulActionPUnit

theorem covariantClass_punit (G : Type*) [SMul G PUnit.{u + 1}] :
    CovariantClass G PUnit.{u + 1} (· • ·) (· ≤ ·) := ⟨fun _ _ _ _ => le_rfl⟩

attribute [local instance] covariantClass_punit

/-- The order complex of an equivariantly contractible poset is equivariantly homotopy equivalent to
a point. -/
theorem IsEquivariantlyContractible.exists_equivariantHomotopyEquiv
    (h : IsEquivariantlyContractible G P) (hP : ∀ (g : G) (p : P), g • p ≤ p → g • p = p) :
    Nonempty (EquivariantHomotopyEquiv G (orderComplex P).Realization
      (orderComplex PUnit.{u + 1}).Realization) := by
  classical
  obtain ⟨e, -⟩ := exists_equivariantHomotopyEquiv_orderComplexMap hP (fun _ _ _ => rfl)
    (OrderHom.const P PUnit.unit) (fun _ _ => rfl) fun H => by
      have h₁ := h H
      have h₂ : ContractibleSpace
          (orderComplex (MulAction.fixedPoints H PUnit.{u + 1})).Realization :=
        Nerve.contractibleSpace_realization_orderComplex_of_forall_le ⟨PUnit.unit, fun _ => rfl⟩
          fun _ => le_rfl
      obtain ⟨e⟩ := ContractibleSpace.hequiv
        (orderComplex (MulAction.fixedPoints H P)).Realization
        (orderComplex (MulAction.fixedPoints H PUnit.{u + 1})).Realization
      exact Nerve.exists_homotopyEquiv_of_homotopic e _ (Nerve.homotopic_of_contractibleSpace _ _)
  exact ⟨e⟩

end Point

end TopComb
