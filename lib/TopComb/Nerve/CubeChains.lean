module

public import Mathlib.Data.Finite.Perm
public import Mathlib.Topology.UnitInterval
public import TopComb.Trisp.ProductRealization

/-!
# Order complexes of finite products and the triangulated cube

For a finite family of posets `P i` the projections induce a continuous bijection from the
realization of the order complex of the product `∀ i, P i` to the product of the realizations of the
order complexes of the `P i`. If the posets are finite, then it is a homeomorphism
(`TopComb.Nerve.orderComplexPiHomeomorph`).

For a finite set `α` the poset `Finset α` of all subsets of `α` is a product of posets with two
ordered elements. So the realization of its order complex is homeomorphic to the unit cube
(`TopComb.Nerve.cubeHomeomorph`): the coordinate `i` of the image of a point is the sum of the
weights of the subsets that contain `i`. The map is linear on every closed simplex. The vertices of
the triangulation are the vertices of the cube.

The maximal chains of `Finset (Fin n)` are given by the permutations `σ` of `Fin n`: the chain of
`σ` consists of the sets `{i | σ i < k}` for `k = 0, …, n` (`TopComb.Nerve.permChainEquiv`). So
there are `n!` maximal chains, and each of them has `n + 1` members. The closed simplex of the chain
of `σ` is the set of the points `x` of the cube with `x j ≤ x i` whenever `σ i ≤ σ j`.

For two finite linear orders `P` and `Q` the realization of the order complex of `P × Q` is
homeomorphic to the product of the simplices with vertex sets `P` and `Q`
(`TopComb.Nerve.prodStdSimplexHomeomorph`). The vertices of this triangulation are the pairs of
vertices.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Example 10.22.
-/

@[expose] public noncomputable section

open Convexity TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex

universe w

namespace TopComb.Nerve

/-! ### Order complexes of finite products -/

section Pi

variable {ι : Type*} (P : ι → Type w) [∀ i, PartialOrder (P i)]

open Classical in
/-- The map from the realization of the order complex of a product of posets to the product of the
realizations of the order complexes that is given by the projections. -/
def orderComplexPiMap :
    C((orderComplex (∀ i, P i)).Realization, ∀ i, (orderComplex (P i)).Realization) :=
  ContinuousMap.pi fun i => (orderComplexMap (Pi.evalOrderHom i)).realizationMap

theorem orderComplexPiMap_val (z : (orderComplex (∀ i, P i)).Realization) (i : ι) :
    (orderComplexPiMap P z i).1 = z.1.mapDomain fun p => p i := by
  classical
  change ((orderComplexMap (Pi.evalOrderHom i)).realizationMap z).1 = _
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_orderComplexMap]
  rfl

/-- An order isomorphism induces a bijection of the realizations of the order complexes. -/
theorem realizationMap_orderIso_bijective {X Y : Type*} [PartialOrder X] [PartialOrder Y]
    [DecidableEq Y] (e : X ≃o Y) :
    Function.Bijective (orderComplexMap (e : X →o Y)).realizationMap := by
  classical
  have hv (z) : ((orderComplexMap (e : X →o Y)).realizationMap z).1 = z.1.mapDomain e := by
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_orderComplexMap]
    rfl
  have hv' (z) : ((orderComplexMap (e.symm : Y →o X)).realizationMap z).1 =
      z.1.mapDomain e.symm := by
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_orderComplexMap]
    rfl
  refine ⟨fun z z' h => Subtype.ext (Finsupp.mapDomain_injective e.injective ?_), fun z =>
    ⟨(orderComplexMap (e.symm : Y →o X)).realizationMap z, Subtype.ext ?_⟩⟩
  · exact (hv z).symm.trans ((congrArg Subtype.val h).trans (hv z'))
  · rw [hv, hv', ← Finsupp.mapDomain_comp, show ⇑e ∘ ⇑e.symm = id from
      funext e.apply_symm_apply, Finsupp.mapDomain_id]

/-- **The order complex of a finite product.** For arbitrary posets the map to the product of the
realizations is bijective. -/
theorem orderComplexPiMap_bijective [Finite ι] : Function.Bijective (orderComplexPiMap P) := by
  classical
  induction ι using Finite.induction_empty_option with
  | @of_equiv α β e ih =>
    let f : (∀ b, P b) ≃o ∀ a, P (e a) :=
      { toEquiv := (Equiv.piCongrLeft P e).symm
        map_rel_iff' := fun {p q} => by
          change (∀ a, p (e a) ≤ q (e a)) ↔ ∀ b, p b ≤ q b
          exact e.forall_congr_right (q := fun b => p b ≤ q b) }
    have h : ⇑(Equiv.piCongrLeft (fun b => (orderComplex (P b)).Realization) e).symm ∘
        orderComplexPiMap P = orderComplexPiMap (fun a => P (e a)) ∘
          (orderComplexMap (f : (∀ b, P b) →o ∀ a, P (e a))).realizationMap := by
      refine funext fun z => funext fun a => Subtype.ext ?_
      refine Eq.trans ?_ (orderComplexPiMap_val (fun a => P (e a)) _ a).symm
      rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_orderComplexMap,
        ← Finsupp.mapDomain_comp]
      exact orderComplexPiMap_val P z (e a)
    refine ((Equiv.piCongrLeft _ e).symm.bijective.of_comp_iff' _).1 ?_
    exact h ▸ (ih _).comp (realizationMap_orderIso_bijective f)
  | h_empty =>
    refine ⟨fun z z' _ => (ChainPoint.equivRealization _).symm.injective
      (Subtype.ext (Subsingleton.elim _ _)), fun x => ⟨ChainPoint.equivRealization _
        ⟨.single fun i => i.elim, Set.subsingleton_of_subsingleton.isChain⟩,
          funext fun i => i.elim⟩⟩
  | @h_option α hα ih =>
    clear hα
    let f : (∀ o, P o) ≃o P none × ∀ a, P (some a) :=
      { toEquiv := Equiv.piOptionEquivProd
        map_rel_iff' := fun {p q} => by
          change (p none ≤ q none ∧ ∀ a, p (some a) ≤ q (some a)) ↔ ∀ o, p o ≤ q o
          exact (Option.forall (p := fun o => p o ≤ q o)).symm }
    let g := (Equiv.piOptionEquivProd (β := fun o => (orderComplex (P o)).Realization)).symm
    let p := @orderComplexProdMap (P none) (∀ a, P (some a)) _ _ (Classical.decEq _)
      (Classical.decEq _)
    have hp : Function.Bijective p := orderComplexProdMap_bijective_of_poset
    have h : orderComplexPiMap P = g ∘ Prod.map id (orderComplexPiMap fun a => P (some a)) ∘ p ∘
          (orderComplexMap (f : (∀ o, P o) →o P none × ∀ a, P (some a))).realizationMap := by
      refine funext fun z => funext fun o => Subtype.ext ?_
      refine (orderComplexPiMap_val _ _ _).trans ?_
      cases o with
      | none =>
        refine Eq.trans ?_ (orderComplexProdMap_fst _).symm
        rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_orderComplexMap,
          ← Finsupp.mapDomain_comp]
        rfl
      | some a =>
        refine Eq.trans ?_ (orderComplexPiMap_val (fun a => P (some a)) _ a).symm
        change _ = Finsupp.mapDomain _ ((orderComplexMap _).realizationMap
          ((orderComplexMap _).realizationMap z)).1
        rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
          PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_orderComplexMap,
          coe_orderComplexMap, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
        rfl
    exact h ▸ g.bijective.comp ((Function.bijective_id.prodMap (ih _)).comp
      (hp.comp (realizationMap_orderIso_bijective f)))

/-- **The order complex of a finite product of finite posets** is homeomorphic to the product of the
order complexes. The weight of a member `p` of the product goes to `p i` for every `i`. -/
def orderComplexPiHomeomorph [Finite ι] [∀ i, Finite (P i)] :
    (orderComplex (∀ i, P i)).Realization ≃ₜ ∀ i, (orderComplex (P i)).Realization :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (orderComplexPiMap_bijective P))
    (orderComplexPiMap P).continuous

theorem orderComplexPiHomeomorph_val [Finite ι] [∀ i, Finite (P i)]
    (z : (orderComplex (∀ i, P i)).Realization) (i : ι) :
    (orderComplexPiHomeomorph P z i).1 = z.1.mapDomain fun p => p i :=
  orderComplexPiMap_val P z i

end Pi

/-! ### The unit cube -/

section Cube

variable (α : Type*)

open Classical in
/-- The poset of the subsets of a finite set is a product of posets with two ordered elements. -/
def finsetOrderIsoPi [Finite α] : Finset α ≃o (α → Bool) where
  toFun S i := decide (i ∈ S)
  invFun p := (Set.toFinite {i | p i}).toFinset
  left_inv S := by ext; simp
  right_inv p := by ext; simp
  map_rel_iff' {S T} := by
    change (∀ i, decide (i ∈ S) ≤ decide (i ∈ T)) ↔ _
    simp [Bool.le_iff_imp, Finset.subset_iff]

@[simp]
theorem finsetOrderIsoPi_apply [Finite α] (S : Finset α) (i : α) :
    finsetOrderIsoPi α S i = true ↔ i ∈ S := by
  classical
  exact decide_eq_true_iff

/-- The order complex of the poset with two ordered elements is homeomorphic to the unit interval:
a point goes to the weight of the larger element. -/
def boolRealizationHomeomorph : (orderComplex Bool).Realization ≃ₜ unitInterval :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun z => ⟨z.1 true, Realization.nonneg _ z true, by
        have h := Realization.sum_eq_one _ z
        rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_bool] at h
        linarith [Realization.nonneg _ z false]⟩ : (orderComplex Bool).Realization → unitInterval)
      ⟨fun z z' h => by
        have h0 : z.1 true = z'.1 true := congrArg Subtype.val h
        have h1 := Realization.sum_eq_one _ z
        have h2 := Realization.sum_eq_one _ z'
        rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_bool] at h1 h2
        refine Subtype.ext (Finsupp.ext fun b => ?_)
        cases b
        · linarith
        · exact h0, fun x => by
        let w : StdSimplex ℝ Bool := ⟨Finsupp.equivFunOnFinite.symm
          fun b => bif b then x.1 else 1 - x.1, fun b => by
            cases b
            · exact sub_nonneg.2 x.2.2
            · exact x.2.1, by
            rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_bool]
            exact add_sub_cancel _ _⟩
        exact ⟨ChainPoint.equivRealization _ ⟨w, fun _ _ _ _ _ => le_total _ _⟩, rfl⟩⟩)
    (((continuous_apply true).comp (continuous_realization_coe _)).subtype_mk _)

theorem boolRealizationHomeomorph_apply (z : (orderComplex Bool).Realization) :
    (boolRealizationHomeomorph z : ℝ) = z.1 true := rfl

variable [Finite α]

/-- **The triangulated unit cube.** The realization of the order complex of the poset of the subsets
of a finite set `α` is homeomorphic to the unit cube with coordinates indexed by `α`. -/
def cubeHomeomorph : (orderComplex (Finset α)).Realization ≃ₜ (α → unitInterval) :=
  letI : DecidableEq (α → Bool) := Classical.decEq _
  haveI : Finite (Finset α) := Finite.of_injective _ (finsetOrderIsoPi α).injective
  (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _
    (realizationMap_orderIso_bijective (finsetOrderIsoPi α))) (ContinuousMap.continuous _)).trans
      ((orderComplexPiHomeomorph fun _ : α => Bool).trans
        (Homeomorph.piCongrRight fun _ => boolRealizationHomeomorph))

variable {α}

theorem cubeHomeomorph_apply [DecidableEq α] (z : (orderComplex (Finset α)).Realization) (i : α) :
    (cubeHomeomorph α z i : ℝ) = z.1.sum fun S r => if i ∈ S then r else 0 := by
  let : DecidableEq (α → Bool) := Classical.decEq _
  have h1 : (cubeHomeomorph α z i : ℝ) = (orderComplexPiHomeomorph (fun _ : α => Bool)
      ((orderComplexMap (finsetOrderIsoPi α : _ →o (α → Bool))).realizationMap z) i).1 true := rfl
  rw [h1, orderComplexPiHomeomorph_val,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_orderComplexMap,
    ← Finsupp.mapDomain_comp, Finsupp.mapDomain, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun S _ => ?_
  by_cases h : i ∈ S
  · rw [ite_eq_left h]
    exact (congrArg (fun b => Finsupp.single b (z.1 S) true)
      ((finsetOrderIsoPi_apply α S i).2 h)).trans Finsupp.single_eq_same
  · rw [ite_eq_right h]
    exact Finsupp.single_eq_of_ne fun h' => h ((finsetOrderIsoPi_apply α S i).1 h'.symm)

/-- **The vertices of the triangulated cube** are the vertices of the cube: the subset `S` goes to
the point whose coordinate `i` is `1` if `i ∈ S` and `0` if `i ∉ S`. -/
theorem cubeHomeomorph_vertex [DecidableEq α] (z : (orderComplex (Finset α)).Realization)
    (S : Finset α) (hz : z.1 = Finsupp.single S 1) (i : α) :
    (cubeHomeomorph α z i : ℝ) = if i ∈ S then 1 else 0 := by
  rw [cubeHomeomorph_apply, hz]
  exact Finsupp.sum_single_index (ite_self 0)

end Cube

/-! ### The maximal chains -/

section Permutations

variable {n : ℕ}

/-- The chain of the sets `{i | σ i < k}` for `k = 0, …, n`. -/
def permChain (σ : Equiv.Perm (Fin n)) : Finset (Finset (Fin n)) :=
  Finset.univ.image fun k : Fin (n + 1) => Finset.univ.filter fun i => (σ i).castSucc < k

/-- The members of the chain of `σ` are the sets that contain with `j` every `i` with
`σ i ≤ σ j`. -/
theorem mem_permChain_iff {σ : Equiv.Perm (Fin n)} {S : Finset (Fin n)} :
    S ∈ permChain σ ↔ ∀ i j, σ i ≤ σ j → j ∈ S → i ∈ S := by
  simp only [permChain, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩ i j hij hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact (Fin.castSucc_le_castSucc_iff.2 hij).trans_lt hj
  · intro h
    by_cases hS : S = Finset.univ
    · exact ⟨Fin.last n, hS ▸ Finset.filter_true_of_mem fun i _ => Fin.castSucc_lt_last _⟩
    · obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image Sᶜ σ
        (Finset.nonempty_iff_ne_empty.2 fun h => hS (Finset.compl_eq_empty_iff S |>.1 h))
      refine ⟨(σ j).castSucc, Finset.ext fun i => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_lt_castSucc_iff]
      refine ⟨fun hi => by_contra fun hi' => ?_, fun hi => lt_of_not_ge fun hji => ?_⟩
      · exact (hmin i (Finset.mem_compl.2 hi')).not_gt hi
      · exact Finset.mem_compl.1 hj (h j i hji hi)

/-- The chain of a permutation has `n + 1` members. -/
theorem card_permChain (σ : Equiv.Perm (Fin n)) : (permChain σ).card = n + 1 := by
  refine (Finset.card_image_of_injective _ ?_).trans (Finset.card_fin _)
  refine .of_lt_imp_ne fun k l hkl h => ?_
  obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hkl.trans_le (Fin.le_last l)).ne
  have h1 := Finset.ext_iff.1 h (σ.symm a)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ.apply_symm_apply] at h1
  exact lt_irrefl _ (h1.2 hkl)

theorem isMaxChain_permChain (σ : Equiv.Perm (Fin n)) :
    IsMaxChain (· ≤ ·) (permChain σ : Set (Finset (Fin n))) := by
  have key {S T : Finset (Fin n)} (hS : S ∈ permChain σ) (h : ¬S ⊆ T)
      (hT : ∀ i j, σ i ≤ σ j → j ∈ T → i ∈ S → i ∈ T) : T ⊆ S := fun j hj => by
    obtain ⟨i, hi, hi'⟩ := Finset.not_subset.1 h
    exact mem_permChain_iff.1 hS _ _ (le_of_not_ge fun hij => hi' (hT i j hij hj hi)) hi
  refine ⟨fun S hS T hT _ => or_iff_not_imp_left.2 fun h => key hS h fun i j hij hj _ =>
    mem_permChain_iff.1 hT i j hij hj, fun t ht hst => hst.antisymm fun T hT => ?_⟩
  refine mem_permChain_iff.2 fun i j hij hj => ?_
  -- compare `T` with the smallest member of the chain that contains `i`
  let D : Finset (Fin n) := Finset.univ.filter fun l => σ l ≤ σ i
  have hD : D ∈ permChain σ := mem_permChain_iff.2 fun a b hab hb => by
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact hab.trans hb
  have hi : i ∈ D := Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩
  rcases ht.total (hst hD) hT with h | h
  · exact h hi
  · have := (Finset.mem_filter.1 (h hj)).2
    rwa [σ.injective (hij.antisymm this)]

theorem permChain_injective : Function.Injective (permChain (n := n)) := fun σ τ h => by
  have key {σ τ : Equiv.Perm (Fin n)} (h : permChain σ = permChain τ) {i j : Fin n}
      (hij : σ i ≤ σ j) : τ i ≤ τ j := by
    have hD : (Finset.univ.filter fun l => τ l ≤ τ j) ∈ permChain τ :=
      mem_permChain_iff.2 fun a b hab hb => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact hab.trans hb
    have := mem_permChain_iff.1 (h.symm.subset hD) i j hij
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩)
    exact (Finset.mem_filter.1 this).2
  let e : Fin n ≃o Fin n :=
    { toEquiv := σ.symm.trans τ
      map_rel_iff' := fun {a b} => by
        refine ⟨fun hab => ?_, fun hab => ?_⟩
        · simpa using key h.symm hab
        · exact key h (by simpa using hab) }
  have he : e = OrderIso.refl _ := Subsingleton.elim _ _
  refine Equiv.ext fun i => ?_
  have := congrArg (fun e : Fin n ≃o Fin n => e (σ i)) he
  exact (this.symm.trans (congrArg τ (σ.symm_apply_apply i)))

/-- A finite set with a total order that is given by a relation is enumerated in increasing
order. -/
theorem exists_equiv_fin_of_rel {β : Type*} [Fintype β] {n : ℕ} (hn : Fintype.card β = n)
    (r : β → β → Prop) (h1 : ∀ i j k, r i j → r j k → r i k) (h2 : ∀ i j, r i j ∨ r j i)
    (h3 : ∀ i j, r i j → r j i → i = j) : ∃ e : β ≃ Fin n, ∀ i j, e i ≤ e j ↔ r i j := by
  classical
  let : LinearOrder β :=
    { le := r
      le_refl i := (h2 i i).elim id id
      le_trans := h1
      le_antisymm := h3
      le_total := h2
      toDecidableLE := Classical.decRel _ }
  exact ⟨(monoEquivOfFin β hn).symm.toEquiv, fun i j => (monoEquivOfFin β hn).symm.map_rel_iff⟩

/-- Every maximal chain of subsets is the chain of a permutation. -/
theorem exists_permChain_eq {c : Finset (Finset (Fin n))}
    (hc : IsMaxChain (· ≤ ·) (c : Set (Finset (Fin n)))) : ∃ σ, permChain σ = c := by
  obtain ⟨σ, hσ⟩ := exists_equiv_fin_of_rel (Fintype.card_fin n)
    (fun i j => ∀ S ∈ c, j ∈ S → i ∈ S) (fun i j k h h' S hS hk => h S hS (h' S hS hk))
    (fun i j => by
      by_contra! h
      obtain ⟨⟨S, hS, hj, hi⟩, T, hT, hi', hj'⟩ := h
      exact (hc.isChain.total hS hT).elim (fun h => hj' (h hj)) fun h => hi (h hi'))
    fun i j hij hji => by
      -- the union of the members without `i`, together with `i`, is comparable with all members
      by_contra hne
      let U : Finset (Fin n) := insert i ((c.filter fun S => i ∉ S).biUnion id)
      have hU : ∀ S ∈ c, S ≤ U ∨ U ≤ S := fun S hS => by
        by_cases hi : i ∈ S
        · refine .inr (Finset.insert_subset hi (Finset.biUnion_subset.2 fun T hT => ?_))
          have hT := Finset.mem_filter.1 hT
          exact (hc.isChain.total hT.1 hS).resolve_right fun h => hT.2 (h hi)
        · exact .inl ((Finset.subset_biUnion_of_mem id (Finset.mem_filter.2 ⟨hS, hi⟩)).trans
            (Finset.subset_insert _ _))
      have hUc : U ∈ c := by
        have h := hc.2 (hc.isChain.insert (a := U) fun S hS _ => (hU S hS).symm)
          (Set.subset_insert _ _)
        exact Finset.mem_coe.1 (h ▸ Set.mem_insert _ _)
      have hj : j ∈ U := hji U hUc (Finset.mem_insert_self _ _)
      obtain ⟨S, hS, hjS⟩ := Finset.mem_biUnion.1
        (Finset.mem_of_mem_insert_of_ne hj (Ne.symm hne))
      have hS := Finset.mem_filter.1 hS
      exact hS.2 (hij S hS.1 hjS)
  refine ⟨σ, (Finset.coe_injective (hc.2 (isMaxChain_permChain σ).isChain fun S hS => ?_)).symm⟩
  exact mem_permChain_iff.2 fun i j hij hj => (hσ i j).1 hij S hS hj

variable (n) in
/-- **The maximal chains** of the poset of the subsets of `Fin n` are indexed by the permutations of
`Fin n`. -/
def permChainEquiv : Equiv.Perm (Fin n) ≃
    {c : Finset (Finset (Fin n)) // IsMaxChain (· ≤ ·) (c : Set (Finset (Fin n)))} :=
  Equiv.ofBijective (fun σ => ⟨permChain σ, isMaxChain_permChain σ⟩)
    ⟨fun _ _ h => permChain_injective (congrArg Subtype.val h),
      fun c => (exists_permChain_eq c.2).imp fun _ h => Subtype.ext h⟩

@[simp]
theorem permChainEquiv_apply (σ : Equiv.Perm (Fin n)) : (permChainEquiv n σ).1 = permChain σ := rfl

open Nat in
/-- The poset of the subsets of `Fin n` has `n!` maximal chains. -/
theorem card_isMaxChain_finset (n : ℕ) :
    Nat.card {c : Finset (Finset (Fin n)) // IsMaxChain (· ≤ ·) (c : Set (Finset (Fin n)))} =
      n ! :=
  (Nat.card_congr (permChainEquiv n)).symm.trans ((Nat.card_perm).trans
    (congrArg Nat.factorial (Nat.card_fin n)))

/-- **The maximal simplices of the triangulated cube.** The closed simplex of the chain of the
permutation `σ` is the set of the points of the cube whose coordinates decrease in the order given
by `σ`. -/
theorem support_subset_permChain_iff (σ : Equiv.Perm (Fin n))
    (z : (orderComplex (Finset (Fin n))).Realization) :
    z.1.support ⊆ permChain σ ↔
      ∀ i j, σ i ≤ σ j → cubeHomeomorph (Fin n) z j ≤ cubeHomeomorph (Fin n) z i := by
  have hc := (mem_orderComplex_iff.1 (support_mem _ z)).2
  constructor
  · intro h i j hij
    rw [← Subtype.coe_le_coe, cubeHomeomorph_apply, cubeHomeomorph_apply]
    refine Finset.sum_le_sum fun S hS => ?_
    have h0 := Realization.nonneg _ z S
    have h1 := mem_permChain_iff.1 (h hS) i j hij
    dsimp only
    split_ifs with h2 h3
    exacts [le_rfl, (h3 (h1 h2)).elim, h0, le_rfl]
  · intro h S hS
    refine mem_permChain_iff.2 fun i j hij hj => by_contra fun hi => ?_
    have h1 := h i j hij
    rw [← Subtype.coe_le_coe, cubeHomeomorph_apply, cubeHomeomorph_apply] at h1
    refine h1.not_gt (Finset.sum_lt_sum (fun T hT => ?_) ⟨S, hS, ?_⟩)
    · have h0 := Realization.nonneg _ z T
      dsimp only
      split_ifs with h2 h3
      exacts [le_rfl, (h3 ((hc.total hS hT).resolve_right (fun h => hi (h h2)) hj)).elim, h0,
        le_rfl]
    · dsimp only
      rw [ite_eq_left hj, ite_eq_right hi]
      exact (Realization.nonneg _ z S).lt_of_ne' (Finsupp.mem_support_iff.1 hS)

end Permutations

/-! ### Products of two simplices -/

section ProductSimplices

/-- For a finite poset the sums of the barycentric coordinates over the fibers of a map to a finite
set depend continuously on the point. -/
theorem continuous_equivRealization_symm_map {X R : Type*} [PartialOrder X] [Finite X] [Finite R]
    (f : X → R) : Continuous fun z : (orderComplex X).Realization =>
      ((ChainPoint.equivRealization X).symm z).1.map f := by
  classical
  have := Fintype.ofFinite X
  refine (StdSimplex.isEmbedding_toFun_comp_weights ℝ R).continuous_iff.2 ?_
  refine continuous_pi fun r => ?_
  have h (z : (orderComplex X).Realization) : z.1.mapDomain f r =
      ∑ p : X, if f p = r then z.1 p else 0 := by
    rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp), Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun p _ => Finsupp.single_apply
  refine Continuous.congr (continuous_finsetSum Finset.univ fun p _ => ?_) fun z => (h z).symm
  split_ifs
  · exact (continuous_apply p).comp (continuous_realization_coe _)
  · exact continuous_const

variable (P Q : Type*) [LinearOrder P] [LinearOrder Q] [Finite P] [Finite Q]

/-- **The triangulation of a product of two simplices.** For finite linear orders `P` and `Q` the
realization of the order complex of `P × Q` is homeomorphic to the product of the simplices with
vertex sets `P` and `Q`. -/
def prodStdSimplexHomeomorph :
    (orderComplex (P × Q)).Realization ≃ₜ StdSimplex ℝ P × StdSimplex ℝ Q :=
  Continuous.homeoOfEquivCompactToT2
    (f := (ChainPoint.equivRealization (P × Q)).symm.trans
      (Equiv.ofBijective _ (chainPointProj_bijective P Q)))
    ((continuous_equivRealization_symm_map Prod.fst).prodMk
      (continuous_equivRealization_symm_map Prod.snd))

variable {P Q}

theorem prodStdSimplexHomeomorph_fst (z : (orderComplex (P × Q)).Realization) :
    (prodStdSimplexHomeomorph P Q z).1.weights = z.1.mapDomain Prod.fst := rfl

theorem prodStdSimplexHomeomorph_snd (z : (orderComplex (P × Q)).Realization) :
    (prodStdSimplexHomeomorph P Q z).2.weights = z.1.mapDomain Prod.snd := rfl

/-- The vertices of the triangulation are the pairs of vertices of the two simplices. -/
theorem prodStdSimplexHomeomorph_vertex (z : (orderComplex (P × Q)).Realization) (p : P) (q : Q)
    (hz : z.1 = Finsupp.single (p, q) 1) :
    prodStdSimplexHomeomorph P Q z = (.single p, .single q) := by
  refine Prod.ext (StdSimplex.ext ?_) (StdSimplex.ext ?_)
  · rw [prodStdSimplexHomeomorph_fst, hz, Finsupp.mapDomain_single]
    rfl
  · rw [prodStdSimplexHomeomorph_snd, hz, Finsupp.mapDomain_single]
    rfl

end ProductSimplices

end TopComb.Nerve
