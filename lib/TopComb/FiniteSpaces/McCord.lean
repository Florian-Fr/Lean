module

public import TopComb.FiniteSpaces.Fences
public import TopComb.Homotopy.EuclideanRetractExtension
public import TopComb.Connectivity.WeakEquivalenceCompact
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
public import PaperLib.AlgebraicTopology.SimplicialComplex.OrderComplexHomotopy

/-!
# McCord's theorem

Let `X` be a partially ordered set, considered as a topological space whose open sets are the lower
sets, and let `|K(X)|` be the realization of its order complex. The support of a point of `|K(X)|`
is a finite chain. *McCord's map* `|K(X)| → X` sends a point to the smallest element of its support.

* `TopComb.FiniteSpaces.mccordMap X`: McCord's map, a continuous map.
* `TopComb.FiniteSpaces.exists_lift`: **the lifting theorem.** Let `X` be finite, let `g : P → X` be
  a continuous map on a normal space `P` such that `P × [0, 1]` is normal, and let `h₀ : A → |K(X)|`
  be a map on a closed subset with `g ≤ μ ∘ h₀` on `A`, where `μ` is McCord's map. Then `h₀` extends
  to a map `h : P → |K(X)|` with `g ≤ μ ∘ h`. In particular `μ ∘ h` is homotopic to `g`, relative
  to the set where the two maps agree.
* `TopComb.FiniteSpaces.isWeakHomotopyEquivalence_mccordMap`: **McCord's theorem.** McCord's map is
  a weak homotopy equivalence. This holds more generally for posets in which every point has only
  finitely many points below it (`isWeakHomotopyEquivalence_mccordMap_of_finite_Iic`).
* `TopComb.FiniteSpaces.exists_homotopic_mccordMap_comp`,
  `TopComb.FiniteSpaces.homotopic_of_mccordMap_comp`: for finite `X`, composition with McCord's map
  is a bijection from the homotopy classes of maps `P → |K(X)|` to those of maps `P → X`, for all
  compact Hausdorff spaces `P`.
* `TopComb.FiniteSpaces.mccordMap_comp_orderComplexMap`: McCord's map is natural.
* `TopComb.FiniteSpaces.contractibleSpace_realization_of_contractibleSpace`: if the finite space `X`
  is contractible, so is `|K(X)|`.

The proof of the lifting theorem adds the elements of `X` from the top to the bottom. Over the
closed set of the points `p` with `m ≤ g p`, the values of the lift are in the realization of the
order complex of `{x | m ≤ x}`. This is a contractible compact polyhedron, so maps to it extend from
closed subsets.

## References

* M. C. McCord, *Singular homology groups and homotopy groups of finite topological spaces*, Duke
  Math. J. 33 (1966), 465–474.
-/

@[expose] public section

open Set Topology unitInterval AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex.SimplicialMap
open scoped ContinuousMap Topology.Homotopy

namespace TopComb.FiniteSpaces

/-- **Contractible compact polyhedra are absolute extensors**: if `Y` is a contractible Euclidean
neighbourhood retract, every map from a closed subset of `P` to `Y` extends to `P`. Here `P` and
`P × [0, 1]` are normal, for instance `P` is compact and Hausdorff. -/
theorem exists_extension_of_contractibleSpace {P Y : Type*} [TopologicalSpace P]
    [TopologicalSpace Y] [NormalSpace P] [NormalSpace (P × I)] [ContractibleSpace Y]
    (hY : IsEuclideanNeighborhoodRetract Y) {A : Set P} (hA : IsClosed A) (φ : C(A, Y)) :
    ∃ Φ : C(P, Y), ∀ a : A, Φ a = φ a := by
  obtain ⟨y, hy⟩ := (contractible_iff_id_nullhomotopic Y).1 inferInstance
  have H : φ.Homotopic (ContinuousMap.const A y) := by
    have := hy.comp (ContinuousMap.Homotopic.refl φ)
    exact this
  obtain ⟨F₀, G, hG⟩ :=
    HomotopyExtension.exists_homotopy_extension_of_isEuclideanNeighborhoodRetract_of_normalSpace
      hY hA H.some (ContinuousMap.const P y) fun _ => rfl
  exact ⟨F₀, fun a => by
    rw [← G.apply_zero, hG, ContinuousMap.Homotopy.apply_zero]⟩

section Map

variable {X : Type*} [PartialOrder X]

/-- The support of a point of the realization of the order complex has a smallest element. -/
theorem exists_isLeast_support (α : (orderComplex X).Realization) :
    ∃ x, IsLeast (α.1.support : Set X) x := by
  obtain ⟨hne, hch⟩ := mem_orderComplex_iff.1 (support_mem _ α)
  obtain ⟨m, hm⟩ := α.1.support.exists_minimal hne
  refine ⟨m, hm.1, fun y hy => ?_⟩
  rcases hch.total (Finset.mem_coe.2 hm.1) hy with h | h
  · exact h
  · exact hm.2 hy h

/-- The smallest element of the support of a point of `|K(X)|`. -/
noncomputable def supportMin (α : (orderComplex X).Realization) : X :=
  (exists_isLeast_support α).choose

theorem isLeast_supportMin (α : (orderComplex X).Realization) :
    IsLeast (α.1.support : Set X) (supportMin α) := (exists_isLeast_support α).choose_spec

theorem supportMin_eq_iff {α : (orderComplex X).Realization} {x : X} :
    supportMin α = x ↔ IsLeast (α.1.support : Set X) x :=
  ⟨fun h => h ▸ isLeast_supportMin α, fun h => (isLeast_supportMin α).unique h⟩

theorem le_supportMin_iff {α : (orderComplex X).Realization} {x : X} :
    x ≤ supportMin α ↔ ∀ y ∈ α.1.support, x ≤ y :=
  ⟨fun h _ hy => h.trans ((isLeast_supportMin α).2 hy), fun h => h _ (isLeast_supportMin α).1⟩

@[simp]
theorem supportMin_vertex (x : X) : supportMin (vertex (orderComplex X) x) = x := by
  rw [supportMin_eq_iff, support_vertex]
  simp

/-- A point of `|K(X)|` whose support lies in the subset `S` is in the image of `|K(S)|`. -/
theorem mem_range_realizationMap_subtype [DecidableEq X] {S : Set X}
    {α : (orderComplex X).Realization} (hs : ∀ y ∈ α.1.support, y ∈ S) :
    α ∈ range (orderComplexMap (OrderHom.Subtype.val (· ∈ S))).realizationMap := by
  classical
  have hα := TauCeti.mem_standardGeometricComplex_space_iff.1 α.2
  let β : S →₀ ℝ := α.1.comapDomain Subtype.val Subtype.val_injective.injOn
  have hβ : β.mapDomain Subtype.val = α.1 :=
    Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ fun y hy => ⟨⟨y, hs y hy⟩, rfl⟩
  refine ⟨⟨β, TauCeti.mem_standardGeometricComplex_space_iff.2 ⟨fun i => hα.1 _, ?_, ?_⟩⟩, ?_⟩
  · rw [← hα.2.1, ← hβ, Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
  · obtain ⟨hne, hch⟩ := mem_orderComplex_iff.1 hα.2.2
    refine mem_orderComplex_iff.2 ⟨?_, fun a ha b hb hab => ?_⟩
    · obtain ⟨y, hy⟩ := hne
      exact ⟨⟨y, hs y hy⟩, by simpa [β] using hy⟩
    · exact hch (by simpa [β] using ha) (by simpa [β] using hb) fun e => hab (Subtype.ext e)
  · refine Subtype.ext
      ((PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val _ _).trans ?_)
    rw [coe_orderComplexMap]
    exact hβ

variable [TopologicalSpace X] [Topology.IsLowerSet X]

variable (X) in
/-- **McCord's map** `|K(X)| → X`, which sends a point to the smallest element of its support. -/
noncomputable def mccordMap : C((orderComplex X).Realization, X) where
  toFun := supportMin
  continuous_toFun := ⟨fun O hO => by
    have hO' := IsLowerSet.isOpen_iff_isLowerSet.1 hO
    have hset : (supportMin : (orderComplex X).Realization → X) ⁻¹' O =
        ⋃ x ∈ O, {α | (0 : ℝ) < α.1 x} := by
      ext α
      simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
      constructor
      · exact fun h => ⟨_, h, Realization.pos_of_mem_support _ α (isLeast_supportMin α).1⟩
      · rintro ⟨x, hx, h⟩
        exact hO' ((isLeast_supportMin α).2 (Finsupp.mem_support_iff.2 h.ne')) hx
    rw [hset]
    exact isOpen_biUnion fun x _ => isOpen_lt continuous_const
      ((continuous_apply x).comp (continuous_realization_coe (orderComplex X)))⟩

@[simp]
theorem mccordMap_apply (α : (orderComplex X).Realization) : mccordMap X α = supportMin α := rfl

/-- **McCord's map is natural**: an order-preserving map `f : X → Y` commutes with it. -/
theorem mccordMap_comp_orderComplexMap {Y : Type*} [PartialOrder Y] [TopologicalSpace Y]
    [Topology.IsLowerSet Y] [DecidableEq Y] (f : X →o Y) :
    (mccordMap Y).comp (orderComplexMap f).realizationMap =
      (⟨f, IsLowerSet.monotone_iff_continuous.1 f.monotone⟩ : C(X, Y)).comp (mccordMap X) := by
  refine ContinuousMap.ext fun α => ?_
  change supportMin _ = f (supportMin α)
  rw [supportMin_eq_iff, support_realizationMap, Finset.coe_image, coe_orderComplexMap]
  exact ⟨mem_image_of_mem f (isLeast_supportMin α).1,
    forall_mem_image.2 fun y hy => f.monotone ((isLeast_supportMin α).2 hy)⟩

end Map

section Lift

variable {X : Type*} [PartialOrder X] [Finite X]

/-- The realization of the order complex of `{x | m ≤ x}` in that of `X`: the points whose support
lies above `m`. -/
theorem isClosedEmbedding_realizationMap_Ici [DecidableEq X] (m : X) :
    IsClosedEmbedding (orderComplexMap (OrderHom.Subtype.val (· ∈ Ici m))).realizationMap ∧
      range (orderComplexMap (OrderHom.Subtype.val (· ∈ Ici m))).realizationMap =
        {α | m ≤ supportMin α} := by
  classical
  refine ⟨(ContinuousMap.continuous _).isClosedEmbedding
    ((PreAbstractSimplicialComplex.SimplicialMap.realizationMap_injective_iff _).2
      (by rw [coe_orderComplexMap]; exact Subtype.val_injective)), Subset.antisymm ?_ fun α hα =>
        mem_range_realizationMap_subtype (le_supportMin_iff.1 hα)⟩
  rintro _ ⟨β, rfl⟩
  refine le_supportMin_iff.2 fun y hy => ?_
  rw [support_realizationMap] at hy
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hy
  rw [orderComplexMap_apply]
  exact z.2

variable [TopologicalSpace X] [Topology.IsLowerSet X]

/-- **The lifting theorem for McCord's map.** Let `X` be a finite poset, let `g : P → X` be
continuous, where `P` and `P × [0, 1]` are normal, and let `h₀ : A → |K(X)|` be a map on a closed
subset `A` of `P` with `g ≤ μ ∘ h₀` on `A`. Then `h₀` extends to a map `h : P → |K(X)|` with
`g ≤ μ ∘ h`. -/
theorem exists_lift {P : Type*} [TopologicalSpace P] [NormalSpace P] [NormalSpace (P × I)]
    (g : C(P, X)) {A : Set P} (hA : IsClosed A) (h₀ : C(A, (orderComplex X).Realization))
    (hg : ∀ a : A, g a ≤ mccordMap X (h₀ a)) :
    ∃ h : C(P, (orderComplex X).Realization), (∀ a : A, h a = h₀ a) ∧
      ∀ p, g p ≤ mccordMap X (h p) := by
  classical
  have := Fintype.ofFinite X
  -- the lift over the preimage of an upper set `F`
  have key : ∀ F : Finset X, IsUpperSet (F : Set X) →
      ∃ h : P → (orderComplex X).Realization, ContinuousOn h (g ⁻¹' F ∪ A) ∧
        (∀ a : A, h a = h₀ a) ∧ ∀ p ∈ g ⁻¹' F ∪ A, g p ≤ supportMin (h p) := by
    intro F
    induction hn : F.card using Nat.strong_induction_on generalizing F with
    | _ n ih =>
    intro hF
    rcases F.eq_empty_or_nonempty with rfl | hne
    · by_cases hP : Nonempty (orderComplex X).Realization
      · let h : P → (orderComplex X).Realization :=
          fun p => if hp : p ∈ A then h₀ ⟨p, hp⟩ else hP.some
        have hh : ∀ a : A, h a = h₀ a := fun a => dite_eq_left a.2
        refine ⟨h, ?_, hh, ?_⟩
        · rw [Finset.coe_empty, preimage_empty, empty_union,
            continuousOn_iff_continuous_domRestrict]
          exact h₀.continuous.congr fun a => (hh a).symm
        · rintro p (hp | hp)
          · exact absurd hp (by simp)
          · exact hh ⟨p, hp⟩ ▸ hg ⟨p, hp⟩
      · have hX : IsEmpty X := ⟨fun x => hP ⟨vertex (orderComplex X) x⟩⟩
        have hP' : IsEmpty P := ⟨fun p => hX.elim (g p)⟩
        exact ⟨fun p => hP'.elim p, fun p => hP'.elim p, fun a => hP'.elim a, fun p => hP'.elim p⟩
    · obtain ⟨m, hmF, hm⟩ := F.exists_minimal hne
      have hFm : IsUpperSet ((F.erase m : Finset X) : Set X) := fun x y hxy hx => by
        obtain ⟨hxm, hxF⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hx)
        refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e => hxm ?_, hF hxy hxF⟩)
        exact le_antisymm (e ▸ hxy) (hm hxF (e ▸ hxy))
      obtain ⟨h, hc, hh, hle⟩ := ih _ (hn ▸ Finset.card_erase_lt_of_mem hmF) _ rfl hFm
      set C : Set P := g ⁻¹' ((F.erase m : Finset X) : Set X) ∪ A with hC
      have hCcl : IsClosed C := ((IsLowerSet.isClosed_iff_isUpper.2 hFm).preimage
        g.continuous).union hA
      set D : Set P := g ⁻¹' Ici m with hD
      have hDcl : IsClosed D :=
        (IsLowerSet.isClosed_iff_isUpper.2 (IsUpperSet.Ici m)).preimage g.continuous
      obtain ⟨hemb, hrange⟩ := isClosedEmbedding_realizationMap_Ici m
      set i := (orderComplexMap (OrderHom.Subtype.val (· ∈ Ici m))).realizationMap with hi
      -- the restriction of `h` to `C ∩ D` as a map to the order complex of `{x | m ≤ x}`
      let ψ : C(↥(C ∩ D), (orderComplex X).Realization) :=
        ⟨(C ∩ D).domRestrict h,
            continuousOn_iff_continuous_domRestrict.1 (hc.mono inter_subset_left)⟩
      obtain ⟨φ, hφ⟩ := exists_comp_eq_of_range_subset (j := i) hemb.isEmbedding ψ <| by
        rintro _ ⟨p, rfl⟩
        rw [hrange]
        exact (show m ≤ g p from p.2.2).trans (hle p p.2.1)
      have hbot : ContractibleSpace (orderComplex ↥(Ici m)).Realization :=
        PaperLib.AbstractSimplicialComplex.contractibleSpace_realization_orderComplex_of_orderBot
      have hENR : IsEuclideanNeighborhoodRetract (orderComplex ↥(Ici m)).Realization :=
        .realization _
      obtain ⟨Φ, hΦ⟩ := exists_extension_of_contractibleSpace hENR (hCcl.inter hDcl) φ
      have hΦ' : ∀ p ∈ C ∩ D, i (Φ p) = h p := fun p hp => by
        rw [hΦ ⟨p, hp⟩]
        exact DFunLike.congr_fun hφ ⟨p, hp⟩
      let h' : P → (orderComplex X).Realization := fun p => if p ∈ D then i (Φ p) else h p
      have h'C : ∀ p ∈ C, h' p = h p := fun p hp => by
        by_cases hpD : p ∈ D
        · simp only [h', hpD, ite_true]
          exact hΦ' p ⟨hp, hpD⟩
        · simp only [h', hpD, ite_false]
      have h'D : ∀ p ∈ D, h' p = i (Φ p) := fun p hp => ite_eq_left hp
      have hunion : g ⁻¹' (F : Set X) ∪ A = C ∪ D := by
        ext p
        constructor
        · rintro (hp | hp)
          · by_cases hpm : g p = m
            · exact Or.inr hpm.ge
            · exact Or.inl (Or.inl (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hpm, hp⟩)))
          · exact Or.inl (Or.inr hp)
        · rintro ((hp | hp) | hp)
          · exact Or.inl (Finset.mem_of_mem_erase (Finset.mem_coe.1 hp))
          · exact Or.inr hp
          · exact Or.inl (hF hp hmF)
      refine ⟨h', ?_, fun a => (h'C a (Or.inr a.2)).trans (hh a), ?_⟩
      · rw [hunion]
        exact (hc.congr h'C).union_of_isClosed
          ((i.continuous.comp Φ.continuous).continuousOn.congr h'D) hCcl hDcl
      · rw [hunion]
        rintro p hp
        by_cases hpC : p ∈ C
        · rw [h'C p hpC]
          exact hle p hpC
        · have hpD : p ∈ D := hp.resolve_left hpC
          have hgp : g p = m := by
            by_contra hne'
            exact hpC (Or.inl (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne', hF hpD hmF⟩)))
          rw [h'D p hpD, hgp]
          have : i (Φ p) ∈ range i := mem_range_self _
          rwa [hrange] at this
  obtain ⟨h, hc, hh, hle⟩ := key Finset.univ (by simpa using isUpperSet_univ)
  have huniv : g ⁻¹' ((Finset.univ : Finset X) : Set X) ∪ A = univ := by simp
  rw [huniv] at hc hle
  exact ⟨⟨h, continuousOn_univ.1 hc⟩, hh, fun p => hle p (mem_univ p)⟩

/-- **Maps to a finite space lift up to homotopy to the order complex.** -/
theorem exists_homotopic_mccordMap_comp {P : Type*} [TopologicalSpace P] [NormalSpace P]
    [NormalSpace (P × I)] (g : C(P, X)) :
    ∃ h : C(P, (orderComplex X).Realization), ((mccordMap X).comp h).Homotopic g := by
  obtain ⟨h, -, hh⟩ := exists_lift g isClosed_empty ⟨fun a => a.2.elim, by
    exact continuous_of_const fun a => a.2.elim⟩ fun a => a.2.elim
  exact ⟨h, (homotopic_of_le hh).symm⟩

/-- **Maps to the order complex are homotopic if their images in the finite space are.** With
`exists_homotopic_mccordMap_comp` this says that composition with McCord's map is a bijection
`[P, |K(X)|] → [P, X]` of homotopy classes, for example for all compact Hausdorff spaces `P`. The
homotopies are relative to any subset `S` on which the given homotopy is constant. -/
theorem homotopicRel_of_mccordMap_comp {P : Type*} [TopologicalSpace P] [NormalSpace (P × I)]
    [NormalSpace ((I × P) × I)] {h₁ h₂ : C(P, (orderComplex X).Realization)} {S : Set P}
    (hS : IsClosed S) (hh : ∀ p ∈ S, h₁ p = h₂ p)
    (H : ((mccordMap X).comp h₁).HomotopicRel ((mccordMap X).comp h₂) S) :
    h₁.HomotopicRel h₂ S := by
  classical
  obtain ⟨H⟩ := H
  have : NormalSpace (I × P) := (Homeomorph.prodComm I P).symm.normalSpace
  -- the boundary data on `{0, 1} × P ∪ I × S`
  let A₀ : Set (I × P) := {0} ×ˢ univ
  let A₁ : Set (I × P) := {1} ×ˢ univ ∪ univ ×ˢ S
  have hA₀ : IsClosed A₀ := isClosed_singleton.prod isClosed_univ
  have hA₁ : IsClosed A₁ := (isClosed_singleton.prod isClosed_univ).union (isClosed_univ.prod hS)
  let k : I × P → (orderComplex X).Realization := fun q => if q.1 = 0 then h₁ q.2 else h₂ q.2
  have hk₀ : ∀ q ∈ A₀, k q = h₁ q.2 := fun q hq => ite_eq_left hq.1
  have hk₁ : ∀ q ∈ A₁, k q = h₂ q.2 := by
    rintro q (hq | hq)
    · have : q.1 ≠ 0 := by rw [mem_singleton_iff.1 hq.1]; exact one_ne_zero
      exact ite_eq_right this
    · by_cases h0 : q.1 = 0
      · exact (ite_eq_left h0).trans (hh _ hq.2)
      · exact ite_eq_right h0
  have hkc : ContinuousOn k (A₀ ∪ A₁) :=
    ((h₁.continuous.comp continuous_snd).continuousOn.congr hk₀).union_of_isClosed
      ((h₂.continuous.comp continuous_snd).continuousOn.congr hk₁) hA₀ hA₁
  obtain ⟨h, hh', -⟩ := exists_lift H.toContinuousMap (hA₀.union hA₁)
    ⟨(A₀ ∪ A₁).domRestrict k, continuousOn_iff_continuous_domRestrict.1 hkc⟩ <| by
      rintro ⟨⟨t, p⟩, hq⟩
      refine le_of_eq ?_
      change H (t, p) = mccordMap X (k (t, p))
      rcases hq with hq | hq | hq
      · obtain rfl : t = 0 := hq.1
        rw [hk₀ _ hq, H.apply_zero]
        rfl
      · obtain rfl : t = 1 := hq.1
        rw [hk₁ _ (Or.inl hq), H.apply_one]
        rfl
      · rw [hk₁ _ (Or.inr hq), H.eq_snd t hq.2]
        rfl
  have hv : ∀ q ∈ A₀ ∪ A₁, h q = k q := fun q hq => hh' ⟨q, hq⟩
  refine ⟨⟨⟨h, fun p => ?_, fun p => ?_⟩, fun t p hp => ?_⟩⟩
  · exact (hv _ (Or.inl ⟨mem_singleton _, mem_univ _⟩)).trans (hk₀ _ ⟨mem_singleton _, mem_univ _⟩)
  · exact (hv _ (Or.inr (Or.inl ⟨mem_singleton _, mem_univ _⟩))).trans
      (hk₁ _ (Or.inl ⟨mem_singleton _, mem_univ _⟩))
  · exact ((hv _ (Or.inr (Or.inr ⟨mem_univ _, hp⟩))).trans
      (hk₁ _ (Or.inr ⟨mem_univ _, hp⟩))).trans (hh p hp).symm

theorem homotopic_of_mccordMap_comp {P : Type*} [TopologicalSpace P] [NormalSpace (P × I)]
    [NormalSpace ((I × P) × I)] {h₁ h₂ : C(P, (orderComplex X).Realization)}
    (H : ((mccordMap X).comp h₁).Homotopic ((mccordMap X).comp h₂)) : h₁.Homotopic h₂ := by
  obtain ⟨K⟩ := homotopicRel_of_mccordMap_comp isClosed_empty (fun _ h => h.elim)
    (H.map fun K => { K with prop' := fun _ _ h => h.elim })
  exact ⟨K.toHomotopy⟩

/-- **McCord's theorem.** For a finite `T₀` space `X`, McCord's map `|K(X)| → X` is a weak homotopy
equivalence. -/
theorem isWeakHomotopyEquivalence_mccordMap : (mccordMap X).IsWeakHomotopyEquivalence where
  exists_joined x := ⟨vertex (orderComplex X) x, by
    rw [mccordMap_apply, supportMin_vertex]⟩
  bijective n α := by
    constructor
    · intro a b hab
      induction a using Quotient.inductionOn with | h p => ?_
      induction b using Quotient.inductionOn with | h q => ?_
      rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk] at hab
      have H : (GenLoop.map (mccordMap X) rfl p).1.HomotopicRel (GenLoop.map (mccordMap X) rfl q).1
        (Cube.boundary (Fin n)) := Quotient.exact hab
      refine Quotient.sound (homotopicRel_of_mccordMap_comp ?_ (fun z hz => ?_) ?_)
      · exact Cube.isClosed_boundary
      · exact (p.2 z hz).trans (q.2 z hz).symm
      · convert H using 1
        · exact ContinuousMap.ext fun z => (GenLoop.map_apply (mccordMap X) rfl p z).symm
        · exact ContinuousMap.ext fun z => (GenLoop.map_apply (mccordMap X) rfl q z).symm
    · intro b
      induction b using Quotient.inductionOn with | h p => ?_
      obtain ⟨h, hh, hle⟩ := exists_lift p.1 (Cube.isClosed_boundary (N := Fin n))
        (ContinuousMap.const _ α) fun z => (p.2 z z.2).le
      refine ⟨⟦⟨h, fun z hz => hh ⟨z, hz⟩⟩⟧, ?_⟩
      rw [HomotopyGroup.map_mk]
      have H := (homotopicRel_of_le (g := (mccordMap X).comp h) hle (S := Cube.boundary (Fin n))
        fun z hz => (p.2 z hz).trans (congrArg (mccordMap X) (hh ⟨z, hz⟩).symm)).symm
      refine Quotient.sound ?_
      change ContinuousMap.HomotopicRel _ _ _
      convert H using 1
      exact ContinuousMap.ext fun z => GenLoop.map_apply (mccordMap X) rfl _ z

/-- If a finite `T₀` space is contractible, so is the realization of its order complex. The converse
does not hold; see `TopComb.FiniteSpaces.Examples`. -/
theorem contractibleSpace_realization_of_contractibleSpace [ContractibleSpace X] :
    ContractibleSpace (orderComplex X).Realization := by
  obtain ⟨x, hx⟩ := (contractible_iff_id_nullhomotopic X).1 inferInstance
  refine (contractible_iff_id_nullhomotopic _).2 ⟨vertex (orderComplex X) x, ?_⟩
  refine homotopic_of_mccordMap_comp ?_
  have := hx.comp (ContinuousMap.Homotopic.refl (mccordMap X))
  convert this using 1
  · rfl
  · exact ContinuousMap.ext fun α => supportMin_vertex x

end Lift

section LocallyFinite

variable {X : Type*} [PartialOrder X] [TopologicalSpace X] [Topology.IsLowerSet X]

/-- **McCord's theorem for locally finite spaces.** Let `X` be a poset such that every point has
only finitely many points below it. Then McCord's map `|K(X)| → X` is a weak homotopy equivalence.
-/
theorem isWeakHomotopyEquivalence_mccordMap_of_finite_Iic (hX : ∀ x : X, (Iic x).Finite) :
    (mccordMap X).IsWeakHomotopyEquivalence := by
  classical
  refine isWeakHomotopyEquivalence_of_isCompact _ fun s t hs ht => ?_
  -- a finite lower set that contains the supports of the points of `s` and the points of `t`
  obtain ⟨v, hv⟩ := exists_finset_support_subset_of_isCompact hs
  obtain ⟨w, hw⟩ := ht.elim_finite_subcover (fun x : X => Iic x) isOpen_lowerSet_Iic
    fun x _ => mem_iUnion.2 ⟨x, le_rfl⟩
  let L : Set X := ⋃ x ∈ v ∪ w, Iic x
  have hL : L.Finite := (v ∪ w).finite_toSet.biUnion fun x _ => hX x
  have : Finite L := hL
  let j : C(L, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let i := (orderComplexMap (OrderHom.Subtype.val (· ∈ L))).realizationMap
  have hinj : Function.Injective i :=
    (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_injective_iff _).2
      (by rw [coe_orderComplexMap]; exact Subtype.val_injective)
  refine ⟨_, _, L, _, i, j, mccordMap L, ((i.continuous).isClosedEmbedding hinj).isEmbedding,
    .subtypeVal, mccordMap_comp_orderComplexMap (OrderHom.Subtype.val (· ∈ L)), fun α hα => ?_,
    fun x hx => ?_, isWeakHomotopyEquivalence_mccordMap⟩
  · have hs' : ∀ y ∈ α.1.support, y ∈ L := fun y hy =>
      mem_iUnion₂.2 ⟨y, Finset.mem_union_left _ (hv α hα hy), le_rfl⟩
    exact mem_range_realizationMap_subtype hs'
  · obtain ⟨y, hy, h⟩ := mem_iUnion₂.1 (hw hx)
    exact ⟨⟨x, mem_iUnion₂.2 ⟨y, Finset.mem_union_right _ hy, h⟩⟩, rfl⟩

end LocallyFinite

end TopComb.FiniteSpaces
