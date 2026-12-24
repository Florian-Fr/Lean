module

public import TopComb.Hocolim.NerveDiagram
public import TopComb.Homotopy.CofibrationGluing
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.NDRPair

/-!
# The projection lemma for finite closed coverings by cofibrations

Let `U` be a finite closed covering of a space `X` such that the inclusions of all intersections
`⋂ i ∈ J, U i`, `J ≠ ∅`, are cofibrations. Then the projection of the homotopy colimit of the nerve
diagram of `U` to `X` is a homotopy equivalence
(`TopComb.exists_homotopyEquiv_nerveProj_of_cofibration`).

For a finite closed covering the homotopy colimit is homeomorphic to the closed subspace of
`|K| × X` that consists of the pairs `(b, x)` such that `x` lies in `U i` for all vertices `i` of
the carrier of `b` (`TopComb.nerveHocolimHomeomorph`). It is covered by the closed subspaces of the
pairs with `x ∈ U i`. Their intersections are cofibrations, since they are finite unions of products
of cofibrations, and the projections of the intersections to `⋂ i ∈ J, U i` are homotopy
equivalences, by straight lines to a vertex in `J`. The gluing lemma for closed
cofibrations gives the result.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Remark 15.20.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Convexity Topology Filter TauCeti TauCeti.SetLike Set unitInterval
open TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex TopComb.Simplicial TopComb.Nerve

open scoped ContinuousMap

namespace TopComb

open GluingData ArrowPicture TrispDiagram

variable {ι X : Type u} [TopologicalSpace X] (K : AbstractSimplicialComplex ι) (U : ι → Set X)

/-- The pairs `(b, x)` of a point of `|K|` and a point of `X` such that `x` lies in `U i` for all
vertices `i` of the carrier of `b` and for all `i ∈ J`. -/
def coverPairs (J : Finset ι) : Set (K.Realization × X) :=
  {p | (∀ i ∈ p.1.1.support, p.2 ∈ U i) ∧ ∀ i ∈ J, p.2 ∈ U i}

variable {K U}

omit [TopologicalSpace X] in
theorem coverPairs_eq_iUnion (J : Finset ι) : coverPairs K U J =
    ⋃ S : Face K, {b : K.Realization | (b.1.support : Set ι) ⊆ S.1} ×ˢ
      {x | (∀ i ∈ S.1, x ∈ U i) ∧ ∀ i ∈ J, x ∈ U i} := by
  ext p
  simp only [coverPairs, mem_iUnion, mem_prod, mem_ofPred_eq]
  constructor
  · exact fun h => ⟨⟨_, K.support_mem p.1⟩, subset_rfl, h⟩
  · rintro ⟨S, hS, h⟩
    exact ⟨fun i hi => h.1 i (hS hi), h.2⟩

theorem isClosed_setOf_support_subset (s : Set ι) :
    IsClosed {b : K.Realization | (b.1.support : Set ι) ⊆ s} := by
  have : {b : K.Realization | (b.1.support : Set ι) ⊆ s} = ⋂ i ∈ sᶜ, {b | b.1 i = 0} := by
    ext b
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
    exact ⟨fun h i hi => by_contra fun h0 => hi (h (Finsupp.mem_support_iff.mpr h0)),
      fun h i hi => by_contra fun h0 => Finsupp.mem_support_iff.mp hi (h i h0)⟩
  rw [this]
  exact isClosed_biInter fun i _ => isClosed_eq
    ((continuous_apply i).comp (continuous_realization_coe K)) continuous_const

theorem isClosed_setOf_forall_mem (hU : ∀ i, IsClosed (U i)) (S J : Finset ι) :
    IsClosed {x | (∀ i ∈ S, x ∈ U i) ∧ ∀ i ∈ J, x ∈ U i} := by
  simp only [ofPred_and, ofPred_forall]
  exact (isClosed_biInter fun i _ => hU i).inter (isClosed_biInter fun i _ => hU i)

/-- The product of two closed cofibrations is a cofibration. -/
theorem hasHomotopyExtensionProperty_prod {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set Y} {B : Set Z} (hA : HasHomotopyExtensionProperty A) (hAc : IsClosed A)
    (hB : HasHomotopyExtensionProperty B) (hBc : IsClosed B) :
    HasHomotopyExtensionProperty (A ×ˢ B) := by
  let j : A × Z → Y × Z := Prod.map Subtype.val id
  have hr : range j = A ×ˢ (univ : Set Z) := by
    rw [range_prodMap, Subtype.range_coe, range_id]
  have h₁ : HasHomotopyExtensionProperty (range j) := by
    rw [hr]
    simpa using hA.prod_univ_union_univ_prod hAc (hasHomotopyExtensionProperty_empty (X := Z))
      isClosed_empty
  have h₂ := (hB.univ_prod (Y := A) hBc).image_of_isEmbedding
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.id) h₁
  convert h₂ using 1
  ext ⟨y, z⟩
  simp [and_comm]

omit [TopologicalSpace X] in
theorem coverPairs_inter (J J' : Finset ι) [DecidableEq ι] :
    coverPairs K U J ∩ coverPairs K U J' = coverPairs K U (J ∪ J') := by
  ext p
  simp only [coverPairs, mem_inter_iff, mem_ofPred_eq, Finset.mem_union]
  exact ⟨fun h => ⟨h.1.1, fun i hi => hi.elim (h.1.2 i) (h.2.2 i)⟩,
    fun h => ⟨⟨h.1, fun i hi => h.2 i (.inl hi)⟩, h.1, fun i hi => h.2 i (.inr hi)⟩⟩

/-- The projections of the homotopy colimit of the nerve diagram to `|K|` and to `X`, as a map to
the subspace of the pairs `(b, x)` such that `x` lies in `U i` for all vertices `i` of the carrier
of `b`. -/
def toCoverPairs : C(hocolim (nerveDiagram K U), coverPairs K U ∅) where
  toFun z := ⟨(nerveBase K U z, nerveProj K U z), fun _ hi => nerveProj_mem z hi, by simp⟩
  continuous_toFun :=
    ((nerveBase K U).continuous.prodMk (nerveProj K U).continuous).subtype_mk _

variable [Finite ι]

theorem isClosed_coverPairs (hU : ∀ i, IsClosed (U i)) (J : Finset ι) :
    IsClosed (coverPairs K U J) := by
  rw [coverPairs_eq_iUnion]
  exact isClosed_iUnion_of_finite fun S =>
    (isClosed_setOf_support_subset _).prod (isClosed_setOf_forall_mem hU _ _)

theorem hasHomotopyExtensionProperty_coverPairs (hU : ∀ i, IsClosed (U i))
    (hcof : ∀ J : Finset ι, J.Nonempty → HasHomotopyExtensionProperty (⋂ i ∈ J, U i))
    (J : Finset ι) : HasHomotopyExtensionProperty (coverPairs K U J) := by
  classical
  have := Fintype.ofFinite (Face K)
  have h := hasHomotopyExtensionProperty_biUnion (Finset.univ : Finset (Face K))
    (fun S => {b : K.Realization | (b.1.support : Set ι) ⊆ S.1} ×ˢ
      {x | (∀ i ∈ S.1, x ∈ U i) ∧ ∀ i ∈ J, x ∈ U i})
    (fun S _ => (isClosed_setOf_support_subset _).prod (isClosed_setOf_forall_mem hU _ _))
    fun T _ hT => ?_
  · rw [coverPairs_eq_iUnion]
    simpa using h
  · -- an intersection of the products is a product
    let R : Finset ι := T.biUnion fun S => S.1
    have hR : (R ∪ J).Nonempty := by
      obtain ⟨S, hS⟩ := hT
      obtain ⟨i, hi⟩ := (K.isRelLowerSet_faces S.2).1
      exact ⟨i, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨S, hS, hi⟩)⟩
    have heq : ⋂ S ∈ T, {b : K.Realization | (b.1.support : Set ι) ⊆ S.1} ×ˢ
        {x | (∀ i ∈ S.1, x ∈ U i) ∧ ∀ i ∈ J, x ∈ U i} =
      {b : K.Realization | (b.1.support : Set ι) ⊆ ⋂ S ∈ T, (S.1 : Set ι)} ×ˢ
        (⋂ i ∈ R ∪ J, U i) := by
      ext p
      simp only [mem_iInter, mem_prod, mem_ofPred_eq, subset_iInter_iff, Finset.mem_union, R,
        Finset.mem_biUnion]
      constructor
      · refine fun h => ⟨fun S hS => (h S hS).1, fun i hi => ?_⟩
        rcases hi with ⟨S, hS, hi⟩ | hi
        · exact (h S hS).2.1 i hi
        · obtain ⟨S, hS⟩ := hT
          exact (h S hS).2.2 i hi
      · exact fun h S hS => ⟨h.1 S hS, fun i hi => h.2 i (.inl ⟨S, hS, hi⟩),
          fun i hi => h.2 i (.inr hi)⟩
    rw [heq]
    exact hasHomotopyExtensionProperty_prod
      (K.hasHomotopyExtensionProperty_setOf_support_subset _) (isClosed_setOf_support_subset _)
      (hcof _ hR) (isClosed_biInter fun i _ => hU i)

variable (K) in
/-- **The homotopy colimit of the nerve diagram of a finite closed covering** is homeomorphic to the
subspace of `|K| × X` of the pairs `(b, x)` such that `x` lies in `U i` for all vertices `i` of the
carrier of `b`. -/
def nerveHocolimHomeomorph (hU : ∀ i, IsClosed (U i)) :
    hocolim (nerveDiagram K U) ≃ₜ coverPairs K U ∅ where
  toFun := toCoverPairs
  invFun p := nerveMk p.1.1 p.1.2 p.2.1
  left_inv z := nerveHocolim_ext (nerveBase_nerveMk _ _ _) (nerveProj_nerveMk _ _ _)
  right_inv p := Subtype.ext (Prod.ext (nerveBase_nerveMk _ _ _) (nerveProj_nerveMk _ _ _))
  continuous_toFun := toCoverPairs.continuous
  continuous_invFun := by
    -- the map is continuous on the finitely many closed sets given by the faces
    let C : Face K → Set (coverPairs K U ∅) := fun S =>
      Subtype.val ⁻¹' ({b : K.Realization | (b.1.support : Set ι) ⊆ S.1} ×ˢ
        {x | (∀ i ∈ S.1, x ∈ U i) ∧ ∀ i ∈ (∅ : Finset ι), x ∈ U i})
    refine (locallyFinite_of_finite C).continuous ?_ (fun S => ?_) fun S => ?_
    · refine eq_univ_of_forall fun p => ?_
      obtain ⟨S, hS⟩ := mem_iUnion.mp ((coverPairs_eq_iUnion (K := K) (U := U) ∅).subset p.2)
      exact mem_iUnion.mpr ⟨S, hS⟩
    · exact ((isClosed_setOf_support_subset _).prod
        (isClosed_setOf_forall_mem hU _ _)).preimage continuous_subtype_val
    · rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_nerveHocolim ?_ (fun i => ?_) fun p => ⟨S.1, .of_forall fun q => ?_⟩
      · simp only [domRestrict_apply, nerveProj_nerveMk]
        exact continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
      · simp only [domRestrict_apply, nerveBase_nerveMk]
        exact (continuous_apply i).comp ((continuous_realization_coe K).comp
          (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)))
      · simp only [domRestrict_apply, nerveProj_nerveMk, nerveBase_nerveMk]
        exact ⟨Finset.coe_subset.mp q.2.1, q.2.2.1⟩

theorem nerveHocolimHomeomorph_apply (hU : ∀ i, IsClosed (U i)) (z : hocolim (nerveDiagram K U)) :
    (nerveHocolimHomeomorph K hU z).1 = (nerveBase K U z, nerveProj K U z) := rfl

/-- The projection of the pairs with `x ∈ U i` for all `i ∈ J` to the intersection of these sets is
a homotopy equivalence, if `K` contains the nerve of `U`. -/
theorem isHomotopyEquivOn_coverPairs
    (hK : ∀ S : Finset ι, S.Nonempty → (⋂ i ∈ S, U i).Nonempty → S ∈ K) {J : Finset ι}
    (hJ : J.Nonempty) :
    IsHomotopyEquivOn (fun p : coverPairs K U ∅ => p.1.2) (Subtype.val ⁻¹' coverPairs K U J)
      (⋂ i ∈ J, U i) := by
  classical
  obtain ⟨j, hj⟩ := hJ
  let E : Set (coverPairs K U ∅) := Subtype.val ⁻¹' coverPairs K U J
  let v : K.Realization := vertex K j
  have hv : v.1.support ⊆ {j} := by
    rw [vertex_val]
    exact Finsupp.support_single_subset
  have hvU : ∀ x ∈ ⋂ i ∈ J, U i, ∀ i ∈ v.1.support, x ∈ U i := fun x hx i hi => by
    rw [Finset.mem_singleton.mp (hv hi)]
    exact mem_iInter₂.mp hx j hj
  have hx : Continuous fun e : E => e.1.1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hb : Continuous fun e : E => e.1.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  let p : C(E, ↥(⋂ i ∈ J, U i)) := ⟨fun e => ⟨e.1.1.2, mem_iInter₂.mpr e.2.2⟩, hx.subtype_mk _⟩
  let s : C(↥(⋂ i ∈ J, U i), E) :=
    ⟨fun x => ⟨⟨(v, x.1), hvU x.1 x.2, by simp⟩, hvU x.1 x.2, mem_iInter₂.mp x.2⟩,
      ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _⟩
  have hseg : ∀ e : E, ∃ S ∈ K, e.1.1.1.1.support ⊆ S ∧ v.1.support ⊆ S := fun e => by
    refine ⟨e.1.1.1.1.support ∪ {j}, hK _ ⟨j, by simp⟩ ⟨e.1.1.2, mem_iInter₂.mpr fun i hi => ?_⟩,
      Finset.subset_union_left, hv.trans Finset.subset_union_right⟩
    exact (Finset.mem_union.mp hi).elim (e.2.1 i) fun hi =>
      Finset.mem_singleton.mp hi ▸ e.2.2 j hj
  have hmem : ∀ (t : I) (e : E), ∀ i ∈ (realizationSegment t e.1.1.1 v (hseg e)).1.support,
      e.1.1.2 ∈ U i := fun t e i hi => by
    have := support_realizationSegment_subset t _ _ (hseg e) Finset.subset_union_left
      Finset.subset_union_right hi
    exact (Finset.mem_union.mp this).elim (e.2.1 i) (hvU _ (mem_iInter₂.mpr e.2.2) i)
  have hc : Continuous fun q : I × E => realizationSegment q.1 q.2.1.1.1 v (hseg q.2) := by
    refine continuous_realization_of_finite_faces (Set.toFinite _) fun i => ?_
    simp only [realizationSegment_apply]
    have h1 : Continuous fun q : I × E => (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h1).mul ((continuous_apply i).comp
      ((continuous_realization_coe K).comp (hb.comp continuous_snd)))).add (h1.mul continuous_const)
  have hh : (ContinuousMap.id E).Homotopic (s.comp p) := ⟨{
    toFun := fun q => ⟨⟨(realizationSegment q.1 q.2.1.1.1 v (hseg q.2), q.2.1.1.2),
      hmem q.1 q.2, by simp⟩, hmem q.1 q.2, q.2.2.2⟩
    continuous_toFun := ((hc.prodMk (hx.comp continuous_snd)).subtype_mk _).subtype_mk _
    map_zero_left := fun e => Subtype.ext (Subtype.ext (Prod.ext
      (realizationSegment_zero _ _ (hseg e)) rfl))
    map_one_left := fun e => Subtype.ext (Subtype.ext (Prod.ext
      (realizationSegment_one _ _ (hseg e)) rfl)) }⟩
  exact ⟨⟨p, s, hh.symm, .refl _⟩, fun _ => rfl⟩

/-- **The projection lemma for finite closed coverings by cofibrations.** Let `U` be a finite closed
covering of `X` such that the inclusions of all intersections `⋂ i ∈ J, U i` with `J` nonempty are
cofibrations, and let `K` be the nerve of `U` or a larger complex. Then the projection of the
homotopy colimit of the nerve diagram to `X` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_nerveProj_of_cofibration (hU : ∀ i, IsClosed (U i))
    (hcof : ∀ J : Finset ι, J.Nonempty → HasHomotopyExtensionProperty (⋂ i ∈ J, U i))
    (hc : ⋃ i, U i = univ)
    (hK : ∀ S : Finset ι, S.Nonempty → (⋂ i ∈ S, U i).Nonempty → S ∈ K) :
    ∃ e : hocolim (nerveDiagram K U) ≃ₕ X, e.toFun = nerveProj K U := by
  classical
  let A : ι → Set (coverPairs K U ∅) := fun i => Subtype.val ⁻¹' coverPairs K U {i}
  have hA : ∀ J : Finset ι, J.Nonempty → ⋂ i ∈ J, A i = Subtype.val ⁻¹' coverPairs K U J := by
    rintro J ⟨j, hj⟩
    ext p
    refine mem_iInter₂.trans ⟨fun h => ⟨p.2.1, fun i hi => ?_⟩, fun h i hi => ⟨p.2.1, ?_⟩⟩
    · exact (h i hi).2 i (Finset.mem_singleton_self i)
    · exact fun k hk => Finset.mem_singleton.mp hk ▸ h.2 i hi
  have hpr : Continuous fun p : coverPairs K U ∅ => p.1.2 :=
    continuous_snd.comp continuous_subtype_val
  obtain ⟨e, he⟩ := exists_homotopyEquiv_of_iUnion_eq_univ
    (f := (⟨fun p => p.1.2, hpr⟩ : C(coverPairs K U ∅, X))) (A := A) (C := U)
    (eq_univ_of_forall fun p => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hc.symm ▸ mem_univ p.1.2)
      exact mem_iUnion.mpr ⟨i, p.2.1, fun k hk => Finset.mem_singleton.mp hk ▸ hi⟩) hc
    (fun i => (isClosed_coverPairs hU _).preimage continuous_subtype_val) hU
    (fun J hJ => by
      rw [hA J hJ]
      exact hasHomotopyExtensionProperty_preimage_val (fun p hp => ⟨hp.1, by simp⟩)
        (isClosed_coverPairs hU _) (hasHomotopyExtensionProperty_coverPairs hU hcof _)
        (isClosed_coverPairs hU _) (hasHomotopyExtensionProperty_coverPairs hU hcof _))
    hcof fun J hJ => by
      rw [hA J hJ]
      exact isHomotopyEquivOn_coverPairs hK hJ
  exact ⟨(nerveHocolimHomeomorph K hU).toHomotopyEquiv.trans e,
    ContinuousMap.ext fun z => ContinuousMap.congr_fun he _⟩

end TopComb
