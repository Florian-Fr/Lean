module

public import TopComb.Cech.SingularComparisonColimit
public import TopComb.Cech.SingularComparisonLeray
public import TopComb.Cech.CupProduct
public import TopComb.Smith.FixedQuotient
public import TopComb.Cech.ClosedSubspace

@[expose] public section

/-!
# Čech and singular cohomology agree for spaces with good coverings

If every open covering of `X` has a refinement whose nonempty finite intersections are acyclic
(for instance contractible), the comparison map `Ȟⁿ(X; M) → Hⁿ(X; M)` is an isomorphism
(`Cech.isIso_cechToSingular_of_cofinal`). This holds when `X` has a basis of open sets whose
nonempty finite intersections are contractible (`Cech.isIso_cechToSingular_of_isTopologicalBasis`),
for example for the open subsets of a real normed space
(`Cech.isIso_cechToSingular_of_isOpen`).
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

namespace TopComb.Cech

section Nerve

variable {X : TopCat.{0}} (𝒱 : Covering X)

/-- The index of a vertex of the nerve of a covering in the family of the covering. -/
def vertexIndex (V : 𝒱.Vertex) : FamilyVertex (coveringFamily 𝒱) :=
  ⟨⟨V.val⟩, by
    rw [coe_coveringFamily_of_mem V.mem]
    exact V.nonempty⟩

/-- **The nerve of a covering maps to the nerve of its family**, by `Cech.vertexIndex`. -/
def fromNerveMap : PreAbstractSimplicialComplex.SimplicialMap
    𝒱.nerve.toPreAbstractSimplicialComplex
    (familyNerve (coveringFamily 𝒱)).toPreAbstractSimplicialComplex where
  toFun := vertexIndex 𝒱
  map_face' := by
    intro t ⟨hne, x, hx⟩
    refine ⟨hne.image _, x, ?_⟩
    simp only [Set.mem_iInter, Finset.mem_image] at hx ⊢
    rintro _ ⟨V, hV, rfl⟩
    change x ∈ ((coveringFamily 𝒱 ⟨V.val⟩ : Opens X) : Set X)
    rw [coe_coveringFamily_of_mem V.mem]
    exact hx V hV

variable (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)

/-- **The cohomology of the nerve of a covering is the cohomology of the nerve of its family.** -/
theorem isIso_cohomologyMap_toNerveMap_coveringVertex :
    IsIso (Smith.cohomologyMap (Smith.relChainComplexMap R (L := ⊥) (L' := 𝒱.subnerve .rel ∅)
      (toNerveMap (coveringVertex 𝒱) (coe_coveringFamily_subset_coveringVertex 𝒱))
      (fun _ h => (h : False).elim)) M n) := by
  refine ⟨Smith.cohomologyMap (Smith.relChainComplexMap R (L := 𝒱.subnerve .rel ∅) (L' := ⊥)
    (fromNerveMap 𝒱) (fun _ h => (GCovering.notMem_subnerve_empty h).elim)) M n, ?_, ?_⟩
  · rw [cohomologyMap_relChainComplexMap_comp _ _ _ _
      (PreAbstractSimplicialComplex.SimplicialMap.id _)
      (fun s h => (GCovering.notMem_subnerve_empty h).elim)
      (fun V => (PreAbstractSimplicialComplex.SimplicialMap.id_apply V).trans rfl),
      Smith.relChainComplexMap_id R _ PreAbstractSimplicialComplex.SimplicialMap.id_apply,
      Smith.cohomologyMap_id]
  · rw [cohomologyMap_relChainComplexMap_comp _ _ _ _
      (PreAbstractSimplicialComplex.SimplicialMap.id _) (fun _ h => (h : False).elim)
      (fun i => (PreAbstractSimplicialComplex.SimplicialMap.id_apply i).trans rfl),
      Smith.relChainComplexMap_id R _ PreAbstractSimplicialComplex.SimplicialMap.id_apply,
      Smith.cohomologyMap_id]

/-- **The comparison map of a covering with acyclic intersections is an isomorphism.** -/
theorem isIso_coveringLeg (h𝒱 : HasAcyclicIntersections (coveringFamily 𝒱) R) :
    IsIso (coveringLeg R M n 𝒱) := by
  have := isIso_cohomologyMap_toNerveMap_coveringVertex 𝒱 R M n
  have := isIso_familyComparison h𝒱 M n (iUnion_coveringFamily 𝒱)
  rw [coveringLeg]
  infer_instance

end Nerve

section Cofinal

variable (X : TopCat.{0}) (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)

/-- **Čech and singular cohomology agree for spaces with cofinal good coverings**: if every open
covering of `X` has a refinement whose family has acyclic intersections, the comparison map
`Ȟⁿ(X; M) → Hⁿ(X; M)` is an isomorphism. -/
theorem isIso_cechToSingular_of_cofinal
    (hX : ∀ 𝒰 : Covering X, ∃ 𝒱 : Covering X,
      𝒱.Refines 𝒰 ∧ HasAcyclicIntersections (coveringFamily 𝒱) R) :
    IsIso (cechToSingular X R M n) := by
  have e₂ (𝒱 : Covering X) (z) : (cechToSingular X R M n).hom
      ((toCohomology .rel ∅ M n 𝒱).hom z) = (coveringLeg R M n 𝒱).hom z :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (toCohomology_cechToSingular R M n 𝒱)) z
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero (cechToSingular X R M n).hom).2 fun x hx => ?_, fun z => ?_⟩
  · obtain ⟨𝒰, y, rfl⟩ := exists_rep_toCohomology x
    obtain ⟨𝒱, h, h𝒱⟩ := hX 𝒰
    have hp := h.isProjection_projection
    have e₁ : (toCohomology .rel ∅ M n 𝒰).hom y = (toCohomology .rel ∅ M n 𝒱).hom
        ((hp.cohomologyMap .rel ∅ M n).hom y) :=
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (GCovering.IsProjection.cohomologyMap_comp_toCohomology h hp)) y).symm
    have := isIso_coveringLeg 𝒱 R M n h𝒱
    have hinj := ((ConcreteCategory.isIso_iff_bijective _).1 this).1
    rw [e₁, e₂] at hx
    rw [e₁, hinj (hx.trans (map_zero _).symm), map_zero]
  · obtain ⟨𝒱, -, h𝒱⟩ := hX (GCovering.ofSets {Set.univ} (by simp) (Set.sUnion_singleton _))
    have := isIso_coveringLeg 𝒱 R M n h𝒱
    obtain ⟨w, hw⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 this).2 z
    exact ⟨(toCohomology .rel ∅ M n 𝒱).hom w, (e₂ 𝒱 w).trans hw⟩

variable {X} in
theorem coe_finset_inf_coveringFamily {𝒱 : Covering X} {s : Finset (CoveringIndex X)}
    (h : (⋂ S ∈ s, (coveringFamily 𝒱 S : Set X)).Nonempty) :
    ((s.inf (coveringFamily 𝒱) : Opens X) : Set X) = ⋂ b ∈ s.image CoveringIndex.val, b := by
  rw [Opens.coe_finset_inf, Finset.inf_eq_iInf, Finset.set_biInter_finset_image]
  refine Set.iInter₂_congr fun S hS => ?_
  exact coe_coveringFamily_of_mem (mem_of_nonempty_coveringFamily (nonempty_of_mem h hS))

/-- **Čech and singular cohomology agree for spaces with a good basis**: if `X` has a basis of
open sets whose nonempty finite intersections are contractible, the comparison map
`Ȟⁿ(X; M) → Hⁿ(X; M)` is an isomorphism. -/
theorem isIso_cechToSingular_of_isTopologicalBasis {B : Set (Set X)} (hB : IsTopologicalBasis B)
    (hc : ∀ t : Finset (Set X), t.Nonempty → (t : Set (Set X)) ⊆ B →
      (⋂ b ∈ t, b).Nonempty → ContractibleSpace (⋂ b ∈ t, b)) :
    IsIso (cechToSingular X R M n) := by
  refine isIso_cechToSingular_of_cofinal X R M n fun 𝒰 => ?_
  refine ⟨GCovering.ofSets {b | b ∈ B ∧ ∃ U ∈ 𝒰.sets, b ⊆ U} (fun b hb => hB.isOpen hb.1)
    (Set.eq_univ_of_forall fun x => ?_), fun b hb => hb.2, ?_⟩
  · obtain ⟨U, hU, hxU⟩ := 𝒰.exists_mem x
    obtain ⟨b, hb, hxb, hbU⟩ := hB.exists_subset_of_mem_open hxU (𝒰.isOpen U hU)
    exact ⟨b, ⟨hb, U, hU, hbU⟩, hxb⟩
  refine hasAcyclicIntersections_of_contractible _ R fun s hs h => ?_
  have hsub : ((s.image CoveringIndex.val : Finset (Set X)) : Set (Set X)) ⊆ B := by
    intro b hb
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hb
    exact (mem_of_nonempty_coveringFamily (nonempty_of_mem h hS)).1
  have e := coe_finset_inf_coveringFamily h
  have hne : (⋂ b ∈ s.image CoveringIndex.val, b).Nonempty := by
    rw [← e, Opens.coe_finset_inf, Finset.inf_eq_iInf]
    simpa using h
  have := hc _ (hs.image _) hsub hne
  exact (Homeomorph.setCongr e).contractibleSpace

end Cofinal

section Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : Type) [CommRing R]
  (M : ModuleCat.{0} R) (n : ℕ)

/-- The open subsets of `W` that are preimages of convex open sets of `E` contained in `W`. -/
def convexBasis (W : Set E) : Set (Set W) :=
  {b | ∃ C : Set E, IsOpen C ∧ Convex ℝ C ∧ C ⊆ W ∧ b = Subtype.val ⁻¹' C}

theorem isTopologicalBasis_convexBasis {W : Set E} (hW : IsOpen W) :
    IsTopologicalBasis (convexBasis W) := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun a u hau hu => ?_
  · rintro _ ⟨C, hC, -, -, rfl⟩
    exact hC.preimage continuous_subtype_val
  · obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hu
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hO.inter hW) a.1 ⟨hau, a.2⟩
    exact ⟨_, ⟨Metric.ball a.1 r, Metric.isOpen_ball, convex_ball _ _,
      fun x hx => (hball hx).2, rfl⟩, Metric.mem_ball_self hr,
      fun x hx => (hball hx).1⟩

theorem convex_image_iInter_convexBasis {W : Set E} (t : Finset (Set W)) (htne : t.Nonempty)
    (ht : (t : Set (Set W)) ⊆ convexBasis W) :
    Convex ℝ (Subtype.val '' ⋂ b ∈ t, b) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a c ha hc hac
  obtain ⟨b₀, hb₀⟩ := htne
  obtain ⟨C₀, -, hC₀, hC₀W, rfl⟩ := ht hb₀
  have hW : a • x.1 + c • y.1 ∈ W :=
    hC₀W (hC₀ (Set.mem_iInter₂.1 hx _ hb₀) (Set.mem_iInter₂.1 hy _ hb₀) ha hc hac)
  refine ⟨⟨_, hW⟩, Set.mem_iInter₂.2 fun b hb => ?_, rfl⟩
  obtain ⟨C, -, hC, -, rfl⟩ := ht hb
  exact hC (Set.mem_iInter₂.1 hx _ hb) (Set.mem_iInter₂.1 hy _ hb) ha hc hac

/-- **Čech and singular cohomology agree for open subsets of real normed spaces**: for an open
set `W` of a real normed space, the comparison map `Ȟⁿ(W; M) → Hⁿ(W; M)` is an isomorphism. -/
theorem isIso_cechToSingular_of_isOpen {W : Set E} (hW : IsOpen W) :
    IsIso (cechToSingular (TopCat.of W) R M n) :=
  isIso_cechToSingular_of_isTopologicalBasis (TopCat.of W) R M n
    (isTopologicalBasis_convexBasis hW) fun t htne ht hne =>
      have := (convex_image_iInter_convexBasis t htne ht).contractibleSpace (hne.image _)
      (Topology.IsEmbedding.subtypeVal.homeomorphImage _).contractibleSpace

end Normed

end TopComb.Cech
