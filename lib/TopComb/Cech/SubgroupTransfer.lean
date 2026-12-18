module

public import TopComb.Cech.Transfer

@[expose] public section

/-!
# The transfer of a subgroup in Čech cohomology

Bredon, *Introduction to Compact Transformation Groups*, Section III.7, p. 142 ("the analog of
the generalized transfer (2.5) and also the duals in cohomology"), used in the proof of Theorem
III.7.12. Let `G` be a finite group acting on a paracompact Hausdorff space `X`, `H ≤ G` a
subgroup, `A ⊆ X` invariant, and `q : X/H → X/G` the map of orbit spaces.

* `Cech.GCovering.restrict`: a `G`-covering is an `H`-covering; the `H`-coverings obtained from
  the regular `G`-coverings are cofinal (`Cech.final_regularRestrict`, by Theorem III.6.1), so
  `Ȟⁿ(X/H, A/H; M)` is the colimit of `Hⁿ(K(𝒰)/H, K(𝒰|A)/H; M)` over the regular `G`-coverings
  `𝒰` (`Cech.regularSubgroupOrbitCohomologyIso`).
* `Cech.subgroupQuotientNatTrans`, `Cech.subgroupTransferNatTrans`: the maps `(π_{G/H})^*` and
  `(μ_{G/H})^*` of (2.5) on the orbit complexes of the regular `G`-coverings, as natural
  transformations; on each nerve `(μ_{G/H})^* (π_{G/H})^* = [G : H]`
  (`Cech.GCovering.nerveSubgroupQuotient_comp_nerveSubgroupTransfer`, the dual of (2.6)).
* `Cech.subgroupQuotientCohomologyMap`: `q^* : Ȟⁿ(X/G, A/G; M) → Ȟⁿ(X/H, A/H; M)`;
  `Cech.subgroupTransferCohomology`: the transfer `(μ_{G/H})^* : Ȟⁿ(X/H, A/H; M) →
  Ȟⁿ(X/G, A/G; M)`; `(μ_{G/H})^* q^* = [G : H]`
  (`Cech.subgroupQuotientCohomologyMap_comp_subgroupTransferCohomology`), so `q^*` is injective
  when the index `[G : H]` is a unit of the coefficients
  (`Cech.injective_subgroupQuotientCohomologyMap`, and
  `Cech.injective_subgroupQuotientCohomologyMap_empty` for `A = ∅`), for instance for
  `R = ZMod p` and `p ∤ [G : H]`.
-/

noncomputable section

open Set Finset CategoryTheory Limits AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped Pointwise

namespace TopComb.Cech

universe u v

open GCovering

section Restrict

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- A subgroup of a group acting by homeomorphisms acts by homeomorphisms. -/
instance continuousConstSMul_subgroup [ContinuousConstSMul G X] (H : Subgroup G) :
    ContinuousConstSMul H X :=
  ⟨fun h => continuous_const_smul (h : G)⟩

namespace GCovering

/-- **A `G`-covering as an `H`-covering** for a subgroup `H ≤ G`: the same members. -/
def restrict (𝒰 : GCovering G X) (H : Subgroup G) : GCovering H X where
  sets := 𝒰.sets
  isOpen := 𝒰.isOpen
  sUnion_eq := 𝒰.sUnion_eq
  smul_mem h U hU := 𝒰.smul_mem (h : G) U hU
  eq_of_inter h U hU hne := 𝒰.eq_of_inter (h : G) U hU hne

/-- The members of `𝒰` as an `H`-covering are the members of `𝒰`. -/
theorem restrict_sets (𝒰 : GCovering G X) (H : Subgroup G) : (𝒰.restrict H).sets = 𝒰.sets :=
  rfl

variable {H : Subgroup G} {𝒰 : GCovering G X}

/-- The vertex of the nerve of `𝒰` as an `H`-covering. -/
def restrictVertex (V : 𝒰.Vertex) : (𝒰.restrict H).Vertex :=
  ⟨V.val, V.mem, V.nonempty⟩

/-- The vertex of `K(𝒰)` of a vertex of the nerve of `𝒰` as an `H`-covering. -/
def unrestrictVertex (W : (𝒰.restrict H).Vertex) : 𝒰.Vertex :=
  ⟨W.val, W.mem, W.nonempty⟩

variable (𝒰 H) in
/-- The identity of members is a refinement projection from `𝒰` to `𝒰` as an `H`-covering. -/
theorem isProjection_restrictVertex : IsProjection 𝒰 (𝒰.restrict H) restrictVertex :=
  fun _ => subset_rfl

variable (𝒰 H) in
/-- The identity of members is a refinement projection from `𝒰` as an `H`-covering to `𝒰`. -/
theorem isProjection_unrestrictVertex : IsProjection (𝒰.restrict H) 𝒰 unrestrictVertex :=
  fun _ => subset_rfl

/-- `restrictVertex` is `H`-equivariant. -/
theorem restrictVertex_smul (h : H) (V : 𝒰.Vertex) :
    restrictVertex (h • V) = h • (restrictVertex V : (𝒰.restrict H).Vertex) :=
  rfl

/-- `unrestrictVertex` is `H`-equivariant. -/
theorem unrestrictVertex_smul (h : H) (W : (𝒰.restrict H).Vertex) :
    unrestrictVertex (h • W) = h • unrestrictVertex W :=
  rfl

/-- The linear order on the orbits of the vertices of `K(𝒰)` under a subgroup,
`Smith.orbitQuotientLinearOrder`. -/
instance orbitQuotientSubgroupLinearOrder (𝒰 : GCovering G X) (H : Subgroup G) :
    LinearOrder (MulAction.orbitRel.Quotient H 𝒰.Vertex) :=
  Smith.orbitQuotientLinearOrder H 𝒰.Vertex

end GCovering

variable (H : Subgroup G)

variable (G X) in
/-- **`G`-coverings as `H`-coverings**, a functor. -/
def restrictFunctor : GCovering G X ⥤ GCovering H X :=
  (show Monotone fun 𝒰 : GCovering G X => 𝒰.restrict H from fun _ _ h => h).functor

variable (G X) in
/-- **The regular `G`-coverings as `H`-coverings**, a functor. -/
abbrev regularRestrict : ↥{𝒰 : GCovering G X | 𝒰.IsRegular} ⥤ GCovering H X :=
  regularFunctor G X ⋙ restrictFunctor G X H

/-- **The `H`-coverings obtained from regular `G`-coverings are cofinal** (Theorem III.6.1,
Bredon, p. 135, for a paracompact Hausdorff `G`-space and `G` finite). -/
theorem final_regularRestrict [Finite G] [ContinuousConstSMul G X] [ParacompactSpace X]
    [T2Space X] : (regularRestrict G X H).Final := by
  have := final_of_isCofinal (isCofinal_isRegular (G := G) (X := X))
  have : (restrictFunctor G X H).Final := by
    rw [restrictFunctor, Monotone.final_functor_iff]
    intro 𝒱
    obtain ⟨𝒰, -, -, href, -⟩ :=
      exists_regular_refinement (G := G) (ofSets 𝒱.sets 𝒱.isOpen 𝒱.sUnion_eq)
    exact ⟨𝒰, href⟩
  exact Functor.final_comp _ _

end Restrict

section Nerve

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  (H : Subgroup G) {A : Set X} {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

namespace GCovering

variable (𝒰 : GCovering G X)

/-- **The simplicial map `K(𝒰)/H → K(𝒰)/G`**, read on the nerve of `𝒰` as an `H`-covering:
`{hU} ↦ {gU}`. -/
def subgroupOrbitSimplicialMap :
    SimplicialMap ((𝒰.restrict H).nerve.quotient H).toPreAbstractSimplicialComplex
      (𝒰.nerve.quotient G).toPreAbstractSimplicialComplex :=
  (Smith.subgroupQuotientSimplicialMap 𝒰.nerve H).comp
    (Smith.quotientSimplicialMap (G := H) (isProjection_unrestrictVertex H 𝒰).simplicialMap
      fun _ _ => rfl)

/-- `{hU} ↦ {gU}`. -/
theorem subgroupOrbitSimplicialMap_mk (W : (𝒰.restrict H).Vertex) :
    𝒰.subgroupOrbitSimplicialMap H (Quotient.mk _ W) = Quotient.mk _ (unrestrictVertex W) := by
  rw [subgroupOrbitSimplicialMap, SimplicialMap.comp_apply]
  rfl

/-- `K(𝒰|A)/H` goes into `K(𝒰|A)/G`. -/
theorem subgroupOrbitSimplicialMap_mapsTo :
    ∀ ⦃t⦄, t ∈ Smith.preQuotient H ((𝒰.restrict H).subnerve .rel A) →
      t.image (𝒰.subgroupOrbitSimplicialMap H) ∈ Smith.preQuotient G (𝒰.subnerve .rel A) :=
  fun t ht => by
    rw [subgroupOrbitSimplicialMap, SimplicialMap.coe_comp, ← Finset.image_image]
    exact Smith.subgroupQuotientSimplicialMap_mapsTo H
      (Smith.quotientSimplicialMap_mapsTo _ _
        (fun _ hs => (isProjection_unrestrictVertex H 𝒰).image_mem_nerveRel hs) ht)

/-- **The simplicial map `K(𝒰)/H → K(𝒰 as an H-covering)/H`** of the identity of vertices. -/
def restrictQuotientSimplicialMap :
    SimplicialMap (𝒰.nerve.quotient H).toPreAbstractSimplicialComplex
      ((𝒰.restrict H).nerve.quotient H).toPreAbstractSimplicialComplex :=
  Smith.quotientSimplicialMap (G := H) (isProjection_restrictVertex H 𝒰).simplicialMap
    fun _ _ => rfl

/-- `K(𝒰|A)/H` goes into the same subcomplex of the nerve of `𝒰` as an `H`-covering. -/
theorem restrictQuotientSimplicialMap_mapsTo :
    ∀ ⦃t⦄, t ∈ Smith.preQuotient H (𝒰.nerveRel A) →
      t.image (𝒰.restrictQuotientSimplicialMap H) ∈
        Smith.preQuotient H ((𝒰.restrict H).subnerve .rel A) :=
  Smith.quotientSimplicialMap_mapsTo _ _
    fun _ hs => (isProjection_restrictVertex H 𝒰).image_mem_nerveRel hs

/-- **`(π_{G/H})^*` on the nerve** (Bredon, (2.5), p. 120, dual form):
`Hⁿ(K(𝒰)/G, K(𝒰|A)/G; M) → Hⁿ(K(𝒰)/H, K(𝒰|A)/H; M)`, read on the nerve of `𝒰` as an
`H`-covering. -/
def nerveSubgroupQuotient :
    Smith.relCohomology (𝒰.nerve.quotient G) (Smith.preQuotient G (𝒰.subnerve .rel A)) R M n ⟶
      Smith.relCohomology ((𝒰.restrict H).nerve.quotient H)
        (Smith.preQuotient H ((𝒰.restrict H).subnerve .rel A)) R M n :=
  Smith.cohomologyMap (Smith.relChainComplexMap R (𝒰.subgroupOrbitSimplicialMap H)
    (𝒰.subgroupOrbitSimplicialMap_mapsTo H)) M n

variable [Fintype G]

/-- **The transfer `(μ_{G/H})^*` on the nerve of a regular `G`-covering** (Bredon, (2.5),
p. 120, dual form): `Hⁿ(K(𝒰)/H, K(𝒰|A)/H; M) → Hⁿ(K(𝒰)/G, K(𝒰|A)/G; M)`, read on the nerve of
`𝒰` as an `H`-covering. -/
def nerveSubgroupTransfer (h𝒰 : 𝒰.IsRegular) (hA : ∀ g : G, g • A ⊆ A) :
    Smith.relCohomology ((𝒰.restrict H).nerve.quotient H)
        (Smith.preQuotient H ((𝒰.restrict H).subnerve .rel A)) R M n ⟶
      Smith.relCohomology (𝒰.nerve.quotient G) (Smith.preQuotient G (𝒰.subnerve .rel A)) R M n :=
  haveI : Smith.IsRegularAction 𝒰.nerve G := h𝒰
  haveI := isInvariant_nerveRel (𝒰 := 𝒰) hA
  Smith.cohomologyMap (Smith.relChainComplexMap R (𝒰.restrictQuotientSimplicialMap H)
      (𝒰.restrictQuotientSimplicialMap_mapsTo H)) M n ≫
    Smith.cohomologyMap (Smith.subgroupTransferChainComplexMap (𝒰.nerveRel_le A) H R) M n

/-- **The dual of (2.6) on the nerve** (Bredon, p. 121): `(μ_{G/H})^* (π_{G/H})^* = [G : H]`. -/
theorem nerveSubgroupQuotient_comp_nerveSubgroupTransfer (h𝒰 : 𝒰.IsRegular)
    (hA : ∀ g : G, g • A ⊆ A) :
    𝒰.nerveSubgroupQuotient H M n ≫ 𝒰.nerveSubgroupTransfer H M n h𝒰 hA = H.index • 𝟙 _ := by
  have : Smith.IsRegularAction 𝒰.nerve G := h𝒰
  have := isInvariant_nerveRel (𝒰 := 𝒰) hA
  have e := cohomologyMap_relChainComplexMap_comp (𝒰.restrictQuotientSimplicialMap H)
    (𝒰.restrictQuotientSimplicialMap_mapsTo (A := A) H) (𝒰.subgroupOrbitSimplicialMap H)
    (𝒰.subgroupOrbitSimplicialMap_mapsTo H) (Smith.subgroupQuotientSimplicialMap 𝒰.nerve H)
    (Smith.subgroupQuotientSimplicialMap_mapsTo H)
    (fun o => by
      induction o using Quotient.inductionOn with
      | h V => exact (subgroupOrbitSimplicialMap_mk H 𝒰 (restrictVertex V)).symm) M n
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e)).trans ?_
  exact Smith.subgroupQuotientCohomologyMap_comp_subgroupTransferCohomology (𝒰.nerveRel_le A) H
    R M n

end GCovering

end Nerve

section NatTrans

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  (H : Subgroup G) {A : Set X} {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **`(π_{G/H})^*` on the nerves of the regular `G`-coverings**, a natural transformation. -/
def subgroupQuotientNatTrans :
    regularFunctor G X ⋙ orbitCohomologyDiagram G X A M n ⟶
      regularRestrict G X H ⋙ orbitCohomologyDiagram H X A M n where
  app 𝒰 := 𝒰.1.nerveSubgroupQuotient H M n
  naturality {𝒰 𝒱} h := by
    have hp := Refines.isProjection_projection (leOfHom ((regularFunctor G X).map h))
    have hpe := Refines.projection_smul (leOfHom ((regularFunctor G X).map h))
    have hpH : IsProjection (𝒱.1.restrict H) (𝒰.1.restrict H) fun W =>
        restrictVertex ((leOfHom ((regularFunctor G X).map h)).projection (unrestrictVertex W)) :=
      fun W => hp (unrestrictVertex W)
    have hpHe : ∀ (c : H) (W : (𝒱.1.restrict H).Vertex),
        restrictVertex (H := H)
            ((leOfHom ((regularFunctor G X).map h)).projection (unrestrictVertex (c • W))) =
          c • restrictVertex (H := H)
            ((leOfHom ((regularFunctor G X).map h)).projection (unrestrictVertex W)) :=
      fun c W => congrArg restrictVertex (hpe (c : G) (unrestrictVertex W))
    have m₁ : (orbitCohomologyDiagram G X A M n).map ((regularFunctor G X).map h) =
        hp.quotientCohomologyMap hpe (fun _ hs => hp.image_mem_nerveRel hs) M n :=
      quotientDiagram_map ((regularFunctor G X).map h) hp hpe
    have m₂ : (orbitCohomologyDiagram H X A M n).map ((regularRestrict G X H).map h) =
        hpH.quotientCohomologyMap hpHe (fun _ hs => hpH.image_mem_nerveRel hs) M n :=
      quotientDiagram_map ((regularRestrict G X H).map h) hpH hpHe
    have e₁ := cohomologyMap_relChainComplexMap_comp (𝒱.1.subgroupOrbitSimplicialMap H)
      (𝒱.1.subgroupOrbitSimplicialMap_mapsTo (A := A) H)
      (Smith.quotientSimplicialMap hp.simplicialMap hpe)
      (Smith.quotientSimplicialMap_mapsTo _ hpe fun _ hs => hp.image_mem_nerveRel hs)
      ((Smith.quotientSimplicialMap hp.simplicialMap hpe).comp (𝒱.1.subgroupOrbitSimplicialMap H))
      (fun t ht => by
        rw [SimplicialMap.coe_comp, ← Finset.image_image]
        exact Smith.quotientSimplicialMap_mapsTo _ hpe (fun _ hs => hp.image_mem_nerveRel hs)
          (𝒱.1.subgroupOrbitSimplicialMap_mapsTo H ht))
      (fun _ => SimplicialMap.comp_apply _ _ _) M n
    have e₂ := cohomologyMap_relChainComplexMap_comp
      (Smith.quotientSimplicialMap (G := H) hpH.simplicialMap hpHe)
      (Smith.quotientSimplicialMap_mapsTo _ hpHe fun _ hs => hpH.image_mem_nerveRel hs)
      (𝒰.1.subgroupOrbitSimplicialMap H) (𝒰.1.subgroupOrbitSimplicialMap_mapsTo (A := A) H)
      ((Smith.quotientSimplicialMap hp.simplicialMap hpe).comp (𝒱.1.subgroupOrbitSimplicialMap H))
      (fun t ht => by
        rw [SimplicialMap.coe_comp, ← Finset.image_image]
        exact Smith.quotientSimplicialMap_mapsTo _ hpe (fun _ hs => hp.image_mem_nerveRel hs)
          (𝒱.1.subgroupOrbitSimplicialMap_mapsTo H ht))
      (fun o => by
        induction o using Quotient.inductionOn with
        | h W =>
          rw [SimplicialMap.comp_apply, subgroupOrbitSimplicialMap_mk]
          exact (subgroupOrbitSimplicialMap_mk H 𝒰.1 (restrictVertex
            ((leOfHom ((regularFunctor G X).map h)).projection (unrestrictVertex W)))).symm) M n
    exact (congrArg (· ≫ _) ((Functor.comp_map _ _ _).trans m₁)).trans
      (e₁.trans (e₂.symm.trans (congrArg (_ ≫ ·) ((Functor.comp_map _ _ _).trans m₂).symm)))

variable [Fintype G] (hA : ∀ g : G, g • A ⊆ A)

/-- **The transfers `(μ_{G/H})^*` on the nerves of the regular `G`-coverings**, a natural
transformation. -/
def subgroupTransferNatTrans :
    regularRestrict G X H ⋙ orbitCohomologyDiagram H X A M n ⟶
      regularFunctor G X ⋙ orbitCohomologyDiagram G X A M n where
  app 𝒰 := 𝒰.1.nerveSubgroupTransfer H M n 𝒰.2 hA
  naturality {𝒰 𝒱} h := by
    have hp := Refines.isProjection_projection (leOfHom ((regularFunctor G X).map h))
    have hpe := Refines.projection_smul (leOfHom ((regularFunctor G X).map h))
    have hpH : IsProjection (𝒱.1.restrict H) (𝒰.1.restrict H) fun W =>
        restrictVertex ((leOfHom ((regularFunctor G X).map h)).projection (unrestrictVertex W)) :=
      fun W => hp (unrestrictVertex W)
    have hpHe : ∀ (c : H) (W : (𝒱.1.restrict H).Vertex),
        restrictVertex (H := H)
            ((leOfHom ((regularFunctor G X).map h)).projection (unrestrictVertex (c • W))) =
          c • restrictVertex (H := H)
            ((leOfHom ((regularFunctor G X).map h)).projection (unrestrictVertex W)) :=
      fun c W => congrArg restrictVertex (hpe (c : G) (unrestrictVertex W))
    have m₁ : (orbitCohomologyDiagram G X A M n).map ((regularFunctor G X).map h) =
        hp.quotientCohomologyMap hpe (fun _ hs => hp.image_mem_nerveRel hs) M n :=
      quotientDiagram_map ((regularFunctor G X).map h) hp hpe
    have m₂ : (orbitCohomologyDiagram H X A M n).map ((regularRestrict G X H).map h) =
        hpH.quotientCohomologyMap hpHe (fun _ hs => hpH.image_mem_nerveRel hs) M n :=
      quotientDiagram_map ((regularRestrict G X H).map h) hpH hpHe
    have : Smith.IsRegularAction 𝒰.1.nerve G := 𝒰.2
    have : Smith.IsRegularAction 𝒱.1.nerve G := 𝒱.2
    have := isInvariant_nerveRel (𝒰 := 𝒰.1) hA
    have := isInvariant_nerveRel (𝒰 := 𝒱.1) hA
    have : Smith.IsRegularAction ((regularFunctor G X).obj 𝒰).nerve G := 𝒰.2
    have : Smith.IsRegularAction ((regularFunctor G X).obj 𝒱).nerve G := 𝒱.2
    have := isInvariant_nerveRel (𝒰 := (regularFunctor G X).obj 𝒰) hA
    have := isInvariant_nerveRel (𝒰 := (regularFunctor G X).obj 𝒱) hA
    have hf : ∀ ⦃s : Finset 𝒱.1.Vertex⦄, s ∈ 𝒱.1.nerveRel A →
        s.image hp.simplicialMap ∈ 𝒰.1.nerveRel A := fun _ hs => hp.image_mem_nerveRel hs
    have e₃ := cohomologyMap_relChainComplexMap_comp (𝒱.1.restrictQuotientSimplicialMap H)
      (𝒱.1.restrictQuotientSimplicialMap_mapsTo (A := A) H)
      (Smith.quotientSimplicialMap (G := H) hpH.simplicialMap hpHe)
      (Smith.quotientSimplicialMap_mapsTo _ hpHe fun _ hs => hpH.image_mem_nerveRel hs)
      ((𝒰.1.restrictQuotientSimplicialMap H).comp (Smith.quotientSimplicialMap (G := H)
        hp.simplicialMap (Smith.subgroup_equivariant H _ hpe)))
      (fun t ht => by
        rw [SimplicialMap.coe_comp, ← Finset.image_image]
        exact 𝒰.1.restrictQuotientSimplicialMap_mapsTo H
          (Smith.quotientSimplicialMap_mapsTo _ (Smith.subgroup_equivariant H _ hpe) hf ht))
      (fun o => by
        induction o using Quotient.inductionOn with
        | h V => rw [SimplicialMap.comp_apply]; rfl) M n
    have e₄ := cohomologyMap_relChainComplexMap_comp
      (Smith.quotientSimplicialMap (G := H) hp.simplicialMap (Smith.subgroup_equivariant H _ hpe))
      (Smith.quotientSimplicialMap_mapsTo _ (Smith.subgroup_equivariant H _ hpe) hf)
      (𝒰.1.restrictQuotientSimplicialMap H) (𝒰.1.restrictQuotientSimplicialMap_mapsTo (A := A) H)
      ((𝒰.1.restrictQuotientSimplicialMap H).comp (Smith.quotientSimplicialMap (G := H)
        hp.simplicialMap (Smith.subgroup_equivariant H _ hpe)))
      (fun t ht => by
        rw [SimplicialMap.coe_comp, ← Finset.image_image]
        exact 𝒰.1.restrictQuotientSimplicialMap_mapsTo H
          (Smith.quotientSimplicialMap_mapsTo _ (Smith.subgroup_equivariant H _ hpe) hf ht))
      (fun _ => SimplicialMap.comp_apply _ _ _) M n
    have e₅ := Smith.subgroupTransferCohomology_naturality H hp.simplicialMap hpe R hf
      (𝒱.1.nerveRel_le A) (𝒰.1.nerveRel_le A) M n
    refine (congrArg (· ≫ _) ((Functor.comp_map _ _ _).trans m₂)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (e₃.trans e₄.symm)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₅).trans
          ((Category.assoc _ _ _).symm.trans ?_)))))
    exact congrArg (_ ≫ ·) ((Functor.comp_map _ _ _).trans m₁).symm

end NatTrans

section Spaces

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] (H : Subgroup G) {A : Set X} {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (n : ℕ)

omit [ContinuousConstSMul G X] in
/-- The map `q : X/H → X/G` of orbit spaces is continuous. -/
theorem continuous_subgroupOrbitMap :
    Continuous (Smith.subgroupOrbitMap G H :
      MulAction.orbitRel.Quotient H X → MulAction.orbitRel.Quotient G X) :=
  Continuous.quotient_map' continuous_id _

omit [TopologicalSpace X] [ContinuousConstSMul G X] in
/-- `q` maps `A/H` into `A/G`. -/
theorem image_mk_subset_preimage_subgroupOrbitMap (A : Set X) :
    Quotient.mk (MulAction.orbitRel H X) '' A ⊆
      Smith.subgroupOrbitMap G H ⁻¹' (Quotient.mk (MulAction.orbitRel G X) '' A) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hx, rfl⟩

variable (A) in
/-- **The map `q^* : Ȟⁿ(X/G, A/G; M) → Ȟⁿ(X/H, A/H; M)` of the map of orbit spaces**
`q : X/H → X/G` (Bredon, p. 142, with (2.5), p. 120). -/
def subgroupQuotientCohomologyMap :
    cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
        (Quotient.mk (MulAction.orbitRel G X) '' A) M n ⟶
      cohomology PUnit.{1} (MulAction.orbitRel.Quotient H X)
        (Quotient.mk (MulAction.orbitRel H X) '' A) M n :=
  cohomologyMap (G := PUnit.{1}) .rel M n (continuous_subgroupOrbitMap H) (fun _ _ => rfl)
    (image_mk_subset_preimage_subgroupOrbitMap H A)

namespace GCovering

variable (𝒰 : GCovering G X)

omit [ContinuousConstSMul G X] in
/-- The orbit set of `{gU}` is the image under `q` of the orbit set of `{hU}`. -/
theorem orbitSet_subgroupOrbitSimplicialMap
    (o : MulAction.orbitRel.Quotient H (𝒰.restrict H).Vertex) :
    𝒰.orbitSet (𝒰.subgroupOrbitSimplicialMap H o) =
      Smith.subgroupOrbitMap G H '' (𝒰.restrict H).orbitSet o := by
  induction o using Quotient.inductionOn with
  | h W =>
    rw [subgroupOrbitSimplicialMap_mk]
    change Quotient.mk _ '' W.val = Smith.subgroupOrbitMap G H '' (Quotient.mk _ '' W.val)
    rw [image_image]
    rfl

/-- **The projection along `q` from `(𝒰 as an H-covering)*` to `𝒰*`**: `π_H(U) ↦ π_G(U)`. -/
def subgroupOrbitProjection (W : (𝒰.restrict H).orbitCovering.Vertex) :
    𝒰.orbitCovering.Vertex :=
  𝒰.orbitVertex (𝒰.subgroupOrbitSimplicialMap H ((𝒰.restrict H).orbitSection W))

/-- `π_H(U) ↦ π_G(U)` is a projection along `q`. -/
theorem isProjectionAlong_subgroupOrbitProjection :
    IsProjectionAlong (Smith.subgroupOrbitMap G H) (𝒰.restrict H).orbitCovering 𝒰.orbitCovering
      (𝒰.subgroupOrbitProjection H) := fun W x hx => by
  change Smith.subgroupOrbitMap G H x ∈
    𝒰.orbitSet (𝒰.subgroupOrbitSimplicialMap H ((𝒰.restrict H).orbitSection W))
  rw [orbitSet_subgroupOrbitSimplicialMap, orbitSet_orbitSection]
  exact mem_image_of_mem _ hx

/-- **`q^*` on the nerves** (Proposition III.6.2 for `G` and for `H`): under
`Hⁿ(K(𝒰*), K(𝒰*|A/G)) ≅ Hⁿ(K(𝒰)/G, K(𝒰|A)/G)` and the same for `H`, the map of the projection
along `q` is `(π_{G/H})^*`. -/
theorem isProjectionAlong_subgroupOrbitProjection_cohomologyMap_comp :
    (𝒰.isProjectionAlong_subgroupOrbitProjection H).cohomologyMap .rel
        (image_mk_subset_preimage_subgroupOrbitMap H A) M n ≫
        (orbitNerveCohomologyIso (𝒰.restrict H) A M n).hom =
      (orbitNerveCohomologyIso 𝒰 A M n).hom ≫ 𝒰.nerveSubgroupQuotient H M n := by
  have hψ : ∀ ⦃t⦄, t ∈ Smith.preQuotient H ((𝒰.restrict H).subnerve .rel A) →
      t.image ((isOrbitProjection_orbitVertex 𝒰).simplicialMap.comp
        (𝒰.subgroupOrbitSimplicialMap H)) ∈
        𝒰.orbitCovering.subnerve .rel (Quotient.mk (MulAction.orbitRel G X) '' A) :=
    fun t ht => by
      rw [SimplicialMap.coe_comp, ← Finset.image_image]
      exact (isOrbitProjection_orbitVertex 𝒰).image_mem_nerveRel
        (𝒰.subgroupOrbitSimplicialMap_mapsTo H ht)
  have e₁ := cohomologyMap_relChainComplexMap_comp (𝒰.subgroupOrbitSimplicialMap H)
    (𝒰.subgroupOrbitSimplicialMap_mapsTo (A := A) H)
    (isOrbitProjection_orbitVertex 𝒰).simplicialMap
    (fun _ ht => (isOrbitProjection_orbitVertex 𝒰).image_mem_nerveRel ht)
    ((isOrbitProjection_orbitVertex 𝒰).simplicialMap.comp (𝒰.subgroupOrbitSimplicialMap H)) hψ
    (fun _ => SimplicialMap.comp_apply _ _ _) M n
  have e₂ := cohomologyMap_relChainComplexMap_comp
    (isOrbitProjection_orbitVertex (𝒰.restrict H)).simplicialMap
    (fun _ ht => (isOrbitProjection_orbitVertex (𝒰.restrict H)).image_mem_nerveRel (S := A) ht)
    (𝒰.isProjectionAlong_subgroupOrbitProjection H).simplicialMap
    (fun _ hs => (𝒰.isProjectionAlong_subgroupOrbitProjection H).image_mem_subnerve (k := .rel)
      (image_mk_subset_preimage_subgroupOrbitMap H A) hs)
    ((isOrbitProjection_orbitVertex 𝒰).simplicialMap.comp (𝒰.subgroupOrbitSimplicialMap H)) hψ
    (fun o => by
      rw [SimplicialMap.comp_apply]
      refine Vertex.ext ?_
      change 𝒰.orbitSet (𝒰.subgroupOrbitSimplicialMap H o) = 𝒰.orbitSet
        (𝒰.subgroupOrbitSimplicialMap H
          ((𝒰.restrict H).orbitSection ((𝒰.restrict H).orbitVertex o)))
      rw [orbitSet_subgroupOrbitSimplicialMap, orbitSet_subgroupOrbitSimplicialMap,
        orbitSet_orbitSection]
      rfl) M n
  exact e₂.trans e₁.symm

end GCovering

end Spaces

section Colimit

variable {G : Type*} [Group G] [Fintype G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X] (H : Subgroup G) {A : Set X}
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

variable (A) in
/-- **`Ȟⁿ(X/H, A/H; M)` from the regular `G`-coverings** (Bredon, pp. 135 and 141): the colimit
of `Hⁿ(K(𝒰)/H, K(𝒰|A)/H; M)` over the regular `G`-coverings `𝒰`, read as `H`-coverings, is the
Čech cohomology of `(X/H, A/H)` (Theorem III.6.1, Proposition III.6.2). -/
def regularSubgroupOrbitCohomologyIso :
    colimit (regularRestrict G X H ⋙ orbitCohomologyDiagram H X A M n) ≅
      cohomology PUnit.{1} (MulAction.orbitRel.Quotient H X)
        (Quotient.mk (MulAction.orbitRel H X) '' A) M n :=
  haveI := final_regularRestrict (G := G) (X := X) H
  Functor.Final.colimitIso (regularRestrict G X H) _ ≪≫ orbitCohomologyIso A M n

/-- The isomorphism `Cech.regularSubgroupOrbitCohomologyIso` on the orbit complexes. -/
@[reassoc]
theorem ι_regularSubgroupOrbitCohomologyIso_hom (𝒰 : ↥{𝒰 : GCovering G X | 𝒰.IsRegular}) :
    colimit.ι (regularRestrict G X H ⋙ orbitCohomologyDiagram H X A M n) 𝒰 ≫
        (regularSubgroupOrbitCohomologyIso H A M n).hom =
      colimit.ι (orbitCohomologyDiagram H X A M n) (𝒰.1.restrict H) ≫
        (orbitCohomologyIso A M n).hom := by
  have := final_regularRestrict (G := G) (X := X) H
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (Functor.Final.ι_colimitIso_hom (regularRestrict G X H) _ 𝒰))

/-- Two maps out of `Ȟⁿ(X/H, A/H; M)` agree if they agree on the cohomology of the orbit
complexes `K(𝒰)/H` of the regular `G`-coverings `𝒰`. -/
theorem regularSubgroupOrbitCohomology_hom_ext {N : ModuleCat.{max u v} R}
    {φ ψ : cohomology PUnit.{1} (MulAction.orbitRel.Quotient H X)
      (Quotient.mk (MulAction.orbitRel H X) '' A) M n ⟶ N}
    (h : ∀ 𝒰 : ↥{𝒰 : GCovering G X | 𝒰.IsRegular},
      colimit.ι (regularRestrict G X H ⋙ orbitCohomologyDiagram H X A M n) 𝒰 ≫
          (regularSubgroupOrbitCohomologyIso H A M n).hom ≫ φ =
        colimit.ι (regularRestrict G X H ⋙ orbitCohomologyDiagram H X A M n) 𝒰 ≫
          (regularSubgroupOrbitCohomologyIso H A M n).hom ≫ ψ) : φ = ψ := by
  rw [← cancel_epi (regularSubgroupOrbitCohomologyIso H A M n).hom]
  exact colimit.hom_ext h

/-- **`q^*` on the orbit complexes of the regular `G`-coverings** is `(π_{G/H})^*`. -/
@[reassoc]
theorem ι_regularOrbitCohomologyIso_hom_subgroupQuotientCohomologyMap
    (𝒰 : ↥{𝒰 : GCovering G X | 𝒰.IsRegular}) :
    colimit.ι (regularFunctor G X ⋙ orbitCohomologyDiagram G X A M n) 𝒰 ≫
        (regularOrbitCohomologyIso G A M n).hom ≫ subgroupQuotientCohomologyMap H A M n =
      𝒰.1.nerveSubgroupQuotient H M n ≫
        colimit.ι (regularRestrict G X H ⋙ orbitCohomologyDiagram H X A M n) 𝒰 ≫
          (regularSubgroupOrbitCohomologyIso H A M n).hom := by
  have hq := 𝒰.1.isProjectionAlong_subgroupOrbitProjection H
  have key : (orbitNerveCohomologyIso 𝒰.1 A M n).inv ≫
      hq.cohomologyMap .rel (image_mk_subset_preimage_subgroupOrbitMap H A) M n =
        𝒰.1.nerveSubgroupQuotient H M n ≫ (orbitNerveCohomologyIso (𝒰.1.restrict H) A M n).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact 𝒰.1.isProjectionAlong_subgroupOrbitProjection_cohomologyMap_comp H M n
  have e₁ : colimit.ι (regularFunctor G X ⋙ orbitCohomologyDiagram G X A M n) 𝒰 ≫
      (regularOrbitCohomologyIso G A M n).hom ≫ subgroupQuotientCohomologyMap H A M n =
        (orbitNerveCohomologyIso 𝒰.1 A M n).inv ≫
          hq.cohomologyMap .rel (image_mk_subset_preimage_subgroupOrbitMap H A) M n ≫
            toCohomology .rel _ M n (𝒰.1.restrict H).orbitCovering := by
    refine (ι_regularOrbitCohomologyIso_hom_assoc M n 𝒰 _).trans
      ((ι_orbitCohomologyIso_hom_assoc A M n 𝒰.1 _).trans ?_)
    exact congrArg (_ ≫ ·) (toCohomology_comp_cohomologyMap _ _ hq _)
  have e₂ : 𝒰.1.nerveSubgroupQuotient H M n ≫
      colimit.ι (regularRestrict G X H ⋙ orbitCohomologyDiagram H X A M n) 𝒰 ≫
        (regularSubgroupOrbitCohomologyIso H A M n).hom =
      𝒰.1.nerveSubgroupQuotient H M n ≫ (orbitNerveCohomologyIso (𝒰.1.restrict H) A M n).inv ≫
        toCohomology .rel _ M n (𝒰.1.restrict H).orbitCovering :=
    congrArg (_ ≫ ·) ((ι_regularSubgroupOrbitCohomologyIso_hom H M n 𝒰).trans
      (ι_orbitCohomologyIso_hom A M n (𝒰.1.restrict H)))
  refine e₁.trans (((Category.assoc _ _ _).symm.trans ?_).trans e₂.symm)
  exact (congrArg (· ≫ _) key).trans (Category.assoc _ _ _)

variable (hA : ∀ g : G, g • A ⊆ A)

/-- **The transfer `(μ_{G/H})^*` in Čech cohomology** (Bredon, p. 142, "the analog of the
generalized transfer (2.5)", in the dual form): `Ȟⁿ(X/H, A/H; M) → Ȟⁿ(X/G, A/G; M)`, the colimit
of the transfers of the nerves of the regular `G`-coverings. -/
def subgroupTransferCohomology :
    cohomology PUnit.{1} (MulAction.orbitRel.Quotient H X)
        (Quotient.mk (MulAction.orbitRel H X) '' A) M n ⟶
      cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
        (Quotient.mk (MulAction.orbitRel G X) '' A) M n :=
  (regularSubgroupOrbitCohomologyIso H A M n).inv ≫ colimMap (subgroupTransferNatTrans H M n hA) ≫
    (regularOrbitCohomologyIso G A M n).hom

/-- **`(μ_{G/H})^*` on the orbit complexes** of the regular `G`-coverings. -/
@[reassoc]
theorem ι_regularSubgroupOrbitCohomologyIso_hom_subgroupTransferCohomology
    (𝒰 : ↥{𝒰 : GCovering G X | 𝒰.IsRegular}) :
    colimit.ι (regularRestrict G X H ⋙ orbitCohomologyDiagram H X A M n) 𝒰 ≫
        (regularSubgroupOrbitCohomologyIso H A M n).hom ≫ subgroupTransferCohomology H M n hA =
      𝒰.1.nerveSubgroupTransfer H M n 𝒰.2 hA ≫
        colimit.ι (regularFunctor G X ⋙ orbitCohomologyDiagram G X A M n) 𝒰 ≫
          (regularOrbitCohomologyIso G A M n).hom := by
  rw [subgroupTransferCohomology, Iso.hom_inv_id_assoc, ι_colimMap_assoc]
  exact Category.assoc _ _ _

/-- **The dual of (2.6) in Čech cohomology** (Bredon, p. 142, with (2.6), p. 121):
`(μ_{G/H})^* q^* = [G : H]` on `Ȟⁿ(X/G, A/G; M)`. -/
theorem subgroupQuotientCohomologyMap_comp_subgroupTransferCohomology :
    subgroupQuotientCohomologyMap H A M n ≫ subgroupTransferCohomology H M n hA =
      H.index • 𝟙 _ := by
  refine regularOrbitCohomology_hom_ext M n fun 𝒰 => ?_
  refine (ι_regularOrbitCohomologyIso_hom_subgroupQuotientCohomologyMap_assoc H M n 𝒰 _).trans
    ((congrArg (_ ≫ ·)
      (ι_regularSubgroupOrbitCohomologyIso_hom_subgroupTransferCohomology H M n hA 𝒰)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (𝒰.1.nerveSubgroupQuotient_comp_nerveSubgroupTransfer H M n 𝒰.2 hA)).trans ?_)))
  refine (Preadditive.nsmul_comp _ _ _).trans ((congrArg (_ • ·) (Category.id_comp _)).trans ?_)
  rw [Preadditive.comp_nsmul, Category.comp_id, Preadditive.comp_nsmul]
  rfl

/-- `(μ_{G/H})^* (q^* y) = [G : H] y`. -/
theorem subgroupTransferCohomology_subgroupQuotientCohomologyMap
    (y : cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
      (Quotient.mk (MulAction.orbitRel G X) '' A) M n) :
    (subgroupTransferCohomology H M n hA).hom ((subgroupQuotientCohomologyMap H A M n).hom y) =
      (H.index : R) • y := by
  have h := congrArg (fun f => f.hom y)
    (subgroupQuotientCohomologyMap_comp_subgroupTransferCohomology H M n hA)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_nsmul, ModuleCat.hom_id,
    LinearMap.smul_apply, LinearMap.id_apply] at h
  rw [h, Nat.cast_smul_eq_nsmul]

include hA in
/-- **`q^*` is injective when the index is a unit** (Bredon, p. 142, with (2.6), p. 121, as
used in the proof of Theorem III.7.12): for a subgroup `H ≤ G` with `[G : H]` a unit of `R`,
`q^* : Ȟⁿ(X/G, A/G; M) → Ȟⁿ(X/H, A/H; M)` is injective. -/
theorem injective_subgroupQuotientCohomologyMap (hH : IsUnit (H.index : R)) :
    Function.Injective (subgroupQuotientCohomologyMap H A M n).hom := by
  intro y y' h
  have h' := congrArg (subgroupTransferCohomology H M n hA).hom h
  rw [subgroupTransferCohomology_subgroupQuotientCohomologyMap,
    subgroupTransferCohomology_subgroupQuotientCohomologyMap] at h'
  exact hH.smul_left_cancel.mp h'

omit [Fintype G] [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X] in
/-- `q^*` for any pairs `(X/G, B)` and `(X/H, C)` with `B = A/G` and `C = A/H` is `q^*`. -/
theorem cohomologyMap_subgroupOrbitMap_eq {B : Set (MulAction.orbitRel.Quotient G X)}
    {C : Set (MulAction.orbitRel.Quotient H X)} (hB : Quotient.mk (MulAction.orbitRel G X) '' A = B)
    (hC : Quotient.mk (MulAction.orbitRel H X) '' A = C)
    (hCB : C ⊆ Smith.subgroupOrbitMap G H ⁻¹' B) :
    cohomologyMap (G := PUnit.{1}) .rel M n (continuous_subgroupOrbitMap H) (fun _ _ => rfl) hCB =
      eqToHom (by rw [hB]) ≫ subgroupQuotientCohomologyMap H A M n ≫ eqToHom (by rw [hC]) := by
  subst hB hC
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- **`q^*` is injective on absolute cohomology when the index is a unit** (Bredon, p. 142, as
used in the proof of Theorem III.7.12): for a subgroup `H ≤ G` with `[G : H]` a unit of `R`,
`q^* : Ȟⁿ(X/G; M) → Ȟⁿ(X/H; M)` is injective. -/
theorem injective_subgroupQuotientCohomologyMap_empty (hH : IsUnit (H.index : R)) :
    Function.Injective (cohomologyMap (G := PUnit.{1}) .rel M n (continuous_subgroupOrbitMap H)
      (fun _ _ => rfl) (empty_subset _) :
        cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X) ∅ M n ⟶
          cohomology PUnit.{1} (MulAction.orbitRel.Quotient H X) ∅ M n).hom := by
  rw [cohomologyMap_subgroupOrbitMap_eq H (A := ∅) M n (image_empty _) (image_empty _)]
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp]
  refine (ModuleCat.mono_iff_injective _).mp inferInstance |>.comp
    ((injective_subgroupQuotientCohomologyMap H M n (fun _ => by simp) hH).comp
      ((ModuleCat.mono_iff_injective _).mp inferInstance))

end Colimit

end TopComb.Cech
