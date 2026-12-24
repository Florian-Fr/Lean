module

public import TopComb.BorelGeneralGroups.Excision
public import TopComb.TransformationGroups.BundleExercises.OrbitClassifyingMaps

/-!
# Borel constructions of subgroups and induced spaces

Let `K` be a subgroup of a topological group `G` such that `G` is a numerable principal `K`-space,
i.e. `G → G/K` is a numerable principal bundle; this holds for closed subgroups of compact Lie
groups. Then `EG` with the action of `K` is a universal numerable principal `K`-space, and
`EK ×_K X → EG ×_K X` is a homotopy equivalence for every `K`-space `X`. Together with the
homeomorphism `EG ×_K X ≅ EG ×_G (G ×_K X)` this gives the isomorphism
`H*_G(G ×_K X, G ×_K A) ≅ H*_K(X, A)` of T. tom Dieck, *Transformation Groups*, de Gruyter 1987,
III.(1.9).

* `TopComb.JoinBorel.isNumerablePrincipal_subgroup_of_isClosed`: closed subgroups of compact Lie
  groups;
* `TopComb.JoinBorel.exists_homotopyEquiv_subgroupModel`: the homotopy equivalence
  `EK ×_K X → EG ×_K X`;
* `TopComb.JoinBorel.IsInducedSpace`: the `G`-space `Z` is induced from the `K`-space `X`, and
  `TopComb.JoinBorel.isInducedSpace_twistedProduct`, `TopComb.JoinBorel.IsInducedSpace.inducedSub`:
  the examples `G ×_K X` and `G ×_K A ⊆ G ×_K X`;
* `TopComb.JoinBorel.IsInducedSpace.exists_homeomorph`: the homeomorphism `EG ×_K X ≅ EG ×_G Z`;
* `TopComb.JoinBorel.IsInducedSpace.isIso_inductionPair`: the isomorphism of the relative Borel
  cohomology groups.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology MulAction TauCeti TopCat

namespace TopComb.JoinBorel

open MilnorJoin AbelianBundle

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K : Subgroup G}

/-! ### The universal space of a subgroup -/

section Universal

/-- For a closed subgroup `K` of a compact Lie group `G` the space `G` is a numerable principal
`K`-space. -/
theorem isNumerablePrincipal_subgroup_of_isClosed [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hK : IsClosed (K : Set G)) :
    IsNumerablePrincipal K G := by
  have : T2Space G := hG.1
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  exact isNumerablePrincipal_iff_isFamilyNumerable.2
    (isFamilyNumerable_of_paracompactSpace (isFiniteDimRealLieGroup_subgroup_of_isClosed hG K hK)
      fun x => (Subgroup.eq_bot_iff_forall _).2 fun h hh =>
        Subtype.ext (mul_eq_right.1 (show (h : G) * x = x from hh)))

/-- The map `EK → EG` of the inclusion of a subgroup, as a map of `K`-spaces. -/
def subgroupJoinMap (K : Subgroup G) : EquivariantMap K (MilnorJoin K) (MilnorJoin G) :=
  ⟨mapHom (subgroupInclusion K), mapHom_smul (subgroupInclusion K)⟩

/-- If `G` is a numerable principal `K`-space, then `EK → EG` is a `K`-homotopy equivalence. -/
theorem exists_inverse_subgroupJoinMap (hK : IsNumerablePrincipal K G) :
    ∃ ψ : EquivariantMap K (MilnorJoin G) (MilnorJoin K),
      EquivariantHomotopic (ψ.comp (subgroupJoinMap K)) (EquivariantMap.id K _) ∧
      EquivariantHomotopic ((subgroupJoinMap K).comp ψ) (EquivariantMap.id K _) := by
  have : ContinuousSMul K (MilnorJoin G) :=
    ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
  have hu : IsUniversalPrincipal K (MilnorJoin G) :=
    isUniversalPrincipal_milnorJoin.restrictSubgroup hK
  have hc := (isUniversalPrincipal_iff.1 hu).2
  have hc' := (isUniversalPrincipal_iff.1 (isUniversalPrincipal_milnorJoin (G := K))).2
  obtain ⟨ψ⟩ := (nonempty_map_and_homotopic_of_contractible hc' hu.1).1
  exact ⟨ψ, (nonempty_map_and_homotopic_of_contractible hc' isNumerablePrincipal_milnorJoin).2 _ _,
    (nonempty_map_and_homotopic_of_contractible hc hu.1).2 _ _⟩

end Universal

/-! ### The Borel construction of a subgroup formed with `EG` -/

section Model

variable {X : Type} [TopologicalSpace X] [MulAction K X] [ContinuousSMul K X]

variable (K X) in
/-- The space `EG ×_K X` for a subgroup `K` of `G` and a `K`-space `X`. -/
abbrev SubgroupSpace : Type := orbitRel.Quotient K (MilnorJoin G × X)

/-- The map `EK ×_K X → EG ×_K X`. -/
def toSubgroupSpace : C(Space K X, SubgroupSpace K X) :=
  MilnorJoin.onOrbits ((subgroupJoinMap K).toContinuousMap.prodMap (ContinuousMap.id X))
    fun k z ↦ Prod.ext ((subgroupJoinMap K).map_smul' k z.1) rfl

/-- **Restricting `EG`** (T. tom Dieck, *Transformation Groups*, III.1, p. 179): if `G` is a
numerable principal `K`-space, then `EK ×_K X → EG ×_K X` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_subgroupModel (hK : IsNumerablePrincipal K G) :
    ∃ e : ContinuousMap.HomotopyEquiv (Space K X) (SubgroupSpace K X),
      e.toFun = toSubgroupSpace := by
  obtain ⟨ψ, ⟨H⟩, ⟨L⟩⟩ := exists_inverse_subgroupJoinMap hK
  let i : EquivariantMap K (MilnorJoin K × X) (MilnorJoin G × X) :=
    ⟨(subgroupJoinMap K).toContinuousMap.prodMap (ContinuousMap.id X),
      fun k z ↦ Prod.ext ((subgroupJoinMap K).map_smul' k z.1) rfl⟩
  have : ContinuousSMul K (MilnorJoin G) :=
    ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
  obtain ⟨e, he⟩ := BorelComparison.orbit_equiv i
    ⟨i.map_smul', ψ.toContinuousMap.prodMap (ContinuousMap.id X),
      fun k z ↦ Prod.ext (ψ.map_smul' k z.1) rfl,
      ⟨⟨H.toHomotopy.prodMap (.refl (ContinuousMap.id X)),
        fun t k z ↦ Prod.ext (H.prop' t k z.1) rfl⟩⟩,
      ⟨⟨L.toHomotopy.prodMap (.refl (ContinuousMap.id X)),
        fun t k z ↦ Prod.ext (L.prop' t k z.1) rfl⟩⟩⟩
  exact ⟨e, he.trans (ContinuousMap.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)⟩

end Model

/-! ### Induced spaces -/

section Induced

variable {X : Type} [TopologicalSpace X] [MulAction K X] {Z : Type} [TopologicalSpace Z]
  [MulAction G Z]

variable (K) in
/-- The `G`-space `Z` is **induced** from the `K`-space `X` along the map `j : X → Z`: the map `j`
is compatible with the actions of `K`, the map `G × X → Z`, `(g, x) ↦ g j(x)`, is an open quotient
map, and `g j(x) = j(x')` holds only if `g ∈ K` and `x' = g x`. So `Z` is a model of `G ×_K X`. -/
structure IsInducedSpace (j : C(X, Z)) : Prop where
  map_smul : ∀ (k : K) x, j (k • x) = (k : G) • j x
  isOpenQuotientMap : IsOpenQuotientMap fun p : G × X ↦ p.1 • j p.2
  exists_of_eq : ∀ (g : G) x x', g • j x = j x' → ∃ k : K, (k : G) = g ∧ k • x = x'

/-- The space `G ×_K X` is induced from `X` along `x ↦ [1, x]`. -/
theorem isInducedSpace_twistedProduct [ContinuousSMul K X] :
    IsInducedSpace K (⟨fun x ↦ TwistedProduct.mk 1 x, TwistedProduct.continuous_mk_one⟩ :
      C(X, TwistedProduct K X)) where
  map_smul k x := TwistedProduct.mk_one_smul k x
  isOpenQuotientMap := by
    convert TwistedProduct.isOpenQuotientMap_mk' (H := K) (A := X) using 1
    exact funext fun p ↦ (TwistedProduct.mk_eq_smul_mk_one p.1 p.2).symm
  exists_of_eq g x x' h := by
    obtain ⟨k, hk, hx⟩ := TwistedProduct.mk_eq_mk_iff.1
      ((TwistedProduct.mk_eq_smul_mk_one (H := K) g x).trans h)
    refine ⟨k⁻¹, ?_, by rw [hx, inv_smul_smul]⟩
    rw [Subgroup.coe_inv]
    exact inv_eq_of_mul_eq_one_left hk.symm

/-- The invariant subset `G A` of `Z` generated by the image of an invariant subset `A` of `X`; for
`Z = G ×_K X` this is `G ×_K A`. -/
def inducedSub (j : C(X, Z)) (A : SubMulAction K X) : SubMulAction G Z where
  carrier := {z | ∃ g : G, ∃ a ∈ A, g • j a = z}
  smul_mem' := by
    rintro g _ ⟨g', a, ha, rfl⟩
    exact ⟨g * g', a, ha, mul_smul _ _ _⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The map `j` maps `A` to `G A`. -/
theorem mem_inducedSub (j : C(X, Z)) {A : SubMulAction K X} {x : X} (hx : x ∈ A) :
    j x ∈ inducedSub j A := ⟨1, x, hx, one_smul G _⟩

omit [IsTopologicalGroup G] in
/-- The preimage of `G A` is `A`. -/
theorem IsInducedSpace.mem_inducedSub_iff {j : C(X, Z)} (h : IsInducedSpace K j)
    (A : SubMulAction K X) (g : G) (x : X) : g • j x ∈ inducedSub j A ↔ x ∈ A := by
  refine ⟨fun ⟨g', a, ha, he⟩ ↦ ?_, fun hx ↦ (inducedSub j A).smul_mem g (mem_inducedSub j hx)⟩
  obtain ⟨k, -, rfl⟩ := h.exists_of_eq (g⁻¹ * g') a x (by rw [mul_smul, he, inv_smul_smul])
  exact A.smul_mem k ha

omit [IsTopologicalGroup G] in
/-- The invariant subset `G A` of the induced space `Z` is induced from `A`. -/
theorem IsInducedSpace.inducedSub {j : C(X, Z)} (h : IsInducedSpace K j) (A : SubMulAction K X) :
    IsInducedSpace K (⟨fun x ↦ ⟨j x, mem_inducedSub j x.2⟩, by fun_prop⟩ :
      C(A, JoinBorel.inducedSub j A)) where
  map_smul k x := Subtype.ext (h.map_smul k x)
  isOpenQuotientMap := by
    let S : Set Z := JoinBorel.inducedSub j A
    let e : G × A ≃ₜ ↥((fun p : G × X ↦ p.1 • j p.2) ⁻¹' S) :=
      { toFun := fun p ↦ ⟨(p.1, p.2), (h.mem_inducedSub_iff A _ _).2 p.2.2⟩
        invFun := fun p ↦ (p.1.1, ⟨p.1.2, (h.mem_inducedSub_iff A _ _).1 p.2⟩)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact (isOpenQuotientMap_restrictPreimage h.isOpenQuotientMap S).comp e.isOpenQuotientMap
  exists_of_eq g x x' hx := by
    obtain ⟨k, hk, hk'⟩ := h.exists_of_eq g x x' (congrArg Subtype.val hx)
    exact ⟨k, hk, Subtype.ext hk'⟩

variable [ContinuousSMul G Z]

/-- **The homeomorphism** `EG ×_K X ≅ EG ×_G Z`, `[e, x] ↦ [e, j(x)]`, for the `G`-space `Z` induced
from the `K`-space `X` (T. tom Dieck, *Transformation Groups*, III.(1.9)). -/
theorem IsInducedSpace.exists_homeomorph {j : C(X, Z)} (h : IsInducedSpace K j) :
    ∃ e : SubgroupSpace K X ≃ₜ Space G Z,
      ∀ z : MilnorJoin G × X, e (Quotient.mk _ z) = Quotient.mk _ (z.1, j z.2) := by
  let Φ : MilnorJoin G × X → Space G Z := fun z ↦ Quotient.mk _ (z.1, j z.2)
  have hΦ : Continuous Φ := continuous_quotient_mk'.comp (by fun_prop)
  let π : MilnorJoin G × (G × X) → MilnorJoin G × X := fun p ↦ (p.2.1⁻¹ • p.1, p.2.2)
  have hπ : Continuous π := by fun_prop
  have hπs : Function.Surjective π := fun z ↦ ⟨(z.1, (1, z.2)), Prod.ext (by simp [π]) rfl⟩
  have hc : Φ ∘ π = Quotient.mk (orbitRel G (MilnorJoin G × Z)) ∘
      Prod.map id fun p : G × X ↦ p.1 • j p.2 := funext fun p ↦
    Quotient.sound ⟨p.2.1⁻¹, Prod.ext rfl (inv_smul_smul p.2.1 (j p.2.2))⟩
  have hq : IsOpenQuotientMap (Φ ∘ π) := by
    rw [hc]
    exact isOpenQuotientMap_quotientMk.comp (IsOpenQuotientMap.id.prodMap h.isOpenQuotientMap)
  have hΦo : IsOpenMap Φ := fun U hU ↦ by
    have : Φ '' U = (Φ ∘ π) '' (π ⁻¹' U) := by
      rw [image_comp, image_preimage_eq U hπs]
    rw [this]
    exact hq.isOpenMap _ (hU.preimage hπ)
  have hr (z z' : MilnorJoin G × X) : orbitRel K _ z z' ↔ Φ z = Φ z' := by
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hz ↦ ?_⟩
    · subst hk
      exact Quotient.sound ⟨(k : G), Prod.ext rfl (h.map_smul k z'.2).symm⟩
    · obtain ⟨g, hg⟩ := Quotient.exact hz
      obtain ⟨k, rfl, hk⟩ := h.exists_of_eq g z'.2 z.2 (congrArg Prod.snd hg)
      exact ⟨k, Prod.ext (show (k : G) • z'.1 = z.1 from congrArg Prod.fst hg) hk⟩
  let F : SubgroupSpace K X → Space G Z := Quotient.lift Φ fun z z' hz ↦ (hr z z').1 hz
  have hF : Continuous F := hΦ.quotient_lift _
  have hFb : Function.Bijective F := by
    refine ⟨fun a b hab ↦ ?_, fun w ↦ ?_⟩
    · induction a using Quotient.inductionOn with | _ a
      induction b using Quotient.inductionOn with | _ b
      exact Quotient.sound ((hr a b).2 hab)
    · obtain ⟨p, hp⟩ := hq.surjective w
      exact ⟨Quotient.mk _ (π p), hp⟩
  have hFo : IsOpenMap F := fun U hU ↦ by
    have : F '' U = Φ '' (Quotient.mk (orbitRel K (MilnorJoin G × X)) ⁻¹' U) := by
      refine Eq.trans ?_ (image_image F (Quotient.mk (orbitRel K (MilnorJoin G × X))) _)
      rw [image_preimage_eq U Quotient.mk_surjective]
    rw [this]
    exact hΦo _ (hU.preimage continuous_quotient_mk')
  exact ⟨(Equiv.ofBijective F hFb).toHomeomorphOfContinuousOpen hF hFo, fun _ ↦ rfl⟩

variable [ContinuousSMul K X]

/-- If `G` is a numerable principal `K`-space and `Z` is induced from the `K`-space `X`, then
`EK ×_K X → EG ×_G Z` is a homotopy equivalence. -/
theorem IsInducedSpace.exists_homotopyEquiv {j : C(X, Z)} (h : IsInducedSpace K j)
    (hK : IsNumerablePrincipal K G) :
    ∃ e : ContinuousMap.HomotopyEquiv (Space K X) (Space G Z),
      e.toFun = change (subgroupInclusion K) j h.map_smul := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_subgroupModel (X := X) hK
  obtain ⟨t, ht⟩ := h.exists_homeomorph
  refine ⟨e.trans t.toHomotopyEquiv, ContinuousMap.ext fun z ↦ ?_⟩
  induction z using Quotient.inductionOn with | _ z
  change t (e.toFun (Quotient.mk _ z)) = _
  rw [he]
  exact ht _

/-- The map of Borel pairs `(X_K, A_K) → (Z_G, (G A)_G)` for the `G`-space `Z` induced from the
`K`-space `X`. -/
def IsInducedSpace.inductionPair {j : C(X, Z)} (h : IsInducedSpace K j) (A : SubMulAction K X) :
    pair A ⟶ pair (JoinBorel.inducedSub j A) :=
  changePair A (JoinBorel.inducedSub j A) (subgroupInclusion K) j h.map_smul
    fun _ hx ↦ mem_inducedSub j hx

variable {C : Type*} [Category C] [HasCoproducts.{0} C] [Abelian C] (R : C)
  (k : Type*) [Ring k] [Linear k C] (M : C)

/-- **The induction isomorphism** `H*_G(G ×_K X, G ×_K A) ≅ H*_K(X, A)` (T. tom Dieck,
*Transformation Groups*, III.(1.9)), for a subgroup `K` such that `G` is a numerable principal
`K`-space, and with `G ×_K X` replaced by any `G`-space `Z` induced from `X`. -/
theorem IsInducedSpace.isIso_inductionPair {j : C(X, Z)} (h : IsInducedSpace K j)
    (hK : IsNumerablePrincipal K G) (A : SubMulAction K X) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (h.inductionPair A) n) := by
  obtain ⟨e, he⟩ := h.exists_homotopyEquiv hK
  obtain ⟨e', he'⟩ := (h.inducedSub A).exists_homotopyEquiv hK
  refine TopPair.isIso_singularCohomologyMap_of_forall_isIso _ (fun m ↦ ?_) (fun m ↦ ?_) n
  · have hs : TopPair.Hom.fst (h.inductionPair A) = ofHom e.toFun := (congrArg ofHom he).symm
    rw [hs]
    exact e.isIso_singularCohomologyMap R k M m
  · have hs : TopPair.Hom.snd (h.inductionPair A) = ofHom e'.toFun := (congrArg ofHom he').symm
    rw [hs]
    exact e'.isIso_singularCohomologyMap R k M m

end Induced

end TopComb.JoinBorel
