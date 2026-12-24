module

public import TopComb.BurnsideRingLie.InducedRetracts
public import TopComb.BurnsideRing.Functoriality
public import TopComb.TransformationGroups.InductionFormulas

/-!
# Homomorphisms between Burnside rings of compact Lie groups

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), pp. 243–244. Let `G` be a compact Lie
group.

* `LieBurnsideRing.res α` ((2.12)): a continuous homomorphism `α : G₁ → G₂` induces the ring
  homomorphism `α^* : A(G₂) → A(G₁)`, `[X] ↦ [res_α X]`;
* `LieBurnsideRing.weylFixed H` ((2.13)): the ring homomorphism `A(G) → A(WH)`, `[X] ↦ [X^H]`;
* `LieBurnsideRing.ind H` ((2.14)): the additive homomorphism `e_H^G : A(H) → A(G)`,
  `[X] ↦ [G ×_H X]`, with `mark_ind`, `χ((G ×_H X)^K) = ∑ χ(X^{g⁻¹Kg ∩ H})`, the sum over
  `gH ∈ (G/H)^K`, for `(K) ∈ φ(G)`, and `ind_eq_zero`: `e_H^G = 0` if `WH` is infinite.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

universe u

namespace TopComb

open Cech

/-! ### Closed subgroups and their Weyl groups as compact Lie groups -/

section Instances

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G]

/-- The normalizer of a closed subgroup of a compact group is compact. -/
instance compactSpace_normalizer_subgroupSpace (H : SubgroupSpace G) :
    CompactSpace (Subgroup.normalizer (H.toSubgroup : Set G)) :=
  isCompact_iff_compactSpace.1 (Subgroup.isClosed_normalizer H.isClosed).isCompact

/-- The Weyl group of a closed subgroup of a compact group is compact. -/
instance compactSpace_weylGroup_subgroupSpace (H : SubgroupSpace G) :
    CompactSpace (NormalizerQuotient H.toSubgroup) :=
  inferInstanceAs (CompactSpace (Subgroup.normalizer (H.toSubgroup : Set G) ⧸ _))

variable [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

omit [IsTopologicalGroup G] in
/-- A closed subgroup of a compact Lie group is a Lie group. -/
instance fact_isFiniteDimRealLieGroup_subgroupSpace (H : SubgroupSpace G) :
    Fact (TopologicalGroup.IsFiniteDimRealLieGroup H.toSubgroup) :=
  ⟨isFiniteDimRealLieGroup_subgroup_of_isClosed hG.out _ H.isClosed⟩

/-- The Weyl group of a closed subgroup of a compact Lie group is a Lie group. -/
instance fact_isFiniteDimRealLieGroup_weylGroup (H : SubgroupSpace G) :
    Fact (TopologicalGroup.IsFiniteDimRealLieGroup (NormalizerQuotient H.toSubgroup)) :=
  ⟨isFiniteDimRealLieGroup_quotient (isFiniteDimRealLieGroup_subgroup_of_isClosed hG.out _
    (Subgroup.isClosed_normalizer H.isClosed_toSubgroup))
    (H.isClosed_toSubgroup.preimage continuous_subtype_val)⟩

/-- The Weyl group of a closed subgroup of a compact Lie group is a Hausdorff space. -/
instance t2Space_weylGroup_subgroupSpace (H : SubgroupSpace G) :
    T2Space (NormalizerQuotient H.toSubgroup) :=
  (fact_isFiniteDimRealLieGroup_weylGroup H).out.t2Space

end Instances

namespace LieBurnsideRing

attribute [local instance] finiteFixedOrbits_of_fact

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]
  {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G']
  [T2Space G'] [hG' : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G')]

/-! ### Ring homomorphisms given by fixed point sets -/

/-- **Ring homomorphisms given by functors on compact `G`-ENRs**: let `X ↦ F(X)` assign a compact
`G'`-ENR to each compact `G`-ENR and `K ↦ c(K)` a closed subgroup of `G` to each closed subgroup of
`G'` such that `χ(F(X)^K) = χ(X^{c(K)})`. Then `[X] ↦ [F(X)]` is a well-defined ring homomorphism
`A(G) → A(G')`. -/
def ringHomOfFixedPoints (F : CompactGENR G → CompactGENR G')
    (c : SubgroupSpace G' → SubgroupSpace G)
    (h : ∀ X K, fixedEulerChar K.toSubgroup (F X) = fixedEulerChar (c K).toSubgroup X) :
    LieBurnsideRing G →+* LieBurnsideRing G' :=
  have key : ∀ x K, mark K (ofGENR (F (Function.surjInv ofGENR_surjective x))) = mark (c K) x :=
    fun x K => by
      rw [mark_ofGENR, h, ← mark_ofGENR, Function.surjInv_eq ofGENR_surjective]
  { toFun := fun x => ofGENR (F (Function.surjInv ofGENR_surjective x))
    map_one' := ext_mark fun K => by rw [key, map_one, map_one]
    map_mul' := fun x y => ext_mark fun K => by rw [key, map_mul, map_mul, key, key]
    map_zero' := ext_mark fun K => by rw [key, map_zero, map_zero]
    map_add' := fun x y => ext_mark fun K => by rw [key, map_add, map_add, key, key] }

/-- `φ_K` of the image of `x` is `φ_{c(K)}(x)`. -/
theorem mark_ringHomOfFixedPoints (F : CompactGENR G → CompactGENR G')
    (c : SubgroupSpace G' → SubgroupSpace G)
    (h : ∀ X K, fixedEulerChar K.toSubgroup (F X) = fixedEulerChar (c K).toSubgroup X)
    (K : SubgroupSpace G') (x : LieBurnsideRing G) :
    mark K (ringHomOfFixedPoints F c h x) = mark (c K) x := by
  change mark K (ofGENR (F (Function.surjInv ofGENR_surjective x))) = mark (c K) x
  rw [mark_ofGENR, h, ← mark_ofGENR, Function.surjInv_eq ofGENR_surjective]

/-- The ring homomorphism maps `[X]` to `[F(X)]`. -/
theorem ringHomOfFixedPoints_ofGENR (F : CompactGENR G → CompactGENR G')
    (c : SubgroupSpace G' → SubgroupSpace G)
    (h : ∀ X K, fixedEulerChar K.toSubgroup (F X) = fixedEulerChar (c K).toSubgroup X)
    (X : CompactGENR G) : ringHomOfFixedPoints F c h (ofGENR X) = ofGENR (F X) :=
  ext_mark fun K => by
    rw [mark_ringHomOfFixedPoints, mark_ofGENR, mark_ofGENR, h]

/-! ### Restriction along a homomorphism -/

section Res

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] hG [IsTopologicalGroup G']
  [CompactSpace G'] [T2Space G'] hG'

/-- **The `G₁`-space `res_α X`** for a continuous homomorphism `α : G₁ → G₂` and a compact `G₂`-ENR
`X`: the space `X` with the action `g x = α(g) x`. -/
def _root_.TopComb.CompactGENR.res (α : G' →* G) (hα : Continuous α) (X : CompactGENR G) :
    CompactGENR G' :=
  let _ : MulAction G' X := MulAction.compHom X α
  ⟨X, X.isGENR.of_monoidHom α hα fun _ _ => rfl⟩

/-- `(res_α X)^K = X^{α(K)}`. -/
theorem _root_.TopComb.CompactGENR.fixedEulerChar_res (α : G' →* G) (hα : Continuous α)
    (X : CompactGENR G) (K : Subgroup G') :
    fixedEulerChar K (X.res α hα) = fixedEulerChar (K.map α) X := by
  refine eulerChar_eq_of_homeomorph (Homeomorph.setCongr (X := X) ?_) preimage_empty
  ext x
  constructor
  · rintro hx _ ⟨k, hk, rfl⟩
    exact hx k hk
  · exact fun hx k hk => hx (α k) ⟨k, hk, rfl⟩

end Res

/-- **The Burnside ring is a contravariant functor** (tom Dieck, *Transformation Groups*, display
IV.(2.12) (p. 243)): a continuous homomorphism `α : G₁ → G₂` of compact Lie groups induces the ring
homomorphism `α^* : A(G₂) → A(G₁)`, `[X] ↦ [res_α X]`. -/
def res (α : G' →* G) (hα : Continuous α) : LieBurnsideRing G →+* LieBurnsideRing G' :=
  ringHomOfFixedPoints (CompactGENR.res α hα)
    (fun K => .mk (K.toSubgroup.map α) (K.isClosed.isCompact.image hα).isClosed)
    fun X K => X.fixedEulerChar_res α hα K.toSubgroup

/-- `α^*[X] = [res_α X]`. -/
theorem res_ofGENR (α : G' →* G) (hα : Continuous α) (X : CompactGENR G) :
    res α hα (ofGENR X) = ofGENR (X.res α hα) := ringHomOfFixedPoints_ofGENR _ _ _ X

/-- `φ_K(α^* x) = φ_{α(K)}(x)`. -/
theorem mark_res (α : G' →* G) (hα : Continuous α) (K : SubgroupSpace G') (x : LieBurnsideRing G) :
    mark K (res α hα x) =
      mark (.mk (K.toSubgroup.map α) (K.isClosed.isCompact.image hα).isClosed) x :=
  mark_ringHomOfFixedPoints _ _ _ K x

/-- `id^* = id`. -/
theorem res_id : res (MonoidHom.id G) continuous_id = RingHom.id (LieBurnsideRing G) :=
  RingHom.ext fun x => ext_mark fun K => by
    rw [mark_res]
    exact congrArg (fun L => mark L x) (SubgroupSpace.toSubgroup_injective (Subgroup.map_id _))

/-- `(α ∘ β)^* = β^* ∘ α^*`. -/
theorem res_comp {G'' : Type} [Group G''] [TopologicalSpace G''] [IsTopologicalGroup G'']
    [CompactSpace G''] [T2Space G''] [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G'')]
    (α : G' →* G) (hα : Continuous α) (β : G'' →* G') (hβ : Continuous β) :
    res (α.comp β) (hα.comp hβ) = (res β hβ).comp (res α hα) :=
  RingHom.ext fun x => ext_mark fun K => by
    rw [RingHom.comp_apply, mark_res, mark_res, mark_res]
    exact congrArg (fun L => mark L x)
      (SubgroupSpace.toSubgroup_injective (Subgroup.map_map _ _ _).symm)

/-! ### Fixed point sets as `WH`-spaces -/

section Weyl

/-- **The `WH`-space `X^H`** for a closed subgroup `H` of `G` and a compact `G`-ENR `X`. -/
def _root_.TopComb.CompactGENR.weylFixed (H : SubgroupSpace G) (X : CompactGENR G) :
    CompactGENR (NormalizerQuotient H.toSubgroup) :=
  have := X.isGENR.continuousSMul
  have := X.isGENR.isENR.metrizableSpace
  { carrier := fixedSubMulAction H.toSubgroup X
    compact := isCompact_iff_compactSpace.1
      (isClosed_fixedSubMulAction (H := H.toSubgroup) (X := X)).isCompact
    isGENR := X.isGENR.fixedPoints_weyl hG.out H.isClosed_toSubgroup }

/-- The preimage in `NH ⊆ G` of a closed subgroup of `WH = NH/H`. -/
def weylPreimageSpace (H : SubgroupSpace G)
    (K : SubgroupSpace (NormalizerQuotient H.toSubgroup)) : SubgroupSpace G :=
  .mk (weylPreimage H.toSubgroup K.toSubgroup) (by
    rw [weylPreimage, Subgroup.coe_map]
    have h := Subgroup.isClosed_normalizer H.isClosed_toSubgroup
    exact h.isClosedEmbedding_subtypeVal.isClosedMap _
      (K.isClosed_toSubgroup.preimage continuous_quotient_mk'))

omit [T2Space G] in
/-- `(X^H)^{K/H} = X^K` for `H ⊴ K`. -/
theorem _root_.TopComb.CompactGENR.fixedEulerChar_weylFixed (H : SubgroupSpace G)
    (X : CompactGENR G) (K : SubgroupSpace (NormalizerQuotient H.toSubgroup)) :
    fixedEulerChar K.toSubgroup (X.weylFixed H) =
      fixedEulerChar (weylPreimageSpace H K).toSubgroup X := by
  have hle : ∀ x : X, (∀ g ∈ (weylPreimageSpace H K).toSubgroup, g • x = x) →
      ∀ h ∈ H.toSubgroup, h • x = x := fun x hx h hh => hx h (le_weylPreimage _ _ hh)
  let e : fixedSubMulAction K.toSubgroup (fixedSubMulAction H.toSubgroup X) ≃ₜ
      fixedSubMulAction (weylPreimageSpace H K).toSubgroup X :=
    { toFun := fun x => ⟨x.1.1, by
        rintro _ ⟨n, hn, rfl⟩
        exact congrArg Subtype.val (x.2 n hn)⟩
      invFun := fun x => ⟨⟨x.1, hle _ x.2⟩, fun k hk => by
        induction k using QuotientGroup.induction_on with | H n => ?_
        exact Subtype.ext (x.2 n ⟨n, hk, rfl⟩)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact eulerChar_eq_of_homeomorph e preimage_empty

/-- **The homomorphism `φ̃_H : A(G) → A(WH)`** (tom Dieck, *Transformation Groups*, display
IV.(2.13) (p. 243)): the ring homomorphism `[X] ↦ [X^H]`, where `X^H` is considered as a
`WH`-space. -/
def weylFixed (H : SubgroupSpace G) :
    LieBurnsideRing G →+* LieBurnsideRing (NormalizerQuotient H.toSubgroup) :=
  ringHomOfFixedPoints (CompactGENR.weylFixed H) (weylPreimageSpace H)
    (CompactGENR.fixedEulerChar_weylFixed H)

/-- `φ̃_H[X] = [X^H]`. -/
theorem weylFixed_ofGENR (H : SubgroupSpace G) (X : CompactGENR G) :
    weylFixed H (ofGENR X) = ofGENR (X.weylFixed H) := ringHomOfFixedPoints_ofGENR _ _ _ X

/-- `φ_{K/H}(φ̃_H x) = φ_K(x)` for `H ⊴ K`. -/
theorem mark_weylFixed (H : SubgroupSpace G) (K : SubgroupSpace (NormalizerQuotient H.toSubgroup))
    (x : LieBurnsideRing G) : mark K (weylFixed H x) = mark (weylPreimageSpace H K) x :=
  mark_ringHomOfFixedPoints _ _ _ K x

end Weyl

/-! ### Induction -/

section Ind

/-- **Spaces over a finite set**: `χ(T) = ∑_e χ(π⁻¹(e))` for a compact Euclidean neighbourhood
retract `T` and a continuous map `π : T → E` to a finite discrete space. -/
theorem _root_.TopComb.IsENR.eulerChar_eq_finsum_fiber {T E : Type u} [TopologicalSpace T]
    [CompactSpace T] (hT : IsENR T) [TopologicalSpace E] [T2Space E] [Finite E] {π : T → E}
    (hπ : Continuous π) : eulerChar T ∅ = ∑ᶠ e, eulerChar ↥(π ⁻¹' {e}) ∅ := by
  classical
  have := Fintype.ofFinite E
  have := hT.metrizableSpace
  have hfg : ∀ s : Set E, CohomologyFG ↥(π ⁻¹' s) ∅ intCoeff.{u} := fun s =>
    have : CompactSpace ↥(π ⁻¹' s) :=
      isCompact_iff_compactSpace.1 (s.toFinite.isClosed.preimage hπ).isCompact
    (hT.of_isOpen ((isOpen_discrete s).preimage hπ)).cohomologyFG
  have key : ∀ s : Finset E,
      eulerChar ↥(π ⁻¹' (s : Set E)) ∅ = ∑ e ∈ s, eulerChar ↥(π ⁻¹' {e}) ∅ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : IsEmpty ↥(π ⁻¹' ((∅ : Finset E) : Set E)) := ⟨fun x => by simpa using x.2⟩
      rw [Finset.sum_empty, eulerChar_of_isEmpty]
    | insert a s ha ih =>
      have h := eulerChar_union_add_inter (P := π ⁻¹' {a}) (Q := π ⁻¹' (s : Set E))
        ((toFinite _).isClosed.preimage hπ) ((toFinite _).isClosed.preimage hπ) (hfg _) (hfg _)
        (by rw [← preimage_inter]; exact hfg _) (by rw [← preimage_union]; exact hfg _)
      have : IsEmpty ↥(π ⁻¹' {a} ∩ π ⁻¹' (s : Set E)) :=
        ⟨fun x => ha (by simpa [show π x = a from x.2.1] using x.2.2)⟩
      rw [eulerChar_of_isEmpty ↥(π ⁻¹' {a} ∩ π ⁻¹' (s : Set E)), add_zero, ih] at h
      rw [Finset.sum_insert ha, ← h, Finset.coe_insert, insert_eq, preimage_union]
  have h := key Finset.univ
  rw [Finset.coe_univ, preimage_univ] at h
  rw [finsum_eq_sum_of_fintype, ← h]
  exact (eulerChar_eq_of_homeomorph (Homeomorph.Set.univ T) preimage_empty).symm

omit [T2Space G] in
/-- **The `G`-space `G ×_H X`** for a closed subgroup `H` of `G` and a compact `H`-ENR `X`. -/
def _root_.TopComb.CompactGENR.ind (H : SubgroupSpace G) (X : CompactGENR H.toSubgroup) :
    CompactGENR G :=
  ⟨TwistedProduct H.toSubgroup X, X.isGENR.twistedProduct hG.out H.isClosed_toSubgroup⟩

/-- The map `(G ×_H X)^K → (G/H)^K` with `[g, x] ↦ gH`. -/
def _root_.TopComb.CompactGENR.indProj (H : SubgroupSpace G) (X : CompactGENR H.toSubgroup)
    (K : SubgroupSpace G) (z : fixedSubMulAction K.toSubgroup (TwistedProduct H.toSubgroup X)) :
    fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup) :=
  ⟨TwistedProduct.twistedProj (z : TwistedProduct H.toSubgroup X), fun k hk => by
    rw [← TwistedProduct.twistedProj_smul]
    exact congrArg _ (z.2 k hk)⟩

omit [T2Space G] in
/-- **The fibre of `(G ×_H X)^K → (G/H)^K` over `gH`** (tom Dieck, *Transformation Groups*, proof of
Proposition IV.(2.14) (p. 244)) is homeomorphic to `X^{g⁻¹Kg ∩ H}`. -/
theorem _root_.TopComb.CompactGENR.eulerChar_fiber_ind (H : SubgroupSpace G)
    (X : CompactGENR H.toSubgroup) (K : SubgroupSpace G)
    (q : fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup)) :
    eulerChar ↥(X.indProj H K ⁻¹' {q}) ∅ =
      fixedEulerChar (H.restrict ((q : G ⧸ H.toSubgroup).out⁻¹ • K)).toSubgroup X := by
  have := X.isGENR.continuousSMul
  have := X.isGENR.isENR.metrizableSpace
  have hI := X.isGENR.twistedProduct hG.out H.isClosed_toSubgroup
  have := hI.isENR.metrizableSpace
  obtain ⟨q, hq⟩ := q
  set g : G := q.out with hg
  have hgq : (g : G ⧸ H.toSubgroup) = q := QuotientGroup.out_eq' q
  have hgK : ∀ k ∈ K.toSubgroup, g⁻¹ * k * g ∈ H.toSubgroup := fun k hk =>
    (mem_fixedSubMulAction_mk_iff g).1 (hgq.symm ▸ hq) k hk
  have hmem : ∀ k ∈ K.toSubgroup, ∀ x : X, k • (TwistedProduct.mk g x :
      TwistedProduct H.toSubgroup X) = TwistedProduct.mk g x ↔
        ∃ h : k ∈ K.toSubgroup, (⟨g⁻¹ * k * g, hgK k h⟩ : H.toSubgroup) • x = x := by
    intro k hk x
    have : k * g = g * ((⟨g⁻¹ * k * g, hgK k hk⟩ : H.toSubgroup) : G) := by
      simp [mul_assoc]
    rw [TwistedProduct.smul_mk, this, TwistedProduct.mk_mul_smul, TwistedProduct.mk_eq_mk_iff]
    constructor
    · rintro ⟨h, hh, hx⟩
      have h1 : h = 1 := Subtype.ext (by simpa using hh)
      exact ⟨hk, by rwa [h1, one_smul] at hx⟩
    · rintro ⟨_, hx⟩
      exact ⟨1, by simp, by rw [hx, one_smul]⟩
  let f : fixedSubMulAction (H.restrict (g⁻¹ • K)).toSubgroup X →
      ↥(X.indProj H K ⁻¹' {⟨q, hq⟩}) := fun x =>
    ⟨⟨TwistedProduct.mk g x.1, fun k hk => (hmem k hk x.1).2 ⟨hk, x.2 _ ⟨k, hk, by
      change g⁻¹ * k * (g⁻¹)⁻¹ = g⁻¹ * k * g
      rw [inv_inv]⟩⟩⟩, Subtype.ext ((TwistedProduct.twistedProj_mk g x.1).trans hgq)⟩
  have hfc : Continuous f := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact TwistedProduct.continuous_mk'.comp (continuous_const.prodMk continuous_subtype_val)
  have hfb : Function.Bijective f := by
    constructor
    · intro x y hxy
      have h : (TwistedProduct.mk g x.1 : TwistedProduct H.toSubgroup X) = .mk g y.1 :=
        congrArg (fun z => z.1.1) hxy
      obtain ⟨h, hh, hx⟩ := TwistedProduct.mk_eq_mk_iff.1 h
      have h1 : h = 1 := Subtype.ext (by simpa using hh)
      exact Subtype.ext (by rw [hx, h1, one_smul])
    · rintro ⟨⟨z, hz⟩, hzq⟩
      obtain ⟨a, x, rfl⟩ := TwistedProduct.mk_surjective z
      have ha : (g : G ⧸ H.toSubgroup) = (a : G ⧸ H.toSubgroup) := hgq.trans
        ((congrArg Subtype.val hzq).symm.trans (TwistedProduct.twistedProj_mk a x))
      let h : H.toSubgroup := ⟨g⁻¹ * a, QuotientGroup.eq.1 ha⟩
      have hx : (TwistedProduct.mk g (h • x) : TwistedProduct H.toSubgroup X) = .mk a x := by
        rw [← TwistedProduct.mk_mul_smul]
        congr 1
        exact mul_inv_cancel_left g a
      refine ⟨⟨h • x, ?_⟩, Subtype.ext (Subtype.ext hx)⟩
      rintro ⟨_, _⟩ ⟨k, hk, rfl⟩
      obtain ⟨_, h'⟩ := (hmem k hk (h • x)).1 (by rw [hx]; exact hz k hk)
      refine Eq.trans (congrArg (· • h • x) (Subtype.ext ?_)) h'
      change g⁻¹ * k * (g⁻¹)⁻¹ = g⁻¹ * k * g
      rw [inv_inv]
  have : CompactSpace (fixedSubMulAction (H.restrict (g⁻¹ • K)).toSubgroup X) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction
      (H := (H.restrict (g⁻¹ • K)).toSubgroup) (X := X)).isCompact
  let e := (Equiv.ofBijective f hfb).toHomeomorphOfIsInducing
    (hfc.isClosedEmbedding hfb.1).isInducing
  exact (eulerChar_eq_of_homeomorph e preimage_empty).symm

omit [T2Space G] in
/-- **The Euler characteristics of `(G ×_H X)^K`** (tom Dieck, *Transformation Groups*, proof of
Proposition IV.(2.14) (p. 244)): for `(K) ∈ φ(G)`,
`χ((G ×_H X)^K) = ∑ χ(X^{g⁻¹Kg ∩ H})`, the sum over the finite set of `gH ∈ (G/H)^K`. -/
theorem _root_.TopComb.CompactGENR.fixedEulerChar_ind (H : SubgroupSpace G)
    (X : CompactGENR H.toSubgroup) (K : SubgroupSpace G)
    (hK : Finite (NormalizerQuotient K.toSubgroup)) :
    fixedEulerChar K.toSubgroup (X.ind H) =
      ∑ᶠ q : fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup),
        fixedEulerChar (H.restrict ((q : G ⧸ H.toSubgroup).out⁻¹ • K)).toSubgroup X := by
  have := (X.ind H).isGENR.continuousSMul
  have := (X.ind H).isGENR.isENR.metrizableSpace
  have : IsClosed (H.toSubgroup : Set G) := H.isClosed_toSubgroup
  have := finite_fixedSubMulAction_quotient hG.out K hK H.isClosed_toSubgroup
  have : CompactSpace (fixedSubMulAction K.toSubgroup (X.ind H)) :=
    isCompact_iff_compactSpace.1
      (isClosed_fixedSubMulAction (H := K.toSubgroup) (X := X.ind H)).isCompact
  have hπ : Continuous (X.indProj H K) :=
    (TwistedProduct.continuous_twistedProj.comp continuous_subtype_val).subtype_mk _
  exact (((X.ind H).isGENR.fixedPoints K.toSubgroup).isENR.eulerChar_eq_finsum_fiber hπ).trans
    (finsum_congr fun q => X.eulerChar_fiber_ind H K q)

/-- The elements of `A(G)` are determined by the numbers `φ_K(x)`, `(K) ∈ φ(G)`. -/
theorem ext_mark_finite {x y : LieBurnsideRing G}
    (h : ∀ K : SubgroupSpace G, Finite (NormalizerQuotient K.toSubgroup) → mark K x = mark K y) :
    x = y := by
  refine ghost_injective G (LocallyConstant.ext fun c => ?_)
  have := h c.1.rep (finite_normalizerQuotient_rep c)
  rw [mark_apply, mark_apply, c.1.mk_rep] at this
  exact this

/-- **Induction** (tom Dieck, *Transformation Groups*, Proposition IV.(2.14) (p. 243)): for a closed
subgroup `H` of the compact Lie group `G`, the additive homomorphism `e_H^G : A(H) → A(G)`,
`[X] ↦ [G ×_H X]`. -/
def ind (H : SubgroupSpace G) : LieBurnsideRing H.toSubgroup →+ LieBurnsideRing G :=
  AddMonoidHom.mk' (fun x => ofGENR ((Function.surjInv ofGENR_surjective x).ind H)) fun x y =>
    ext_mark_finite fun K hK => by
      have := finite_fixedSubMulAction_quotient hG.out K hK H.isClosed_toSubgroup
      rw [map_add, mark_ofGENR, mark_ofGENR, mark_ofGENR, CompactGENR.fixedEulerChar_ind H _ K hK,
        CompactGENR.fixedEulerChar_ind H _ K hK, CompactGENR.fixedEulerChar_ind H _ K hK,
        ← finsum_add_distrib (toFinite _) (toFinite _)]
      refine finsum_congr fun q => ?_
      simp only [← mark_ofGENR, Function.surjInv_eq ofGENR_surjective, map_add]

/-- **The marks of induced elements** (tom Dieck, *Transformation Groups*, proof of Proposition
IV.(2.14) (p. 244)): for `(K) ∈ φ(G)`, `φ_K(e_H^G x) = ∑ φ_{g⁻¹Kg ∩ H}(x)`, the sum over
`gH ∈ (G/H)^K`. -/
theorem mark_ind (H K : SubgroupSpace G) (hK : Finite (NormalizerQuotient K.toSubgroup))
    (x : LieBurnsideRing H.toSubgroup) :
    mark K (ind H x) = ∑ᶠ q : fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup),
      mark (H.restrict ((q : G ⧸ H.toSubgroup).out⁻¹ • K)) x := by
  change mark K (ofGENR ((Function.surjInv ofGENR_surjective x).ind H)) = _
  rw [mark_ofGENR, CompactGENR.fixedEulerChar_ind H _ K hK]
  refine finsum_congr fun q => ?_
  rw [← mark_ofGENR, Function.surjInv_eq ofGENR_surjective]

/-- `e_H^G[X] = [G ×_H X]`. -/
theorem ind_ofGENR (H : SubgroupSpace G) (X : CompactGENR H.toSubgroup) :
    ind H (ofGENR X) = ofGENR (X.ind H) :=
  ext_mark_finite fun K hK => by
    rw [mark_ind H K hK, mark_ofGENR, CompactGENR.fixedEulerChar_ind H _ K hK]
    rfl

/-- **Induction from subgroups with infinite Weyl group** (tom Dieck, *Transformation Groups*,
Proposition IV.(2.14) (p. 243)): if `WH` is infinite, then `e_H^G = 0`. -/
theorem ind_eq_zero (H : SubgroupSpace G) (hH : Infinite (NormalizerQuotient H.toSubgroup)) :
    ind H = 0 := by
  refine AddMonoidHom.ext fun x => ext_mark_finite fun K hK => ?_
  have hfin := finite_fixedSubMulAction_quotient hG.out K hK H.isClosed_toSubgroup
  have : IsClosed (H.toSubgroup : Set G) := H.isClosed_toSubgroup
  have h := mark_orbit H K
  rw [orbit_eq_zero hH, map_zero, fixedEulerChar_eq_card, eq_comm, Nat.cast_eq_zero] at h
  have : IsEmpty (fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup)) := Finite.card_eq_zero_iff.1 h
  rw [mark_ind H K hK, finsum_of_isEmpty, AddMonoidHom.zero_apply, map_zero]

end Ind

end LieBurnsideRing

end TopComb
