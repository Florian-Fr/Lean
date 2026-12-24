module

public import TopComb.AdditiveInvariant.PointedClassesLie.OrbitTypeClass

/-!
# Fixed point sets and induction for complexes with finitely generated homology groups

Let `G` be a compact Lie group, `H` a closed subgroup and `WH = NH/H`. Let `𝔄_G` be the class of the
finite-dimensional pointed `G`-complexes `X` with finitely many orbit types for which all groups
`H_n(X^K; ℤ)`, `K` closed, are finitely generated.

* `PointedGSpace.finite_orbitTypes_fixed`: if `X` has finitely many orbit types, all of closed
  subgroups, then so has the `WH`-space `X^H`.
* `PointedGSpace.IsFiniteTypeGComplex.fixed_lie`: `X ↦ X^H` maps `𝔄_G` to `𝔄_{WH}`.
* `PointedGSpace.IsFiniteTypeGComplex.induced_lie`: `Y ↦ G⁺ ∧_{NH} Y` maps the members of `𝔄_{WH}`
  which are free outside the base point to `𝔄_G`.
* `ConeGroup.finiteTypeFixedPointsEquivLie`: `X ↦ X^H` induces an isomorphism from the group of the
  members of `𝔄_G` of the orbit type `(H)` to the group of the free members of `𝔄_{WH}`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction Function

namespace TopComb

namespace PointedGSpace

variable {G : Type} [Group G] [TopologicalSpace G] {H : Subgroup G} {X : PointedGSpace.{0} G}

/-- For a closed subgroup `K` the points of `X^H` of the `G`-orbit type `(K)` have finitely many
`WH`-orbit types. -/
theorem finite_orbitTypeOf_fixed [FiniteFixedOrbits G] (hH : IsClosed (H : Set G))
    {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    {d | ∃ x : (fixedFunctor H).obj X, orbitTypeOf G x.1 = OrbitType.mk K ∧
      orbitTypeOf (NormalizerQuotient H) x = d}.Finite := by
  let T := {x : (fixedFunctor H).obj X // orbitTypeOf G x.1 = OrbitType.mk K}
  have hg : ∀ x : T, ∃ g : G, K.map (MulAut.conj g).toMonoidHom = stabilizer G x.1.1 := fun x ↦
    orbitType_mk_eq_mk_iff.1 x.2.symm
  choose g hg using hg
  have hmem : ∀ (x : T) (a : G), (g x)⁻¹ * a * g x ∈ K ↔ a • (x.1.1 : X) = x.1.1 := by
    intro x a
    rw [← mem_stabilizer_iff, ← hg x, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  have := FiniteFixedOrbits.finite H K hH hK
  let ψ : T → orbitRel.Quotient (Subgroup.normalizer (H : Set G)) (fixedPointsNormalizer H K) :=
    fun x ↦ Quotient.mk _ ⟨(g x : G ⧸ K), (mem_fixedPointsNormalizer_mk_iff _).2 fun h hh ↦
      (hmem x h).2 (x.1.2 ⟨h, hh⟩)⟩
  let t : T → OrbitType (NormalizerQuotient H) := fun x ↦ orbitTypeOf (NormalizerQuotient H) x.1
  have key : ∀ x x', ψ x = ψ x' → t x = t x' := by
    intro x x' hxx
    obtain ⟨n, hn⟩ := Quotient.exact hxx
    have hn' : (((n : G) * g x' : G) : G ⧸ K) = g x := congrArg Subtype.val hn
    have h1 : ((n : G) * g x')⁻¹ * g x ∈ K := QuotientGroup.eq.1 hn'
    have h2 : ∀ a : G, a • (x.1.1 : X) = x.1.1 ↔ a • (n : G) • (x'.1.1 : X) = (n : G) • x'.1.1 := by
      intro a
      rw [← hmem x, ← inv_smul_eq_iff, smul_smul, smul_smul, ← hmem x']
      have he : (g x)⁻¹ * a * g x = (((n : G) * g x')⁻¹ * g x)⁻¹ *
          ((g x')⁻¹ * ((n : G)⁻¹ * a * n) * g x') * (((n : G) * g x')⁻¹ * g x) := by group
      rw [he, K.mul_mem_cancel_right h1, K.mul_mem_cancel_left (K.inv_mem h1), mul_assoc _ a]
    have h3 : stabilizer (NormalizerQuotient H) x.1 =
        stabilizer (NormalizerQuotient H) ((n : NormalizerQuotient H) • x'.1) := by
      ext w
      induction w using QuotientGroup.induction_on with | H m =>
      exact (Subtype.ext_iff (a1 := (m : NormalizerQuotient H) • x.1)).trans
        ((h2 m).trans (Subtype.ext_iff (a1 := (m : NormalizerQuotient H) •
          (n : NormalizerQuotient H) • x'.1) (a2 := (n : NormalizerQuotient H) • x'.1)).symm)
    exact (congrArg OrbitType.mk h3).trans (orbitTypeOf_smul _ _ _)
  have hfin : Finite (range t) := by
    refine Finite.of_injective (fun d : range t ↦ ψ d.2.choose) fun d d' h ↦ Subtype.ext ?_
    exact d.2.choose_spec.symm.trans ((key _ _ h).trans d'.2.choose_spec)
  exact (toFinite (range t)).subset (by rintro d ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)

/-- **Orbit types of fixed point sets**: if the pointed Hausdorff `G`-space `X` has finitely many
orbit types, then the `WH`-space `X^H` has finitely many orbit types. -/
theorem finite_orbitTypes_fixed [FiniteFixedOrbits G] [ContinuousSMul G X] [T2Space X]
    (hH : IsClosed (H : Set G)) (hX : (orbitTypes X).Finite) :
    (orbitTypes ((fixedFunctor H).obj X)).Finite := by
  refine (hX.biUnion fun c hc ↦ ?_ : (⋃ c ∈ orbitTypes X, {d | ∃ x : (fixedFunctor H).obj X,
    orbitTypeOf G x.1 = c ∧ orbitTypeOf (NormalizerQuotient H) x = d}).Finite).subset ?_
  · obtain ⟨x, -, rfl⟩ := hc
    exact finite_orbitTypeOf_fixed hH (isClosed_stabilizer_of_t2 x)
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_iUnion₂.2 ⟨_, ⟨x.1, fun h ↦ hx (Subtype.ext h), rfl⟩, x, rfl, rfl⟩

/-- **For a member `X` of the class of `G` the space `X^H` belongs to the class of `WH`**, for a
closed subgroup `H` of a compact Lie group `G`. -/
theorem IsFiniteTypeGComplex.fixed_lie [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hH : IsClosed (H : Set G))
    (hX : IsFiniteTypeGComplex X) : IsFiniteTypeGComplex ((fixedFunctor H).obj X) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : FiniteFixedOrbits G := .of_isFiniteDimRealLieGroup hG
  have := hX.continuousSMul
  have := t2Space_of_isGComplex hX.isGComplex
  obtain ⟨K, m, hm⟩ := hX.exists_complex
  obtain ⟨M, hM⟩ := exists_complex_fixed (H := H) hH K
  refine ⟨continuousSMul_fixed, ⟨M, m, (hM m).trans
    ((congrArg (Subtype.val ⁻¹' ·) hm).trans preimage_univ)⟩,
      finite_orbitTypes_fixed hH hX.finite_orbitTypes, fun K hK n ↦ ?_⟩
  let L : Subgroup G := (K.comap (QuotientGroup.mk' _)).map (Subgroup.subtype _)
  have hLc : IsClosed (L : Set G) := (Subgroup.isClosed_normalizer hH).isClosedMap_subtype_val _
    (hK.preimage QuotientGroup.continuous_mk)
  have hL : ∀ n : Subgroup.normalizer (H : Set G),
      (n : G) ∈ L ↔ (n : NormalizerQuotient H) ∈ K := by
    intro n
    refine ⟨?_, fun hn ↦ ⟨n, hn, rfl⟩⟩
    rintro ⟨n', hn', he⟩
    obtain rfl := Subtype.ext he
    exact hn'
  refine finite_singH_congr (fixedFixedHomeomorph X K L (fun g hg ↦ ?_) ?_ hL).symm
    (hX.finite_homology L hLc n)
  · refine (hL ⟨g, Subgroup.le_normalizer hg⟩).2 ?_
    have : ((⟨g, Subgroup.le_normalizer hg⟩ : Subgroup.normalizer (H : Set G)) :
        NormalizerQuotient H) = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 hg)
    rw [this]
    exact K.one_mem
  · rintro _ ⟨n, -, rfl⟩
    exact n.2

/-- **For a member `Y` of the class of `WH` with free orbits apart from the base point the space
`G⁺ ∧_{NH} Y` belongs to the class of `G`**, for a closed subgroup `H` of a compact Lie group
`G`. -/
theorem IsFiniteTypeGComplex.induced_lie [IsTopologicalGroup G]
    [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hH : IsClosed (H : Set G))
    {Y : PointedGSpace.{0} (NormalizerQuotient H)} (hY : IsFiniteTypeGComplex Y)
    (hfree : ∀ y : Y, y ≠ Y.pt → orbitTypeOf (NormalizerQuotient H) y = OrbitType.mk ⊥) :
    IsFiniteTypeGComplex ((inducedFunctor H).obj Y) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : FiniteFixedOrbits G := .of_isFiniteDimRealLieGroup hG
  have := hY.continuousSMul
  have := t2Space_of_isGComplex hY.isGComplex
  obtain ⟨K, m, hm⟩ := hY.exists_complex
  obtain ⟨M, hM⟩ := exists_complex_induced hH K
  let Z := (inducedFunctor H).obj Y
  have hcZ : ContinuousSMul G Z := inferInstanceAs (ContinuousSMul G (Collapse (inducedBase Y)))
  have hZ := orbitTypeOf_induced hfree
  have : T2Space Z := t2Space_of_isGComplex ⟨M⟩
  refine ⟨hcZ, ⟨M, m, hM m hm⟩, (finite_singleton (OrbitType.mk H)).subset ?_, fun K _ n ↦ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hZ z hz
  obtain ⟨M', -⟩ := exists_complex_fixed (H := H) hH M
  have hcF : ContinuousSMul (NormalizerQuotient H) ((fixedFunctor H).obj Z) := continuousSMul_fixed
  refine finite_singH_fixedPoints_of_orbitType hG hH Z hZ M'.isGCofibration (fun n ↦ ?_) K n
  have hbot : IsClosed ((⊥ : Subgroup (NormalizerQuotient H)) : Set (NormalizerQuotient H)) := by
    have : IsClosed ((H.subgroupOf (Subgroup.normalizer (H : Set G)) :
        Subgroup (Subgroup.normalizer (H : Set G))) : Set (Subgroup.normalizer (H : Set G))) :=
      hH.preimage continuous_subtype_val
    rw [Subgroup.coe_bot]
    exact isClosed_singleton
  have h := (isFinitelyGeneratedOn_integralFixedPointHomology_iff ⊥ _).1
    ((hY.isFinitelyGeneratedOn hbot).congr (.of_iso (fixedInducedIso hH Y hfree))) n
  exact finite_singH_congr
    { toFun := fun x ↦ x.1
      invFun := fun x ↦ ⟨x, fun w ↦ by
        have hw : (w : NormalizerQuotient H) = 1 := Subgroup.mem_bot.1 w.2
        change (w : NormalizerQuotient H) • x = x
        rw [hw, one_smul]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ } h

end PointedGSpace

section Equivalence

open PointedGSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

/-- **`K(C(H)) ≅ K(C_{WH}(1))`** (T. tom Dieck, *Transformation Groups*, IV (1.34), Exercise 8) for
a closed subgroup `H` of a compact Lie group `G` and the class of the finite-dimensional pointed
complexes with finitely many orbit types and finitely generated homology groups of the fixed point
sets. The isomorphism is induced by `X ↦ X^H`. -/
def ConeGroup.finiteTypeFixedPointsEquivLie {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    ConeGroup (ofType (IsFiniteTypeGComplex (G := G)) (OrbitType.mk H)) ≃+
      ConeGroup (ofType (IsFiniteTypeGComplex (G := NormalizerQuotient H)) (OrbitType.mk ⊥)) :=
  ConeGroup.fixedPointsEquiv hH
    (fun _ hX ↦
      have := hX.1.continuousSMul
      ⟨this, t2Space_of_isGComplex hX.1.isGComplex, hX.2⟩)
    (fun Y hY ↦ by
      have := hY.1.continuousSMul
      have := t2Space_of_isGComplex hY.1.isGComplex
      exact ⟨inferInstance, inferInstance, hY.2⟩)
    (fun _ hX ↦ ⟨hX.1.fixed_lie hG hH, orbitTypeOf_fixed hH hX.2⟩)
    fun _ hY ↦ ⟨hY.1.induced_lie hG hH hY.2, orbitTypeOf_induced hY.2⟩

/-- The isomorphism maps `k(X)` to `k(X^H)`. -/
theorem ConeGroup.finiteTypeFixedPointsEquivLie_univ {H : Subgroup G} (hH : IsClosed (H : Set G))
    (X : (ofType (IsFiniteTypeGComplex (G := G)) (OrbitType.mk H)).FullSubcategory) :
    finiteTypeFixedPointsEquivLie hG hH ((univ _).k X) =
      (univ (ofType (IsFiniteTypeGComplex (G := NormalizerQuotient H)) (OrbitType.mk ⊥))).k
        ⟨(fixedFunctor H).obj X.obj, X.property.1.fixed_lie hG hH,
          orbitTypeOf_fixed hH X.property.2⟩ :=
  ConeGroup.fixedPointsEquiv_univ hH _ _ _ _ X

end Equivalence

end TopComb
