module

public import TopComb.EulerCharacteristicBundles.BundleFormula
public import TopComb.EulerCharacteristic.ProductInvariant
public import TopComb.LieGroups.Finiteness.QuotientLieGroup

@[expose] public section

/-!
# The actions of `NH/H` on fixed point sets

Let `H` and `K` be closed subgroups of a compact Lie group `G` and let `W = NH/H`.

* `IsGENR.fixedPoints_normalizerQuotient`: the fixed point set `Y^H` of a `G`-ENR `Y` is a `W`-ENR.
* `orbitFactorAction`: for a `G`-space `X`, the group `W` acts on `(X × G/H)^K/NK` through right
  translations of `G/H`.
* `orbitFactorProdAction`: the action of `NK × W` on `(X × G/H)^K` that combines the action of `NK`
  with the right translations; for a `G`-ENR `X` the space `(X × G/H)^K` is a `(NK × W)`-ENR
  (`IsGENR.isGENR_orbitFactorProd`).
-/

noncomputable section

open Set Topology CategoryTheory MulAction
open scoped Pointwise

universe u

namespace TopComb

open Cech

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- **Fixed point sets as spaces over `NH/H`**: the fixed point set `Y^H` of a `G`-ENR `Y` is an
`NH/H`-ENR. -/
theorem IsGENR.fixedPoints_normalizerQuotient {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    (h : IsGENR G Y) (H : Subgroup G) :
    IsGENR (NormalizerQuotient H) (fixedSubMulAction H Y) := by
  rcases isEmpty_or_nonempty (fixedSubMulAction H Y) with hF | ⟨⟨x₀⟩⟩
  · exact Or.inl hF
  rcases h with h | ⟨m, ρ, e, N, r, hρ, he, heG, hN, heN, hNG, hr, hre, hrG⟩
  · exact (h.false x₀).elim
  classical
  obtain ⟨j, hj, hjG, V, hV, hjV, hVG, R, hR, hRG⟩ := exists_fixed_equivariant_retraction ρ H he heG
    hN heN hNG ⟨fun v ↦ r v, hr.domRestrict⟩ hre (fun g v ↦ hrG g v v.2)
  refine Or.inr ⟨_, normalizerQuotientFixedHom ρ H, j, V,
    fun v ↦ if hv : v ∈ V then R ⟨v, hv⟩ else x₀,
    continuous_normalizerQuotientFixedHom ρ H hρ, hj,
    fun g y ↦ hjG g y, hV, hjV,
    fun g v hv ↦ hVG g v hv, ?_, fun y ↦ ?_, fun g v hv ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert R.continuous using 1
    exact funext fun v ↦ dite_eq_left v.2
  · exact (dite_eq_left (hjV (mem_range_self y))).trans (hR y)
  · have h1 : orthogonalOp (normalizerQuotientFixedHom ρ H) g v ∈ V := hVG g v hv
    have h2 : (fun v ↦ if hv : v ∈ V then R ⟨v, hv⟩ else x₀) v = R ⟨v, hv⟩ := dite_eq_left hv
    rw [h2]
    exact (dite_eq_left h1).trans (hRG g ⟨v, hv⟩)

section Actions

variable (H K : Subgroup G) (X : Type u) [MulAction G X]

omit [TopologicalSpace G]

/-- **The group `NH/H` acts on `(X × G/H)^K/NK`** by right translations of the factor `G/H`. -/
@[implicit_reducible]
def orbitFactorAction :
    MulAction (NormalizerQuotient H) (orbitRel.Quotient (Subgroup.normalizer (K : Set G))
      (fixedSubMulAction K (X × G ⧸ H))) where
  smul w := Quotient.map (fun z : fixedSubMulAction K (X × G ⧸ H) =>
    ⟨((z : X × G ⧸ H).1, w • (z : X × G ⧸ H).2), fun k hk =>
      Prod.ext (congrArg Prod.fst (z.2 k hk) : k • (z : X × G ⧸ H).1 = (z : X × G ⧸ H).1) (by
        change k • w • (z : X × G ⧸ H).2 = w • (z : X × G ⧸ H).2
        rw [smul_comm, show k • (z : X × G ⧸ H).2 = _ from congrArg Prod.snd (z.2 k hk)])⟩) (by
      rintro _ z ⟨m, rfl⟩
      exact ⟨m, Subtype.ext (Prod.ext rfl (smul_comm (m : G) w (z : X × G ⧸ H).2))⟩)
  one_smul e := by
    induction e using Quotient.inductionOn with | h z => ?_
    exact congrArg (Quotient.mk _) (Subtype.ext (Prod.ext rfl
      (one_smul (NormalizerQuotient H) (z : X × G ⧸ H).2)))
  mul_smul v w e := by
    induction e using Quotient.inductionOn with | h z => ?_
    exact congrArg (Quotient.mk _) (Subtype.ext (Prod.ext rfl (mul_smul v w (z : X × G ⧸ H).2)))

/-- **The action of `NK × NH/H` on `(X × G/H)^K`**: the normalizer of `K` acts diagonally and `NH/H`
by right translations of the factor `G/H`. -/
@[implicit_reducible]
def orbitFactorProdAction :
    MulAction (Subgroup.normalizer (K : Set G) × NormalizerQuotient H)
      (fixedSubMulAction K (X × G ⧸ H)) where
  smul p z := p.1 • ⟨((z : X × G ⧸ H).1, p.2 • (z : X × G ⧸ H).2), fun k hk =>
      Prod.ext (congrArg Prod.fst (z.2 k hk) : k • (z : X × G ⧸ H).1 = (z : X × G ⧸ H).1) (by
        change k • p.2 • (z : X × G ⧸ H).2 = p.2 • (z : X × G ⧸ H).2
        rw [smul_comm, show k • (z : X × G ⧸ H).2 = _ from congrArg Prod.snd (z.2 k hk)])⟩
  one_smul z := Subtype.ext (Prod.ext (one_smul G (z : X × G ⧸ H).1)
    ((one_smul G _).trans (one_smul (NormalizerQuotient H) (z : X × G ⧸ H).2)))
  mul_smul p q z := Subtype.ext (Prod.ext (mul_smul (p.1 : G) (q.1 : G) (z : X × G ⧸ H).1) (by
    change ((p.1 * q.1 : Subgroup.normalizer (K : Set G)) : G) • (p.2 * q.2) • (z : X × G ⧸ H).2 =
      (p.1 : G) • p.2 • (q.1 : G) • q.2 • (z : X × G ⧸ H).2
    rw [Subgroup.coe_mul, mul_smul, mul_smul, ← smul_comm (q.1 : G) p.2]))

end Actions

section Retract

variable {H K : Subgroup G} {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- **`(X × G/H)^K` is an equivariant Euclidean neighbourhood retract for `NK × NH/H`**, if `X` is a
`G`-ENR and `H` is closed. -/
theorem IsGENR.isGENR_orbitFactorProd [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsGENR G X)
    (hH : IsClosed (H : Set G)) :
    letI := orbitFactorProdAction H K X
    IsGENR (Subgroup.normalizer (K : Set G) × NormalizerQuotient H)
      (fixedSubMulAction K (X × G ⧸ H)) := by
  let _ := orbitFactorProdAction H K X
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : IsClosed (H : Set G) := hH
  have hNc := Subgroup.isClosed_normalizer hH
  have : CompactSpace (Subgroup.normalizer (H : Set G)) :=
    isCompact_iff_compactSpace.1 hNc.isCompact
  have hWc : IsClosed ((H.subgroupOf (Subgroup.normalizer (H : Set G)) :
      Subgroup (Subgroup.normalizer (H : Set G))) : Set (Subgroup.normalizer (H : Set G))) :=
    hH.preimage continuous_subtype_val
  have hW : TopologicalGroup.IsFiniteDimRealLieGroup (NormalizerQuotient H) :=
    isFiniteDimRealLieGroup_quotient (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNc) hWc
  have hP : TopologicalGroup.IsFiniteDimRealLieGroup (G × NormalizerQuotient H) :=
    isFiniteDimRealLieGroup_prod hG hW
  -- the actions of `G × NH/H` on `X` and on `G/H`
  let _ : MulAction (G × NormalizerQuotient H) X :=
    MulAction.compHom X (MonoidHom.fst G (NormalizerQuotient H))
  let _ : MulAction (G × NormalizerQuotient H) (G ⧸ H) :=
    MulAction.prodOfSMulCommClass G (NormalizerQuotient H) (G ⧸ H)
  have : ContinuousSMul (G × NormalizerQuotient H) (G ⧸ H) :=
    ⟨(continuous_fst.comp continuous_fst).smul
      ((continuous_snd.comp continuous_fst).smul continuous_snd)⟩
  have : IsPretransitive (G × NormalizerQuotient H) (G ⧸ H) := ⟨fun x y => by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
    refine ⟨(g, 1), ?_⟩
    change g • (1 : NormalizerQuotient H) • x = y
    rw [one_smul, hg]⟩
  have h₁ : IsGENR (G × NormalizerQuotient H) X :=
    hX.of_monoidHom (MonoidHom.fst G (NormalizerQuotient H)) continuous_fst fun _ _ => rfl
  have h₂ : IsGENR (G × NormalizerQuotient H) (G ⧸ H) := isGENR_of_isPretransitive hP
  have h₃ := (h₁.prod hP h₂).fixedPoints (K.prod (⊥ : Subgroup (NormalizerQuotient H)))
  let φ : Subgroup.normalizer (K : Set G) × NormalizerQuotient H →*
      Subgroup.normalizer ((K.prod (⊥ : Subgroup (NormalizerQuotient H)) :
        Subgroup (G × NormalizerQuotient H)) : Set (G × NormalizerQuotient H)) :=
    { toFun := fun p => ⟨((p.1 : G), p.2), by
        rw [Subgroup.mem_normalizer_iff]
        rintro ⟨a, b⟩
        have := Subgroup.mem_normalizer_iff.1 p.1.2 a
        simp [Subgroup.mem_prod, this]⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hφ : Continuous φ :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _
  let _ : MulAction (Subgroup.normalizer (K : Set G) × NormalizerQuotient H)
      (fixedSubMulAction (K.prod (⊥ : Subgroup (NormalizerQuotient H))) (X × G ⧸ H)) :=
    MulAction.compHom _ φ
  have hmem : ∀ z : X × G ⧸ H, (∀ p ∈ K.prod (⊥ : Subgroup (NormalizerQuotient H)), p • z = z) ↔
      ∀ k ∈ K, k • z = z := fun z => by
    have key : ∀ k : G, ((k, 1) : G × NormalizerQuotient H) • z = k • z := fun k =>
      Prod.ext rfl (congrArg (k • ·) (one_smul (NormalizerQuotient H) z.2))
    refine ⟨fun h k hk => (key k).symm.trans (h (k, 1) ⟨hk, rfl⟩), ?_⟩
    rintro h ⟨k, w⟩ ⟨hk, hw⟩
    obtain rfl : w = 1 := hw
    exact (key k).trans (h k hk)
  let e : fixedSubMulAction (K.prod (⊥ : Subgroup (NormalizerQuotient H))) (X × G ⧸ H) ≃ₜ
      fixedSubMulAction K (X × G ⧸ H) :=
    { toFun := fun z => ⟨z.1, (hmem z.1).1 z.2⟩
      invFun := fun z => ⟨z.1, (hmem z.1).2 z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  exact (h₃.of_monoidHom φ hφ fun _ _ => rfl).of_homeomorph e fun _ _ => rfl

end Retract

section Quotient

variable {H K : Subgroup G} {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- The action of `NH/H` on `(X × G/H)^K/NK` is continuous. -/
theorem continuousSMul_orbitFactorAction [IsTopologicalGroup G] [ContinuousSMul G X] :
    letI := orbitFactorAction H K X
    ContinuousSMul (NormalizerQuotient H) (orbitRel.Quotient (Subgroup.normalizer (K : Set G))
      (fixedSubMulAction K (X × G ⧸ H))) := by
  let _ := orbitFactorAction H K X
  have hq : IsQuotientMap (Prod.map id (Quotient.mk (orbitRel (Subgroup.normalizer (K : Set G))
      (fixedSubMulAction K (X × G ⧸ H)))) : NormalizerQuotient H × _ → NormalizerQuotient H × _) :=
    (IsOpenQuotientMap.id.prodMap MulAction.isOpenQuotientMap_quotientMk).isQuotientMap
  refine ⟨hq.continuous_iff.2 (continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _))⟩
  have h : Continuous fun p : NormalizerQuotient H × fixedSubMulAction K (X × G ⧸ H) =>
      (p.2 : X × G ⧸ H) := continuous_subtype_val.comp continuous_snd
  exact (continuous_fst.comp h).prodMk (continuous_fst.smul (continuous_snd.comp h))

/-- **Commutative subgroups of `NH/H` have finitely many isotropy groups on `(X × G/H)^K/NK`**, for
a `G`-ENR `X`. -/
theorem IsGENR.finite_range_stabilizer_orbitFactor [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsGENR G X)
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) {L : Subgroup (NormalizerQuotient H)}
    (hL : IsClosed (L : Set (NormalizerQuotient H))) (hc : ∀ a b : L, a * b = b * a) :
    letI := orbitFactorAction H K X
    (range fun q : orbitRel.Quotient (Subgroup.normalizer (K : Set G))
      (fixedSubMulAction K (X × G ⧸ H)) => stabilizer L q).Finite := by
  let _ := orbitFactorAction H K X
  let _ := orbitFactorProdAction H K X
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hNc := Subgroup.isClosed_normalizer hH
  have : CompactSpace (Subgroup.normalizer (H : Set G)) :=
    isCompact_iff_compactSpace.1 hNc.isCompact
  have hMc := Subgroup.isClosed_normalizer hK
  have : CompactSpace (Subgroup.normalizer (K : Set G)) :=
    isCompact_iff_compactSpace.1 hMc.isCompact
  have hWc : IsClosed ((H.subgroupOf (Subgroup.normalizer (H : Set G)) :
      Subgroup (Subgroup.normalizer (H : Set G))) : Set (Subgroup.normalizer (H : Set G))) :=
    hH.preimage continuous_subtype_val
  have hW : TopologicalGroup.IsFiniteDimRealLieGroup (NormalizerQuotient H) :=
    isFiniteDimRealLieGroup_quotient (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNc) hWc
  have hP := isFiniteDimRealLieGroup_prod (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hMc) hW
  let Γ : Subgroup (Subgroup.normalizer (K : Set G) × NormalizerQuotient H) :=
    (⊤ : Subgroup (Subgroup.normalizer (K : Set G))).prod L
  have hΓ : IsClosed (Γ : Set (Subgroup.normalizer (K : Set G) × NormalizerQuotient H)) :=
    isClosed_univ.prod hL
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 hΓ.isCompact
  have hE : IsGENR Γ (fixedSubMulAction K (X × G ⧸ H)) :=
    (hX.isGENR_orbitFactorProd hG hH).of_monoidHom Γ.subtype continuous_subtype_val fun _ _ => rfl
  have hfin := hE.finite_range_orbitTypeOf (isFiniteDimRealLieGroup_subgroup_of_isClosed hP _ hΓ)
  -- the projection of a subgroup of `NK × L` to `L`
  let π : Γ →* L :=
    { toFun := fun p => ⟨p.1.2, p.2.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hst : ∀ z : fixedSubMulAction K (X × G ⧸ H), stabilizer L (Quotient.mk (orbitRel
      (Subgroup.normalizer (K : Set G)) (fixedSubMulAction K (X × G ⧸ H))) z) =
        (stabilizer Γ z).map π := by
    intro z
    ext l
    constructor
    · intro hl
      obtain ⟨n, hn⟩ := Quotient.exact (mem_stabilizer_iff.1 hl)
      exact ⟨⟨(n⁻¹, l), ⟨trivial, l.2⟩⟩, inv_smul_eq_iff.2 hn.symm, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact Quotient.sound ⟨p.1.1⁻¹, inv_smul_eq_iff.2 hp.symm⟩
  refine (hfin.image fun o => (Quotient.out o : Subgroup Γ).map π).subset ?_
  rintro _ ⟨q, rfl⟩
  induction q using Quotient.inductionOn with | h z => ?_
  refine ⟨_, ⟨z, rfl⟩, ?_⟩
  refine Eq.trans ?_ (hst z).symm
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 (Quotient.out_eq (orbitTypeOf Γ z))
  rw [← ha, Subgroup.map_map]
  refine congrArg (fun f : Γ →* L => Subgroup.map f (Quotient.out (orbitTypeOf Γ z)))
    (MonoidHom.ext fun p => ?_)
  change π p = π (a * p * a⁻¹)
  rw [map_mul, map_mul, hc (π a), mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

/-- **Orbit spaces of `V × (X × G/H)^K/NK`**: let `X` be a compact `G`-ENR, `V` a compact `NH/H`-ENR
and `V₀ ⊆ V` a closed `NH/H`-subspace which is an `NH/H`-ENR. For every closed subgroup `L` of
`NH/H` the orbit space of `V × (X × G/H)^K/NK` under `L`, relative to the part over `V₀`, is of
finite type. -/
theorem IsGENR.cohomologyFG_orbitFactor [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsGENR G X) [CompactSpace X]
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) {V : Type u} [TopologicalSpace V]
    [CompactSpace V] [MulAction (NormalizerQuotient H) V] (hV : IsGENR (NormalizerQuotient H) V)
    (V₀ : SubMulAction (NormalizerQuotient H) V) (hV₀ : IsClosed (V₀ : Set V))
    (hV₀E : IsGENR (NormalizerQuotient H) V₀) {L : Subgroup (NormalizerQuotient H)}
    (hL : IsClosed (L : Set (NormalizerQuotient H))) :
    letI := orbitFactorAction H K X
    CohomologyFG (orbitRel.Quotient L (V × orbitRel.Quotient (Subgroup.normalizer (K : Set G))
      (fixedSubMulAction K (X × G ⧸ H))))
      (Quotient.mk (orbitRel L _) '' (Prod.fst ⁻¹' (V₀ : Set V)))
        intCoeff.{u} := by
  let _ := orbitFactorAction H K X
  let _ := orbitFactorProdAction H K X
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := hV.continuousSMul
  have := hX.continuousSMul
  have := hV.isENR.metrizableSpace
  have := hX.isENR.metrizableSpace
  have : IsClosed (H : Set G) := hH
  have hNc := Subgroup.isClosed_normalizer hH
  have : CompactSpace (Subgroup.normalizer (H : Set G)) :=
    isCompact_iff_compactSpace.1 hNc.isCompact
  have hMc := Subgroup.isClosed_normalizer hK
  have : CompactSpace (Subgroup.normalizer (K : Set G)) :=
    isCompact_iff_compactSpace.1 hMc.isCompact
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL.isCompact
  have : CompactSpace (fixedSubMulAction K (X × G ⧸ H)) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := K) (X := X × G ⧸ H)).isCompact
  have hWc : IsClosed ((H.subgroupOf (Subgroup.normalizer (H : Set G)) :
      Subgroup (Subgroup.normalizer (H : Set G))) : Set (Subgroup.normalizer (H : Set G))) :=
    hH.preimage continuous_subtype_val
  have hW : TopologicalGroup.IsFiniteDimRealLieGroup (NormalizerQuotient H) :=
    isFiniteDimRealLieGroup_quotient (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNc) hWc
  have hP := isFiniteDimRealLieGroup_prod (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hMc) hW
  let E := fixedSubMulAction K (X × G ⧸ H)
  let F := orbitRel.Quotient (Subgroup.normalizer (K : Set G)) E
  have : T2Space F := t2Space_orbitRel_quotient
  have : ContinuousSMul (NormalizerQuotient H) F := continuousSMul_orbitFactorAction
  -- the `(NK × NH/H)`-ENR `V × (X × G/H)^K`
  let P := Subgroup.normalizer (K : Set G) × NormalizerQuotient H
  let _ : MulAction P V := MulAction.compHom V (MonoidHom.snd _ (NormalizerQuotient H))
  have hVP : IsGENR P V := hV.of_monoidHom (MonoidHom.snd _ _) continuous_snd fun _ _ => rfl
  let V₁ : SubMulAction P V := ⟨V₀, fun p _ hv => V₀.smul_mem p.2 hv⟩
  have hV₁ : IsGENR P V₁ := by
    let _ : MulAction P V₀ := MulAction.compHom V₀ (MonoidHom.snd _ (NormalizerQuotient H))
    exact (hV₀E.of_monoidHom (MonoidHom.snd _ _) continuous_snd fun _ _ => rfl :
      IsGENR P V₀).of_homeomorph (Y := V₁) (Homeomorph.refl _) fun _ _ => rfl
  have hE : IsGENR P E := hX.isGENR_orbitFactorProd hG hH
  have hVE := hVP.prod hP hE
  have hVE₀ := hV₁.isGENR_prodSubMulAction hP hE
  let Γ : Subgroup P := (⊤ : Subgroup (Subgroup.normalizer (K : Set G))).prod L
  have hΓ : IsClosed (Γ : Set P) := isClosed_univ.prod hL
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 hΓ.isCompact
  have : ContinuousSMul P (V × E) := hVE.continuousSMul
  have hcl : IsClosed (prodSubMulAction V₁ E : Set (V × E)) := hV₀.preimage continuous_fst
  have hinv : ∀ γ : Γ, γ • (prodSubMulAction V₁ E : Set (V × E)) ⊆ prodSubMulAction V₁ E := by
    rintro γ _ ⟨x, hx, rfl⟩
    exact (prodSubMulAction V₁ E).smul_mem (γ : P) hx
  obtain ⟨h₁, h₂⟩ := hVE.isENR_orbitSpace_subgroup hP (prodSubMulAction V₁ E) hVE₀ hΓ
  have hFG := h₁.cohomologyFG_pair (isClosed_image_mk hcl hinv) h₂
  -- the homeomorphism with the orbit space under `L`
  have : T2Space (orbitRel.Quotient L (V × F)) := t2Space_orbitRel_quotient
  let f : orbitRel.Quotient Γ (V × E) → orbitRel.Quotient L (V × F) :=
    Quotient.lift (fun x => Quotient.mk (orbitRel L (V × F)) (x.1, Quotient.mk _ x.2)) (by
      rintro _ ⟨v, z⟩ ⟨⟨⟨n, l⟩, hl⟩, rfl⟩
      exact Quotient.sound ⟨⟨l, hl.2⟩, Prod.ext rfl (Quotient.sound ⟨n⁻¹, inv_smul_smul n _⟩)⟩)
  have hf : Continuous f := by
    refine Continuous.quotient_lift ?_ _
    exact continuous_quotient_mk'.comp
      (continuous_fst.prodMk (continuous_quotient_mk'.comp continuous_snd))
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      induction a using Quotient.inductionOn with | h x => ?_
      induction b using Quotient.inductionOn with | h y => ?_
      obtain ⟨l, hl⟩ := Quotient.exact hab
      obtain ⟨n, hn⟩ := Quotient.exact (congrArg Prod.snd hl)
      have hl₁ : (l : NormalizerQuotient H) • y.1 = x.1 := congrArg Prod.fst hl
      exact Quotient.sound ⟨⟨(n⁻¹, l), ⟨trivial, l.2⟩⟩, Prod.ext hl₁
        (inv_smul_eq_iff.2 hn.symm)⟩
    · intro q
      induction q using Quotient.inductionOn with | h x => ?_
      obtain ⟨v, e⟩ := x
      induction e using Quotient.inductionOn with | h z => ?_
      exact ⟨Quotient.mk _ (v, z), rfl⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hf
  have hinv' : ∀ l : L,
      l • (Prod.fst ⁻¹' (V₀ : Set V) : Set (V × F)) ⊆ Prod.fst ⁻¹' (V₀ : Set V) := by
    rintro l _ ⟨x, hx, rfl⟩
    exact V₀.smul_mem (l : NormalizerQuotient H) hx
  refine (cohomologyFG_iff_of_homeomorph e ?_).1 hFG
  ext q
  induction q using Quotient.inductionOn with | h x => ?_
  exact (mk_mem_image_mk_iff hinv').trans (mk_mem_image_mk_iff hinv).symm

end Quotient

end TopComb
