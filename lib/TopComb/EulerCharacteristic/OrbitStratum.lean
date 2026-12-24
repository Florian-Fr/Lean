module

public import TopComb.EulerCharacteristic.FiniteFibre
public import TopComb.EulerCharacteristic.CompactRetract
public import TopComb.EquivariantRetracts.Characterization
public import TopComb.AdditiveInvariant.Over.Induction

@[expose] public section

/-!
# The contribution of one orbit type to the Euler characteristic of `X^K/NK`

Let `G` be a compact Lie group, `Y` a compact `G`-ENR and `B ⊆ Y` a closed `G`-subspace that is a
`G`-ENR and contains all points of `Y` that are not of orbit type `(H)`. For a closed subgroup `K`
the projection `(Y − B)^K/NK → (Y − B)/G` is a covering with the finite fibre `(G/H)^K/NK`, and

`χ(Y^K/NK, B^K/NK) = |(G/H)^K/NK| χ(Y/G, B/G)`  (`eulerChar_fixedOrbitSpace_pair`).

The normalizer `N = NH` acts on `V = Y^H` and, by right translations, on the finite set
`E = (G/H)^K/NK` (`normalizerActionFixedOrbits`). The map `(y, gH) ↦ gy` induces a map
`(V × E)/N → Y^K/NK` which is a relative homeomorphism modulo the parts over `B`, as is
`V/N → Y/G`; the formula follows from `Cech.eulerChar_orbit_prod_finite`, applied to the kernel
`N₀` of the action of `N` on `E`.
-/

noncomputable section

open Set Topology CategoryTheory MulAction
open scoped Pointwise

universe u

namespace TopComb

open Cech

section Pair

variable {L : Type*} [Group L] [TopologicalSpace L] [CompactSpace L] {V : Type u}
  [TopologicalSpace V] [MulAction L V]

omit [CompactSpace L] in
/-- **Orbit spaces of invariant subspaces**: for an `L`-subspace `S ⊆ V`, the orbit space `S/L` is
homeomorphic to the image of `S` in `V/L`. -/
def orbitQuotientSubHomeomorph [ContinuousSMul L V] (S : SubMulAction L V) :
    orbitRel.Quotient L S ≃ₜ ↥(Quotient.mk (orbitRel L V) '' (S : Set V)) :=
  (isEmbedding_orbitSpaceMap_subtype S).toHomeomorph.trans (Homeomorph.setCongr (by
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      induction x using Quotient.inductionOn with | h s => exact ⟨s, s.2, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨Quotient.mk _ ⟨v, hv⟩, rfl⟩))

/-- **Orbit spaces of pairs of compact `L`-ENRs are of finite type**: for a compact `L`-ENR `V` and
a closed `L`-subspace `S` that is an `L`-ENR, the pair `(V/L, S/L)` is of finite type. -/
theorem IsGENR.cohomologyFG_orbit_pair [CompactSpace V]
    (hL : TopologicalGroup.IsFiniteDimRealLieGroup L) (h : IsGENR L V) (S : SubMulAction L V)
    (hS : IsClosed (S : Set V)) (h' : IsGENR L S) :
    CohomologyFG (orbitRel.Quotient L V) (Quotient.mk (orbitRel L V) '' (S : Set V))
      intCoeff.{u} := by
  have := h.continuousSMul
  have hinv : ∀ l : L, l • (S : Set V) ⊆ S := by
    rintro l _ ⟨v, hv, rfl⟩
    exact S.smul_mem l hv
  refine (h.isENR_orbitSpace hL).cohomologyFG_pair (isClosed_image_mk hS hinv) ?_
  exact (h'.isENR_orbitSpace hL).of_homeomorph (orbitQuotientSubHomeomorph S)

end Pair

variable {G : Type u} [Group G]

/-- **The normalizer of `H` acts on `(G/H)^K/NK`** by right translations,
`n · [gH] = [g n⁻¹ H]`. -/
@[implicit_reducible]
def normalizerActionFixedOrbits (H K : Subgroup G) :
    MulAction (Subgroup.normalizer (H : Set G)) (FixedOrbitSpace K (G ⧸ H)) where
  smul n := Quotient.map (fun q : fixedSubMulAction K (G ⧸ H) =>
    ⟨(n : NormalizerQuotient H) • (q : G ⧸ H), fun k hk => by rw [smul_comm, q.2 k hk]⟩) (by
      rintro _ q ⟨m, rfl⟩
      exact ⟨m, Subtype.ext (smul_comm (m : G) (n : NormalizerQuotient H) (q : G ⧸ H))⟩)
  one_smul e := by
    induction e using Quotient.inductionOn with | h q => ?_
    exact congrArg (Quotient.mk _) (Subtype.ext (one_smul (NormalizerQuotient H) (q : G ⧸ H)))
  mul_smul n m e := by
    induction e using Quotient.inductionOn with | h q => ?_
    exact congrArg (Quotient.mk _) (Subtype.ext
      (mul_smul (n : NormalizerQuotient H) (m : NormalizerQuotient H) (q : G ⧸ H)))

section Step

variable [TopologicalSpace G] [IsTopologicalGroup G] {H K : Subgroup G}

/-- The normalizer of `H` acts on `(G/H)^K/NK` by continuous maps. -/
theorem continuousConstSMul_normalizerActionFixedOrbits :
    letI := normalizerActionFixedOrbits H K
    ContinuousConstSMul (Subgroup.normalizer (H : Set G)) (FixedOrbitSpace K (G ⧸ H)) :=
  letI := normalizerActionFixedOrbits H K
  ⟨fun n => (continuous_quotient_mk'.comp (((continuous_const_smul (n : NormalizerQuotient H)).comp
    continuous_subtype_val).subtype_mk _)).quotient_lift _⟩

variable {Y : Type u} [TopologicalSpace Y] [MulAction G Y]

/-- The map `Y^H × (G/H)^K/NK → Y^K/NK` with `(y, [gH]) ↦ [gy]`. -/
def cosetFixedOrbitMap (H K : Subgroup G) (Y : Type u) [MulAction G Y] :
    fixedSubMulAction H Y × FixedOrbitSpace K (G ⧸ H) → FixedOrbitSpace K Y := fun x =>
  Quotient.liftOn x.2 (fun q => Quotient.mk _ (⟨cosetSMul (q : G ⧸ H) x.1, fun k hk => by
    rw [← cosetSMul_smul, q.2 k hk]⟩ : fixedSubMulAction K Y)) (by
      rintro _ q ⟨m, rfl⟩
      exact Quotient.sound ⟨m, Subtype.ext (cosetSMul_smul (m : G) (q : G ⧸ H) x.1).symm⟩)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Y] in
/-- The map `(y, [gH]) ↦ [gy]` is constant on the orbits of the normalizer of `H`. -/
theorem cosetFixedOrbitMap_smul (n : Subgroup.normalizer (H : Set G))
    (x : fixedSubMulAction H Y × FixedOrbitSpace K (G ⧸ H)) :
    letI := normalizerActionFixedOrbits H K
    cosetFixedOrbitMap H K Y (n • x) = cosetFixedOrbitMap H K Y x := by
  obtain ⟨y, e⟩ := x
  induction e using Quotient.inductionOn with | h q => ?_
  exact congrArg (Quotient.mk _) (Subtype.ext
    (cosetSMul_smul_smul (n : NormalizerQuotient H) (q : G ⧸ H) y))

/-- The map `(y, [gH]) ↦ [gy]` is continuous. -/
theorem continuous_cosetFixedOrbitMap [ContinuousSMul G Y] :
    Continuous (cosetFixedOrbitMap H K Y) := by
  have hq : IsOpenQuotientMap (Prod.map (id : fixedSubMulAction H Y → fixedSubMulAction H Y)
      (Quotient.mk (orbitRel (Subgroup.normalizer (K : Set G))
        (fixedSubMulAction K (G ⧸ H))))) :=
    IsOpenQuotientMap.id.prodMap isOpenQuotientMap_quotientMk
  refine hq.isQuotientMap.continuous_iff.2 (continuous_quotient_mk'.comp
    (Continuous.subtype_mk ?_ _))
  exact continuous_cosetSMul.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)

/-- The points of `B` fixed by `K`, as a subspace of `Y^K` with the action of the normalizer. -/
def fixedPointsIn (K : Subgroup G) (B : SubMulAction G Y) :
    SubMulAction (Subgroup.normalizer (K : Set G)) (fixedSubMulAction K Y) where
  carrier := {y | (y : Y) ∈ B}
  smul_mem' n _ hy := B.smul_mem (n : G) hy

omit [IsTopologicalGroup G] in
/-- The fixed point set `B^K` of a subspace, as a subspace of `Y^K`. -/
def fixedPointsInHomeomorph (K : Subgroup G) (B : SubMulAction G Y) :
    fixedSubMulAction K B ≃ₜ fixedPointsIn K B where
  toFun y := ⟨⟨y.1.1, fun k hk => congrArg Subtype.val (y.2 k hk)⟩, y.1.2⟩
  invFun y := ⟨⟨y.1.1, y.2⟩, fun k hk => Subtype.ext (y.1.2 k hk)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

omit [IsTopologicalGroup G] in
/-- `B^K` is an `NK`-ENR for a `G`-ENR `B`. -/
theorem IsGENR.isGENR_fixedPointsIn {B : SubMulAction G Y} (hB : IsGENR G B) (K : Subgroup G) :
    IsGENR (Subgroup.normalizer (K : Set G)) (fixedPointsIn K B) :=
  (hB.fixedPoints K).of_homeomorph (fixedPointsInHomeomorph K B) fun _ _ => rfl

omit [IsTopologicalGroup G] in
/-- **`B^K/NK` as a subspace of `Y^K/NK`**, for a `G`-subspace `B` of `Y`. -/
def fixedOrbitSpaceSubHomeomorph [ContinuousSMul G Y] (K : Subgroup G) (B : SubMulAction G Y) :
    FixedOrbitSpace K B ≃ₜ
      ↥(Quotient.mk _ '' (fixedPointsIn K B : Set _) : Set (FixedOrbitSpace K Y)) :=
  (orbitQuotientCongr (Y := fixedPointsIn K B) (fixedPointsInHomeomorph K B) fun _ _ => rfl).trans
    (orbitQuotientSubHomeomorph (fixedPointsIn K B))

variable [CompactSpace G]

/-- **`(G/H)^K/NK` is finite and Hausdorff** for closed subgroups `H`, `K` of a compact Lie
group. -/
theorem finite_t2Space_fixedOrbitSpace_quotient (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) :
    Finite (FixedOrbitSpace K (G ⧸ H)) ∧ T2Space (FixedOrbitSpace K (G ⧸ H)) := by
  have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
  refine ⟨FiniteFixedOrbits.finite K H hK hH, ?_⟩
  have : IsClosed (H : Set G) := hH
  have : T2Space (G ⧸ H) := inferInstance
  have hNK := Subgroup.isClosed_normalizer hK
  have : CompactSpace (Subgroup.normalizer (K : Set G)) :=
    isCompact_iff_compactSpace.1 hNK.isCompact
  have := ((isGENR_of_isPretransitive (X := G ⧸ H) hG).fixedPoints K).isENR_orbitSpace
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNK) |>.metrizableSpace
  infer_instance

/-- **The contribution of one orbit type**: let `Y` be a compact `G`-ENR for a compact Lie group
`G` and `B ⊆ Y` a closed `G`-subspace which is a `G`-ENR, such that all points outside `B` have
orbit type `(H)`. For every closed subgroup `K` of `G`,
`χ(Y^K/NK, B^K/NK) = |(G/H)^K/NK| χ(Y/G, B/G)`. -/
theorem eulerChar_fixedOrbitSpace_pair (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [CompactSpace Y] (h : IsGENR G Y) (B : SubMulAction G Y) (hBc : IsClosed (B : Set Y))
    (hB : IsGENR G B) (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (htype : ∀ y ∉ B, orbitTypeOf G y = OrbitType.mk H) :
    eulerChar (FixedOrbitSpace K Y) (Quotient.mk _ '' (fixedPointsIn K B : Set _)) =
      Nat.card (FixedOrbitSpace K (G ⧸ H)) *
        eulerChar (orbitRel.Quotient G Y) (Quotient.mk (orbitRel G Y) '' (B : Set Y)) := by
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  obtain ⟨hEf, hEt⟩ := finite_t2Space_fixedOrbitSpace_quotient hG hH hK
  -- the points outside `B`
  let S : SubMulAction G Y :=
    { carrier := {y | y ∉ B}
      smul_mem' := fun g y hy hgy => hy (by simpa using B.smul_mem g⁻¹ hgy) }
  have hS : ∀ x : S, IsOrbitOfType (orbit G x) H := fun x => by
    rw [← orbitTypeOf_eq_mk_iff_isOrbitOfType]
    exact (congrArg OrbitType.mk (SubMulAction.stabilizer_of_subMul x)).trans (htype x x.2)
  have hstab : ∀ y ∉ B, y ∈ fixedSubMulAction H Y → stabilizer G y = H := fun y hy hyH => by
    rw [← stabilizer_eq_of_mem_fixedSubMulAction hS (x := ⟨y, hy⟩) fun k hk =>
      Subtype.ext (hyH k hk), SubMulAction.stabilizer_of_subMul]
  have hnorm : ∀ (g : G), ∀ y ∉ B, y ∈ fixedSubMulAction H Y → g • y ∈ fixedSubMulAction H Y →
      g ∈ Subgroup.normalizer (H : Set G) := fun g y hy hyH hgy =>
    mem_normalizer_of_smul_mem hS (x := ⟨y, hy⟩) (fun k hk => Subtype.ext (hyH k hk))
      fun k hk => Subtype.ext (hgy k hk)
  have hmove : ∀ y ∉ B, ∃ g : G, g • y ∈ fixedSubMulAction H Y := fun y hy => by
    obtain ⟨g, hg⟩ := exists_smul_mem_fixedSubMulAction hS ⟨y, hy⟩
    exact ⟨g, fun k hk => congrArg Subtype.val (hg k hk)⟩
  -- the action of the normalizer `N` of `H` on `V = Y^H` and on the finite set `E = (G/H)^K/NK`
  let _ := normalizerActionFixedOrbits H K
  have := continuousConstSMul_normalizerActionFixedOrbits (H := H) (K := K)
  have hNc := Subgroup.isClosed_normalizer hH
  have hNL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNc
  have : CompactSpace (Subgroup.normalizer (H : Set G)) :=
    isCompact_iff_compactSpace.1 hNc.isCompact
  have hMc := Subgroup.isClosed_normalizer hK
  have hML := isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hMc
  have : CompactSpace (Subgroup.normalizer (K : Set G)) :=
    isCompact_iff_compactSpace.1 hMc.isCompact
  have : CompactSpace (fixedSubMulAction H Y) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := H) (X := Y)).isCompact
  have : CompactSpace (fixedSubMulAction K Y) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := K) (X := Y)).isCompact
  have hcontE : ∀ e : FixedOrbitSpace K (G ⧸ H), Continuous
      fun n : Subgroup.normalizer (H : Set G) => n • e := by
    intro e
    induction e using Quotient.inductionOn with | h q => ?_
    refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
    have hmk : Continuous fun n : Subgroup.normalizer (H : Set G) => (n : NormalizerQuotient H) :=
      QuotientGroup.continuous_mk
    exact hmk.smul continuous_const
  have : ContinuousSMul (Subgroup.normalizer (H : Set G)) (FixedOrbitSpace K (G ⧸ H)) :=
    ⟨continuous_prod_of_discrete_right.2 hcontE⟩
  let f := MulAction.toPermHom (Subgroup.normalizer (H : Set G)) (FixedOrbitSpace K (G ⧸ H))
  have hker : ∀ n, n ∈ f.ker ↔ ∀ e : FixedOrbitSpace K (G ⧸ H), n • e = e := fun n =>
    ⟨fun hn e => Equiv.congr_fun hn e, fun hn => Equiv.ext hn⟩
  have : Finite (Subgroup.normalizer (H : Set G) ⧸ f.ker) :=
    Finite.of_injective _ (QuotientGroup.kerLift_injective f)
  have hkc : IsClosed (f.ker : Set (Subgroup.normalizer (H : Set G))) := by
    have : (f.ker : Set (Subgroup.normalizer (H : Set G))) =
        ⋂ e : FixedOrbitSpace K (G ⧸ H), {n | n • e = e} := by
      ext n
      simp only [mem_iInter, mem_ofPred_eq]
      exact hker n
    rw [this]
    exact isClosed_iInter fun e => isClosed_eq (hcontE e) continuous_const
  have hkL := isFiniteDimRealLieGroup_subgroup_of_isClosed hNL _ hkc
  have : CompactSpace f.ker := isCompact_iff_compactSpace.1 hkc.isCompact
  have hV := h.fixedPoints H
  have hV' : IsGENR f.ker (fixedSubMulAction H Y) :=
    hV.of_monoidHom f.ker.subtype continuous_subtype_val fun _ _ => rfl
  have := (hV'.isENR_orbitSpace hkL).metrizableSpace
  -- the subspaces over `B`
  have hVc : IsClosed (fixedPointsIn H B : Set (fixedSubMulAction H Y)) :=
    hBc.preimage continuous_subtype_val
  have hVi : ∀ n : Subgroup.normalizer (H : Set G),
      n • (fixedPointsIn H B : Set (fixedSubMulAction H Y)) ⊆ fixedPointsIn H B := by
    rintro n _ ⟨v, hv, rfl⟩
    exact (fixedPointsIn H B).smul_mem n hv
  have hKi : ∀ n : Subgroup.normalizer (K : Set G),
      n • (fixedPointsIn K B : Set (fixedSubMulAction K Y)) ⊆ fixedPointsIn K B := by
    rintro n _ ⟨v, hv, rfl⟩
    exact (fixedPointsIn K B).smul_mem n hv
  have hBi : ∀ g : G, g • (B : Set Y) ⊆ B := by
    rintro n _ ⟨v, hv, rfl⟩
    exact B.smul_mem n hv
  -- the points of `V` over `B` and the isotropy groups outside them
  have hst : ∀ v ∉ (fixedPointsIn H B : Set (fixedSubMulAction H Y)),
      stabilizer (Subgroup.normalizer (H : Set G)) v ≤ f.ker := by
    intro v hv n hn
    have hnH : (n : G) ∈ H := (hstab v hv v.2).le (mem_stabilizer_iff.2 (congrArg Subtype.val hn))
    have hn1 : (n : NormalizerQuotient H) = 1 := (QuotientGroup.eq_one_iff n).2 hnH
    refine (hker n).2 fun e => ?_
    induction e using Quotient.inductionOn with | h q => ?_
    refine congrArg (Quotient.mk _) (Subtype.ext ?_)
    change (n : NormalizerQuotient H) • (q : G ⧸ H) = q
    rw [hn1, one_smul]
  -- finite type
  have h₂ := hV.cohomologyFG_orbit_pair hNL (fixedPointsIn H B) hVc (hB.isGENR_fixedPointsIn H)
  have hT := (h.fixedPoints K).cohomologyFG_orbit_pair hML (fixedPointsIn K B)
    (hBc.preimage continuous_subtype_val) (hB.isGENR_fixedPointsIn K)
  let S₀ : SubMulAction f.ker (fixedSubMulAction H Y) :=
    { carrier := fixedPointsIn H B
      smul_mem' := fun n _ hv => (fixedPointsIn H B).smul_mem (n : Subgroup.normalizer _) hv }
  have hS₀ : IsGENR f.ker S₀ :=
    ((hB.isGENR_fixedPointsIn H).of_monoidHom f.ker.subtype continuous_subtype_val
      fun _ _ => rfl).of_homeomorph (Homeomorph.setCongr (s := (fixedPointsIn H B :
        Set (fixedSubMulAction H Y))) (t := S₀) rfl) fun _ _ => rfl
  have h₁ := hV'.cohomologyFG_orbit_pair hkL S₀ hVc hS₀
  -- the relative homeomorphism `V/N → Y/G`
  have hYG := (h.isENR_orbitSpace hG).metrizableSpace
  have hVN := (hV.isENR_orbitSpace hNL).metrizableSpace
  have hTm := ((h.fixedPoints K).isENR_orbitSpace hML).metrizableSpace
  have hψ : eulerChar (orbitRel.Quotient (Subgroup.normalizer (H : Set G)) (fixedSubMulAction H Y))
      (Quotient.mk _ '' (fixedPointsIn H B : Set _)) =
      eulerChar (orbitRel.Quotient G Y) (Quotient.mk (orbitRel G Y) '' (B : Set Y)) := by
    let ψ : orbitRel.Quotient (Subgroup.normalizer (H : Set G)) (fixedSubMulAction H Y) →
        orbitRel.Quotient G Y := Quotient.lift (fun v => Quotient.mk _ (v : Y)) (by
      rintro _ v ⟨n, rfl⟩
      exact Quotient.sound ⟨(n : G), rfl⟩)
    have hψc : Continuous ψ :=
      (continuous_quotient_mk'.comp continuous_subtype_val).quotient_lift _
    have hpre : ψ ⁻¹' (Quotient.mk (orbitRel G Y) '' (B : Set Y)) =
        Quotient.mk _ '' (fixedPointsIn H B : Set _) := by
      ext q
      induction q using Quotient.inductionOn with | h v => ?_
      exact (mk_mem_image_mk_iff hBi).trans (mk_mem_image_mk_iff hVi).symm
    rw [← hpre]
    refine eulerChar_eq_of_relHomeomorph hψc (isClosed_image_mk hBc hBi)
      (eq_univ_of_forall fun q => ?_) fun a ha b hb hab => ?_
    · induction q using Quotient.inductionOn with | h y => ?_
      by_cases hy : y ∈ B
      · exact Or.inr ⟨y, hy, rfl⟩
      · obtain ⟨g, hg⟩ := hmove y hy
        exact Or.inl ⟨Quotient.mk _ ⟨g • y, hg⟩, Quotient.sound ⟨g, rfl⟩⟩
    · induction a using Quotient.inductionOn with | h v => ?_
      induction b using Quotient.inductionOn with | h w => ?_
      have hw : (w : Y) ∉ B := fun hw => hb ⟨w, hw, rfl⟩
      obtain ⟨g, hg⟩ : ∃ g : G, g • (w : Y) = v := Quotient.exact hab
      exact Quotient.sound ⟨⟨g, hnorm g w hw w.2 (hg ▸ v.2)⟩, Subtype.ext hg⟩
  -- the relative homeomorphism `(V × E)/N → Y^K/NK`
  let φ : orbitRel.Quotient (Subgroup.normalizer (H : Set G))
      (fixedSubMulAction H Y × FixedOrbitSpace K (G ⧸ H)) → FixedOrbitSpace K Y :=
    Quotient.lift (cosetFixedOrbitMap H K Y) (by
      rintro _ x ⟨n, rfl⟩
      exact cosetFixedOrbitMap_smul n x)
  have hφc : Continuous φ := continuous_cosetFixedOrbitMap.quotient_lift _
  have hVEi : ∀ n : Subgroup.normalizer (H : Set G), n • (Prod.fst ⁻¹' (fixedPointsIn H B : Set _) :
      Set (fixedSubMulAction H Y × FixedOrbitSpace K (G ⧸ H))) ⊆
        Prod.fst ⁻¹' (fixedPointsIn H B : Set _) := by
    rintro n _ ⟨x, hx, rfl⟩
    exact (fixedPointsIn H B).smul_mem n hx
  have hpre : φ ⁻¹' (Quotient.mk _ '' (fixedPointsIn K B : Set _)) =
      Quotient.mk _ '' (Prod.fst ⁻¹' (fixedPointsIn H B : Set _)) := by
    ext q
    induction q using Quotient.inductionOn with | h x => ?_
    obtain ⟨v, e⟩ := x
    induction e using Quotient.inductionOn with | h q => ?_
    refine (mk_mem_image_mk_iff hKi).trans (Iff.trans ?_ (mk_mem_image_mk_iff hVEi).symm)
    obtain ⟨q, hq⟩ := q
    induction q using QuotientGroup.induction_on with | H g => ?_
    change g • (v : Y) ∈ B ↔ (v : Y) ∈ B
    exact ⟨fun hv => by simpa using B.smul_mem g⁻¹ hv, fun hv => B.smul_mem g hv⟩
  have hTc : IsClosed (Quotient.mk _ '' (fixedPointsIn K B : Set _) : Set (FixedOrbitSpace K Y)) :=
    isClosed_image_mk (hBc.preimage continuous_subtype_val) hKi
  have : T2Space (orbitRel.Quotient (Subgroup.normalizer (H : Set G))
      (fixedSubMulAction H Y × FixedOrbitSpace K (G ⧸ H))) := t2Space_orbitRel_quotient
  have hφcov : range φ ∪ Quotient.mk _ '' (fixedPointsIn K B : Set _) = univ := by
    refine eq_univ_of_forall fun q => ?_
    induction q using Quotient.inductionOn with | h y => ?_
    by_cases hy : (y : Y) ∈ B
    · exact Or.inr ⟨y, hy, rfl⟩
    obtain ⟨g, hg⟩ := hmove y hy
    have hgB : g • (y : Y) ∉ B := fun hgy => hy (by simpa using B.smul_mem g⁻¹ hgy)
    refine Or.inl ⟨Quotient.mk _ (⟨g • (y : Y), hg⟩, Quotient.mk _ ⟨((g⁻¹ : G) : G ⧸ H), ?_⟩), ?_⟩
    · intro k hk
      change ((k * g⁻¹ : G) : G ⧸ H) = ((g⁻¹ : G) : G ⧸ H)
      refine (QuotientGroup.eq.2 ?_).symm
      rw [← hstab _ hgB hg, mem_stabilizer_iff, inv_inv, mul_smul, mul_smul, inv_smul_smul,
        y.2 k hk]
    · refine congrArg (Quotient.mk _) (Subtype.ext ?_)
      exact inv_smul_smul g (y : Y)
  have hφinj : InjOn φ (φ ⁻¹' (Quotient.mk _ '' (fixedPointsIn K B : Set _)))ᶜ := by
    rw [hpre]
    intro a ha b hb hab
    induction a using Quotient.inductionOn with | h x => ?_
    induction b using Quotient.inductionOn with | h x' => ?_
    obtain ⟨v, e⟩ := x
    obtain ⟨v', e'⟩ := x'
    have hv' : (v' : Y) ∉ B := fun hw => hb ⟨(v', e'), hw, rfl⟩
    induction e using Quotient.inductionOn with | h q => ?_
    induction e' using Quotient.inductionOn with | h q' => ?_
    obtain ⟨q, hq⟩ := q
    obtain ⟨q', hq'⟩ := q'
    induction q using QuotientGroup.induction_on with | H g => ?_
    induction q' using QuotientGroup.induction_on with | H g' => ?_
    obtain ⟨m, hm⟩ : ∃ m : Subgroup.normalizer (K : Set G),
        m • (⟨g' • (v' : Y), _⟩ : fixedSubMulAction K Y) = ⟨g • (v : Y), _⟩ := Quotient.exact hab
    have hm : (m : G) • g' • (v' : Y) = g • (v : Y) := congrArg Subtype.val hm
    have hgv : (g⁻¹ * m * g') • (v' : Y) = v := by
      rw [mul_smul, mul_smul, hm, inv_smul_smul]
    refine Quotient.sound ⟨⟨g⁻¹ * m * g', hnorm _ v' hv' v'.2 (hgv ▸ v.2)⟩,
      Prod.ext (Subtype.ext hgv) (Quotient.sound ⟨m⁻¹, Subtype.ext ?_⟩)⟩
    change (((m⁻¹ : Subgroup.normalizer (K : Set G)) : G) * g : G) =
      (((g' * (g⁻¹ * m * g')⁻¹ : G)) : G ⧸ H)
    congr 1
    rw [Subgroup.coe_inv]
    group
  have h₃ := (cohomologyFG_iff_of_relHomeomorph hφc hTc hφcov hφinj).2 hT
  have hφ := eulerChar_eq_of_relHomeomorph hφc hTc hφcov hφinj
  rw [hpre] at h₃ hφ
  rw [← hφ, ← hψ]
  exact eulerChar_orbit_prod_finite f.ker (fun n hn => (hker n).1 hn) hVc hVi hst h₁ h₂ h₃

end Step

end TopComb
