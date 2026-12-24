module

public import TopComb.BurnsideRingLie.PrimeIdeals

/-!
# Compact `G`-ENRs and the Burnside ring

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Exercise IV.(2.22) 1 (p. 248): the
Burnside ring of a compact Lie group `G` can be defined with compact `G`-ENRs in place of finite
`G`-complexes.

* `eulerChar_fixedPoints_pair`: if all points of the compact `G`-ENR `Y` outside the closed
  `G`-subspace `B` have orbit type `(H)` and `(G/H)^K` is finite, then
  `χ(Y^K, B^K) = |(G/H)^K| χ(Y/G, B/G)`;
* `EulerClassGroup.marksHom_of`: for a compact `G`-ENR `X` and a finite `G`-complex `Y` with
  `χ(X^K/NK) = χ(Y^K/NK)` for all `K`, also `χ(X^K) = χ(Y^K)` for all `K`;
* `CompactGENR.marks_mem_burnsideSubring`: the function `(H) ↦ χ(X^H)` belongs to `A(G)`;
* `LieBurnsideRing.ofGENR X`: the class `[X] ∈ A(G)`, with `LieBurnsideRing.ofGENR_eq_iff`,
  `LieBurnsideRing.ofGENR_sum`, `LieBurnsideRing.ofGENR_prod`.

The proof of `marksHom_of` removes the orbit types of `X` one at a time, a minimal one first. The
normalizer `N` of `H` acts on `(G/H)^K` by right translations, and `(y, gH) ↦ gy` induces a
relative homeomorphism `(Y^H × (G/H)^K)/N → Y^K` modulo the parts over `B`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise CategoryTheory

universe u

namespace TopComb

open Cech

/-! ### The contribution of one orbit type -/

section Step

variable {G : Type u} [Group G]

/-- **The normalizer of `H` acts on `(G/H)^K`** by right translations, `n · gH = g n⁻¹ H`. -/
@[implicit_reducible]
def normalizerActionFixedPoints (H K : Subgroup G) :
    MulAction (Subgroup.normalizer (H : Set G)) (fixedSubMulAction K (G ⧸ H)) where
  smul n q := ⟨(n : NormalizerQuotient H) • (q : G ⧸ H), fun k hk => by
    rw [smul_comm, q.2 k hk]⟩
  one_smul q := Subtype.ext (one_smul (NormalizerQuotient H) (q : G ⧸ H))
  mul_smul n m q := Subtype.ext
    (mul_smul (n : NormalizerQuotient H) (m : NormalizerQuotient H) (q : G ⧸ H))

variable [TopologicalSpace G] [IsTopologicalGroup G] {H K : Subgroup G}

/-- The normalizer of `H` acts on `(G/H)^K` by continuous maps. -/
theorem continuousConstSMul_normalizerActionFixedPoints :
    letI := normalizerActionFixedPoints H K
    ContinuousConstSMul (Subgroup.normalizer (H : Set G)) (fixedSubMulAction K (G ⧸ H)) :=
  letI := normalizerActionFixedPoints H K
  ⟨fun n => ((continuous_const_smul (n : NormalizerQuotient H)).comp
    continuous_subtype_val).subtype_mk _⟩

variable {Y : Type u} [TopologicalSpace Y] [MulAction G Y]

/-- The map `Y^H × (G/H)^K → Y^K` with `(y, gH) ↦ gy`. -/
def cosetFixedPointMap (H K : Subgroup G) (Y : Type u) [MulAction G Y] :
    fixedSubMulAction H Y × fixedSubMulAction K (G ⧸ H) → fixedSubMulAction K Y := fun x =>
  ⟨cosetSMul (x.2 : G ⧸ H) x.1, fun k hk => by rw [← cosetSMul_smul, x.2.2 k hk]⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Y] in
/-- The map `(y, gH) ↦ gy` is constant on the orbits of the normalizer of `H`. -/
theorem cosetFixedPointMap_smul (n : Subgroup.normalizer (H : Set G))
    (x : fixedSubMulAction H Y × fixedSubMulAction K (G ⧸ H)) :
    letI := normalizerActionFixedPoints H K
    cosetFixedPointMap H K Y (n • x) = cosetFixedPointMap H K Y x :=
  Subtype.ext (cosetSMul_smul_smul (n : NormalizerQuotient H) (x.2 : G ⧸ H) x.1)

/-- The map `(y, gH) ↦ gy` is continuous. -/
theorem continuous_cosetFixedPointMap [ContinuousSMul G Y] :
    Continuous (cosetFixedPointMap H K Y) :=
  Continuous.subtype_mk (continuous_cosetSMul.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)) _

variable [CompactSpace G]

/-- **The contribution of one orbit type to `χ(Y^K)`**: let `Y` be a compact `G`-ENR for a compact
Lie group `G` and `B ⊆ Y` a closed `G`-subspace which is a `G`-ENR, such that all points outside `B`
have orbit type `(H)`. For every closed subgroup `K` of `G` such that `(G/H)^K` is finite,
`χ(Y^K, B^K) = |(G/H)^K| χ(Y/G, B/G)`. -/
theorem eulerChar_fixedPoints_pair (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [CompactSpace Y] (h : IsGENR G Y) (B : SubMulAction G Y) (hBc : IsClosed (B : Set Y))
    (hB : IsGENR G B) (hH : IsClosed (H : Set G))
    [hEf : Finite (fixedSubMulAction K (G ⧸ H))] [hEt : T2Space (fixedSubMulAction K (G ⧸ H))]
    (htype : ∀ y ∉ B, orbitTypeOf G y = OrbitType.mk H) :
    eulerChar (fixedSubMulAction K Y) (fixedPointsIn K B : Set _) =
      Nat.card (fixedSubMulAction K (G ⧸ H)) *
        eulerChar (orbitRel.Quotient G Y) (Quotient.mk (orbitRel G Y) '' (B : Set Y)) := by
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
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
  -- the action of the normalizer `N` of `H` on `V = Y^H` and on the finite set `E = (G/H)^K`
  let _ := normalizerActionFixedPoints H K
  have := continuousConstSMul_normalizerActionFixedPoints (H := H) (K := K)
  have hNc := Subgroup.isClosed_normalizer hH
  have hNL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNc
  have : CompactSpace (Subgroup.normalizer (H : Set G)) :=
    isCompact_iff_compactSpace.1 hNc.isCompact
  have : CompactSpace (fixedSubMulAction H Y) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := H) (X := Y)).isCompact
  have : CompactSpace (fixedSubMulAction K Y) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := K) (X := Y)).isCompact
  have hcontE : ∀ e : fixedSubMulAction K (G ⧸ H), Continuous
      fun n : Subgroup.normalizer (H : Set G) => n • e := by
    intro e
    refine Continuous.subtype_mk ?_ _
    have hmk : Continuous fun n : Subgroup.normalizer (H : Set G) => (n : NormalizerQuotient H) :=
      QuotientGroup.continuous_mk
    exact hmk.smul continuous_const
  have : ContinuousSMul (Subgroup.normalizer (H : Set G)) (fixedSubMulAction K (G ⧸ H)) :=
    ⟨continuous_prod_of_discrete_right.2 hcontE⟩
  let f := MulAction.toPermHom (Subgroup.normalizer (H : Set G)) (fixedSubMulAction K (G ⧸ H))
  have hker : ∀ n, n ∈ f.ker ↔ ∀ e : fixedSubMulAction K (G ⧸ H), n • e = e := fun n =>
    ⟨fun hn e => Equiv.congr_fun hn e, fun hn => Equiv.ext hn⟩
  have : Finite (Subgroup.normalizer (H : Set G) ⧸ f.ker) :=
    Finite.of_injective _ (QuotientGroup.kerLift_injective f)
  have hkc : IsClosed (f.ker : Set (Subgroup.normalizer (H : Set G))) := by
    have : (f.ker : Set (Subgroup.normalizer (H : Set G))) =
        ⋂ e : fixedSubMulAction K (G ⧸ H), {n | n • e = e} := by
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
    refine Subtype.ext ?_
    change (n : NormalizerQuotient H) • (e : G ⧸ H) = e
    rw [hn1, one_smul]
  -- finite type
  have h₂ := hV.cohomologyFG_orbit_pair hNL (fixedPointsIn H B) hVc (hB.isGENR_fixedPointsIn H)
  have hTc : IsClosed (fixedPointsIn K B : Set (fixedSubMulAction K Y)) :=
    hBc.preimage continuous_subtype_val
  have hT := (h.fixedPoints K).isENR.cohomologyFG_pair hTc (hB.isGENR_fixedPointsIn K).isENR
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
  -- the relative homeomorphism `(V × E)/N → Y^K`
  let φ : orbitRel.Quotient (Subgroup.normalizer (H : Set G))
      (fixedSubMulAction H Y × fixedSubMulAction K (G ⧸ H)) → fixedSubMulAction K Y :=
    Quotient.lift (cosetFixedPointMap H K Y) (by
      rintro _ x ⟨n, rfl⟩
      exact cosetFixedPointMap_smul n x)
  have hφc : Continuous φ := continuous_cosetFixedPointMap.quotient_lift _
  have hVEi : ∀ n : Subgroup.normalizer (H : Set G), n • (Prod.fst ⁻¹' (fixedPointsIn H B : Set _) :
      Set (fixedSubMulAction H Y × fixedSubMulAction K (G ⧸ H))) ⊆
        Prod.fst ⁻¹' (fixedPointsIn H B : Set _) := by
    rintro n _ ⟨x, hx, rfl⟩
    exact (fixedPointsIn H B).smul_mem n hx
  have hpre : φ ⁻¹' (fixedPointsIn K B : Set _) =
      Quotient.mk _ '' (Prod.fst ⁻¹' (fixedPointsIn H B : Set _)) := by
    ext q
    induction q using Quotient.inductionOn with | h x => ?_
    obtain ⟨v, q, hq⟩ := x
    refine Iff.trans ?_ (mk_mem_image_mk_iff hVEi).symm
    induction q using QuotientGroup.induction_on with | H g => ?_
    change g • (v : Y) ∈ B ↔ (v : Y) ∈ B
    exact ⟨fun hv => by simpa using B.smul_mem g⁻¹ hv, fun hv => B.smul_mem g hv⟩
  have : T2Space (orbitRel.Quotient (Subgroup.normalizer (H : Set G))
      (fixedSubMulAction H Y × fixedSubMulAction K (G ⧸ H))) := t2Space_orbitRel_quotient
  have hφcov : range φ ∪ (fixedPointsIn K B : Set _) = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : (y : Y) ∈ B
    · exact Or.inr hy
    obtain ⟨g, hg⟩ := hmove y hy
    have hgB : g • (y : Y) ∉ B := fun hgy => hy (by simpa using B.smul_mem g⁻¹ hgy)
    refine Or.inl ⟨Quotient.mk _ (⟨g • (y : Y), hg⟩, ⟨((g⁻¹ : G) : G ⧸ H), ?_⟩), ?_⟩
    · intro k hk
      change ((k * g⁻¹ : G) : G ⧸ H) = ((g⁻¹ : G) : G ⧸ H)
      refine (QuotientGroup.eq.2 ?_).symm
      rw [← hstab _ hgB hg, mem_stabilizer_iff, inv_inv, mul_smul, mul_smul, inv_smul_smul,
        y.2 k hk]
    · exact Subtype.ext (inv_smul_smul g (y : Y))
  have hφinj : InjOn φ (φ ⁻¹' (fixedPointsIn K B : Set _))ᶜ := by
    rw [hpre]
    intro a ha b hb hab
    induction a using Quotient.inductionOn with | h x => ?_
    induction b using Quotient.inductionOn with | h x' => ?_
    obtain ⟨v, q, hq⟩ := x
    obtain ⟨v', q', hq'⟩ := x'
    have hv' : (v' : Y) ∉ B := fun hw => hb ⟨(v', ⟨q', hq'⟩), hw, rfl⟩
    induction q using QuotientGroup.induction_on with | H g => ?_
    induction q' using QuotientGroup.induction_on with | H g' => ?_
    have hm : g • (v : Y) = g' • (v' : Y) := congrArg Subtype.val hab
    have hgv : (g⁻¹ * g') • (v' : Y) = v := by
      rw [mul_smul, ← hm, inv_smul_smul]
    refine Quotient.sound ⟨⟨g⁻¹ * g', hnorm _ v' hv' v'.2 (hgv ▸ v.2)⟩,
      Prod.ext (Subtype.ext hgv) (Subtype.ext ?_)⟩
    change (((g' * (g⁻¹ * g')⁻¹ : G)) : G ⧸ H) = (g : G ⧸ H)
    congr 1
    group
  have h₃ := (cohomologyFG_iff_of_relHomeomorph hφc hTc hφcov hφinj).2 hT
  have hφ := eulerChar_eq_of_relHomeomorph hφc hTc hφcov hφinj
  rw [hpre] at h₃ hφ
  rw [← hφ, ← hψ]
  exact eulerChar_orbit_prod_finite f.ker (fun n hn => (hker n).1 hn) hVc hVi hst h₁ h₂ h₃

end Step

/-! ### The marks of compact `G`-ENRs -/

section Marks

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

attribute [local instance] finiteFixedOrbits_of_fact

namespace EulerClassGroup

omit [T2Space G] in
/-- **One orbit type is removed**: let `B` be a closed `G`-subspace of the compact `G`-ENR `X` which
is a `G`-ENR, such that all points outside `B` have orbit type `(H)`. Then
`u'(X) = u'(B) + χ(X/G, B/G) u'(G/H)` in `U'(G)`, and
`χ(X^K) = χ(B^K) + χ(X/G, B/G) χ((G/H)^K)` if `NK/K` is finite. -/
theorem of_eq_add_and_fixedEulerChar_eq_add (X : CompactGENR G) (B : SubMulAction G X)
    (hBc : IsClosed (B : Set X)) (hB : IsGENR G B) [CompactSpace B] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (htype : ∀ y ∉ B, orbitTypeOf G y = OrbitType.mk H) :
    of X = of ⟨B, hB⟩ + eulerChar (orbitRel.Quotient G X)
        (Quotient.mk (orbitRel G X) '' (B : Set X)) • of (CompactGENR.orbit hG.out H hH) ∧
      ∀ K : SubgroupSpace G, Finite (NormalizerQuotient K.toSubgroup) →
        fixedEulerChar K.toSubgroup X = fixedEulerChar K.toSubgroup B +
          eulerChar (orbitRel.Quotient G X) (Quotient.mk (orbitRel G X) '' (B : Set X)) *
            fixedEulerChar K.toSubgroup (G ⧸ H) := by
  have := X.isGENR.continuousSMul
  have := X.isGENR.isENR.metrizableSpace
  have : IsClosed (H : Set G) := hH
  refine ⟨ext_eulerHom fun K hK => ?_, fun K hK => ?_⟩
  · obtain ⟨hE, _⟩ := X.isGENR.isENR_fixedOrbitSpace hG.out hK
    obtain ⟨hE', _⟩ := hB.isENR_fixedOrbitSpace hG.out hK
    have hMc := Subgroup.isClosed_normalizer hK
    have : CompactSpace (Subgroup.normalizer (K : Set G)) :=
      isCompact_iff_compactSpace.1 hMc.isCompact
    have : CompactSpace (fixedSubMulAction K X) :=
      isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := K) (X := X)).isCompact
    have hTc : IsClosed (Quotient.mk _ '' (fixedPointsIn K B : Set _) :
        Set (FixedOrbitSpace K X)) :=
      isClosed_image_mk (hBc.preimage continuous_subtype_val) (by
        rintro n _ ⟨v, hv, rfl⟩
        exact (fixedPointsIn K B).smul_mem n hv)
    have key := eulerChar_fixedOrbitSpace_pair hG.out X.isGENR B hBc hB hH hK htype
    rw [IsENR.eulerChar_pair hE hTc (hE'.of_homeomorph (fixedOrbitSpaceSubHomeomorph K B)),
      ← eulerChar_eq_of_homeomorph (fixedOrbitSpaceSubHomeomorph K B) (A := ∅) rfl,
      card_fixedOrbitSpace_quotient, sub_eq_iff_eq_add] at key
    rw [map_add, map_zsmul, eulerHom_of, eulerHom_of, eulerHom_of, fixedOrbitEulerChar_orbit hH hK,
      smul_eq_mul, mul_comm, add_comm]
    exact key
  · have hfin := finite_fixedSubMulAction_quotient hG.out K hK hH
    have hTc : IsClosed (fixedPointsIn K.toSubgroup B : Set (fixedSubMulAction K.toSubgroup X)) :=
      hBc.preimage continuous_subtype_val
    have : CompactSpace (fixedSubMulAction K.toSubgroup X) :=
      isCompact_iff_compactSpace.1
        (isClosed_fixedSubMulAction (H := K.toSubgroup) (X := X)).isCompact
    have key := eulerChar_fixedPoints_pair (K := K.toSubgroup) hG.out X.isGENR B hBc hB hH htype
    rw [IsENR.eulerChar_pair (X.isGENR.fixedPoints _).isENR hTc (hB.isGENR_fixedPointsIn _).isENR,
      sub_eq_iff_eq_add] at key
    have hBe : fixedEulerChar K.toSubgroup B =
        eulerChar ↥(fixedPointsIn K.toSubgroup B : Set (fixedSubMulAction K.toSubgroup X)) ∅ :=
      eulerChar_eq_of_homeomorph (fixedPointsInHomeomorph K.toSubgroup B) preimage_empty
    rw [fixedEulerChar_eq_card (X := G ⧸ H), hBe, mul_comm, add_comm]
    exact key

/-- `χ(X^K) = χ(Y^K)` for finite `NK/K`, if `X` is a compact `G`-ENR and `Y` a finite `G`-complex
with `u'(X) = u'(Y)`. -/
theorem marksHom_of_apply (n : ℕ) : ∀ X : CompactGENR G,
    (range (orbitTypeOf G : X → OrbitType G)).ncard = n →
      ∀ K : SubgroupSpace G, Finite (NormalizerQuotient K.toSubgroup) →
        marksHom (of X) (.mk K) = X.marks (.mk K) := by
  induction n with
  | zero =>
    intro X hX K _
    have hfin := X.isGENR.finite_range_orbitTypeOf hG.out
    have : IsEmpty X := range_eq_empty_iff.1 ((ncard_eq_zero hfin).1 hX)
    have h0 : of X = 0 := ext_eulerHom fun K hK => by
      rw [map_zero]
      exact fixedOrbitEulerChar_of_isEmpty K
    rw [h0, map_zero]
    exact (fixedEulerChar_of_isEmpty _).symm
  | succ n ih =>
    intro X hX K hK
    have hfin := X.isGENR.finite_range_orbitTypeOf hG.out
    have := X.isGENR.continuousSMul
    have := X.isGENR.isENR.metrizableSpace
    obtain ⟨o, ⟨⟨x₀, rfl⟩, hmin⟩⟩ := hfin.exists_minimal
      (nonempty_of_ncard_ne_zero (hX ▸ Nat.succ_ne_zero n))
    have hH : IsClosed (stabilizer G x₀ : Set G) := isClosed_stabilizer_of_continuousSMul x₀
    let S : Set (OrbitType G) := range (orbitTypeOf G : X → OrbitType G) \ {orbitTypeOf G x₀}
    have hS : ∀ x y : X, orbitTypeOf G x ∈ S → orbitTypeOf G x ≤ orbitTypeOf G y →
        orbitTypeOf G y ∈ S := by
      refine fun x y hx hxy => ⟨mem_range_self y, fun hy => hx.2 ?_⟩
      have h₁ : orbitTypeOf G x ≤ orbitTypeOf G x₀ := (show orbitTypeOf G y = _ from hy) ▸ hxy
      exact orbitType_mk_eq_of_le_of_le (isClosed_stabilizer_of_continuousSMul x) h₁
        (hmin (mem_range_self x) h₁)
    obtain ⟨hBc, hB⟩ := X.isGENR.isClosed_and_isGENR_pointsOfTypeIn hG.out hS
    have : CompactSpace (pointsOfTypeIn S X) := isCompact_iff_compactSpace.1 hBc.isCompact
    obtain ⟨h₁, h₂⟩ := of_eq_add_and_fixedEulerChar_eq_add X (pointsOfTypeIn S X) hBc hB hH
      fun y hy => by_contra fun hne => hy ⟨mem_range_self y, hne⟩
    have hrange : range (orbitTypeOf G : pointsOfTypeIn S X → OrbitType G) = S := by
      ext o
      constructor
      · rintro ⟨y, rfl⟩
        rw [show orbitTypeOf G y = orbitTypeOf G (y : X) from
          congrArg OrbitType.mk (SubMulAction.stabilizer_of_subMul y)]
        exact y.2
      · intro ho
        obtain ⟨y, rfl⟩ := ho.1
        exact ⟨⟨y, ho⟩, congrArg OrbitType.mk
          (SubMulAction.stabilizer_of_subMul (⟨y, ho⟩ : pointsOfTypeIn S X))⟩
    have hIH := ih ⟨pointsOfTypeIn S X, hB⟩ (by
      refine (congrArg ncard hrange).trans ?_
      rw [ncard_sdiff_singleton_of_mem (mem_range_self x₀), hX, Nat.add_sub_cancel]) K hK
    rw [h₁, map_add, map_zsmul, marksHom_orbit, LocallyConstant.add_apply,
      LocallyConstant.smul_apply, hIH]
    exact (h₂ K hK).symm

/-- **The Euler characteristics `χ(X^K)` are determined by the numbers `χ(X^K/NK)`**: for a compact
`G`-ENR `X` and a finite `G`-complex `Y` with `u'(X) = u'(Y)` one has `χ(X^K) = χ(Y^K)` for all
closed subgroups `K`. -/
theorem marksHom_of (X : CompactGENR G) : marksHom (of X) = X.marks := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_sum_eq_zero hG.out _ (fun H K h => ?_) fun H hH => ?_
  · simp only [LocallyConstant.coe_sub, Pi.sub_apply, marksHom_eq_of_torus _ h,
      X.marks_eq_of_torus h]
  · refine finsum_eq_zero_of_forall_eq_zero fun w => ?_
    rw [LocallyConstant.sub_apply, sub_eq_zero]
    exact marksHom_of_apply _ X rfl _ (mk_mem_finiteWeylClasses_iff.1
      (mem_finiteWeylClasses_of_le hG.out (mk_mem_finiteWeylClasses_iff.2 hH)
        (SubgroupClassSpace.mk_le_mk (H.le_weylSpan w))))

end EulerClassGroup

end Marks

/-! ### The Burnside ring of compact `G`-ENRs -/

section Ring

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

attribute [local instance] finiteFixedOrbits_of_fact

/-- **Compact `G`-ENRs define elements of `A(G)`** (tom Dieck, *Transformation Groups*,
Exercise IV.(2.22) 1 (p. 248)): for a compact `G`-ENR `X` there is a finite `G`-complex with the
same Euler characteristics of the fixed point sets. -/
theorem CompactGENR.marks_mem_burnsideSubring (X : CompactGENR G) :
    X.marks ∈ burnsideSubring G := ⟨EulerClassGroup.of X, EulerClassGroup.marksHom_of X⟩

namespace LieBurnsideRing

/-- **The class `[X] ∈ A(G)` of a compact `G`-ENR `X`**. -/
def ofGENR (X : CompactGENR G) : LieBurnsideRing G := ⟨X.marks, X.marks_mem_burnsideSubring⟩

/-- `φ_H[X] = χ(X^H)` for a compact `G`-ENR `X`. -/
@[simp]
theorem mark_ofGENR (H : SubgroupSpace G) (X : CompactGENR G) :
    mark H (ofGENR X) = fixedEulerChar H.toSubgroup X := rfl

/-- For finite `G`-complexes the two definitions of `[Y]` agree. -/
theorem ofGENR_ofFiniteGComplex (Y : FiniteGComplex G) :
    ofGENR (CompactGENR.ofFiniteGComplex hG.out Y) = of Y := rfl

/-- `[X] = [Y]` if and only if `χ(X^H) = χ(Y^H)` for all closed subgroups `H`. -/
theorem ofGENR_eq_iff {X Y : CompactGENR G} : ofGENR X = ofGENR Y ↔
    ∀ H : Subgroup G, IsClosed (H : Set G) → fixedEulerChar H X = fixedEulerChar H Y :=
  ⟨fun h H hH => congrArg (mark (.mk H hH)) h, fun h => ext_mark fun H => h _ H.isClosed⟩

/-- Every element of `A(G)` is the class of a compact `G`-ENR. -/
theorem ofGENR_surjective : Function.Surjective (ofGENR : CompactGENR G → LieBurnsideRing G) :=
  fun x => by
    obtain ⟨Y, rfl⟩ := of_surjective x
    exact ⟨_, ofGENR_ofFiniteGComplex Y⟩

/-- `[X × Y] = [X] [Y]`. -/
theorem ofGENR_prod (X Y : CompactGENR G) :
    ofGENR (X.prod hG.out Y) = ofGENR X * ofGENR Y := Subtype.ext (CompactGENR.marks_prod X Y)

/-- `[X ⊔ Y] = [X] + [Y]`. -/
theorem ofGENR_sum (X Y : CompactGENR G) :
    ofGENR (X.sum hG.out Y) = ofGENR X + ofGENR Y := Subtype.ext (by
  change (X.sum hG.out Y).marks = X.marks + Y.marks
  rw [← EulerClassGroup.marksHom_of, ← EulerClassGroup.of_add_of, map_add,
    EulerClassGroup.marksHom_of, EulerClassGroup.marksHom_of])

end LieBurnsideRing

end Ring

end TopComb
