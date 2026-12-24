module

public import TopComb.TransformationGroups.Coinduction
public import TopComb.TransformationGroups.MappingSpaces
public import TopComb.TransformationGroups.OrbitSpace
public import TopComb.TransformationGroups.VectorBundle.Induction

/-!
# Induction and coinduction on spaces of equivariant maps

Let `H` be a subgroup of a topological group `G`. The spaces `C_G(X, Y)` of `G`-maps carry the
compact-open topology. T. tom Dieck, *Transformation Groups*, Exercise I.(4.14).12, asks under which
conditions the bijections `Top_G(G ×_H X, Y) ≅ Top_H(X, res Y)` and
`Top_G(Y, m_H^G X) ≅ Top_H(res Y, X)` are homeomorphisms.

* `TopComb.TwistedProduct.inductionHomeomorphOfLocallyCompact`,
  `TopComb.TwistedProduct.inductionHomeomorphOfCompactSubgroup`,
  `TopComb.TwistedProduct.inductionHomeomorphOfLocalSection`: the first bijection is a homeomorphism
  if `X` is locally compact, or if `X` is Hausdorff (more generally, an `R₁`-space) and either `H`
  is compact or `G → G/H` has a local section.
* `TopComb.TwistedProduct.continuous_extendInduction`: the general criterion, that every compact
  subset of `G ×_H X` is the image of a compact subset of `G × X`.
* `TopComb.Coinduced.coinductionHomeomorph`: the second bijection is a homeomorphism if `Y` is
  Hausdorff or locally compact.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MulAction

namespace TopComb

/-! ### Continuity of maps into mapping spaces -/

section MappingSpaces

variable {T X Y : Type*} [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace Y]

/-- A map `Φ : T → C(X, Y)` is continuous if `(t, x) ↦ Φ(t)(x)` is continuous on `T × K` for every
compact subset `K` of `X`. -/
theorem continuous_continuousMap_of_isCompact {Φ : T → C(X, Y)}
    (h : ∀ K : Set X, IsCompact K → Continuous fun p : T × K => Φ p.1 p.2) : Continuous Φ := by
  rw [ContinuousMap.compactOpen_eq_iInf_induced]
  refine continuous_iInf_rng.2 fun K => continuous_iInf_rng.2 fun hK => continuous_induced_rng.2 ?_
  exact ContinuousMap.continuous_of_continuous_uncurry _ (h K hK)

/-- The evaluation `C(X, Y) × K → Y` is continuous for every compact subset `K` of `X`, if `X` is an
`R₁`-space (for instance a Hausdorff space) or locally compact. -/
theorem continuous_eval_of_isCompact (hX : R1Space X ∨ LocallyCompactSpace X) {K : Set X}
    (hK : IsCompact K) : Continuous fun p : C(X, Y) × K => p.1 p.2 := by
  rcases hX with h | h
  · have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    exact ContinuousEval.continuous_eval.comp
      (((ContinuousMap.continuous_restrict K).comp continuous_fst).prodMk continuous_snd)
  · exact ContinuousEval.continuous_eval.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

end MappingSpaces

/-! ### Induction -/

namespace TwistedProduct

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}
  {X : Type*} [TopologicalSpace X] [MulAction H X]
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y]

/-- The map `C_G(G ×_H X, Y) → C_H(X, res Y)`, `F ↦ (x ↦ F [e, x])`, is continuous. -/
theorem continuous_restrictInduction :
    Continuous (restrictInduction : EquivariantMap G (TwistedProduct H X) Y →
      EquivariantMap H X Y) :=
  EquivariantMap.isInducing_toContinuousMap.continuous_iff.2
    ((ContinuousMap.continuous_precomp ⟨_, continuous_mk_one⟩).comp
      EquivariantMap.isInducing_toContinuousMap.continuous)

variable [ContinuousSMul G Y]

omit [IsTopologicalGroup G] in
/-- For an `R₁`-space `X`, the map `C(X, Y) → C(G × X, Y)`, `f ↦ ((g, x) ↦ g f(x))`, is
continuous. -/
theorem continuous_smulExtension [R1Space X] :
    Continuous fun f : C(X, Y) => (⟨fun p : G × X => p.1 • f p.2, by fun_prop⟩ : C(G × X, Y)) := by
  refine continuous_continuousMap_of_isCompact fun K hK => ?_
  let L : Set X := Prod.snd '' K
  have hL : IsCompact L := hK.image continuous_snd
  let s : K → L := fun p => ⟨p.1.2, p.1, p.2, rfl⟩
  have hs : Continuous s := by fun_prop
  exact (by fun_prop : Continuous fun p : C(X, Y) × K => p.2.1.1).smul
    ((continuous_eval_of_isCompact (.inl inferInstance) hL).comp
      (continuous_fst.prodMk (hs.comp continuous_snd)))

/-- **The inverse of the induction bijection is continuous** for an `R₁`-space `X`, if every compact
subset of `G ×_H X` is the image of a compact subset of `G × X`. -/
theorem continuous_extendInduction [R1Space X]
    (h : ∀ K : Set (TwistedProduct H X), IsCompact K →
      ∃ C : Set (G × X), IsCompact C ∧ mk' '' C = K) :
    Continuous (extendInduction : EquivariantMap H X Y →
      EquivariantMap G (TwistedProduct H X) Y) := by
  refine EquivariantMap.isInducing_toContinuousMap.continuous_iff.2
    (ContinuousMap.continuous_compactOpen.2 fun K hK U hU => ?_)
  obtain ⟨C, hC, rfl⟩ := h K hK
  convert (ContinuousMap.isOpen_setOfPred_mapsTo hC hU).preimage
    ((continuous_smulExtension (G := G) (X := X) (Y := Y)).comp
      (EquivariantMap.isInducing_toContinuousMap (G := H)).continuous) using 1
  ext f
  change MapsTo (extendInduction f) (mk' '' C) U ↔ MapsTo (fun p : G × X => p.1 • f p.2) C U
  rw [mapsTo_image_iff]
  exact Iff.of_eq (congrArg (MapsTo · C U) (funext fun p => extendInduction_mk f p.1 p.2))

/-- **Induction as a homeomorphism of mapping spaces, `X` locally compact** (tom Dieck,
*Transformation Groups*, Exercise I.(4.14).12): the bijection `C_G(G ×_H X, Y) ≅ C_H(X, res Y)`,
`F ↦ (x ↦ F [e, x])`, is a homeomorphism for the compact-open topologies. -/
def inductionHomeomorphOfLocallyCompact [ContinuousConstSMul H X] [LocallyCompactSpace X] :
    EquivariantMap G (TwistedProduct H X) Y ≃ₜ EquivariantMap H X Y where
  toEquiv := inductionEquiv
  continuous_toFun := continuous_restrictInduction
  continuous_invFun := by
    refine EquivariantMap.isInducing_toContinuousMap.continuous_iff.2
      (ContinuousMap.continuous_of_continuous_uncurry _ ((continuous_prod_iff (H := H)).2 ?_))
    change Continuous fun q : EquivariantMap H X Y × (G × X) => extendInduction q.1 (mk q.2.1 q.2.2)
    simp only [extendInduction_mk]
    exact (continuous_fst.comp continuous_snd).smul (ContinuousEval.continuous_eval.comp
      ((EquivariantMap.isInducing_toContinuousMap.continuous.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd)))

/-- For a compact subgroup `H`, the preimage in `G × X` of a compact subset of `G ×_H X` is
compact. -/
theorem isProperMap_mk' [ContinuousSMul H X] [CompactSpace H] :
    IsProperMap (mk' : G × X → TwistedProduct H X) := by
  let e : G × X ≃ₜ G × X := (Homeomorph.inv G).prodCongr (Homeomorph.refl X)
  have : ContinuousSMul H G := ⟨(continuous_subtype_val.comp continuous_fst).mul continuous_snd⟩
  exact (isProperMap_orbitRel_mk (G := H) (X := G × X)).comp e.isProperMap

/-- **Induction as a homeomorphism of mapping spaces, `H` compact** (tom Dieck, *Transformation
Groups*, Exercise I.(4.14).12): for a compact subgroup `H` and an `R₁`-space `X`, for instance a
Hausdorff space, the bijection `C_G(G ×_H X, Y) ≅ C_H(X, res Y)` is a homeomorphism. -/
def inductionHomeomorphOfCompactSubgroup [ContinuousSMul H X] [CompactSpace H] [R1Space X] :
    EquivariantMap G (TwistedProduct H X) Y ≃ₜ EquivariantMap H X Y where
  toEquiv := inductionEquiv
  continuous_toFun := continuous_restrictInduction
  continuous_invFun := continuous_extendInduction fun K hK =>
    ⟨mk' ⁻¹' K, isProperMap_mk'.isCompact_preimage hK,
      image_preimage_eq K fun z => let ⟨g, x, h⟩ := mk_surjective z; ⟨(g, x), h⟩⟩

omit [MulAction H X] [TopologicalSpace X] in
/-- Every neighbourhood of a point of a coset space `G/H` contains a closed neighbourhood. -/
theorem exists_isClosed_mem_nhds_quotient {U : Set (G ⧸ H)} {q : G ⧸ H} (hU : U ∈ 𝓝 q) :
    ∃ A ∈ 𝓝 q, IsClosed A ∧ A ⊆ U := by
  have hnhds : ∀ (r : G ⧸ H), ∀ V ∈ 𝓝 (1 : G), (· • r) '' V ∈ 𝓝 r := fun r V hV => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective r
    have h : IsOpenMap fun a : G => a • ((g : G) : G ⧸ H) :=
      QuotientGroup.isOpenMap_coe.comp (Homeomorph.mulRight g).isOpenMap
    simpa using h.image_mem_nhds hV
  have h1 : Tendsto (fun p : G × G => p.1⁻¹ • p.2 • q) (𝓝 1 ×ˢ 𝓝 1) (𝓝 q) := by
    have h : Continuous fun p : G × G => p.1⁻¹ • p.2 • q := by fun_prop
    simpa [nhds_prod_eq] using h.tendsto (1, 1)
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_prod_iff.1 (h1 hU)
  refine ⟨closure ((· • q) '' W), mem_of_superset (hnhds q W hW) subset_closure, isClosed_closure,
    fun r hr => ?_⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, hab⟩ := mem_closure_iff_nhds.1 hr _ (hnhds r V hV)
  have h6 := hVW (mk_mem_prod ha hb)
  change a⁻¹ • b • q ∈ U at h6
  change b • q = a • r at hab
  rwa [hab, inv_smul_smul] at h6

omit [IsTopologicalGroup G] [MulAction H X] [TopologicalSpace X] in
/-- For an open subgroup `H` the projection `G → G/H` has a local section, defined at `eH` only. -/
theorem hasLocalSection_of_isOpen [ContinuousMul G] (hH : IsOpen (H : Set G)) :
    HasLocalSection H := by
  have := QuotientGroup.discreteTopology hH
  exact ⟨{((1 : G) : G ⧸ H)}, isOpen_discrete _, rfl, fun _ => 1, continuousOn_const,
    fun u hu => hu.symm⟩

/-- If `G → G/H` has a local section, every compact subset of `G ×_H X` is the image of a compact
subset of `G × X`. -/
theorem exists_isCompact_image_mk' [ContinuousSMul H X] (hs : HasLocalSection H)
    {K : Set (TwistedProduct H X)} (hK : IsCompact K) :
    ∃ C : Set (G × X), IsCompact C ∧ mk' '' C = K := by
  suffices h : ∃ C : Set (G × X), IsCompact C ∧ mk' '' C ⊆ K ∧ K ⊆ mk' '' C from
    let ⟨C, hC, h1, h2⟩ := h
    ⟨C, hC, h1.antisymm h2⟩
  refine hK.induction_on (p := fun S => ∃ C : Set (G × X), IsCompact C ∧ mk' '' C ⊆ K ∧
      S ⊆ mk' '' C) ⟨∅, isCompact_empty, by simp, by simp⟩
    (fun S T hST ⟨C, hC, h1, h2⟩ => ⟨C, hC, h1, hST.trans h2⟩)
    (fun S T ⟨C, hC, h1, h2⟩ ⟨D, hD, h3, h4⟩ => ⟨C ∪ D, hC.union hD, by
      rw [image_union]
      exact union_subset h1 h3, by
      rw [image_union]
      exact union_subset_union h2 h4⟩) fun z hz => ?_
  obtain ⟨U, hU, hzU, σ, hσ, hσU⟩ := hs.exists_section (twistedProj z)
  obtain ⟨A, hA, hAc, hAU⟩ := exists_isClosed_mem_nhds_quotient (hU.mem_nhds hzU)
  let s : TwistedProduct H X → G × X := fun w =>
    (σ (twistedProj w), coordinate (σ (twistedProj w)) w)
  have hs' : ContinuousOn s (twistedProj ⁻¹' U) :=
    (hσ.comp continuous_twistedProj.continuousOn fun _ h => h).prodMk
      (continuousOn_coordinate hU hσ hσU)
  have hms : ∀ w ∈ twistedProj ⁻¹' U, mk' (s w) = w := fun w hw => mk_coordinate (hσU _ hw)
  have hsub : K ∩ twistedProj ⁻¹' A ⊆ twistedProj ⁻¹' U := fun w hw => hAU hw.2
  refine ⟨K ∩ twistedProj ⁻¹' A, inter_mem_nhdsWithin K
    (continuous_twistedProj.continuousAt.preimage_mem_nhds hA), s '' (K ∩ twistedProj ⁻¹' A),
    (hK.inter_right (hAc.preimage continuous_twistedProj)).image_of_continuousOn (hs'.mono hsub),
    ?_, fun w hw => ⟨s w, ⟨w, hw, rfl⟩, hms w (hsub hw)⟩⟩
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  rw [hms w (hsub hw)]
  exact hw.1

/-- **Induction as a homeomorphism of mapping spaces, local sections** (tom Dieck, *Transformation
Groups*, Exercise I.(4.14).12): if `G → G/H` has a local section and `X` is an `R₁`-space, for
instance a Hausdorff space, the bijection `C_G(G ×_H X, Y) ≅ C_H(X, res Y)` is a homeomorphism. -/
def inductionHomeomorphOfLocalSection [ContinuousSMul H X] [R1Space X] (hs : HasLocalSection H) :
    EquivariantMap G (TwistedProduct H X) Y ≃ₜ EquivariantMap H X Y where
  toEquiv := inductionEquiv
  continuous_toFun := continuous_restrictInduction
  continuous_invFun := continuous_extendInduction fun _ hK => exists_isCompact_image_mk' hs hK

end TwistedProduct

/-! ### Coinduction -/

namespace Coinduced

variable {G : Type*} [Group G] [TopologicalSpace G] {H : Subgroup G}
  {X : Type*} [TopologicalSpace X] [MulAction H X]
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- **Coinduction as a homeomorphism of mapping spaces** (tom Dieck, *Transformation Groups*,
Exercise I.(4.14).12): if `Y` is an `R₁`-space, for instance a Hausdorff space, or locally compact,
the bijection `C_G(Y, m_H^G X) ≅ C_H(res Y, X)`, `F ↦ (y ↦ F(y)(e))`, is a homeomorphism for the
compact-open topologies. The space `m_H^G X = Top_H(G, X)` carries the topology of pointwise
convergence, and `H` is any subgroup. -/
def coinductionHomeomorph (hY : R1Space Y ∨ LocallyCompactSpace Y) :
    EquivariantMap G Y (Coinduced H X) ≃ₜ EquivariantMap H Y X where
  toEquiv := equiv
  continuous_toFun := EquivariantMap.isInducing_toContinuousMap.continuous_iff.2
    ((ContinuousMap.continuous_postcomp ⟨_, continuous_apply 1⟩).comp
      EquivariantMap.isInducing_toContinuousMap.continuous)
  continuous_invFun := by
    refine EquivariantMap.isInducing_toContinuousMap.continuous_iff.2
      (continuous_continuousMap_of_isCompact fun K hK => continuous_iff.2 fun g => ?_)
    exact (continuous_eval_of_isCompact hY hK).comp
      ((((ContinuousMap.continuous_precomp ⟨fun y : Y => g • y, continuous_const_smul g⟩).comp
        EquivariantMap.isInducing_toContinuousMap.continuous).comp continuous_fst).prodMk
          continuous_snd)

end Coinduced

end TopComb
