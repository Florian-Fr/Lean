module

public import TopComb.TransformationGroups.UnitaryOverDiskSingular
public import TopComb.TransformationGroups.SliceTheorem
public import TopComb.Dimension.SectionExtension

/-!
# `G`-spaces that are determined by their singular bundle

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Example V.5.2
(pp. 251–252). Let `X` have a collar of its boundary `B`, with contractible interior, and let `W`
be a `G`-space over `X` with orbit type `G/K` over `B` and `G/H` over `X - B`. By the First
Classification Theorem V.5.1, `W` is given by its singular bundle `σ`, the part of `W` over `B`,
and by an attaching map, that is a cross section of the bundle `σ^H → B` with fibre `(G/K)^H`. If
`(G/K)^H` is so highly connected that any two such cross sections are homotopic, then `W` is
determined by `σ`. The book reads this from the vanishing of the groups `Hⁱ(B; π_i((G/K)^H))`; here
it follows from the extension of cross sections of Lemma II.9.2.

* `TopComb.SpaceOver.exists_fixedPoints_trivialization`: `σ^H → B` is locally trivial with fibre
  `(G/K)^H`.
* `TopComb.SpaceOver.exists_fixedPoints_homotopy`: two cross sections of `σ^H → B` are homotopic
  through cross sections.
* `TopComb.equivalent_iff_singularPart_equivalent`: `W ≅ W'` over `X` if and only if `σ ≅ σ'`
  over `B`.
-/

@[expose] public section

noncomputable section

open Set MulAction Topology unitInterval

open scoped ContDiff Manifold

namespace TopComb

section Fixed

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} {B F : Type*} [TopologicalSpace B] [TopologicalSpace F] [MulAction G F]
  [ContinuousSMul G F] [T2Space F] {τ : B → OrbitType G}

/-- **`σ^H → B` is locally trivial with fibre `(G/K)^H`**, for a `G`-space `σ` over a compact space
`B` with orbit type `G/K` everywhere. -/
theorem SpaceOver.exists_fixedPoints_trivialization
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [CompactSpace B]
    (s : SpaceOver τ F) (hτ : ∀ b, τ b = OrbitType.mk K) (b : B) :
    ∃ (U : Set B) (_ : IsOpen U) (_ : b ∈ U)
      (φ : fixedSubMulAction H (G ⧸ K) × U ≃ₜ
        (fun y : fixedSubMulAction H F => s.proj (y : F)) ⁻¹' U),
      ∀ z, s.proj ((φ z).1 : F) = z.2 := by
  have : CompactSpace F := compactSpace_iff_orbitRel_quotient.2 s.homeo.symm.compactSpace
  obtain ⟨-, d, cs, hL⟩ := hG
  let _ := cs
  have : LieGroup (𝓡 d) ∞ G := hL
  have hX : ∀ x : F, IsOrbitOfType (orbit G x) K := fun x =>
    orbitTypeOf_eq_mk_iff_isOrbitOfType.1 (by rw [s.orbitTypeOf_eq, hτ])
  obtain ⟨A, φ, hA, hb, hφ, hφG⟩ :=
    exists_localTrivialization_of_lieGroup (𝓡 d) hX (s.homeo.symm b)
  let U : Set B := s.homeo.symm ⁻¹' A
  have hπ : ∀ z : (G ⧸ K) × A, s.proj (φ z : F) = s.homeo z.2 := fun z =>
    congrArg s.homeo (hφ z)
  have hinA : ∀ y : F, s.proj y ∈ U → (Quotient.mk (orbitRel G F) y) ∈ A := fun y hy => by
    have : s.homeo.symm (s.proj y) = Quotient.mk (orbitRel G F) y := s.homeo.symm_apply_apply _
    rwa [mem_preimage, this] at hy
  have hsnd : ∀ y : (Quotient.mk (orbitRel G F)) ⁻¹' A,
      ((φ.symm y).2 : orbitRel.Quotient G F) = Quotient.mk (orbitRel G F) (y : F) := fun y => by
    have h := hφ (φ.symm y)
    rw [φ.apply_symm_apply] at h
    exact h.symm
  have hsymm : ∀ (g : G) (y : (Quotient.mk (orbitRel G F)) ⁻¹' A), g • (y : F) = y →
      g • (φ.symm y).1 = (φ.symm y).1 := fun g y hy => by
    have h := hφG g (φ.symm y)
    rw [φ.apply_symm_apply, hy] at h
    have h1 : φ (g • (φ.symm y).1, (φ.symm y).2) = φ (φ.symm y) := by
      rw [φ.apply_symm_apply]
      exact Subtype.ext h
    exact congrArg Prod.fst (φ.injective h1)
  let f : fixedSubMulAction H (G ⧸ K) × U →
      (fun y : fixedSubMulAction H F => s.proj (y : F)) ⁻¹' U := fun z =>
    ⟨⟨φ ((z.1 : G ⧸ K), ⟨s.homeo.symm z.2, z.2.2⟩), fun h hh => by
      rw [← hφG]
      exact congrArg (fun q => (φ (q, _) : F)) (z.1.2 h hh)⟩, by
      rw [mem_preimage, hπ, s.homeo.apply_symm_apply]
      exact z.2.2⟩
  let k : (fun y : fixedSubMulAction H F => s.proj (y : F)) ⁻¹' U →
      fixedSubMulAction H (G ⧸ K) × U := fun y =>
    (⟨(φ.symm ⟨(y.1 : F), hinA _ y.2⟩).1, fun h hh => hsymm h _ (y.1.2 h hh)⟩, ⟨_, y.2⟩)
  have hf : Continuous f := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp
      (φ.continuous.comp (Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _)))) _) _
    · exact continuous_subtype_val.comp continuous_fst
    · exact s.homeo.symm.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hk : Continuous k := by
    refine Continuous.prodMk (Continuous.subtype_mk (continuous_fst.comp
      (φ.symm.continuous.comp (Continuous.subtype_mk ?_ _))) _) (Continuous.subtype_mk ?_ _)
    · exact continuous_subtype_val.comp continuous_subtype_val
    · exact s.continuous_proj.comp (continuous_subtype_val.comp continuous_subtype_val)
  refine ⟨U, hA.preimage s.homeo.symm.continuous, hb, ⟨⟨f, k, fun z => ?_, fun y => ?_⟩, hf, hk⟩,
    fun z => ?_⟩
  · refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact congrArg Prod.fst (φ.symm_apply_apply _)
    · exact (hπ _).trans (s.homeo.apply_symm_apply _)
  · refine Subtype.ext (Subtype.ext ?_)
    have h1 : ((φ.symm ⟨(y.1 : F), hinA _ y.2⟩).1,
        (⟨s.homeo.symm (s.proj (y.1 : F)), y.2⟩ : A)) = φ.symm ⟨(y.1 : F), hinA _ y.2⟩ := by
      refine Prod.ext rfl (Subtype.ext ?_)
      rw [hsnd]
      exact s.homeo.symm_apply_apply _
    change (φ ((φ.symm ⟨(y.1 : F), hinA _ y.2⟩).1, ⟨s.homeo.symm (s.proj (y.1 : F)), y.2⟩) : F) = _
    rw [h1, φ.apply_symm_apply]
  · exact (hπ _).trans (s.homeo.apply_symm_apply _)

/-- **Any two cross sections of `σ^H → B` are homotopic** through cross sections, if the fibre
`(G/K)^H` is a compact `(n - 1)`-connected Euclidean neighbourhood retract and `dim (I × B) ≤ n`
(Bredon, *Introduction to Compact Transformation Groups*, Lemma II.9.2 (p. 105), applied to the
pull-back of `σ^H` to `I × B`). -/
theorem SpaceOver.exists_fixedPoints_homotopy
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [CompactSpace B] [T2Space B] {n : ℕ}
    (hdim : HasCoveringDimLE (I × B) n) {Q : Type*} [TopologicalSpace Q] [CompactSpace Q]
    (hQr : IsEuclideanNeighborhoodRetract Q) (hQ : TopologicalSpace.IsConnBelow n Q)
    (e : Q ≃ₜ fixedSubMulAction H (G ⧸ K))
    (s : SpaceOver τ F) (hτ : ∀ b, τ b = OrbitType.mk K)
    (y₀ y₁ : C(B, fixedSubMulAction H F)) (h₀ : ∀ b, s.proj (y₀ b : F) = b)
    (h₁ : ∀ b, s.proj (y₁ b : F) = b) :
    ∃ z : C(I × B, fixedSubMulAction H F), (∀ p, s.proj (z p : F) = p.2) ∧
      (∀ b, z (0, b) = y₀ b) ∧ ∀ b, z (1, b) = y₁ b := by
  let p : I × fixedSubMulAction H F → I × B := fun q => (q.1, s.proj (q.2 : F))
  have htriv : ∀ b : I × B, ∃ (U : Set (I × B)) (_ : IsOpen U) (_ : b ∈ U)
      (φ : Q × U ≃ₜ p ⁻¹' U), ∀ z, p (φ z) = z.2 := by
    rintro ⟨t, b⟩
    obtain ⟨U, hU, hb, φ, hφ⟩ := s.exists_fixedPoints_trivialization (H := H) hG hτ b
    refine ⟨Prod.snd ⁻¹' U, hU.preimage continuous_snd, hb,
      ⟨⟨fun z => ⟨(z.2.1.1, (φ (e z.1, ⟨z.2.1.2, z.2.2⟩)).1), ?_⟩,
        fun y => (e.symm (φ.symm ⟨y.1.2, y.2⟩).1, ⟨p y.1, y.2⟩), fun z => ?_, fun y => ?_⟩, ?_, ?_⟩,
      fun z => ?_⟩
    · change s.proj ((φ (e z.1, ⟨z.2.1.2, z.2.2⟩)).1 : F) ∈ U
      rw [hφ]
      exact z.2.2
    · refine Prod.ext ?_ (Subtype.ext (Prod.ext rfl (hφ _)))
      change e.symm (φ.symm (φ (e z.1, ⟨z.2.1.2, z.2.2⟩))).1 = z.1
      rw [φ.symm_apply_apply, e.symm_apply_apply]
    · refine Subtype.ext (Prod.ext rfl ?_)
      change (φ (e (e.symm (φ.symm ⟨y.1.2, y.2⟩).1), ⟨s.proj (y.1.2 : F), y.2⟩)).1 = y.1.2
      have h1 : ((φ.symm ⟨y.1.2, y.2⟩).1, (⟨s.proj (y.1.2 : F), y.2⟩ : U)) =
          φ.symm ⟨y.1.2, y.2⟩ := by
        refine Prod.ext rfl (Subtype.ext ?_)
        have h2 := hφ (φ.symm ⟨y.1.2, y.2⟩)
        rw [φ.apply_symm_apply] at h2
        exact h2
      rw [e.apply_symm_apply, h1, φ.apply_symm_apply]
    · refine Continuous.subtype_mk (Continuous.prodMk ?_ (continuous_subtype_val.comp
        (φ.continuous.comp (Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _))))) _
      · exact continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
      · exact e.continuous.comp continuous_fst
      · exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
    · refine Continuous.prodMk (e.symm.continuous.comp (continuous_fst.comp
        (φ.symm.continuous.comp (Continuous.subtype_mk ?_ _)))) (Continuous.subtype_mk ?_ _)
      · exact continuous_snd.comp continuous_subtype_val
      · exact (continuous_fst.comp continuous_subtype_val).prodMk
          (s.continuous_proj.comp (continuous_subtype_val.comp
            (continuous_snd.comp continuous_subtype_val)))
    · exact Prod.ext rfl (hφ _)
  let A : Set (I × B) := {q | q.1 = 0} ∪ {q | q.1 = 1}
  have hA₀ : IsClosed {q : I × B | q.1 = 0} := isClosed_eq continuous_fst continuous_const
  have hA₁ : IsClosed {q : I × B | q.1 = 1} := isClosed_eq continuous_fst continuous_const
  classical
  let r₀ : I × B → fixedSubMulAction H F := fun q => if q.1 = 0 then y₀ q.2 else y₁ q.2
  have hr₀ : ContinuousOn r₀ A := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA₀ hA₁
    · exact (y₀.continuous.comp continuous_snd).continuousOn.congr fun q hq => ite_eq_left hq
    · refine (y₁.continuous.comp continuous_snd).continuousOn.congr fun q hq => ?_
      exact ite_eq_right (by rw [show q.1 = 1 from hq]; exact one_ne_zero)
  let r : C(A, I × fixedSubMulAction H F) := ⟨fun q => (q.1.1, r₀ q.1),
    (continuous_fst.comp continuous_subtype_val).prodMk
      (continuousOn_iff_continuous_domRestrict.1 hr₀)⟩
  have hr : ∀ a, p (r a) = a := fun a => by
    refine Prod.ext rfl ?_
    change s.proj ((if a.1.1 = 0 then y₀ a.1.2 else y₁ a.1.2 : fixedSubMulAction H F) : F) = _
    split_ifs
    · exact h₀ _
    · exact h₁ _
  obtain ⟨T, hT, hTA⟩ :=
    exists_section_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract hdim hQr hQ
      htriv (hA₀.union hA₁) r hr
  refine ⟨ContinuousMap.snd.comp T, fun q => congrArg Prod.snd (hT q), fun b => ?_, fun b => ?_⟩
  · have h := congrArg Prod.snd (hTA ⟨(0, b), Or.inl rfl⟩)
    exact h.trans (ite_eq_left rfl)
  · have h := congrArg Prod.snd (hTA ⟨(1, b), Or.inr rfl⟩)
    exact h.trans (ite_eq_right one_ne_zero)

end Fixed

section Attaching

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H K : Subgroup G} {B X : Type v} [TopologicalSpace B] [TopologicalSpace X]
  {c : BoundaryCollar B X} {τ : X → OrbitType G} (hτH : ∀ x : c.regular, τ x = OrbitType.mk H)

/-- The point `(H, c(b, 1))` of the part of `G/H × X₁` over `c(B × {1})`. -/
def productTopPoint (b : B) : topPart c (productSpaceOverOf hτH) :=
  ⟨ProductOver.mk H (c.top b) ((1 : G) : G ⧸ H), ⟨b, rfl⟩⟩

theorem continuous_productTopPoint : Continuous (productTopPoint hτH) :=
  ((ProductOver.continuous_mk _ _).comp (c.top.continuous.prodMk continuous_const)).subtype_mk _

theorem topBase_productTopPoint (b : B) :
    topBase c (productSpaceOverOf hτH) (productTopPoint hτH b) = b :=
  topBase_eq rfl

theorem stabilizer_productTopPoint (b : B) :
    stabilizer G (productTopPoint hτH b) = H := by
  rw [SubMulAction.stabilizer_of_subMul, productTopPoint, stabilizer_productOver_mk]

/-- Every point of the part of `G/H × X₁` over `c(B × {1})` is `g (H, c(b, 1))`. -/
theorem eq_smul_productTopPoint (a : topPart c (productSpaceOverOf hτH)) {g : G}
    (hg : (g : G ⧸ H) = Pullback.snd _ (a : ProductOver H c.regular)) :
    a = g • productTopPoint hτH (topBase c (productSpaceOverOf hτH) a) := by
  refine Subtype.ext (Pullback.ext (Subtype.ext (onI_topBase a).symm) ?_)
  change Pullback.snd _ (a : ProductOver H c.regular) = g • ((1 : G) : G ⧸ H)
  rw [← hg, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]

variable {F : Type*} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
  {s₀ : SpaceOver (fun b => τ (c.onI (b, 0))) F}

/-- **Attaching maps are related if the cross sections of `σ^H` are homotopic** (Bredon,
*Introduction to Compact Transformation Groups*, p. 252): let `ψ, ψ' : E(ρ|B₁) → F` be equivariant
maps over `B` for the product `ρ = G/H × X₁`. If any two cross sections of `F^H → B` are homotopic
through cross sections, then there is an equivariant homotopy over `B` from `ψ'` to `ψ`. -/
theorem attachingOrbitRel_of_homotopy
    (hF : ∀ y₀ y₁ : C(B, fixedSubMulAction H F), (∀ b, s₀.proj (y₀ b : F) = b) →
      (∀ b, s₀.proj (y₁ b : F) = b) →
      ∃ z : C(I × B, fixedSubMulAction H F), (∀ p, s₀.proj (z p : F) = p.2) ∧
        (∀ b, z (0, b) = y₀ b) ∧ ∀ b, z (1, b) = y₁ b)
    {ψ ψ' : EquivariantMap G (topPart c (productSpaceOverOf hτH)) F}
    (hψ : ∀ a, c.onI (s₀.proj (ψ a), 1) = (productSpaceOverOf hτH).proj a)
    (hψ' : ∀ a, c.onI (s₀.proj (ψ' a), 1) = (productSpaceOverOf hτH).proj a) :
    AttachingOrbitRel c (productSpaceOverOf hτH) s₀ ψ ψ' := by
  have hfix : ∀ (χ : EquivariantMap G (topPart c (productSpaceOverOf hτH)) F) (b : B),
      χ (productTopPoint hτH b) ∈ fixedSubMulAction H F := fun χ b h hh =>
    mem_stabilizer_iff.1 (((stabilizer_productTopPoint hτH b).symm.le.trans
      (stabilizer_le_stabilizer_apply χ.map_smul _)) hh)
  let y (χ : EquivariantMap G (topPart c (productSpaceOverOf hτH)) F) :
      C(B, fixedSubMulAction H F) := ⟨fun b => ⟨χ (productTopPoint hτH b), hfix χ b⟩,
    (χ.toContinuousMap.continuous.comp (continuous_productTopPoint hτH)).subtype_mk _⟩
  obtain ⟨z, hzp, hz0, hz1⟩ := hF (y ψ') (y ψ)
    (fun b => (proj_apply_eq_topBase hψ' _).trans (topBase_productTopPoint hτH b))
    (fun b => (proj_apply_eq_topBase hψ _).trans (topBase_productTopPoint hτH b))
  let tb := topBase c (productSpaceOverOf hτH)
  let Γf : I × topPart c (productSpaceOverOf hτH) → F := fun q =>
    cosetSMul (Pullback.snd _ (q.2 : ProductOver H c.regular)) (z (q.1, tb q.2))
  have hΓc : Continuous Γf := continuous_cosetSMul.comp
    (((Pullback.snd _).continuous.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      (z.continuous.comp (continuous_fst.prodMk (tb.continuous.comp continuous_snd))))
  have hΓg : ∀ t (a : topPart c (productSpaceOverOf hτH)) {g : G},
      (g : G ⧸ H) = Pullback.snd _ (a : ProductOver H c.regular) →
      Γf (t, a) = g • (z (t, tb a) : F) := fun t a g hg => by
    simp only [Γf]
    rw [← hg, cosetSMul_mk]
  have hΓs : ∀ t (g : G) a, Γf (t, g • a) = g • Γf (t, a) := fun t g a => by
    simp only [Γf, tb, topBase_smul]
    exact cosetSMul_smul g _ _
  have hχ : ∀ (χ : EquivariantMap G (topPart c (productSpaceOverOf hτH)) F) (t : I)
      (_ : ∀ b, z (t, b) = y χ b) (a), Γf (t, a) = χ a := fun χ t ht a => by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Pullback.snd _ (a : ProductOver H c.regular))
    rw [hΓg t a hg, ht]
    conv_rhs => rw [eq_smul_productTopPoint hτH a hg]
    exact (χ.map_smul g _).symm
  have hover : ∀ t a, c.onI (s₀.proj (Γf (t, a)), 1) = (productSpaceOverOf hτH).proj a :=
      fun t a => by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Pullback.snd _ (a : ProductOver H c.regular))
    rw [hΓg t a hg, s₀.proj_smul, hzp, onI_topBase]
  let Γ : EquivariantHomotopy (ψ'.comp (topPartMap
      (EquivariantHomeomorph.refl G (ProductOver H c.regular)).toEquivariantMap fun _ => rfl))
      ((EquivariantHomeomorph.refl G F).toEquivariantMap.comp ψ) :=
    { toFun := Γf
      continuous_toFun := hΓc
      map_zero_left := hχ ψ' 0 hz0
      map_one_left := hχ ψ 1 hz1
      prop' := hΓs }
  exact ⟨EquivariantHomeomorph.refl _ _, fun _ => rfl, EquivariantHomeomorph.refl _ F,
    fun _ => rfl, Γ, hover⟩

variable [CompactSpace G] {W W' : Type*} [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
  [T2Space W] [TopologicalSpace W'] [MulAction G W'] [ContinuousSMul G W'] [T2Space W']

/-- **`G`-spaces that are determined by their singular bundle** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem V.5.1 (p. 249) and Example V.5.2 (pp. 251–252)). Let `G` be a
compact Lie group, `H ⊆ K` closed subgroups and `X` a contractible compact Hausdorff space,
hereditarily paracompact, with a collar of its connected boundary `B`. Suppose that `(G/K)^H` is
homeomorphic to a compact `(n - 1)`-connected Euclidean neighbourhood retract `Q`, for some
`n ≥ dim (I × B)`. Then two Hausdorff `G`-spaces over `X` with orbit type `G/K` over `B` and `G/H`
over `X - B` are equivalent over `X` if and only if their singular bundles, the parts over `B`, are
equivalent over `B`. -/
theorem equivalent_iff_singularPart_equivalent (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) [ConnectedSpace B] [CompactSpace B] [ContractibleSpace X]
    [T2Space X] (hX : HereditarilyParacompact X)
    (hXr : HereditarilyParacompact c.regular)
    (hB : ∀ b, τ (c.bottom b) = OrbitType.mk K)
    (hτ : ∀ x ∉ range c.bottom, τ x = OrbitType.mk H) {n : ℕ}
    (hdim : HasCoveringDimLE (I × B) n) {Q : Type*} [TopologicalSpace Q] [CompactSpace Q]
    (hQr : IsEuclideanNeighborhoodRetract Q) (hQ : TopologicalSpace.IsConnBelow n Q)
    (e : Q ≃ₜ fixedSubMulAction H (G ⧸ K)) (s : SpaceOver τ W) (s' : SpaceOver τ W') :
    s.Equivalent s' ↔ (s.singularPart c).Equivalent (s'.singularPart c) := by
  refine ⟨fun h => h.restrictAlong c.isClosedEmbedding_bottom.isEmbedding, fun h => ?_⟩
  have : T2Space B := c.isClosedEmbedding_bottom.isEmbedding.t2Space
  have : ContractibleSpace c.regular := c.contractibleSpace_regular
  have : IsClosed (H : Set G) := hH
  have hτH : ∀ x : c.regular, τ x = OrbitType.mk H := fun x => hτ _ fun ⟨b, hb⟩ =>
    x.2 ⟨(b, 0), by simp, hb⟩
  have hreg : (s.restrict c.regular).Equivalent (productSpaceOverOf hτH) :=
    SpaceOver.equivalent_productSpaceOver hG hH hXr _ hτH
  have hreg' : (s'.restrict c.regular).Equivalent (productSpaceOverOf hτH) :=
    SpaceOver.equivalent_productSpaceOver hG hH hXr _ hτH
  obtain ⟨ψ, hψ, e₁⟩ := exists_glueSpaceOver_equivalent hG hX hB hτ hreg
    (⟨EquivariantHomeomorph.refl _ _, fun _ => rfl⟩ :
      (s.singularPart c).Equivalent (s.singularPart c))
  obtain ⟨ψ', hψ', e₂⟩ := exists_glueSpaceOver_equivalent hG hX hB hτ hreg' h.symm
  have hrel := attachingOrbitRel_of_homotopy hτH
    ((s.singularPart c).exists_fixedPoints_homotopy hG hdim hQr hQ e hB) hψ hψ'
  have := hG.t2Space
  exact e₁.symm.trans ((equivalent_of_attachingOrbitRel hψ hψ'
    (BoundaryCollar.orbitStructure_collar_eq hτ) hG hX hrel).trans e₂)

end Attaching

end TopComb
