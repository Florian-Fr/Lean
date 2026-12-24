module

public import TopComb.TransformationGroups.SecondClassificationTheoremContractible
public import TopComb.TransformationGroups.TwoOrbitExamples.LocalComparison

/-!
# Cross sections of `G`-spaces with two orbit types and the invariant of Corollary V.6.2

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section V.6
(pp. 254–258). Let `X` have a collar of its boundary `B`, and let `H ⊆ K` be closed subgroups of
the compact Lie group `G`. By Corollary V.6.2, for contractible `X` a proper `G`-space over `X`
with orbit types `G/K` on `B` and `G/H` off `B` is given by a map `g : B → N ⧸ S`, `N = N(H)/H`,
`S = (N(H) ∩ N(K))/H`. Here `g` is read off from a cross section.

* `TopComb.SpaceOver.IsCrossSection`: a cross section `x : X → W` of the orbit map with isotropy
  group `H` off the boundary and `n K n⁻¹` at the boundary point `b`, `g(b) = n S`.
* `TopComb.SpaceOver.IsCrossSection.equivalent`: two `G`-spaces having cross sections with the same
  map `g` are equivalent over `X`.
* `TopComb.exists_isCrossSection_ofReduction`: the proper `G`-space `Y(ρ, (Q, f))` has a cross
  section with the map `g` of `f`.
* `TopComb.SpaceOver.IsCrossSection.exists_ofReduction_equivalent`: a `G`-space with a cross section
  with map `g` is equivalent to the space `Y(ρ, (Q, f))` for a reduction `f` with the map `g`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction unitInterval TauCeti TauCeti.MappingCylinder

open scoped TopComb.SecondClassification

namespace TopComb

/-! ### Maps out of a space with a collar -/

/-- **Maps out of `X = X₁ ∪ c(B × [0, 1])`**: compatible maps `X₁ → Z` and `B × [0, 1] → Z`
define a map `X → Z`. -/
theorem BoundaryCollar.exists_glued_map {B X Z : Type*} [TopologicalSpace B] [TopologicalSpace X]
    [TopologicalSpace Z] (c : BoundaryCollar B X) (α : C(c.regular, Z)) (β : C(B × I, Z))
    (h : ∀ b, β (b, 1) = α (c.top b)) :
    ∃ x : C(X, Z), (∀ p : c.regular, x p = α p) ∧ ∀ q, x (c.onI q) = β q := by
  classical
  let F : X → Z := fun p => if hp : p ∈ c.regular then α ⟨p, hp⟩ else
    β (c.mem_range_of_notMem_regular hp).choose
  have h1 : ∀ p : c.regular, F p = α p := fun p => dite_eq_left p.2
  have h2 : ∀ q, F (c.onI q) = β q := by
    rintro ⟨b, t⟩
    by_cases hp : c.onI (b, t) ∈ c.regular
    · have ht : t = 1 := (c.onI_mem_regular_iff b t).1 hp
      subst ht
      exact (dite_eq_left hp).trans (h b).symm
    · refine (dite_eq_right hp).trans (congrArg β ?_)
      exact c.injective_onI (c.mem_range_of_notMem_regular hp).choose_spec
  have hF : Continuous F := by
    rw [← continuousOn_univ, ← c.regular_union_range]
    refine ContinuousOn.union_of_isClosed ?_ ?_ c.isClosed_regular c.isClosed_range_onI
    · rw [continuousOn_iff_continuous_domRestrict]
      exact α.continuous.congr fun p => (h1 p).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      have h3 : (range c.onI).domRestrict F = β ∘ c.isEmbedding_onI.toHomeomorph.symm := by
        ext p
        obtain ⟨q, rfl⟩ := c.isEmbedding_onI.toHomeomorph.surjective p
        rw [comp_apply, Homeomorph.symm_apply_apply]
        exact h2 q
      rw [h3]
      exact β.continuous.comp (Homeomorph.continuous _)
  exact ⟨⟨F, hF⟩, h1, h2⟩

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]
  {H K : Subgroup G} (hHK : H ≤ K)
  {B X : Type u} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  {τ : X → OrbitType G}

/-! ### Cross sections with isotropy groups `H` and `n K n⁻¹` -/

section CrossSection

variable {W W' : Type*} [TopologicalSpace W] [MulAction G W] [TopologicalSpace W']
  [MulAction G W']

/-- **Cross sections of a `G`-space with two orbit types.** A map `x : X → W` is a cross section
with boundary map `g : B → N ⧸ S`, if it is a section of the orbit map, the isotropy group of
`x(p)` is `H` for `p` off the boundary, and the isotropy group of `x(b)`, `b ∈ B`, is `n K n⁻¹` for
`g(b) = n S` (compare Bredon, *Introduction to Compact Transformation Groups*, pp. 254–257). -/
structure SpaceOver.IsCrossSection (s : SpaceOver τ W) (x : C(X, W))
    (g : C(B, NormalizerQuotient H ⧸ normalizerInfQuotient hHK)) : Prop where
  proj_apply : ∀ p, s.proj (x p) = p
  stabilizer_eq : ∀ p, (∀ b, p ≠ c.onI (b, 0)) → stabilizer G (x p) = H
  mem_stabilizer_iff : ∀ b (n : Subgroup.normalizer (H : Set G)),
    g b = (((n : NormalizerQuotient H)) : NormalizerQuotient H ⧸ normalizerInfQuotient hHK) →
      ∀ a : G, a ∈ stabilizer G (x (c.onI (b, 0))) ↔ (n : G)⁻¹ * a * n ∈ K

variable {hHK c}

/-- **Equal boundary maps give equivalent `G`-spaces.** -/
theorem SpaceOver.IsCrossSection.equivalent [IsTopologicalGroup G] [CompactSpace G]
    [ContinuousSMul G W] [T2Space W] [ContinuousSMul G W'] [T2Space W']
    {s : SpaceOver τ W} {s' : SpaceOver τ W'} {x : C(X, W)} {x' : C(X, W')}
    {g : C(B, NormalizerQuotient H ⧸ normalizerInfQuotient hHK)}
    (hx : s.IsCrossSection hHK c x g) (hx' : s'.IsCrossSection hHK c x' g) : s.Equivalent s' := by
  obtain ⟨θ, hθ, -⟩ := s.equivalent_of_sections s' x x' hx.proj_apply hx'.proj_apply fun p => by
    by_cases hp : ∀ b, p ≠ c.onI (b, 0)
    · rw [hx.stabilizer_eq p hp, hx'.stabilizer_eq p hp]
    · push Not at hp
      obtain ⟨b, rfl⟩ := hp
      obtain ⟨m, hm⟩ := QuotientGroup.mk_surjective (g b)
      obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective m
      ext a
      rw [hx.mem_stabilizer_iff b n hm.symm, hx'.mem_stabilizer_iff b n hm.symm]
  exact ⟨θ, hθ⟩

end CrossSection

omit [TopologicalSpace G] in
/-- The group `n K n⁻¹` depends only on the class of `n` in `N ⧸ S`. -/
theorem conj_mem_iff_of_coset_eq {n n' : Subgroup.normalizer (H : Set G)}
    (h : (((n : NormalizerQuotient H)) : NormalizerQuotient H ⧸ normalizerInfQuotient hHK) =
      ((n' : NormalizerQuotient H))) (a : G) :
    (n : G)⁻¹ * a * n ∈ K ↔ (n' : G)⁻¹ * a * n' ∈ K := by
  have h' := QuotientGroup.eq.1 h
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, mem_normalizerInfQuotient] at h'
  obtain ⟨C, hC, hCn⟩ := h'
  have h1 := hHK (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 hCn))
  have h2 := Subgroup.mul_mem _ hC (Subgroup.le_normalizer h1)
  rw [← Subgroup.coe_mul, mul_inv_cancel_left] at h2
  have h3 := Subgroup.mem_normalizer_iff''.1 h2 ((n : G)⁻¹ * a * n)
  rw [h3]
  have h4 : ((n⁻¹ * n' : Subgroup.normalizer (H : Set G)) : G)⁻¹ * ((n : G)⁻¹ * a * n) *
      ((n⁻¹ * n' : Subgroup.normalizer (H : Set G)) : G) = (n' : G)⁻¹ * a * n' := by
    push_cast
    group
  rw [h4]

/-! ### The cross section of `Y(ρ, (Q, f))` -/

section Reduction

attribute [local instance] balancedProductSMulLeft

variable [IsTopologicalGroup G] [CompactSpace G]
  {P : Type u} [TopologicalSpace P] [MulAction (NormalizerQuotient H) P] {pP : P → c.regular}
  (hP : HasEquivariantCharts (NormalizerQuotient H) pP)
  (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
  (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K)

/-- **The cross section of `Y(ρ, (Q, f))`** (Bredon, *Introduction to Compact Transformation
Groups*, pp. 255–257). For a trivialization `e : N × X₁ ≅ P`, the space `Y(ρ, (Q, f))` has the
cross section `p ↦ [H, e(1, p)]` on `X₁`, `c(b, t) ↦ [[H, e(1, c(b, 1))], t]` on the collar. Its
boundary map is the map `g` of `f`: `g(p_Q(q)) = m⁻¹ S` for `f(q) = e(m, c(p_Q(q), 1))`. -/
theorem exists_isCrossSection_ofReduction [T2Space P]
    (e : NormalizerQuotient H × c.regular ≃ₜ P) (he : ∀ m m' x, e (m * m', x) = m • e (m', x))
    (hep : ∀ m x, pP (e (m, x)) = x) {Q : Type u} [TopologicalSpace Q] [T2Space Q]
    [MulAction (normalizerInfQuotient hHK) Q] {pQ : Q → B} {f : Q → regularTop c hP}
    (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f)
    (g : C(B, NormalizerQuotient H ⧸ normalizerInfQuotient hHK))
    (hg : ∀ q, g (pQ q) = (((e.symm (f q : P)).1⁻¹ : NormalizerQuotient H) :
      NormalizerQuotient H ⧸ normalizerInfQuotient hHK)) :
    ∃ x : C(X, (ProperSpaceOver.ofReduction hHK c hP hτH hG hH hK hτK hf).carrier),
      (ProperSpaceOver.ofReduction hHK c hP hτH hG hH hK hτK hf).space.IsCrossSection hHK c x
        g := by
  have hτ₁ := orbitType_regular_of_forall_ne c hτH
  let a₁ : C(c.regular, BalancedProduct (NormalizerQuotient H) (G ⧸ H) P) :=
    ⟨fun p => BalancedProduct.mk _ ((1 : G) : G ⧸ H) (e (1, p)), continuous_quotient_mk'.comp
      (continuous_const.prodMk (e.continuous.comp (continuous_const.prodMk continuous_id)))⟩
  have hpe : ∀ b, e (1, c.top b) ∈ regularTop c hP := fun b => by
    rw [mem_bundleRestrict, hep]
    exact mem_range_self b
  let a₂ : C(B, topPart c (regularSpaceOver c hP hτ₁)) :=
    ⟨fun b => ⟨a₁ (c.top b), (mem_topPart_regularSpaceOver_iff c hP hτ₁ _ _).2 (hpe b)⟩,
      (a₁.continuous.comp c.top.continuous).subtype_mk _⟩
  have hs₁ : ∀ p, stabilizer G (a₁ p) = H := fun p =>
    stabilizer_balancedProduct_mk_one hP (e (1, p))
  let β : C(B × I, secondClassSpace hHK c hP hf hτH) :=
    (CylinderAttach.cylMap (topIncl c _) (secondClassPsi hHK c hP hf hτH).toContinuousMap).comp
      ((mkCyl _).comp ⟨fun q => (σ q.2, a₂ q.1), (continuous_symm.comp continuous_snd).prodMk
        (a₂.continuous.comp continuous_fst)⟩)
  obtain ⟨x, hx₁, hx₂⟩ := c.exists_glued_map
    ((CylinderAttach.inlMap (topIncl c _) (secondClassPsi hHK c hP hf hτH).toContinuousMap).comp a₁)
    β fun b => by
      change CylinderAttach.cylMap _ _ (mkCyl _ (σ 1, a₂ b)) = _
      rw [symm_one, CylinderAttach.cylMap_mkCyl_zero]
      rfl
  have hstab : ∀ q : B × I, stabilizer G (β q) = stabilizer G
      (mkCyl (secondClassPsi hHK c hP hf hτH).toContinuousMap (σ q.2, a₂ q.1)) := fun q =>
    CylinderAttach.stabilizer_cylMap topIncl_smul Subtype.val_injective _
  have ha₂ : ∀ b, stabilizer G (a₂ b) = H := fun b =>
    (SubMulAction.stabilizer_of_subMul (a₂ b)).trans (hs₁ _)
  have hproj : ∀ q : Q, ∀ m : NormalizerQuotient H, m = (e.symm (f q : P)).1 →
      f q = (⟨e (m, c.top (pQ q)), by
        rw [mem_bundleRestrict, hep]
        exact mem_range_self _⟩ : regularTop c hP) := by
    rintro q m rfl
    refine Subtype.ext ?_
    have h1 : (e.symm (f q : P)).2 = c.top (pQ q) := by
      rw [← hep (e.symm (f q : P)).1 (e.symm (f q : P)).2, Prod.mk.eta, e.apply_symm_apply,
        ← hf.proj_apply]
      exact (apply_bundleRestrictProj hP c.isEmbedding_top (f q)).symm
    change (f q : P) = e ((e.symm (f q : P)).1, c.top (pQ q))
    rw [← h1, Prod.mk.eta, e.apply_symm_apply]
  have hψ : ∀ (q : Q) (μ : Subgroup.normalizer (H : Set G)),
      (μ : NormalizerQuotient H) = (e.symm (f q : P)).1 →
      secondClassPsi hHK c hP hf hτH (a₂ (pQ q)) =
        BalancedProduct.mk _ (((μ : G)⁻¹ : G) : G ⧸ K) q := by
    intro q μ hμ
    have h1 : (⟨e (1, c.top (pQ q)), hpe _⟩ : regularTop c hP) =
        (μ : NormalizerQuotient H)⁻¹ • f q := by
      rw [hproj q _ hμ]
      refine Subtype.ext ?_
      change e (1, c.top (pQ q)) = (μ : NormalizerQuotient H)⁻¹ • e (_, c.top (pQ q))
      rw [← he, inv_mul_cancel]
    have h2 : a₂ (pQ q) = regularTopHomeomorph c hP hτ₁ (BalancedProduct.mk _
        ((1 : G) : G ⧸ H) ((μ : NormalizerQuotient H)⁻¹ • f q)) := by
      rw [← h1]
      exact Subtype.ext rfl
    rw [h2, secondClassPsi_mk, inv_inv, normalizerQuotient_smul_mk, one_mul]
    rfl
  refine ⟨x, ⟨fun p => ?_, fun p hp => ?_, fun b n hn a => ?_⟩⟩
  · by_cases hp : p ∈ c.regular
    · have h := hx₁ ⟨p, hp⟩
      change (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH).proj (x p) = p
      rw [show x p = _ from h, secondClassSpaceOver_proj]
      refine (glueProj_inlMap _ _).trans ?_
      refine congrArg Subtype.val ((regularSpaceOver_proj c hP hτ₁ _ _).trans (hep 1 ⟨p, hp⟩))
    · obtain ⟨⟨b, t⟩, rfl⟩ := c.mem_range_of_notMem_regular hp
      change (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH).proj (x (c.onI (b, t))) = _
      rw [hx₂, secondClassSpaceOver_proj]
      refine (glueProj_cylMap_mkCyl _ _ _).trans ?_
      obtain ⟨q, rfl⟩ := hf.hasEquivariantCharts.surjective b
      obtain ⟨μ, hμ⟩ := QuotientGroup.mk_surjective (e.symm (f q : P)).1
      change c.onI ((singularSpaceOver hHK c hG hH hK hf.hasEquivariantCharts hτK).proj
        (secondClassPsi hHK c hP hf hτH (a₂ (pQ q))), σ (σ t)) = _
      rw [hψ q μ hμ, singularSpaceOver_proj, symm_symm]
  · by_cases hpr : p ∈ c.regular
    · change stabilizer G (x p : secondClassSpace hHK c hP hf hτH) = H
      rw [show x p = _ from hx₁ ⟨p, hpr⟩]
      exact (CylinderAttach.stabilizer_inlMap _).trans (hs₁ _)
    · obtain ⟨⟨b, t⟩, rfl⟩ := c.mem_range_of_notMem_regular hpr
      have ht : t ≠ 0 := fun h => hp b (by rw [h])
      change stabilizer G (x (c.onI (b, t)) : secondClassSpace hHK c hP hf hτH) = H
      rw [hx₂, hstab, CylinderAttach.stabilizer_mkCyl_of_lt, ha₂]
      rw [coe_symm_eq]
      have := unitInterval.pos_iff_ne_zero.2 ht
      have h0 : (0 : ℝ) < t := this
      linarith
  · obtain ⟨q, rfl⟩ := hf.hasEquivariantCharts.surjective b
    obtain ⟨μ, hμ⟩ := QuotientGroup.mk_surjective (e.symm (f q : P)).1
    rw [hg, ← hμ, ← QuotientGroup.mk_inv] at hn
    rw [← conj_mem_iff_of_coset_eq (hHK := hHK) hn]
    change a ∈ stabilizer G (x (c.onI (pQ q, 0)) : secondClassSpace hHK c hP hf hτH) ↔ _
    rw [hx₂, hstab]
    have h1 : mkCyl (secondClassPsi hHK c hP hf hτH).toContinuousMap (σ 0, a₂ (pQ q)) =
        mkBase (secondClassPsi hHK c hP hf hτH).toContinuousMap
          (secondClassPsi hHK c hP hf hτH (a₂ (pQ q))) := by
      rw [symm_zero]
      exact mkCyl_one _
    change a ∈ stabilizer G (mkCyl (secondClassPsi hHK c hP hf hτH).toContinuousMap
      (σ 0, a₂ (pQ q))) ↔ _
    rw [h1, CylinderAttach.stabilizer_mkBase, hψ q μ hμ]
    have h2 : (BalancedProduct.mk (normalizerInfQuotient hHK) (((μ : G)⁻¹ : G) : G ⧸ K) q) =
        (μ : G)⁻¹ • BalancedProduct.mk (normalizerInfQuotient hHK) ((1 : G) : G ⧸ K) q := by
      change _ = BalancedProduct.mk _ ((μ : G)⁻¹ • ((1 : G) : G ⧸ K)) q
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
    have h3 : ∀ k : G, k ∈ K ↔ k • BalancedProduct.mk (normalizerInfQuotient hHK)
        ((1 : G) : G ⧸ K) q = BalancedProduct.mk _ ((1 : G) : G ⧸ K) q := fun k => by
      rw [← MulAction.mem_stabilizer_iff,
        stabilizer_balancedProduct_mk_one hf.hasEquivariantCharts q]
    rw [h2, MulAction.mem_stabilizer_iff, h3, mul_smul, mul_smul, Subgroup.coe_inv,
      inv_smul_eq_iff]

include hτK hG hH hK hτH in
/-- **A `G`-space with a cross section is a space `Y(ρ, (Q, f))`** (Bredon, *Introduction to
Compact Transformation Groups*, Corollary V.6.2 (p. 257)). Let `W` be a Hausdorff `G`-space over
`X` with a cross section with boundary map `g`. For each trivialization `e : N × X₁ ≅ P` there is
an `S`-reduction `f : Q → P|B₁` with map `g`, such that `Y(ρ, (Q, f))` is equivalent to `W` over
`X`. -/
theorem SpaceOver.IsCrossSection.exists_ofReduction_equivalent [T2Space P]
    {W : Type*} [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [T2Space W]
    {s : SpaceOver τ W} {x : C(X, W)}
    {g : C(B, NormalizerQuotient H ⧸ normalizerInfQuotient hHK)}
    (hx : s.IsCrossSection hHK c x g)
    (e : NormalizerQuotient H × c.regular ≃ₜ P) (he : ∀ m m' x, e (m * m', x) = m • e (m', x))
    (hep : ∀ m x, pP (e (m, x)) = x) :
    ∃ (Q : Type u) (_ : TopologicalSpace Q) (_ : T2Space Q)
      (_ : MulAction (normalizerInfQuotient hHK) Q) (pQ : Q → B) (f : Q → regularTop c hP)
      (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f),
      (∀ q, g (pQ q) = (((e.symm (f q : P)).1⁻¹ : NormalizerQuotient H) :
        NormalizerQuotient H ⧸ normalizerInfQuotient hHK)) ∧
      (ProperSpaceOver.ofReduction hHK c hP hτH hG hH hK hτK hf).space.Equivalent s := by
  obtain ⟨Q, _, _, _, pQ, f, hf, hg⟩ := exists_isReduction_of_map hHK e he hG hH hK hep g
    (hP := hP)
  obtain ⟨x', hx'⟩ := exists_isCrossSection_ofReduction (hHK := hHK) (c := c) hP hτH hG hH hK hτK
    e he hep hf g hg
  exact ⟨Q, inferInstance, inferInstance, inferInstance, pQ, f, hf, hg, hx'.equivalent hx⟩

end Reduction

end TopComb
