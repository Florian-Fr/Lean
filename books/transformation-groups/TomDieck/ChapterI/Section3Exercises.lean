module

public import TauCeti.Analysis.Complex.UpperHalfPlane.ProperAction
public import TopComb.TransformationGroups.BasicExamples.OrbitSpaceModels
public import TopComb.TransformationGroups.BasicExamples.OrbitSpaceProperties
public import TopComb.TransformationGroups.Homogeneous
public import TopComb.TransformationGroups.OneTypeExtension
public import TopComb.TransformationGroups.ProperActions

/-!
# Chapter I, Section 3: exercises on general properties

Exercises of (3.25) in Chapter I of T. tom Dieck, *Transformation Groups* (pp. 29–31), on
homogeneous spaces, orbit spaces of compact groups, pull-backs and proper actions. The encodings are
those of `TomDieck.ChapterI.Section3`: a `G`-space is `[ContinuousSMul G X]`, the orbit space `X/G`
is `MulAction.orbitRel.Quotient G X`, and a proper action is Mathlib's `ProperSMul G X`. The
exercises on particular spaces are in `TomDieck.ChapterI.Section3ExercisesExamples`.
-/

@[expose] public section

open Set Topology Pointwise MulAction

namespace TomDieck

section Homogeneous

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Exercise I.(3.25).1** (p. 30). Let `H` be a closed subgroup of the compact group `G`. The
group of the `G`-homeomorphisms of `G/H`, with the compact-open topology, is a topological group
isomorphic to `NH/H`; the class of `a ∈ NH` corresponds to `g H ↦ g a⁻¹ H`. -/
theorem exercise_I_3_25_1 [CompactSpace G] (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    letI : TopologicalSpace (TopComb.equivariantHomeomorphSubgroup G (G ⧸ H)) :=
      .induced (fun e => ((e : G ⧸ H ≃ₜ G ⧸ H) : C(G ⧸ H, G ⧸ H))) inferInstance
    IsTopologicalGroup (TopComb.equivariantHomeomorphSubgroup G (G ⧸ H)) ∧
      ∃ e : (Subgroup.normalizer (H : Set G) ⧸ H.subgroupOf (Subgroup.normalizer (H : Set G))) ≃ₜ*
          TopComb.equivariantHomeomorphSubgroup G (G ⧸ H),
        ∀ (a : Subgroup.normalizer (H : Set G)) (g : G),
          (e a : G ⧸ H ≃ₜ G ⧸ H) (g : G ⧸ H) = ((g * (a : G)⁻¹ : G) : G ⧸ H) := by
  let : TopologicalSpace (TopComb.equivariantHomeomorphSubgroup G (G ⧸ H)) :=
    .induced (fun e => ((e : G ⧸ H ≃ₜ G ⧸ H) : C(G ⧸ H, G ⧸ H))) inferInstance
  have hind : IsInducing fun e : TopComb.equivariantHomeomorphSubgroup G (G ⧸ H) =>
    ((e : G ⧸ H ≃ₜ G ⧸ H) : C(G ⧸ H, G ⧸ H)) := ⟨rfl⟩
  let e₀ := TopComb.normalizerQuotientMulEquiv hH
  have he : IsInducing e₀ :=
    (IsInducing.of_comp_iff hind).1 (TopComb.isEmbedding_normalizerQuotientMulEquiv hH).isInducing
  let e : (Subgroup.normalizer (H : Set G) ⧸ H.subgroupOf (Subgroup.normalizer (H : Set G))) ≃ₜ*
      TopComb.equivariantHomeomorphSubgroup G (G ⧸ H) :=
    { e₀ with
      continuous_toFun := he.continuous
      continuous_invFun := he.continuous_iff.2
        (continuous_id.congr fun x => (e₀.apply_symm_apply x).symm) }
  refine ⟨?_, e, fun a g => TopComb.normalizerHom_apply a g⟩
  have hi : IsInducing e.symm := e.symm.toHomeomorph.isInducing
  exact Topology.IsInducing.isTopologicalGroup e.symm.toMulEquiv.toMonoidHom hi

/-- **Exercise I.(3.25).6** (p. 30). A topological group `G` is connected if it has a subgroup `H`
such that `H` and `G/H` are connected. -/
theorem exercise_I_3_25_6 (H : Subgroup G) [ConnectedSpace H] [ConnectedSpace (G ⧸ H)] :
    ConnectedSpace G := by
  have : PreconnectedSpace G := by
    refine ⟨isPreconnected_of_forall_constant fun f hf x _ y _ => ?_⟩
    have hf' : Continuous f := continuousOn_univ.1 hf
    have h1 : ∀ (g : G) (h : H), f (g * h) = f g := fun g h => by
      have := Continuous.isConst_of_preconnectedSpace (f := fun h : H => f (g * h))
        (by fun_prop) h 1
      simpa using this
    have h2 : Continuous (Quotient.lift f fun a b hab => by
        have := h1 a ⟨a⁻¹ * b, QuotientGroup.leftRel_apply.1 hab⟩
        simpa using this.symm : G ⧸ H → Bool) := hf'.quotient_lift _
    exact Continuous.isConst_of_preconnectedSpace h2 (x : G ⧸ H) (y : G ⧸ H)
  exact { toNonempty := ⟨1⟩ }

/-- **Exercise I.(3.25).7** (p. 30). Let `H` be the closure of `{e}` in the topological group `G`.
Then `H` is a normal subgroup, `G/H` is Hausdorff, and every continuous homomorphism from `G` into a
Hausdorff group `K` factors uniquely, and continuously, over `G → G/H`. -/
theorem exercise_I_3_25_7 :
    ∃ (H : Subgroup G) (_ : H.Normal), (H : Set G) = closure {1} ∧ T2Space (G ⧸ H) ∧
      ∀ (K : Type*) [Group K] [TopologicalSpace K] [T2Space K] (f : G →* K), Continuous f →
        ∃! f' : G ⧸ H →* K, Continuous f' ∧ f'.comp (QuotientGroup.mk' H) = f := by
  have hn : (Subgroup.topologicalClosure (⊥ : Subgroup G)).Normal :=
    Subgroup.is_normal_topologicalClosure ⊥
  have hcl : IsClosed ((Subgroup.topologicalClosure (⊥ : Subgroup G) : Subgroup G) : Set G) :=
    Subgroup.isClosed_topologicalClosure ⊥
  refine ⟨Subgroup.topologicalClosure ⊥, hn, ?_, inferInstance, ?_⟩
  · rw [Subgroup.topologicalClosure_coe, Subgroup.coe_bot]
  · intro K _ _ _ f hf
    have hker : Subgroup.topologicalClosure (⊥ : Subgroup G) ≤ f.ker :=
      Subgroup.topologicalClosure_minimal _ bot_le (isClosed_singleton.preimage hf)
    refine ⟨QuotientGroup.lift _ f hker, ⟨hf.quotient_lift _, ?_⟩, fun f' hf' => ?_⟩
    · ext g
      rfl
    · ext g
      exact DFunLike.congr_fun hf'.2 g

/-- **Exercise I.(3.25).8** (p. 30). There are a `G`-space `X` and subgroups `H ⊊ K` of `G` with
`X^H = X^K` such that `K` is an isotropy group of `X` and `H` is not: the group `G = ℤ/2` (given as
`{1, -1}`) acting on the point `X = G/G`, with `H = {1}` and `K = G`. -/
theorem exercise_I_3_25_8 :
    ∃ H K : Subgroup ℤˣ, H < K ∧
      fixedPoints H (ℤˣ ⧸ (⊤ : Subgroup ℤˣ)) = fixedPoints K (ℤˣ ⧸ (⊤ : Subgroup ℤˣ)) ∧
      (∃ x : ℤˣ ⧸ (⊤ : Subgroup ℤˣ), stabilizer ℤˣ x = K) ∧
      ¬ ∃ x : ℤˣ ⧸ (⊤ : Subgroup ℤˣ), stabilizer ℤˣ x = H := by
  have hlt : (⊥ : Subgroup ℤˣ) < ⊤ :=
    bot_lt_iff_ne_bot.2 fun h =>
      absurd (Subgroup.mem_bot.1 (h ▸ Subgroup.mem_top (-1 : ℤˣ))) (by decide)
  have : Subsingleton (ℤˣ ⧸ (⊤ : Subgroup ℤˣ)) := QuotientGroup.subsingleton_quotient_top
  have hs : ∀ x : ℤˣ ⧸ (⊤ : Subgroup ℤˣ), stabilizer ℤˣ x = ⊤ := fun x =>
    eq_top_iff.2 fun g _ => Subsingleton.elim _ _
  refine ⟨⊥, ⊤, hlt, ?_, ⟨((1 : ℤˣ) : ℤˣ ⧸ (⊤ : Subgroup ℤˣ)), hs _⟩, ?_⟩
  · ext x
    exact ⟨fun _ g => Subsingleton.elim _ _, fun _ g => Subsingleton.elim _ _⟩
  · rintro ⟨x, hx⟩
    exact hlt.ne (hx.symm.trans (hs x))

end Homogeneous

section Orbits

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [ContinuousSMul G X]

omit [IsTopologicalGroup G] in
/-- **Exercise I.(3.25).12** (p. 30). For a `G`-subset `A` of a `G`-space `X`, the canonical map
`A/G → X/G` is an embedding: `A/G` carries the subspace topology. In particular `X^G → X/G` is an
embedding. -/
theorem exercise_I_3_25_12 :
    (∀ A : SubMulAction G X, IsEmbedding (TopComb.subMulActionQuotientMap A)) ∧
      IsEmbedding fun x : fixedPoints G X => Quotient.mk (orbitRel G X) (x : X) :=
  ⟨TopComb.isEmbedding_subMulActionQuotientMap, TopComb.isEmbedding_mk_fixedPoints⟩

omit [IsTopologicalGroup G] in
/-- **Exercise I.(3.25).13** (p. 30). The category of `G`-spaces has pull-backs: for `G`-maps
`f : X → B` and `h : Y → B`, the subspace `P = {(x, y) | f x = h y}` of `X × Y` with the diagonal
action is a `G`-space, and two `G`-maps `a : Z → X`, `b : Z → Y` with `f a = h b` come from a unique
`G`-map `Z → P`. -/
theorem exercise_I_3_25_13 {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B] [MulAction G Y]
    [MulAction G B] [ContinuousSMul G Y] (f : EquivariantMap G X B) (h : EquivariantMap G Y B) :
    ContinuousSMul G (TopComb.EquivariantPullback f h) ∧
      ∀ (Z : Type*) [TopologicalSpace Z] [MulAction G Z] (a : EquivariantMap G Z X)
        (b : EquivariantMap G Z Y), (∀ z, f (a z) = h (b z)) →
        ∃! c : EquivariantMap G Z (TopComb.EquivariantPullback f h),
          ∀ z, (c z : X × Y).1 = a z ∧ (c z : X × Y).2 = b z := by
  refine ⟨⟨Continuous.subtype_mk
    (f := fun p : G × TopComb.EquivariantPullback f h => p.1 • (p.2 : X × Y)) (by fun_prop) _⟩,
    fun Z _ _ a b hab => ?_⟩
  refine ⟨⟨⟨fun z => ⟨(a z, b z), hab z⟩, by fun_prop⟩, fun g z => Subtype.ext
    (Prod.ext (a.map_smul g z) (b.map_smul g z))⟩, fun z => ⟨rfl, rfl⟩, fun c hc => ?_⟩
  exact DFunLike.ext _ _ fun z => Subtype.ext (Prod.ext (hc z).1 (hc z).2)

omit [IsTopologicalGroup G] in
/-- **Exercise I.(3.25).14** (p. 30). Let `f : B → X/G` be continuous and let
`C = {(b, x) | f b = p x}` be the pull-back of `p : X → X/G`, with the action `g (b, x) = (b, g x)`.
Then `r : C → B`, `(b, x) ↦ b`, is canonically homeomorphic to the orbit map `C → C/G`. -/
theorem exercise_I_3_25_14 {B : Type*} [TopologicalSpace B] (f : B → orbitRel.Quotient G X)
    (hf : Continuous f) :
    letI : MulAction G {c : B × X // f c.1 = Quotient.mk (orbitRel G X) c.2} :=
      { smul := fun g c => ⟨(c.1.1, g • c.1.2), c.2.trans
          (Quotient.sound (orbitRel_apply.2 ⟨g⁻¹, inv_smul_smul g _⟩))⟩
        one_smul := fun _ => Subtype.ext (Prod.ext rfl (one_smul G _))
        mul_smul := fun g h _ => Subtype.ext (Prod.ext rfl (mul_smul g h _)) }
    ContinuousSMul G {c : B × X // f c.1 = Quotient.mk (orbitRel G X) c.2} ∧
      ∃ e : orbitRel.Quotient G {c : B × X // f c.1 = Quotient.mk (orbitRel G X) c.2} ≃ₜ B,
        ∀ c, e (Quotient.mk _ c) = c.1.1 := by
  let : MulAction G {c : B × X // f c.1 = Quotient.mk (orbitRel G X) c.2} :=
    { smul := fun g c => ⟨(c.1.1, g • c.1.2), c.2.trans
        (Quotient.sound (orbitRel_apply.2 ⟨g⁻¹, inv_smul_smul g _⟩))⟩
      one_smul := fun _ => Subtype.ext (Prod.ext rfl (one_smul G _))
      mul_smul := fun g h _ => Subtype.ext (Prod.ext rfl (mul_smul g h _)) }
  let r : {c : B × X // f c.1 = Quotient.mk (orbitRel G X) c.2} → B := fun c => c.1.1
  have hr : Continuous r := continuous_fst.comp continuous_subtype_val
  have hsurj : Function.Surjective r := fun b => by
    obtain ⟨x, hx⟩ := Quotient.exists_rep (f b)
    exact ⟨⟨(b, x), hx.symm⟩, rfl⟩
  have hopen : IsOpenMap r := by
    refine isOpenMap_iff_nhds_le.2 fun c V hV => ?_
    obtain ⟨⟨b, x⟩, hc⟩ := c
    rw [Filter.mem_map, nhds_subtype_eq_comap] at hV
    obtain ⟨T, hT, hTV⟩ := hV
    obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.1 hT
    have h1 : f ⁻¹' (Quotient.mk (orbitRel G X) '' W) ∈ 𝓝 b :=
      hf.continuousAt.preimage_mem_nhds
        (by rw [show f b = Quotient.mk (orbitRel G X) x from hc]
            exact isOpenQuotientMap_quotientMk.isOpenMap.image_mem_nhds hW)
    filter_upwards [hU, h1] with b' hb' ⟨x', hx', hbx⟩
    exact hTV (a := ⟨(b', x'), hbx.symm⟩) (hUW ⟨hb', hx'⟩)
  refine ⟨⟨Continuous.subtype_mk ((by fun_prop : Continuous
    fun p : G × {c : B × X // f c.1 = Quotient.mk (orbitRel G X) c.2} =>
      (p.2.1.1, p.1 • p.2.1.2))) _⟩,
    TopComb.orbitSpaceHomeomorph r (hopen.isQuotientMap hr hsurj) ?_, fun c => rfl⟩
  rintro ⟨⟨b, x⟩, hc⟩ ⟨⟨b', x'⟩, hc'⟩
  constructor
  · rintro (rfl : b = b')
    obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.exact (hc.symm.trans hc'))
    exact ⟨g, Subtype.ext (Prod.ext rfl hg)⟩
  · rintro ⟨g, hg⟩
    exact (congrArg (fun c => c.1.1) hg).symm

/-- **Exercise I.(3.25).15** (p. 30). Let `G` be compact and let `A` be a closed `G`-subset of `X`.
Each neighbourhood of `A` contains a `G`-invariant neighbourhood; it can be chosen open. (The
hypothesis that `A` is closed is not needed.) -/
theorem exercise_I_3_25_15 [CompactSpace G] {A U : Set X} (hA : ∀ (g : G), ∀ a ∈ A, g • a ∈ A)
    (hU : U ∈ 𝓝ˢ A) :
    ∃ V : Set X, IsOpen V ∧ (∀ (g : G), ∀ x ∈ V, g • x ∈ V) ∧ A ⊆ V ∧ V ⊆ U :=
  TopComb.exists_isOpen_invariant_of_isClosed hA hU

/-- **Exercise I.(3.25).16** (p. 31). The action map `G × X → X` of a compact group is closed. -/
theorem exercise_I_3_25_16 [CompactSpace G] : IsClosedMap fun p : G × X => p.1 • p.2 :=
  TopComb.isClosedMap_smul_of_compactSpace

omit [IsTopologicalGroup G] in
/-- **Exercise I.(3.25).17** (p. 31). If the actions of `G` and `K` on `X` commute, there is an
induced continuous action of `K` on the orbit space `X/G`, `k (G x) = G (k x)`. (In the book, `K`
acts from the left and `G` from the right.) -/
theorem exercise_I_3_25_17 {K : Type*} [Group K] [TopologicalSpace K] [MulAction K X]
    [ContinuousSMul K X] [SMulCommClass G K X] :
    letI := TopComb.commutingQuotientMulAction G X K
    ContinuousSMul K (orbitRel.Quotient G X) ∧ ∀ (k : K) (x : X),
      k • Quotient.mk (orbitRel G X) x = Quotient.mk (orbitRel G X) (k • x) :=
  ⟨TopComb.continuousSMul_commutingQuotient, fun _ _ => rfl⟩

/-- **Exercise I.(3.25).18** (p. 31). Let the compact group `G` act on `X`. If `X` is regular,
completely regular, normal, completely normal, compactly generated, separable metrizable, or
paracompact, then `X/G` has the same property. (For the Hausdorff property see (3.1).) -/
theorem exercise_I_3_25_18 [CompactSpace G] :
    (RegularSpace X → RegularSpace (orbitRel.Quotient G X)) ∧
    (CompletelyRegularSpace X → CompletelyRegularSpace (orbitRel.Quotient G X)) ∧
    (NormalSpace X → NormalSpace (orbitRel.Quotient G X)) ∧
    (CompletelyNormalSpace X → CompletelyNormalSpace (orbitRel.Quotient G X)) ∧
    (CompactlyGeneratedSpace X → CompactlyGeneratedSpace (orbitRel.Quotient G X)) ∧
    (TopologicalSpace.SeparableSpace X ∧ TopologicalSpace.MetrizableSpace X →
      TopologicalSpace.SeparableSpace (orbitRel.Quotient G X) ∧
        TopologicalSpace.MetrizableSpace (orbitRel.Quotient G X)) ∧
    (ParacompactSpace X → ParacompactSpace (orbitRel.Quotient G X)) :=
  ⟨fun _ => TopComb.regularSpace_orbitRel_quotient,
    fun _ => TopComb.completelyRegularSpace_orbitRel_quotient,
    fun _ => TopComb.normalSpace_orbitRel_quotient,
    fun _ => TopComb.completelyNormalSpace_orbitRel_quotient, fun _ => inferInstance,
    fun ⟨_, _⟩ => TopComb.separable_metrizable_orbitRel_quotient,
    fun _ => TopComb.paracompactSpace_orbitRel_quotient⟩

/-- **Exercise I.(3.25).19** (p. 31). Let the compact group `G` act on `X` and let `C ⊆ X` be a
closed fundamental domain. Then `X/G → X`, `p(x) ↦ G x ∩ C`, is a continuous section of
`p : X → X/G`. -/
theorem exercise_I_3_25_19 [CompactSpace G] {C : Set X} (hC : IsClosed C)
    (h : TopComb.IsOrbitFundamentalDomain G C) :
    ∃ σ : C(orbitRel.Quotient G X, X), (∀ q, Quotient.mk (orbitRel G X) (σ q) = q) ∧
      ∀ x : X, orbit G x ∩ C = {σ (Quotient.mk (orbitRel G X) x)} := by
  have h' := TopComb.isOrbitFundamentalDomain_iff.1 h
  obtain ⟨σ, h1, h2⟩ := TopComb.exists_continuous_section_of_isClosed hC h'
  exact ⟨σ, h1, fun x => eq_singleton_iff_unique_mem.2 ⟨h2 x, fun y hy =>
    (h' x).unique ⟨hy.2, hy.1⟩ ⟨(h2 x).2, (h2 x).1⟩⟩⟩

end Orbits

section Proper

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **Exercise I.(3.25).21** (p. 31). The action of `G` on itself by left translation is proper. -/
theorem exercise_I_3_25_21 [IsTopologicalGroup G] : ProperSMul G G :=
  inferInstance

/-- **Exercise I.(3.25).22** (p. 31). If `G` acts properly on `X`, then so does every closed
subgroup `H` of `G`. -/
theorem exercise_I_3_25_22 {X : Type*} [TopologicalSpace X] [MulAction G X] [ProperSMul G X]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) : ProperSMul H X :=
  inferInstance

/-- **Exercise I.(3.25).23** (p. 31). Let `f : X → Y` be a proper surjective `G`-map. If `G` acts
properly on `X`, then `G` acts properly on `Y`. -/
theorem exercise_I_3_25_23 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X]
    [MulAction G Y] [ContinuousSMul G Y] [ProperSMul G X] (f : EquivariantMap G X Y)
    (hf : IsProperMap f) (hsurj : Function.Surjective f) : ProperSMul G Y :=
  TopComb.properSMul_of_isProperMap_of_surjective hf hsurj f.map_smul

/-- **Exercise I.(3.25).24** (p. 31). For a compact subgroup `K` of a topological group `G` the
left translation action of `G` on `G/K` is proper, and so is its restriction to every closed, for
instance every discrete, subgroup. (The book assumes that `G` is a Lie group.) -/
theorem exercise_I_3_25_24 [IsTopologicalGroup G] (K : Subgroup G) (hK : IsCompact (K : Set G)) :
    ProperSMul G (G ⧸ K) ∧
      (∀ Γ : Subgroup G, IsClosed (Γ : Set G) → ProperSMul Γ (G ⧸ K)) ∧
      ∀ Γ : Subgroup G, T2Space G → DiscreteTopology Γ → ProperSMul Γ (G ⧸ K) := by
  have hcl : IsClosedMap (QuotientGroup.mk : G → G ⧸ K) := QuotientGroup.isClosedMap_coe hK
  have hp : IsProperMap (QuotientGroup.mk : G → G ⧸ K) := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.2
      ⟨QuotientGroup.continuous_mk, hcl, fun q => ?_⟩
    induction q using QuotientGroup.induction_on with
    | H g =>
      have : (QuotientGroup.mk : G → G ⧸ K) ⁻¹' {(g : G ⧸ K)} =
          (fun k => g * k) '' (K : Set G) := by
        ext x
        rw [mem_preimage, mem_singleton_iff, eq_comm, QuotientGroup.eq]
        exact ⟨fun h => ⟨_, h, mul_inv_cancel_left g x⟩, by rintro ⟨k, hk, rfl⟩; simpa using hk⟩
      rw [this]
      exact hK.image (by fun_prop)
  have h : ProperSMul G (G ⧸ K) :=
    TopComb.properSMul_of_isProperMap_of_surjective hp QuotientGroup.mk_surjective fun _ _ => rfl
  exact ⟨h, fun Γ hΓ => inferInstance, fun Γ _ _ =>
    have : IsClosed (Γ : Set G) := Γ.isClosed_of_discreteTopology
    inferInstance⟩

open scoped MatrixGroups in
/-- **Exercise I.(3.25).24**, the example (p. 31). The action of `PSL(2, ℝ)` on the upper half plane
is proper. -/
theorem exercise_I_3_25_24_upperHalfPlane : ProperSMul PSL(2, ℝ) UpperHalfPlane :=
  inferInstance

/-- **Exercise I.(3.25).25** (p. 31; Bourbaki, *Topologie générale*, III.4.5, Theorem 1). Let the
Hausdorff topological group `G` act on the locally compact Hausdorff space `X`, and suppose that for
compact subsets `K` and `L` of `X` the set `{g | g K ∩ L ≠ ∅}` is relatively compact in `G`. Then
`G` acts properly, and `G` is locally compact if `X` is not empty. -/
theorem exercise_I_3_25_25 [IsTopologicalGroup G] [T2Space G] {X : Type*} [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] [T2Space X] [LocallyCompactSpace X]
    (h : ∀ K L : Set X, IsCompact K → IsCompact L →
      IsCompact (closure {g : G | (g • K ∩ L).Nonempty})) :
    ProperSMul G X ∧ (Nonempty X → LocallyCompactSpace G) :=
  ⟨TopComb.properSMul_of_isCompact_closure h,
    fun _ => TopComb.locallyCompactSpace_of_isCompact_closure h⟩

end Proper

end TomDieck
