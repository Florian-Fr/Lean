module

public import TopComb.TransformationGroups.SmoothSpecial.SmoothStructures

/-!
# Smooth and topological classification of special `G`-manifolds

A smooth special `G`-manifold over `X` with constant orbit type over the interior is a special
topological `G`-manifold (`TopComb.IsRigidSpecialManifold.isRigidTopologicalSpecial`). For rigid
representations the forgetful map from the smooth equivalence classes over `X`
(`TopComb.SmoothSpecialClasses`) to the topological equivalence classes over `X`
(`TopComb.TopologicalSpecialClasses`) is bijective (`TopComb.bijective_forgetSmoothSpecial`). This
is Theorem VI.6.2 of G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press,
1972 (p. 331).
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology Filter TauCeti TopologicalSpace Module

open scoped ContDiff Manifold

namespace TopComb

universe u v

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G]
  [CompactSpace G] [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless]

section Forget

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  {X : Type*} [TopologicalSpace X] {φ : M → X} {m : ℕ}
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]

/-- The orbit type of a smooth special `G`-manifold over `X` is locally constant over the boundary
of `X`. -/
theorem IsSpecialManifold.eventually_orbitTypeOf_eq (hM : IsSpecialManifold I G IM M m)
    (hφ : IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ) {x : M}
    (hx : (𝓡∂ (m + 1)).IsBoundaryPoint (φ x)) :
    ∀ᶠ b in 𝓝 (φ x), (𝓡∂ (m + 1)).IsBoundaryPoint b →
      ∀ p, φ p = b → orbitTypeOf G p = orbitTypeOf G x := by
  obtain ⟨n, ρ, hρ, hn, ht, σ, hσ, hσx⟩ :=
    ((hM.isBoundaryPoint_iff hφ x).1 hx).exists_isProductSlice
  let _ := orthogonalDistribMulAction ρ
  filter_upwards [(hσ.isOpen_range hφ.toIsOrbitMap).mem_nhds ⟨(0, 0), congrArg φ hσx⟩]
  rintro _ ⟨q, rfl⟩ hq p hp
  obtain ⟨g, hg⟩ := hφ.exists_smul_eq hp
  rw [← hg, orbitTypeOf_smul, hσ.orbitTypeOf_eq_iff ht]
  exact (hσ.isBoundaryPoint_iff hn ht hφ q.1 q.2).1 hq

/-- **Smooth special `G`-manifolds are special topological `G`-manifolds.** Here the orbit type is
assumed to be constant over the interior of `X`, that is, there is one principal orbit type. -/
theorem IsRigidSpecialManifold.isRigidTopologicalSpecial {M : Type u} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] {D : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin D)) M]
    [IsManifold (𝓡 D) ∞ M] [MulAction G M] [ContMDiffSMul I (𝓡 D) ∞ G M] {φ : M → X}
    (hM : IsRigidSpecialManifold I G (𝓡 D) M m) (hφ : IsSmoothOrbitMap G (𝓡 D) (𝓡∂ (m + 1)) φ)
    (hint : ∀ p p', (𝓡∂ (m + 1)).IsInteriorPoint (φ p) → (𝓡∂ (m + 1)).IsInteriorPoint (φ p') →
      orbitTypeOf G p = orbitTypeOf G p') : IsRigidTopologicalSpecial I G φ m := by
  have hM' := hM.isLinearSpecialManifold.isSpecialManifold
  refine { hφ.toIsOrbitMap with
    interior := hint
    boundary := fun p p' hp hp' ↦ ?_
    boundary_ne := fun p p' hp hp' h ↦ ?_
    exists_smooth := fun x _ ↦ ⟨D, M, _, _, inferInstance, inferInstance, _, inferInstance, id,
      .id, fun _ _ ↦ rfl, hM, x, rfl⟩ }
  · have hpre : IsPreconnected (connectedComponentIn ((𝓡∂ (m + 1)).boundary X) (φ p)) :=
      isPreconnected_connectedComponentIn
    refine hpre.induction₂ (fun b b' ↦ ∀ q q', φ q = b → φ q' = b' →
      orbitTypeOf G q' = orbitTypeOf G q) (fun b hb ↦ ?_)
      (fun b b' b'' _ _ _ h1 h2 q q'' hq hq'' ↦ ?_)
      (fun b b' _ _ h1 q q' hq hq' ↦ (h1 q' q hq' hq).symm) (mem_connectedComponentIn hp) hp' p p'
      rfl rfl
    · obtain ⟨q₀, rfl⟩ := hφ.surjective b
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hM'.eventually_orbitTypeOf_eq hφ
        (connectedComponentIn_subset ((𝓡∂ (m + 1)).boundary X) _ hb)), self_mem_nhdsWithin]
        with b' hb' hb'c q q' hq hq'
      have hc := connectedComponentIn_subset ((𝓡∂ (m + 1)).boundary X) _ hb'c
      obtain ⟨g, rfl⟩ := hφ.exists_smul_eq hq
      rw [hb' hc q' hq', orbitTypeOf_smul]
    · obtain ⟨q', hq'⟩ := hφ.surjective b'
      exact (h2 q' q'' hq' hq'').trans (h1 q q' hq hq')
  · have h1 := (hM'.isBoundaryPoint_iff hφ p).1 hp
    refine h1.not_eventually ?_
    filter_upwards [(hφ.continuous.tendsto p).eventually (hM'.eventually_orbitTypeOf_eq hφ hp)]
      with q hq
    by_cases hb : (𝓡∂ (m + 1)).IsBoundaryPoint (φ q)
    · exact hq hb q rfl
    · exact (hint q p' ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 hb)
        hp').trans h.symm

end Forget

/-! ### The equivalence classes -/

variable {X : Type*} [TopologicalSpace X] [T2Space X] {m : ℕ}
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]

variable (I G X m) in
/-- **Smooth special `G`-manifolds over `X`** (Bredon, *Introduction to Compact Transformation
Groups*, Section VI.6, pp. 326-327), with rigid representations and one principal orbit type: a
smooth special `G`-manifold `M` and a smooth map `φ : M → X` that induces a diffeomorphism
`M/G ≅ X`. -/
structure SmoothSpecialOver where
  /-- The dimension of the manifold. -/
  D : ℕ
  /-- The manifold. -/
  M : Type u
  [topologicalSpace : TopologicalSpace M]
  [t2Space : T2Space M]
  [secondCountableTopology : SecondCountableTopology M]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin D)) M]
  [isManifold : IsManifold (𝓡 D) ∞ M]
  [mulAction : MulAction G M]
  [contMDiffSMul : ContMDiffSMul I (𝓡 D) ∞ G M]
  /-- The map that induces the diffeomorphism of the orbit space with `X`. -/
  φ : M → X
  special : IsRigidSpecialManifold I G (𝓡 D) M m
  isSmoothOrbitMap : IsSmoothOrbitMap G (𝓡 D) (𝓡∂ (m + 1)) φ
  interior : ∀ p p', (𝓡∂ (m + 1)).IsInteriorPoint (φ p) → (𝓡∂ (m + 1)).IsInteriorPoint (φ p') →
    orbitTypeOf G p = orbitTypeOf G p'

variable (I G X m) in
/-- **Special topological `G`-manifolds over `X`** (Bredon, *Introduction to Compact Transformation
Groups*, Section VI.6, p. 331), with rigid representations; see
`TopComb.IsRigidTopologicalSpecial`. -/
structure TopologicalSpecialOver where
  /-- The `G`-space. -/
  M : Type u
  [topologicalSpace : TopologicalSpace M]
  [t2Space : T2Space M]
  [secondCountableTopology : SecondCountableTopology M]
  [mulAction : MulAction G M]
  [continuousSMul : ContinuousSMul G M]
  /-- The map that induces the homeomorphism of the orbit space with `X`. -/
  φ : M → X
  special : IsRigidTopologicalSpecial I G φ m

attribute [instance] SmoothSpecialOver.topologicalSpace SmoothSpecialOver.t2Space
  SmoothSpecialOver.secondCountableTopology SmoothSpecialOver.chartedSpace
  SmoothSpecialOver.isManifold SmoothSpecialOver.mulAction SmoothSpecialOver.contMDiffSMul
  TopologicalSpecialOver.topologicalSpace TopologicalSpecialOver.t2Space
  TopologicalSpecialOver.secondCountableTopology TopologicalSpecialOver.mulAction
  TopologicalSpecialOver.continuousSMul

omit [LieGroup I ∞ G] [CompactSpace G] [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless]
  [T2Space X] [IsManifold (𝓡∂ (m + 1)) ∞ X] in
variable (I G X m) in
/-- Smooth equivalence over `X`: the smooth special `G`-manifolds `M` and `N` over `X` are
equivalent if there is an equivariant diffeomorphism `M → N` over `X`. -/
def smoothSpecialSetoid : Setoid (SmoothSpecialOver.{u} I G X m) where
  r P Q := ∃ h : P.M → Q.M, IsDiffeoOver G (𝓡 P.D) (𝓡 Q.D) P.φ Q.φ h
  iseqv := by
    refine ⟨fun P ↦ ⟨id, ⟨continuous_id, fun _ _ ↦ rfl, fun _ ↦ rfl⟩, contMDiff_id, id,
      contMDiff_id, fun _ ↦ rfl, fun _ ↦ rfl⟩, ?_, ?_⟩
    · rintro P Q ⟨h, hh⟩
      obtain ⟨k, hk, h1, h2⟩ := hh.exists_inverse
      exact ⟨k, ⟨hk.continuous, fun g p ↦ h1.injective (by rw [hh.map_smul, h2, h2]),
        fun p ↦ by rw [← hh.comp_eq, h2]⟩, hk, h, hh.contMDiff, h2, h1⟩
    · rintro P Q R ⟨h, hh⟩ ⟨h', hh'⟩
      obtain ⟨k, hk, h1, h2⟩ := hh.exists_inverse
      obtain ⟨k', hk', h1', h2'⟩ := hh'.exists_inverse
      exact ⟨h' ∘ h, ⟨hh'.continuous.comp hh.continuous,
        fun g p ↦ by rw [comp_apply, hh.map_smul, hh'.map_smul, comp_apply],
        fun p ↦ by rw [comp_apply, hh'.comp_eq, hh.comp_eq]⟩, hh'.contMDiff.comp hh.contMDiff,
        k ∘ k', hk.comp hk', h1'.comp h1, h2'.comp h2⟩

omit [CompactSpace G] [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless]
  [T2Space X] [IsManifold (𝓡∂ (m + 1)) ∞ X] in
variable (I G X m) in
/-- Topological equivalence over `X`: the special topological `G`-manifolds `M` and `N` over `X` are
equivalent if there is an equivariant homeomorphism `M → N` over `X`. -/
def topologicalSpecialSetoid : Setoid (TopologicalSpecialOver.{u} I G X m) where
  r P Q := ∃ h : P.M → Q.M, IsHomeoOver G P.φ Q.φ h
  iseqv := by
    refine ⟨fun P ↦ ⟨id, ⟨continuous_id, fun _ _ ↦ rfl, fun _ ↦ rfl⟩, id, continuous_id,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, ?_, ?_⟩
    · rintro P Q ⟨h, hh⟩
      obtain ⟨k, hk, h1, h2⟩ := hh.exists_inverse
      exact ⟨k, ⟨hk, fun g p ↦ h1.injective (by rw [hh.map_smul, h2, h2]),
        fun p ↦ by rw [← hh.comp_eq, h2]⟩, h, hh.continuous, h2, h1⟩
    · rintro P Q R ⟨h, hh⟩ ⟨h', hh'⟩
      obtain ⟨k, hk, h1, h2⟩ := hh.exists_inverse
      obtain ⟨k', hk', h1', h2'⟩ := hh'.exists_inverse
      exact ⟨h' ∘ h, ⟨hh'.continuous.comp hh.continuous,
        fun g p ↦ by rw [comp_apply, hh.map_smul, hh'.map_smul, comp_apply],
        fun p ↦ by rw [comp_apply, hh'.comp_eq, hh.comp_eq]⟩, k ∘ k', hk.comp hk',
        h1'.comp h1, h2'.comp h2⟩

variable (I G X m) in
/-- **The set `ℳ^∞(G, X)`** of smooth equivalence classes over `X` of smooth special `G`-manifolds
over `X` (Bredon, *Introduction to Compact Transformation Groups*, Section VI.6, p. 331), for rigid
representations. -/
abbrev SmoothSpecialClasses : Type _ := Quotient (smoothSpecialSetoid.{u} I G X m)

variable (I G X m) in
/-- **The set `ℳ⁰(G, X)`** of topological equivalence classes over `X` of special topological
`G`-manifolds over `X` (Bredon, *Introduction to Compact Transformation Groups*, Section VI.6,
p. 331), for rigid representations. -/
abbrev TopologicalSpecialClasses : Type _ := Quotient (topologicalSpecialSetoid.{u} I G X m)

/-- The special topological `G`-manifold underlying a smooth special `G`-manifold. -/
def SmoothSpecialOver.toTopological (P : SmoothSpecialOver.{u} I G X m) :
    TopologicalSpecialOver.{u} I G X m :=
  haveI : ContinuousSMul G P.M := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓡 P.D) ∞
  { M := P.M
    φ := P.φ
    special := P.special.isRigidTopologicalSpecial P.isSmoothOrbitMap P.interior }

variable (I G X m) in
/-- **The forgetful map** `ℳ^∞(G, X) → ℳ⁰(G, X)`. -/
def forgetSmoothSpecial :
    SmoothSpecialClasses.{u} I G X m → TopologicalSpecialClasses.{u} I G X m :=
  Quotient.map SmoothSpecialOver.toTopological fun _ _ ⟨h, hh⟩ ↦ ⟨h, hh.isHomeoOver⟩

variable (I G X m) in
/-- **The smooth and the topological classification agree** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem VI.6.2 (p. 331)). For rigid representations, the forgetful map
`ℳ^∞(G, X) → ℳ⁰(G, X)` is a one-one correspondence. -/
theorem bijective_forgetSmoothSpecial : Bijective (forgetSmoothSpecial.{u} I G X m) := by
  constructor
  · rintro ⟨P⟩ ⟨Q⟩ h
    obtain ⟨h, hh⟩ := Quotient.exact h
    obtain ⟨h', hh', -⟩ := P.special.exists_isDiffeoOver
      Q.special.isLinearSpecialManifold.isSpecialManifold P.isSmoothOrbitMap Q.isSmoothOrbitMap hh
    exact Quotient.sound ⟨h', hh'⟩
  · rintro ⟨P⟩
    obtain ⟨D, _, _, _, h1, h2⟩ := P.special.exists_smoothStructure
    let Q : SmoothSpecialOver.{u} I G X m := ⟨D, P.M, P.φ, h1, h2, P.special.interior⟩
    exact ⟨Quotient.mk _ Q, rfl⟩

end TopComb
