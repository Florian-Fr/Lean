module

public import TopComb.TransformationGroups.SmoothKnots.ModelTube
public import TopComb.TransformationGroups.SmoothKnots.PairFunction

/-!
# Every pair `(X, Σ)` is the pair of a knot manifold

* `TopComb.IsKnotOrbitMap.isKnotManifold`: an `O(n)`-manifold whose pair `(M/G, M^G)` is a pair
  `(X, Σ)` as in Theorem VI.7.2 of Bredon's book is an `O(n)`-knot manifold.
* `TopComb.IsRegularFamily.isKnotOrbitMap_proj`: the pair of `M(s)` is `X` with the zero set of `s`.
* `TopComb.IsKnotPair.exists_isKnotOrbitMap`: every pair `(X, Σ)` with `dim X ≥ 4` is the pair of a
  closed smooth `O(n)`-manifold.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Matrix Manifold Topology Module TauCeti

open scoped ContDiff Manifold

namespace TopComb

/-- Orientability is invariant under homeomorphisms. -/
theorem IsOrientableManifold.of_homeomorph {k : ℕ} {A B : Type} [TopologicalSpace A] [T2Space A]
    [TopologicalSpace B] [T2Space B] (h : IsOrientableManifold k A) (e : B ≃ₜ A) :
    IsOrientableManifold k B := by
  obtain ⟨c, ⟨o⟩⟩ := h
  have h1 : IsOpenEmbedding (⟨e, e.continuous⟩ : C(B, A)) := e.isOpenEmbedding
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin k)) B :=
    e.symm.isOpenEmbedding.isLocalHomeomorph.chartedSpace e.symm.surjective
  exact ⟨_, ⟨o.comap h1⟩⟩

/-- The three orbit types of a knot manifold: a point of `A` is one of type `G/G`. -/
theorem knotStructure_eq_top_iff {n : ℕ} (hn : 2 ≤ n) {X : Type} {B A : Set X} {x : X} :
    knotStructure n B A x = OrbitType.mk ⊤ ↔ x ∈ A := by
  have h1 : ∀ i, 1 ≤ i → OrbitType.mk (orthogonalStabilizer n i) ≠ OrbitType.mk ⊤ := by
    intro i hi h
    have h2 : orthogonalStabilizer n i = ⊤ := orbitType_mk_eq_top_iff.1 h
    let j : Fin n := ⟨0, by omega⟩
    have h3 : (-1 : orthogonalGroup (Fin n) ℝ) ∈ orthogonalStabilizer n i :=
      h2 ▸ Subgroup.mem_top _
    have h4 : (-1 : orthogonalGroup (Fin n) ℝ) • EuclideanSpace.single j (1 : ℝ) =
        EuclideanSpace.single j (1 : ℝ) := by
      simp only [orthogonalStabilizer, Subgroup.mem_iInf, mem_stabilizer_iff] at h3
      exact h3 j (by change 0 < i; omega)
    have h5 : (-1 : orthogonalGroup (Fin n) ℝ) • EuclideanSpace.single j (1 : ℝ) =
        -EuclideanSpace.single j (1 : ℝ) := by
      ext i
      change ((-1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ _) i = _
      simp [Matrix.one_apply]
    have h6 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) (h5.symm.trans h4)
    simp at h6
    norm_num at h6
  unfold knotStructure
  split_ifs with h h'
  · exact iff_of_true rfl h
  · exact iff_of_false (h1 1 le_rfl) h
  · exact iff_of_false (h1 2 one_le_two) h

/-- The type depends only on the stratum of the point. -/
theorem knotStructure_congr {n : ℕ} {X Y : Type} {B A : Set X} {B' A' : Set Y} {x : X} {y : Y}
    (hA : x ∈ A ↔ y ∈ A') (hB : x ∈ B ↔ y ∈ B') :
    knotStructure n B A x = knotStructure n B' A' y := by
  unfold knotStructure
  by_cases h : x ∈ A
  · rw [ite_eq_left h, ite_eq_left (hA.1 h)]
  rw [ite_eq_right h, ite_eq_right fun h' ↦ h (hA.2 h')]
  by_cases h' : x ∈ B
  · rw [ite_eq_left h', ite_eq_left (hB.1 h')]
  · rw [ite_eq_right h', ite_eq_right fun h'' ↦ h' (hB.2 h'')]

section Pair

variable {n k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X]
  {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
  {φ : M → X}

omit [T2Space X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X] [T2Space M] in
/-- The fixed points are the points over `Σ`. -/
theorem IsKnotOrbitMap.mem_fixedPoints_iff (hφ : IsKnotOrbitMap n Z φ) (hn : 2 ≤ n) (p : M) :
    p ∈ fixedPoints (orthogonalGroup (Fin n) ℝ) M ↔ φ p ∈ Subtype.val '' Z := by
  rw [mem_fixedPoints_iff_orbitTypeOf, hφ.orbitTypeOf_eq, knotStructure_eq_top_iff hn]

omit [T2Space X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X] [T2Space M] in
/-- **The homeomorphism `M/G ≅ X`.** -/
theorem IsOrbitMap.exists_homeomorph (hφ : IsOrbitMap (orthogonalGroup (Fin n) ℝ) φ) :
    ∃ e : orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M ≃ₜ X,
      ∀ p, e (Quotient.mk _ p) = φ p := by
  let q : orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M → X :=
    Quotient.lift φ fun p p' h ↦ (hφ.eq_iff p p').2 h
  have hq : IsQuotientMap (Quotient.mk _ : M → orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M) :=
    isQuotientMap_quot_mk
  have h1 : IsHomeomorph q := by
    refine ⟨hq.continuous_iff.2 hφ.continuous, fun U hU ↦ ?_, ?_, ?_⟩
    · have h2 : q '' U = φ '' (Quotient.mk _ ⁻¹' U) := by
        rw [show φ = q ∘ Quotient.mk _ from rfl, image_comp, image_preimage_eq _ hq.surjective]
      rw [h2]
      exact hφ.isOpenQuotientMap.isOpenMap _ (hU.preimage hq.continuous)
    · rintro ⟨p⟩ ⟨p'⟩ h
      exact Quotient.sound ((hφ.eq_iff p p').1 h)
    · intro x
      obtain ⟨p, hp⟩ := hφ.surjective x
      exact ⟨Quotient.mk _ p, hp⟩
  exact ⟨h1.homeomorph q, fun p ↦ rfl⟩

omit [T2Space X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X] [T2Space M] in
/-- **The fixed point set is `Σ`.** -/
theorem IsKnotOrbitMap.exists_homeomorph_fixedPoints (hφ : IsKnotOrbitMap n Z φ) (hn : 2 ≤ n) :
    ∃ e : fixedPoints (orthogonalGroup (Fin n) ℝ) M ≃ₜ Z, ∀ p, ((e p : _) : X) = φ p := by
  have h1 : fixedPoints (orthogonalGroup (Fin n) ℝ) M = φ ⁻¹' (Subtype.val '' Z) := by
    ext p
    exact hφ.mem_fixedPoints_iff hn p
  have h2 := hφ.isOpenQuotientMap.restrictPreimage (Subtype.val '' Z)
  have h3 : IsHomeomorph ((Subtype.val '' Z).restrictPreimage φ) := by
    refine ⟨h2.continuous, h2.isOpenMap, fun p p' h ↦ Subtype.ext ?_, h2.surjective⟩
    obtain ⟨g, hg⟩ := hφ.toIsOrbitMap.exists_smul_eq (congrArg Subtype.val h)
    exact hg.symm.trans ((hφ.mem_fixedPoints_iff hn _).2 p'.2 g)
  let e₁ := IsEmbedding.subtypeVal.homeomorphImage Z
  refine ⟨((Homeomorph.setCongr h1).trans (h3.homeomorph _)).trans e₁.symm, fun p ↦ ?_⟩
  have h4 := e₁.apply_symm_apply ((h3.homeomorph _) (Homeomorph.setCongr h1 p))
  exact congrArg Subtype.val h4

omit [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X] in
/-- **Manifolds over a pair `(X, Σ)` are knot manifolds.** -/
theorem IsKnotOrbitMap.isKnotManifold (hφ : IsKnotOrbitMap n Z φ) (h : IsKnotPair Z) (hn : 2 ≤ n) :
    IsKnotManifold n k M := by
  obtain ⟨e, he⟩ := hφ.toIsOrbitMap.exists_homeomorph
  obtain ⟨f, -⟩ := hφ.exists_homeomorph_fixedPoints hn
  have := h.contractible
  have hbd : ∀ q, q ∈ manifoldBoundary (orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M) (k + 2) ↔
      e q ∈ (𝓡∂ (k + 2 + 1)).boundary X := fun q ↦ by
    rw [← manifoldBoundary_eq_boundary (k := k + 2),
      mem_manifoldBoundary_iff_of_isOpenEmbedding e.isOpenEmbedding]
  have hfix : ∀ p : M, (Quotient.mk _ p : orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M) ∈
      (Quotient.mk _ '' fixedPoints (orthogonalGroup (Fin n) ℝ) M : Set _) ↔
        φ p ∈ Subtype.val '' Z := fun p ↦ by
    constructor
    · rintro ⟨p', hp', hpp'⟩
      rw [← he, ← hpp', he]
      exact (hφ.mem_fixedPoints_iff hn p').1 hp'
    · exact fun hp ↦ ⟨p, (hφ.mem_fixedPoints_iff hn p).2 hp, rfl⟩
  refine ⟨e.contractibleSpace, (isManifoldWithBoundaryOfDim_of_chartedSpace
    (X := X)).of_isOpenEmbedding e.isOpenEmbedding, fun p ↦ ?_, ?_, ?_,
      h.orientable.of_homeomorph f⟩
  · rw [hφ.orbitTypeOf_eq]
    exact knotStructure_congr (hfix p).symm ((hbd (Quotient.mk _ p)).trans (by rw [he])).symm
  · rintro _ ⟨p, hp, rfl⟩
    rw [hbd, he]
    obtain ⟨z, -, hz⟩ := (hφ.mem_fixedPoints_iff hn p).1 hp
    exact hz ▸ z.2
  · have h1 : ConnectedSpace Z := isConnected_iff_connectedSpace.1 h.connected
    exact isConnected_iff_connectedSpace.2 (f.symm.surjective.connectedSpace f.symm.continuous)

end Pair

section Model

variable {n k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X]
  {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)} {s : X → ℝ × ℂ}

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X] in
/-- **The orbit types of `M(s)`.** -/
theorem IsRegularFamily.orbitTypeOf_eq (hs : IsRegularFamily (k + 2) s) (hn : 2 ≤ n)
    (hzero : ∀ x, s x = 0 ↔ x ∈ Subtype.val '' Z) (p : KnotModel n s) :
    orbitTypeOf (orthogonalGroup (Fin n) ℝ) p =
      knotStructure n ((𝓡∂ (k + 2 + 1)).boundary X) (Subtype.val '' Z) p.proj := by
  have h1 : stabilizer (orthogonalGroup (Fin n) ℝ) p =
      stabilizer (orthogonalGroup (Fin n) ℝ) p.vec := by
    ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff]
    exact ⟨fun h ↦ congrArg KnotModel.vec h, fun h ↦ KnotModel.ext rfl h⟩
  have h2 : orbitTypeOf (orthogonalGroup (Fin n) ℝ) p =
      orbitTypeOf (orthogonalGroup (Fin n) ℝ) p.vec := by rw [orbitTypeOf, orbitTypeOf, h1]
  rw [h2, orbitTypeOf_framePair hn]
  have h0 := pairGram_fst_nonneg p.vec
  have hle : ‖(pairGram p.vec).2‖ ≤ (pairGram p.vec).1 := pairGram_mem p.vec
  have hθ : (s p.proj).1 = (pairGram p.vec).1 ^ 2 - ‖(pairGram p.vec).2‖ ^ 2 := by
    rw [← p.gramTheta_vec, gramTheta_fst, Complex.normSq_eq_norm_sq]
  unfold knotStructure
  split_ifs with h h'
  · have h3 : p.vec = 0 := by
      rw [← gramTheta_eq_zero_iff, p.gramTheta_vec]
      exact (hzero _).2 h
    exact coneStructure_zero (by rw [h3, pairGram_zero]; rfl)
  · have h3 : (s p.proj).1 = 0 := (hs.fst_eq_zero_iff _).2 h'
    have h4 : ‖(pairGram p.vec).2‖ = (pairGram p.vec).1 :=
      (pow_left_inj₀ (norm_nonneg _) h0 two_ne_zero).1 (by linarith)
    refine coneStructure_boundary (h0.lt_of_ne fun h5 ↦ h ((hzero _).1 ?_)) h4
    rw [← p.gramTheta_vec, gramTheta_eq_zero_iff]
    exact framePair_mem_fixedPoints_iff.1 ((pairGram_fst_eq_zero_iff _).1 h5.symm)
  · refine coneStructure_interior (hle.lt_of_ne fun h5 ↦ h' ((hs.fst_eq_zero_iff _).1 ?_))
    rw [hθ, h5, sub_self]

/-- **The pair of `M(s)`** (Bredon, *Introduction to Compact Transformation Groups*, p. 334) is
`(X, Σ)`, for a regular family `s` with zero set `Σ`. -/
theorem IsRegularFamily.isKnotOrbitMap_proj (hs : IsRegularFamily (k + 2) s) (h : IsKnotPair Z)
    (hn : 2 ≤ n) (hzero : ∀ x, s x = 0 ↔ x ∈ Subtype.val '' Z)
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) (KnotModel n s)]
    (hM : IsSmoothlyEmbedded (EuclideanSpace ℝ (Fin (2 * n + k)))
      ((𝓡∂ (k + 2 + 1)).prod 𝓘(ℝ, FramePair n))
        (KnotModel.incl : KnotModel n s → X × FramePair n)) :
    IsKnotOrbitMap n Z (KnotModel.proj : KnotModel n s → X) := by
  have hcl : IsClosed ((𝓡∂ (k + 2 + 1)).boundary X) :=
    (𝓡∂ (k + 2 + 1)).isClosed_boundary_of_finiteDimensional
  have : IsManifold (𝓡 (k + 2)) ∞ ((𝓡∂ (k + 2 + 1)).boundary X) := isManifold_boundary X
  have : CompactSpace ((𝓡∂ (k + 2 + 1)).boundary X) := isCompact_iff_compactSpace.1 hcl.isCompact
  have : CompactSpace Z := isCompact_iff_compactSpace.1 h.isClosed.isCompact
  have : Nonempty Z := h.connected.nonempty.to_subtype
  obtain ⟨iZ, hZm, hZe⟩ := exists_chartedSpace_of_isSubmanifoldAt h.isSubmanifoldAt
  have hZ0 : {x | s x = 0} = Subtype.val '' Z := by
    ext x
    exact hzero x
  obtain ⟨τ, κ, hτ⟩ := hs.exists_isKnotTube hM ((isSmoothlyEmbedded_boundary X).comp hZe)
    (by rw [range_comp, Subtype.range_coe]) hzero
  have h1 := IsRegularFamily.isSmoothOrbitMapOff_proj hM hs hn
  rw [hZ0] at h1
  exact ⟨h1, hs.orbitTypeOf_eq hn hzero, Z, _, iZ, hZm, τ, κ, hτ⟩

/-- **Every pair occurs** (Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.7.2
(p. 335)): for a pair `(X, Σ)` with `X` compact of dimension `k + 3 ≥ 4` there is a closed smooth
`O(n)`-manifold `M` of dimension `2n + k`, `n ≥ 2`, with `(M/G, M^G) ≅ (X, Σ)`; it is an
`O(n)`-knot manifold. -/
theorem IsKnotPair.exists_isKnotOrbitMap (h : IsKnotPair Z) (hk : k ≠ 0) (hn : 2 ≤ n)
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
    [ChartedSpace HG (orthogonalGroup (Fin n) ℝ)] [LieGroup I ∞ (orthogonalGroup (Fin n) ℝ)] :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M)
      (_ : IsManifold (𝓡 (2 * n + k)) ∞ M) (_ : MulAction (orthogonalGroup (Fin n) ℝ) M)
      (_ : ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M) (φ : M → X),
      IsKnotManifold n k M ∧ IsKnotOrbitMap n Z φ := by
  obtain ⟨s, hs, hzero⟩ := h.exists_isRegularFamily hk
  obtain ⟨c, hcm, hM⟩ := hs.exists_isSmoothlyEmbedded (n := n) (d := 2 * n + k) (by omega)
  have hφ := hs.isKnotOrbitMap_proj h hn hzero hM
  have hc : CompactSpace (KnotModel n s) := by
    refine ⟨?_⟩
    have h1 := (KnotModel.isProperMap_proj (n := n) hs.contMDiff.continuous).isCompact_preimage
      (isCompact_univ (X := X))
    rwa [preimage_univ] at h1
  exact ⟨KnotModel n s, inferInstance, inferInstance, hc, c, hcm, inferInstance,
    hM.contMDiffSMul I, KnotModel.proj, hφ.isKnotManifold h hn, hφ⟩

end Model

end TopComb
