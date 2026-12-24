module

public import TopComb.EquivariantHomotopy.StableTheory.HomologyTheories
public import TopComb.KTheory.EquivariantDegrees.DegreeZero
public import TopComb.KTheory.EquivariantPairs.CofibreSequence

/-!
# The long exact sequence of a pair in equivariant K-theory

Let `G` be a finite group and let `(X, A)` be a compact Hausdorff pair of `G`-spaces, with `A`
closed in `X`. The groups `K_G^{-n}(X, A) = K̃_G(Sⁿ ∧ X/A)`, `n ≥ 0`, are `TopComb.degreeK n P`. The
long exact sequence

`… → K_G^{-n-1}(X) → K_G^{-n-1}(A) → K_G^{-n}(X, A) → K_G^{-n}(X) → K_G^{-n}(A)`

is given by `TopComb.exact_degreeK_space`, `TopComb.exact_degreeK_pair` and
`TopComb.exact_degreeK_sub`. The connecting homomorphism is `TopComb.degreeKBoundary`; it is natural
(`TopComb.degreeKBoundary_natural`). In degree zero the sequence contains the exact sequence
`K̃_G(X/A) → K_G(X) → K_G(A)`.

Compare G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §2.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Set unitInterval

universe u v

namespace TopComb

open BurnsideRing PointedGSpace GTopPair

variable {G : Type u} [Group G]

/-! ### The suspension of the degree -/

section Shift

/-- The homeomorphism `S¹ ∧ (Sⁿ ∧ Y) ≅ Sⁿ⁺¹ ∧ Y`. -/
def lineSuspension (n : ℕ) (Y : PointedGSpace.{v} G) :
    (suspension (TrivialRep G 1)).obj ((suspension (TrivialRep G n)).obj Y) ⟶
      (suspension (TrivialRep G (n + 1))).obj Y :=
  sphereSumMap Y.smul_pt (trivialSum' G n) fun _ _ ↦ rfl

/-- The inverse homeomorphism `Sⁿ⁺¹ ∧ Y ≅ S¹ ∧ (Sⁿ ∧ Y)`. -/
def lineSuspensionInv (n : ℕ) (Y : PointedGSpace.{v} G) :
    (suspension (TrivialRep G (n + 1))).obj Y ⟶
      (suspension (TrivialRep G 1)).obj ((suspension (TrivialRep G n)).obj Y) :=
  sphereSumInv Y.smul_pt (trivialSum' G n) fun _ _ ↦ rfl

theorem lineSuspension_comp_inv (n : ℕ) (Y : PointedGSpace.{v} G) :
    lineSuspension n Y ≫ lineSuspensionInv n Y = 𝟙 _ :=
  hom_ext_apply fun z ↦ (sphereSumHomeomorph Y.smul_pt (trivialSum' G n)).symm_apply_apply z

theorem lineSuspensionInv_comp (n : ℕ) (Y : PointedGSpace.{v} G) :
    lineSuspensionInv n Y ≫ lineSuspension n Y = 𝟙 _ :=
  hom_ext_apply fun z ↦ (sphereSumHomeomorph Y.smul_pt (trivialSum' G n)).apply_symm_apply z

theorem lineSuspension_naturality (n : ℕ) {Y Y' : PointedGSpace.{v} G} (f : Y ⟶ Y') :
    (suspension (TrivialRep G 1)).map ((suspension (TrivialRep G n)).map f) ≫ lineSuspension n Y' =
      lineSuspension n Y ≫ (suspension (TrivialRep G (n + 1))).map f :=
  (sphereSumMap_naturality (trivialSum' G n) (fun _ _ ↦ rfl) (map f)).symm

/-- The isomorphism `K̃_G(Sⁿ⁺¹ ∧ Y) ≅ K̃_G(S¹ ∧ (Sⁿ ∧ Y))`. -/
def lineSuspensionK (n : ℕ) (Y : PointedGSpace.{v} G) :
    reducedContinuousK ((suspension (TrivialRep G (n + 1))).obj Y) ≃ₗ[repRing ℂ G]
      reducedContinuousK ((suspension (TrivialRep G 1)).obj
        ((suspension (TrivialRep G n)).obj Y)) :=
  .ofLinearMap (reducedKMap (lineSuspension n Y)) (reducedKMap (lineSuspensionInv n Y))
    (by rw [← reducedKMap_comp, lineSuspension_comp_inv, reducedKMap_id])
    (by rw [← reducedKMap_comp, lineSuspensionInv_comp, reducedKMap_id])

theorem lineSuspensionK_natural (n : ℕ) {Y Y' : PointedGSpace.{v} G} (f : Y ⟶ Y') (z) :
    lineSuspensionK n Y (reducedKMap ((suspension (TrivialRep G (n + 1))).map f) z) =
      reducedKMap ((suspension (TrivialRep G 1)).map ((suspension (TrivialRep G n)).map f))
        (lineSuspensionK n Y' z) := by
  change reducedKMap _ (reducedKMap _ z) = reducedKMap _ (reducedKMap _ z)
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← reducedKMap_comp, ← reducedKMap_comp,
    lineSuspension_naturality]

end Shift

/-! ### The quotients of a pair -/

section Quotients

variable [TopologicalSpace G] (P : GTopPair G) [CompactSpace P.carrier] [T2Space P.carrier]
  (hP : IsClosed (P.sub : Set P.carrier))

include hP in
theorem isCompactT2_quotSpace : IsCompactT2 P.quotSpace where
  compactSpace := inferInstance
  t2Space := t2Space_quotSpace P hP
  continuousConstSMul := ⟨fun g ↦ by
    have h : Continuous fun p : Unit × P.quotSpace ↦ g • p.2 :=
      AdjunctionSpace.continuous_prod_iff.2 ⟨Collapse.continuous_mk.comp
        ((continuous_const_smul g).comp continuous_snd),
          (continuous_const : Continuous fun _ : Unit × PUnit ↦ Collapse.pt P.sub)⟩
    exact h.comp (continuous_const.prodMk continuous_id : Continuous fun z ↦ ((), z))⟩

theorem isCompactT2_quotSpace_ofSpace (X : Type u) [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] [CompactSpace X] [T2Space X] :
    IsCompactT2 (ofSpace X : GTopPair G).quotSpace :=
  isCompactT2_quotSpace (ofSpace X) isClosed_empty

include hP in
theorem isClosedEmbedding_fromSub : IsClosedEmbedding (map (quotSpaceMap P.fromSub)).1 := by
  have : CompactSpace P.sub := isCompact_iff_compactSpace.1 hP.isCompact
  have := (isCompactT2_quotSpace_ofSpace (G := G) P.sub).compactSpace
  have := (isCompactT2_quotSpace_ofSpace (G := G) P.carrier).t2Space
  refine (map (quotSpaceMap P.fromSub)).1.continuous.isClosedEmbedding fun z z' h ↦ ?_
  have hne (a : P.sub) : (Collapse.mk (ofSpace P.carrier : GTopPair G).sub a.1) ≠
      Collapse.pt _ := fun h ↦ Collapse.mk_eq_pt_iff.1 h
  rcases Collapse.mk_or_pt z with ⟨a, rfl⟩ | rfl
  · rcases Collapse.mk_or_pt z' with ⟨a', rfl⟩ | rfl
    · exact congrArg _ (Subtype.ext ((Collapse.mk_eq_mk_iff fun h ↦ h).1 h))
    · exact absurd h (hne a)
  · rcases Collapse.mk_or_pt z' with ⟨a', rfl⟩ | rfl
    · exact absurd h.symm (hne a')
    · rfl

include hP in
theorem isCollapse_toPair : IsCollapse (map (quotSpaceMap P.toPair)).1
    (range (map (quotSpaceMap P.fromSub)).1) P.quotSpace.pt := by
  have := (isCompactT2_quotSpace_ofSpace (G := G) P.carrier).compactSpace
  have := t2Space_quotSpace P hP
  refine isCollapse_of_compact (map (quotSpaceMap P.toPair)).1.continuous (fun z ↦ ?_) ?_
    fun z z' h hz ↦ ?_
  · rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
    exacts [⟨Collapse.mk _ x, rfl⟩, ⟨Collapse.pt _, rfl⟩]
  · rintro _ ⟨z, rfl⟩
    rcases Collapse.mk_or_pt z with ⟨a, rfl⟩ | rfl
    exacts [Collapse.mk_of_mem a.2, rfl]
  · have hpt : Collapse.pt _ ∈ range (map (quotSpaceMap P.fromSub)).1 := ⟨Collapse.pt _, rfl⟩
    rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
    · have hx : x ∉ P.sub := fun hx ↦ hz ⟨Collapse.mk _ ⟨x, hx⟩, rfl⟩
      rcases Collapse.mk_or_pt z' with ⟨x', rfl⟩ | rfl
      · exact congrArg _ ((Collapse.mk_eq_mk_iff hx).1 h)
      · exact absurd (Collapse.mk_eq_pt_iff.1 h) hx
    · exact absurd hpt hz

end Quotients

/-! ### The long exact sequence -/

section Sequence

variable [TopologicalSpace G] (n : ℕ) (P : GTopPair G) [CompactSpace P.carrier]
  [T2Space P.carrier] (hP : IsClosed (P.sub : Set P.carrier))

include hP

theorem isCompactT2_suspendedPair : IsCompactT2 (suspendedPair n P) :=
  (isCompactT2_quotSpace P hP).suspension n

theorem isCompactT2_suspendedPair_sub :
    IsCompactT2 (suspendedPair n (ofSpace P.sub : GTopPair G)) :=
  have : CompactSpace P.sub := isCompact_iff_compactSpace.1 hP.isCompact
  (isCompactT2_quotSpace_ofSpace P.sub).suspension n

omit hP in
theorem isCompactT2_suspendedPair_space :
    IsCompactT2 (suspendedPair n (ofSpace P.carrier : GTopPair G)) :=
  (isCompactT2_quotSpace_ofSpace P.carrier).suspension n

theorem isClosedEmbedding_suspendedPairMap :
    IsClosedEmbedding (map (suspendedPairMap n P.fromSub)).1 :=
  have : CompactSpace P.sub := isCompact_iff_compactSpace.1 hP.isCompact
  isClosedEmbedding_suspension n (isCompactT2_quotSpace_ofSpace P.sub)
    (isCompactT2_quotSpace_ofSpace P.carrier) (isClosedEmbedding_fromSub P hP)

theorem isCollapse_suspendedPairMap : IsCollapse (map (suspendedPairMap n P.toPair)).1
    (range (map (suspendedPairMap n P.fromSub)).1) (suspendedPair n P).pt :=
  isCollapse_suspension n (isCompactT2_quotSpace_ofSpace P.carrier) (isCompactT2_quotSpace P hP)
    (isCollapse_toPair P hP)

variable [Finite G]

omit hP in
/-- **The connecting homomorphism** `K_G^{-n-1}(A) → K_G^{-n}(X, A)`. -/
def degreeKBoundary (hP : IsClosed (P.sub : Set P.carrier)) :
    degreeK (n + 1) (ofSpace P.sub : GTopPair G) →ₗ[repRing ℂ G] degreeK n P :=
  cofibreBoundary (isCompactT2_suspendedPair_sub n P hP) (isCompactT2_suspendedPair_space n P)
    (isCompactT2_suspendedPair n P hP) (isClosedEmbedding_suspendedPairMap n P hP)
    (isCollapse_suspendedPairMap n P hP) ∘ₗ
    (lineSuspensionK n (ofSpace P.sub : GTopPair G).quotSpace).toLinearMap

/-- **The long exact sequence**, exactness of `K_G^{-n}(X, A) → K_G^{-n}(X) → K_G^{-n}(A)`. -/
theorem exact_degreeK_space :
    Function.Exact (degreeKMap n P.toPair) (degreeKMap n P.fromSub) :=
  exact_reducedKMap_collapse (isCompactT2_suspendedPair_space n P)
    (isClosedEmbedding_suspendedPairMap n P hP) (isCollapse_suspendedPairMap n P hP)

/-- **The long exact sequence**, exactness of `K_G^{-n-1}(A) → K_G^{-n}(X, A) → K_G^{-n}(X)`. -/
theorem exact_degreeK_pair :
    Function.Exact (degreeKBoundary n P hP) (degreeKMap n P.toPair) := by
  have h := exact_cofibreBoundary_collapse (isCompactT2_suspendedPair_sub n P hP)
    (isCompactT2_suspendedPair_space n P) (isCompactT2_suspendedPair n P hP)
    (isClosedEmbedding_suspendedPairMap n P hP) (isCollapse_suspendedPairMap n P hP)
  intro w
  exact (h w).trans (lineSuspensionK n (ofSpace P.sub : GTopPair G).quotSpace).surjective.exists

/-- **The long exact sequence**, exactness of
`K_G^{-n-1}(X) → K_G^{-n-1}(A) → K_G^{-n}(X, A)`. -/
theorem exact_degreeK_sub :
    Function.Exact (degreeKMap (n + 1) P.fromSub) (degreeKBoundary n P hP) := by
  have h := exact_line_cofibreBoundary (isCompactT2_suspendedPair_sub n P hP)
    (isCompactT2_suspendedPair_space n P) (isCompactT2_suspendedPair n P hP)
    (isClosedEmbedding_suspendedPairMap n P hP) (isCollapse_suspendedPairMap n P hP)
  intro w
  refine (h (lineSuspensionK n _ w)).trans
    ((lineSuspensionK n (ofSpace P.carrier : GTopPair G).quotSpace).surjective.exists.trans
      (exists_congr fun z ↦ ?_))
  exact (Eq.congr_left (lineSuspensionK_natural n (quotSpaceMap P.fromSub) z).symm).trans
    (lineSuspensionK n _).injective.eq_iff

/-- The connecting homomorphisms are natural for maps of pairs. -/
theorem degreeKBoundary_natural {Q : GTopPair G} [CompactSpace Q.carrier] [T2Space Q.carrier]
    (hQ : IsClosed (Q.sub : Set Q.carrier)) (f : P ⟶ Q) (z) :
    degreeKBoundary n P hP (degreeKMap (n + 1) (ofMap (subMap f)) z) =
      degreeKMap n f (degreeKBoundary n Q hQ z) := by
  have key {P₁ P₂ P₃ P₄ : GTopPair G} (a : P₁ ⟶ P₂) (b : P₂ ⟶ P₄) (c : P₁ ⟶ P₃) (d : P₃ ⟶ P₄)
      (h : a ≫ b = c ≫ d) : suspendedPairMap n a ≫ suspendedPairMap n b =
        suspendedPairMap n c ≫ suspendedPairMap n d := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← quotSpaceMap_comp, ← quotSpaceMap_comp, h]
  have h := cofibreBoundary_natural (isCompactT2_suspendedPair_sub n P hP)
    (isCompactT2_suspendedPair_space n P) (isCompactT2_suspendedPair n P hP)
    (isClosedEmbedding_suspendedPairMap n P hP) (isCollapse_suspendedPairMap n P hP)
    (isCompactT2_suspendedPair_sub n Q hQ) (isCompactT2_suspendedPair_space n Q)
    (isCompactT2_suspendedPair n Q hQ) (isClosedEmbedding_suspendedPairMap n Q hQ)
    (isCollapse_suspendedPairMap n Q hQ)
    (suspendedPairMap n (ofMap (subMap f))) (suspendedPairMap n (ofMap f.toMap))
    (suspendedPairMap n f) (key _ _ _ _ (GTopPair.hom_ext fun _ ↦ rfl))
    (key _ _ _ _ (GTopPair.hom_ext fun _ ↦ rfl)) (lineSuspensionK n _ z)
  exact (congrArg _ (lineSuspensionK_natural n (quotSpaceMap (ofMap (subMap f))) z)).trans h

/-- **Exactness of `K̃_G(X/A) → K_G(X) → K_G(A)`** for a compact Hausdorff pair; the first map is
the pullback along `X → X/A` and the second one is the restriction to `A`. For `A = ∅` the space
`X/A` is the disjoint union of `X` and a base point. -/
theorem exact_quotSpace :
    Function.Exact (fun y : reducedContinuousK P.quotSpace ↦
        pullContinuousK (⟨Collapse.mk P.sub, fun _ _ ↦ rfl⟩ : P.carrier →[G] P.quotSpace)
          Collapse.continuous_mk y.1)
      (pullContinuousK (⟨Subtype.val, fun _ _ ↦ rfl⟩ : P.sub →[G] P.carrier)
        continuous_subtype_val) := by
  have h := exact_reducedKMap_collapse (isCompactT2_quotSpace_ofSpace P.carrier)
    (isClosedEmbedding_fromSub P hP) (isCollapse_toPair P hP)
  -- the restrictions to `X` and to `A` in terms of the pointed spaces `X/∅` and `A/∅`
  have h1 (y : reducedContinuousK P.quotSpace) : pullContinuousK
      (⟨Collapse.mk P.sub, fun _ _ ↦ rfl⟩ : P.carrier →[G] P.quotSpace) Collapse.continuous_mk y.1 =
        reducedQuotEquiv P.carrier (reducedKMap (quotSpaceMap P.toPair) y) :=
    pullContinuousK_comp (inclQuot (G := G) P.carrier)
      (isClopenDecomposition_quotSpace P.carrier).left.continuous
      (underlyingHom (quotSpaceMap P.toPair)) (continuous_underlyingHom _) y.1
  have h2 (y : reducedContinuousK (ofSpace P.carrier : GTopPair G).quotSpace) :
      pullContinuousK (⟨Subtype.val, fun _ _ ↦ rfl⟩ : P.sub →[G] P.carrier) continuous_subtype_val
        (reducedQuotEquiv P.carrier y) =
          reducedQuotEquiv P.sub (reducedKMap (quotSpaceMap P.fromSub) y) :=
    (pullContinuousK_comp _ _ (inclQuot (G := G) P.carrier)
      (isClopenDecomposition_quotSpace P.carrier).left.continuous y.1).symm.trans
        (pullContinuousK_comp (inclQuot (G := G) P.sub)
          (isClopenDecomposition_quotSpace P.sub).left.continuous
          (underlyingHom (quotSpaceMap P.fromSub)) (continuous_underlyingHom _) y.1)
  intro x
  obtain ⟨y, rfl⟩ := (reducedQuotEquiv (G := G) P.carrier).surjective x
  rw [h2, LinearEquiv.map_eq_zero_iff, h y]
  refine exists_congr fun z ↦ ?_
  exact (reducedQuotEquiv (G := G) P.carrier).injective.eq_iff.symm.trans
    (Eq.congr_left (h1 z).symm)

end Sequence

end TopComb
