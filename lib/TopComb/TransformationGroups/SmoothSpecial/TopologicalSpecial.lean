module

public import TopComb.TransformationGroups.SmoothSpecial.BoundaryPieces

/-!
# Special topological `G`-manifolds and their smooth structures

Special topological `G`-manifolds over a manifold `X` with boundary
(`TopComb.IsRigidTopologicalSpecial`; G. E. Bredon, *Introduction to Compact Transformation Groups*,
Academic Press, 1972, Section VI.6, p. 331), and the passage from local smooth structures to a
smooth structure of the whole space (`TopComb.exists_smoothStructure_of_local`).
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology Filter TauCeti TopologicalSpace Module

open scoped ContDiff Manifold

namespace TopComb

universe u

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G]
  [CompactSpace G] [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [MulAction G M]
  {X : Type*} [TopologicalSpace X] [T2Space X] {φ : M → X} {m D : ℕ}
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]

variable (I G φ m) in
/-- **Special topological `G`-manifolds over `X`** (Bredon, *Introduction to Compact Transformation
Groups*, Section VI.6, p. 331), with rigid representations. The orbit type is constant over the
interior of `X` and over each component of the boundary `B`, the orbits over `B` are nonprincipal,
and each of them has a neighbourhood that is equivariantly homeomorphic to a smooth special
`G`-manifold. In the book the points of `B` correspond to the nonprincipal orbits; the field
`boundary_ne` states this. -/
structure IsRigidTopologicalSpecial : Prop extends IsOrbitMap G φ where
  interior : ∀ p p', (𝓡∂ (m + 1)).IsInteriorPoint (φ p) → (𝓡∂ (m + 1)).IsInteriorPoint (φ p') →
    orbitTypeOf G p = orbitTypeOf G p'
  boundary : ∀ p p', (𝓡∂ (m + 1)).IsBoundaryPoint (φ p) →
    φ p' ∈ connectedComponentIn ((𝓡∂ (m + 1)).boundary X) (φ p) → orbitTypeOf G p' = orbitTypeOf G p
  boundary_ne : ∀ p p', (𝓡∂ (m + 1)).IsBoundaryPoint (φ p) → (𝓡∂ (m + 1)).IsInteriorPoint (φ p') →
    orbitTypeOf G p ≠ orbitTypeOf G p'
  exists_smooth : ∀ x, (𝓡∂ (m + 1)).IsBoundaryPoint (φ x) →
    ∃ (D : ℕ) (C : Type u) (_ : TopologicalSpace C) (_ : ChartedSpace (EuclideanSpace ℝ (Fin D)) C)
      (_ : IsManifold (𝓡 D) ∞ C) (_ : T2Space C) (_ : MulAction G C)
      (_ : ContMDiffSMul I (𝓡 D) ∞ G C) (κ : C → M), IsOpenEmbedding κ ∧
        (∀ (g : G) c, κ (g • c) = g • κ c) ∧ IsRigidSpecialManifold I G (𝓡 D) C m ∧ x ∈ range κ

/-- **Smooth structures from local smooth structures.** If every point of `X` has a neighbourhood
with a special piece, there is a smooth structure on `M` for which `G` acts smoothly, `M` is a
special `G`-manifold, and `φ` is a smooth orbit map. -/
theorem exists_smoothStructure_of_local (hφ : IsOrbitMap G φ)
    (hloc : ∀ b : X, ∃ U, IsOpen U ∧ b ∈ U ∧ Nonempty (SpecialPiece.{u, u} I G m φ D U)) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin D)) M) (_ : ContMDiffSMul I (𝓡 D) ∞ G M),
      IsManifold (𝓡 D) ∞ M ∧ IsRigidSpecialManifold I G (𝓡 D) M m ∧
        IsSmoothOrbitMap G (𝓡 D) (𝓡∂ (m + 1)) φ := by
  obtain ⟨P⟩ := SpecialPiece.nonempty_univ hφ hloc
  let e : Unit → P.C → M := fun _ ↦ P.κ
  have he : ∀ j, IsOpenEmbedding (e j) := fun _ ↦ P.isOpenEmbedding
  have hcover : ∀ x, ∃ j c, e j c = x := fun x ↦
    let ⟨c, hc⟩ := P.exists_eq (mem_univ (φ x))
    ⟨(), c, hc⟩
  have hdeck : ∀ j k (x y : P.C), e j x = e k y →
      ∃ T : P.C → P.C, ContMDiffAt (𝓡 D) (𝓡 D) ∞ T x ∧ e k ∘ T =ᶠ[𝓝 x] e j := fun _ _ _ _ _ ↦
    ⟨id, contMDiffAt_id, Eventually.of_forall fun _ ↦ rfl⟩
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin D)) M := chartedSpaceOfIsOpenEmbedding he hcover
  have hman : IsManifold (𝓡 D) ∞ M := isManifold_chartedSpaceOfIsOpenEmbedding he hcover hdeck
  have hloc : IsLocalDiffeomorph (𝓡 D) (𝓡 D) ∞ P.κ :=
    isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding he hcover hdeck ()
  have hbij : Bijective P.κ := ⟨P.isOpenEmbedding.injective, fun x ↦ P.exists_eq (mem_univ (φ x))⟩
  let Φ : P.C ≃ₘ^∞⟮𝓡 D, 𝓡 D⟯ M := hloc.diffeomorphOfBijective hbij
  have hΦ : ∀ c, Φ c = P.κ c := fun c ↦ congrFun (hloc.coe_diffeomorphOfBijective hbij) c
  have hsm : ContMDiffSMul I (𝓡 D) ∞ G M := by
    refine ⟨(Φ.contMDiff.comp (contMDiff_fst.smul
      (Φ.symm.contMDiff.comp contMDiff_snd))).congr fun p ↦ ?_⟩
    change p.1 • p.2 = Φ (p.1 • Φ.symm p.2)
    rw [hΦ, P.map_smul, ← hΦ, Φ.apply_symm_apply]
  have hpiece : IsOpenPiece G (𝓡 D) P.κ := ⟨P.map_smul, P.isOpenEmbedding.injective, hloc⟩
  refine ⟨cs, hsm, hman, fun x ↦ ?_, { hφ with smooth_iff := fun U hU f ↦ ?_ }⟩
  · obtain ⟨c, rfl⟩ := P.exists_eq (mem_univ (φ x))
    exact (P.special c).imp (hpiece.isRegularOrbitPoint_iff c).2
      (hpiece.isRigidSpecialOrbitPoint_iff c).2
  · rw [P.smooth_iff U (subset_univ U) hU f]
    refine ⟨fun h ↦ ?_, fun h ↦ h.comp hloc.contMDiff.contMDiffOn fun c hc ↦ hc⟩
    refine (h.comp Φ.symm.contMDiff.contMDiffOn fun x hx ↦ ?_).congr fun x hx ↦ ?_
    · change φ (P.κ (Φ.symm x)) ∈ U
      rwa [← hΦ, Φ.apply_symm_apply]
    · change f (φ x) = f (φ (P.κ (Φ.symm x)))
      rw [← hΦ, Φ.apply_symm_apply]

end TopComb
