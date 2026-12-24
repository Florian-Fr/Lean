module

public import TopComb.TransformationGroups.SmoothSpecial.InteriorPieces
public import TopComb.TransformationGroups.SmoothSpecial.TopologicalSpecial

/-!
# Smooth structures on special topological `G`-manifolds

Let `X` be a smooth manifold with boundary and `M` a special topological `G`-manifold over `X`, with
rigid representations. Then `M` has a smooth structure for which `G` acts smoothly, `M` is a smooth
special `G`-manifold, and the smooth structure of `X` is the one induced from `M`
(`TopComb.IsRigidTopologicalSpecial.exists_smoothStructure`). By
`TopComb.IsRigidSpecialManifold.exists_isDiffeoOver` it is unique up to equivalence over `X`. This
is Theorem VI.6.3 of G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press,
1972 (p. 331).
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology Filter TauCeti TopologicalSpace Module

open scoped ContDiff Manifold

namespace TopComb

universe u v w

/-- The interior of a manifold with boundary is dense. -/
theorem frequently_isInteriorPoint {X : Type*} [TopologicalSpace X] {m : ℕ}
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X] {b : X} {W : Set X}
    (hW : W ∈ 𝓝 b) : ∃ b' ∈ W, (𝓡∂ (m + 1)).IsInteriorPoint b' := by
  by_cases hb : (𝓡∂ (m + 1)).IsInteriorPoint b
  · exact ⟨b, mem_of_mem_nhds hW, hb⟩
  obtain ⟨χ, hχW, -⟩ := exists_smoothParam_boundary
    ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).2 hb) hW
  refine ⟨χ.toFun (1, 0), hχW ⟨(1, 0), zero_le_one, rfl⟩, ?_⟩
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, χ.isBoundaryPoint_iff zero_le_one]
  exact one_ne_zero

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  {G : Type v} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G]
  [CompactSpace G] [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless]

section Slice

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace HM M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M]

omit [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless] in
/-- In a slice at a special singular point, the points with the orbit type of the centre are the
fixed points of the isotropy group of the centre. -/
theorem IsProductSlice.orbitTypeOf_eq_iff {x : M} {n m : ℕ}
    {ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin n) ℝ} (ht : IsSphereTransitive ρ)
    {σ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → M}
    (hσ : letI := orthogonalDistribMulAction ρ; IsProductSlice I IM (stabilizer G x) σ)
    (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    orbitTypeOf G (σ q) = orbitTypeOf G x ↔ q.1 = 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ := orthogonalDistribMulAction ρ
  have hle : stabilizer G (σ q) ≤ stabilizer G x := fun g hg ↦ by
    obtain ⟨k, rfl, -⟩ := (hσ.mem_stabilizer_iff g q.1 q.2).1 hg
    exact k.2
  constructor
  · intro h
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 (Eq.symm h)
    have heq : stabilizer G x = stabilizer G (σ q) :=
      eq_of_le_of_map_conj_eq (isClosed_stabilizer_of_contMDiffSMul I IM _) hle ha
    obtain ⟨k, hk⟩ := ht.exists_eq (norm_neg q.1).symm
    have h2 : k • q.1 = q.1 := (hσ.coe_mem_stabilizer_iff k q.1 q.2).1 (heq ▸ k.2)
    have h3 : (2 : ℝ) • q.1 = 0 := by
      rw [two_smul]
      exact (congrArg (q.1 + ·) (h2.symm.trans hk)).trans (add_neg_cancel _)
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  · intro h
    have heq : stabilizer G (σ q) = stabilizer G x := le_antisymm hle fun g hg ↦
      (hσ.coe_mem_stabilizer_iff ⟨g, hg⟩ q.1 q.2).2 (by rw [h, smul_zero])
    exact congrArg OrbitType.mk heq

/-- Near a special singular orbit the orbit type is not constant. -/
theorem IsSpecialOrbitPoint.not_eventually {x : M} {m : ℕ}
    (hx : IsSpecialOrbitPoint I G IM m x) :
    ¬ ∀ᶠ y in 𝓝 x, orbitTypeOf G y = orbitTypeOf G x := by
  intro h
  obtain ⟨n, ρ, hρ, hn, ht, σ, hσ, hσx⟩ := hx.exists_isProductSlice
  let _ := orthogonalDistribMulAction ρ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨e, he⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) zero_le_one
  have h4 : Continuous fun r : ℝ ↦ σ (r • e, 0) := hσ.contMDiff.continuous.comp (by fun_prop)
  have h5 := h4.tendsto 0
  rw [zero_smul, hσx] at h5
  obtain ⟨r, hr, hr0⟩ := (((h5.eventually h).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioi 0)).exists
  have h6 := (hσ.orbitTypeOf_eq_iff ht _).1 hr
  rcases smul_eq_zero.1 h6 with h7 | h7
  · exact (ne_of_gt hr0) h7
  · rw [h7, norm_zero] at he
    exact zero_ne_one he

end Slice

section Existence

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [MulAction G M]
  [ContinuousSMul G M] {X : Type*} [TopologicalSpace X] [T2Space X] {φ : M → X} {m : ℕ}
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]

/-- **Smooth structures on special topological `G`-manifolds** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem VI.6.3 (p. 331), existence). Let `M` be a special topological
`G`-manifold over the smooth manifold `X` with boundary, with rigid representations. There is a
smooth structure on `M` for which `G` acts smoothly, `M` is a smooth special `G`-manifold, and which
induces the given smooth structure on `X`. -/
theorem IsRigidTopologicalSpecial.exists_smoothStructure
    (hM : IsRigidTopologicalSpecial I G φ m) :
    ∃ (D : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin D)) M) (_ : ContMDiffSMul I (𝓡 D) ∞ G M),
      IsManifold (𝓡 D) ∞ M ∧ IsRigidSpecialManifold I G (𝓡 D) M m ∧
        IsSmoothOrbitMap G (𝓡 D) (𝓡∂ (m + 1)) φ := by
  have hφ := hM.toIsOrbitMap
  rcases isEmpty_or_nonempty X with hX | ⟨⟨b₀⟩⟩
  · exact ⟨0, exists_smoothStructure_of_local hφ fun b ↦ (hX.false b).elim⟩
  obtain ⟨b₁, -, hb₁⟩ := frequently_isInteriorPoint (m := m) (b := b₀) univ_mem
  obtain ⟨x₁, rfl⟩ := hφ.surjective b₁
  obtain ⟨D, hD, -⟩ := exists_specialPiece_interior (I := I) hφ hb₁ fun p hp ↦
    hM.interior p x₁ hp hb₁
  have hcl : ∀ x : M, IsClosed (stabilizer G x : Set G) := fun x ↦
    TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)
  refine ⟨D, exists_smoothStructure_of_local hφ fun b ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hφ.surjective b
  by_cases hb : (𝓡∂ (m + 1)).IsInteriorPoint (φ x)
  · obtain ⟨D', hD', U, hU, hxU, hP⟩ := exists_specialPiece_interior (I := I) hφ hb fun p hp ↦
      hM.interior p x hp hb
    rw [finrank_subgroupModelSpace_eq_of_orbitType I (hcl x) (hcl x₁)
      (hM.interior x x₁ hb hb₁)] at hD'
    obtain rfl : D' = D := by omega
    have h1 := SpecialPiece.nonempty_iUnion_of_disjoint hφ.continuous hφ.map_smul
      (U := fun _ : Unit ↦ U) (fun _ ↦ hU) (fun _ ↦ hP) fun _ _ h ↦ (h rfl).elim
    rw [iUnion_const] at h1
    exact ⟨U, hU, hxU, h1⟩
  · rw [← ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint] at hb
    obtain ⟨D', C, _, _, _, _, _, _, κ, hκ, hκG, hC, c, rfl⟩ := hM.exists_smooth x hb
    have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    have hκt : ∀ c, stabilizer G (κ c) = stabilizer G c := fun c ↦ by
      ext g
      rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hκG, hκ.injective.eq_iff]
    have hκt' : ∀ c c', orbitTypeOf G c = orbitTypeOf G c' ↔
        orbitTypeOf G (κ c) = orbitTypeOf G (κ c') := fun c c' ↦ by
      change OrbitType.mk _ = OrbitType.mk _ ↔ OrbitType.mk _ = OrbitType.mk _
      rw [hκt, hκt]
    -- near every point of `C` there are points over the interior of `X`
    have hnear : ∀ c, ∀ W ∈ 𝓝 c, ∃ c' ∈ W, (𝓡∂ (m + 1)).IsInteriorPoint (φ (κ c')) := by
      intro c W hW
      have h1 : φ '' (κ '' W) ∈ 𝓝 (φ (κ c)) :=
        hφ.isOpenQuotientMap.isOpenMap.image_mem_nhds (hκ.isOpenMap.image_mem_nhds hW)
      obtain ⟨_, ⟨_, ⟨c', hc', rfl⟩, rfl⟩, h2⟩ := frequently_isInteriorPoint (m := m) h1
      exact ⟨c', hc', h2⟩
    have hc : IsRigidSpecialOrbitPoint I G (𝓡 D') m c := (hC c).resolve_left fun h ↦ by
      obtain ⟨c', hc', h2⟩ := hnear c _ h.1
      exact hM.boundary_ne (κ c) (κ c') hb h2 ((hκt' _ _).1 hc').symm
    obtain ⟨c', -, hc'⟩ := hnear c univ univ_mem
    have hreg : IsRegularOrbitPoint I G (EuclideanSpace ℝ (Fin D')) m c' :=
      (hC c').resolve_right fun h ↦ by
        refine h.isLinearSpecialOrbitPoint.isSpecialOrbitPoint.not_eventually ?_
        have h1 : ∀ᶠ y in 𝓝 c', (𝓡∂ (m + 1)).IsInteriorPoint (φ (κ y)) :=
          ((hφ.continuous.comp hκ.continuous).tendsto c').eventually
            (((𝓡∂ (m + 1)).isOpen_interior (n := ∞) (by simp)).mem_nhds hc')
        filter_upwards [h1] with y hy using (hκt' _ _).2 (hM.interior _ _ hy hc')
    have h3 := hreg.2
    rw [finrank_subgroupModelSpace_eq_of_orbitType I
      (isClosed_stabilizer_of_contMDiffSMul I (𝓡 D') c') (hcl x₁)
      (by rw [← hκt]; exact hM.interior _ _ hc' hb₁), finrank_euclideanSpace_fin] at h3
    obtain rfl : D' = D := by omega
    exact exists_specialPiece_boundary hφ hκ hκG hC hc hb hM.interior fun p hp ↦
      hM.boundary (κ c) p hb hp

end Existence

end TopComb
