module

public import TopComb.TransformationGroups.ComplementaryDimensionSectionExistence

/-!
# Uniqueness of actions with fixed point set of complementary dimension

Let `ρ` be an orthogonal representation of the compact Lie group `G` on `ℝᵈ⁺¹`. The structure
`TopComb.IsComplementaryAction ρ m M` collects the hypotheses and the conclusion (a) of Theorem
V.2.1 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
p. 230, with the orthogonal action of `G` on `Sᵈ` given by `ρ`: `G` acts locally smoothly on the
`(m + d + 1)`-manifold `M`, which is an integral cohomology sphere, every orbit that is not fixed is
equivalent to `Sᵈ`, and `M^G` has dimension `m`.

Two such actions with homeomorphic orbit spaces are equivalent, by an equivalence over the given
homeomorphism. The proof is the one of the book: the homeomorphism of the orbit spaces is a
homeomorphism of the cross sections of part (d), and it extends to the spaces by Corollary I.3.4.

## Main results

* `TopComb.exists_homeomorph_of_sections`: a homeomorphism of orbit spaces lifts to an equivariant
  homeomorphism if there are cross sections with the same isotropy groups.
* `TopComb.IsComplementaryAction.isPrincipalIsotropy`: the isotropy group of a unit vector is a
  principal isotropy group.
* `TopComb.IsComplementaryAction.exists_homeomorph`: uniqueness in Theorem V.2.1.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace MulAction

namespace TopComb

section Sections

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M] {N : Type*} [TopologicalSpace N] [T2Space N] [MulAction G N]
  [ContinuousSMul G N]

omit [T2Space N] in
/-- A map of orbit spaces lifts to an equivariant map if there are cross sections `s` of
`M → M/G` and `t` of `N → N/G` for which the isotropy groups increase. The lift takes `s` to `t`. -/
theorem exists_equivariant_of_sections (f : C(orbitRel.Quotient G M, orbitRel.Quotient G N))
    (s : C(orbitRel.Quotient G M, M)) (hs : ∀ q, Quotient.mk (orbitRel G M) (s q) = q)
    (t : C(orbitRel.Quotient G N, N)) (ht : ∀ q, Quotient.mk (orbitRel G N) (t q) = q)
    (hst : ∀ q, stabilizer G (s q) ≤ stabilizer G (t (f q))) :
    ∃ F : C(M, N), (∀ (g : G) (x : M), F (g • x) = g • F x) ∧
      (∀ x, Quotient.mk (orbitRel G N) (F x) = f (Quotient.mk (orbitRel G M) x)) ∧
      ∀ q, F (s q) = t (f q) := by
  have : CompactSpace (orbitRel.Quotient G M) := inferInstanceAs (CompactSpace (Quotient _))
  have hmk : ∀ x : range s, s (Quotient.mk (orbitRel G M) (x : M)) = x := by
    rintro ⟨_, q, rfl⟩
    exact congrArg s (hs q)
  have hrep : ∀ x : M, ∃ g : G, g • s (Quotient.mk (orbitRel G M) x) = x := fun x =>
    orbitRel_apply.1 (Quotient.exact (hs (Quotient.mk (orbitRel G M) x)).symm)
  let φ : C(range s, N) := ⟨fun x => t (f (Quotient.mk (orbitRel G M) (x : M))),
    t.continuous.comp (f.continuous.comp (continuous_quotient_mk'.comp continuous_subtype_val))⟩
  have hC : ∀ x : M, ∃! c, c ∈ range s ∧ c ∈ orbit G x := fun x => by
    obtain ⟨g, hg⟩ := hrep x
    refine ⟨s (Quotient.mk (orbitRel G M) x), ⟨mem_range_self _, g⁻¹, ?_⟩, ?_⟩
    · exact inv_smul_eq_iff.2 hg.symm
    · rintro _ ⟨⟨q, rfl⟩, g', hg'⟩
      have h₁ : Quotient.mk (orbitRel G M) (s q) = Quotient.mk (orbitRel G M) x :=
        Quotient.sound (orbitRel_apply.2 ⟨g', hg'⟩)
      rw [← h₁, hs q]
  obtain ⟨F, ⟨hF, hFs⟩, -⟩ := existsUnique_equivariant_extension_of_section
    (isCompact_range s.continuous).isClosed hC φ fun c => by
      have := hst (Quotient.mk (orbitRel G M) (c : M))
      rwa [hmk c] at this
  have h₁ : ∀ q, F (s q) = t (f q) := fun q => by
    rw [hFs ⟨s q, mem_range_self q⟩]
    exact congrArg (fun q => t (f q)) (hs q)
  refine ⟨F, hF, fun x => ?_, h₁⟩
  obtain ⟨g, hg⟩ := hrep x
  have h₂ : F x = g • t (f (Quotient.mk (orbitRel G M) x)) := by
    rw [← h₁, ← hF, hg]
  rw [h₂]
  exact (Quotient.sound (orbitRel_apply.2 ⟨g, rfl⟩)).trans (ht _)

/-- **Homeomorphisms of orbit spaces with cross sections** (from Corollary I.3.4 of Bredon,
*Introduction to Compact Transformation Groups*). Let `s` and `t` be cross sections of the orbit
maps of the compact `G`-spaces `M` and `N`, and let `f : M/G ≃ₜ N/G` be a homeomorphism such that
`s(q)` and `t(f(q))` have the same isotropy group for all `q`. Then there is an equivariant
homeomorphism `F : M ≃ₜ N` over `f`. -/
theorem exists_homeomorph_of_sections [CompactSpace N]
    (f : orbitRel.Quotient G M ≃ₜ orbitRel.Quotient G N)
    (s : C(orbitRel.Quotient G M, M)) (hs : ∀ q, Quotient.mk (orbitRel G M) (s q) = q)
    (t : C(orbitRel.Quotient G N, N)) (ht : ∀ q, Quotient.mk (orbitRel G N) (t q) = q)
    (hst : ∀ q, stabilizer G (s q) = stabilizer G (t (f q))) :
    ∃ F : M ≃ₜ N, (∀ (g : G) (x : M), F (g • x) = g • F x) ∧
      ∀ x, Quotient.mk (orbitRel G N) (F x) = f (Quotient.mk (orbitRel G M) x) := by
  obtain ⟨F, hF, hFf, hFs⟩ := exists_equivariant_of_sections (f : C(_, _)) s hs t ht
    fun q => (hst q).le
  obtain ⟨F', hF', -, hFs'⟩ := exists_equivariant_of_sections (f.symm : C(_, _)) t ht s hs
    fun q => by
      have := (hst (f.symm q)).ge
      rwa [f.apply_symm_apply] at this
  refine ⟨⟨⟨F, F', fun x => ?_, fun y => ?_⟩, F.continuous, F'.continuous⟩, hF, hFf⟩
  · obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.exact (hs (Quotient.mk (orbitRel G M) x)).symm)
    have hg' : g • s (Quotient.mk (orbitRel G M) x) = x := hg
    rw [← hg', hF, hF', hFs, hFs']
    exact congrArg (fun q => g • s q) (f.symm_apply_apply _)
  · obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.exact (ht (Quotient.mk (orbitRel G N) y)).symm)
    have hg' : g • t (Quotient.mk (orbitRel G N) y) = y := hg
    rw [← hg', hF', hF, hFs', hFs]
    exact congrArg (fun q => g • t q) (f.apply_symm_apply _)

end Sections

/-- **The isotropy group `G_u`** of a vector `u ∈ ℝⁿ` in the orthogonal representation `ρ`. -/
def vectorStabilizer {G : Type*} [Group G] {n : ℕ} (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : Subgroup G :=
  letI := orthogonalMulAction ρ
  stabilizer G u

theorem mem_vectorStabilizer {G : Type*} [Group G] {n : ℕ}
    {ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ} {u : EuclideanSpace ℝ (Fin n)} {g : G} :
    g ∈ vectorStabilizer ρ u ↔ orthogonalOp ρ g u = u :=
  Iff.rfl

/-- **Actions with fixed point set of complementary dimension** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem V.2.1, p. 230). For an orthogonal representation `ρ` of `G` on
`ℝᵈ⁺¹`, the group `G` acts locally smoothly on `M`, which is locally homeomorphic to `ℝⁿ`,
`n = m + d + 1`, and is an integral Čech cohomology `n`-sphere; every orbit that is not a fixed
point is `G`-homeomorphic to the unit sphere `Sᵈ` with the action `ρ`; and
`dim M^G = m = n - d - 1`, in the sense that some point of `M^G` has a neighbourhood in `M^G`
homeomorphic to `ℝᵐ`. -/
structure IsComplementaryAction {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (ρ : G →* Matrix.orthogonalGroup (Fin (d + 1)) ℝ) (m : ℕ) (M : Type) [TopologicalSpace M]
    [MulAction G M] : Prop where
  isLocallyEuclideanAt : ∀ x : M, IsLocallyEuclideanAt x (m + d + 1)
  isLocallySmooth : IsLocallySmooth G M
  isIntCohomologySphere : Cech.IsIntCohomologySphere M (m + d + 1)
  exists_orbit_homeomorph : ∀ x : M, x ∉ fixedPoints G M →
    ∃ e : orbit G x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ∀ (g : G) (y : orbit G x),
        (e (g • y) : EuclideanSpace ℝ (Fin (d + 1))) = orthogonalOp ρ g (e y)
  exists_fixedPoint : ∃ (x : M) (hx : x ∈ fixedPoints G M),
    IsLocallyEuclideanAt (⟨x, hx⟩ : fixedPoints G M) m

namespace IsComplementaryAction

section Isotropy

variable {G : Type*} [Group G] [TopologicalSpace G] {d m : ℕ}
  {ρ : G →* Matrix.orthogonalGroup (Fin (d + 1)) ℝ} {M : Type} [TopologicalSpace M]
  [MulAction G M] (h : IsComplementaryAction ρ m M)
include h

/-- Some point is not fixed, since `M` and `M^G` have different dimensions. -/
theorem exists_notMem_fixedPoints : ∃ x : M, x ∉ fixedPoints G M := by
  by_contra! hall
  obtain ⟨x, hx, hloc⟩ := h.exists_fixedPoint
  have hu : fixedPoints G M = univ := eq_univ_of_forall hall
  have ho : IsOpenEmbedding (Subtype.val : fixedPoints G M → M) :=
    (hu ▸ isOpen_univ : IsOpen (fixedPoints G M)).isOpenEmbedding_subtypeVal
  have := (hloc.map ho).eq (h.isLocallyEuclideanAt x)
  omega

/-- Every nonfixed orbit contains a point with isotropy group `G_u`, for a given unit vector `u`. -/
theorem exists_smul_stabilizer_eq {u : EuclideanSpace ℝ (Fin (d + 1))} (hu : ‖u‖ = 1) {x : M}
    (hx : x ∉ fixedPoints G M) : ∃ g : G, stabilizer G (g • x) = vectorStabilizer ρ u := by
  obtain ⟨e, he⟩ := h.exists_orbit_homeomorph x hx
  obtain ⟨⟨_, g, rfl⟩, hy⟩ := e.surjective ⟨u, by simpa using hu⟩
  refine ⟨g, Subgroup.ext fun k => ?_⟩
  rw [mem_stabilizer_iff, mem_vectorStabilizer]
  have h₁ := he k ⟨g • x, g, rfl⟩
  have hy' : (e ⟨g • x, g, rfl⟩ : EuclideanSpace ℝ (Fin (d + 1))) = u := congrArg Subtype.val hy
  rw [hy'] at h₁
  rw [← h₁, ← hy', ← Subtype.ext_iff, e.injective.eq_iff, Subtype.ext_iff]
  rfl

/-- **The isotropy group of a unit vector is a principal isotropy group** of the action on `M`. -/
theorem isPrincipalIsotropy {u : EuclideanSpace ℝ (Fin (d + 1))} (hu : ‖u‖ = 1) :
    IsPrincipalIsotropy G M (vectorStabilizer ρ u) := by
  constructor
  · obtain ⟨x, hx⟩ := h.exists_notMem_fixedPoints
    obtain ⟨g, hg⟩ := h.exists_smul_stabilizer_eq hu hx
    exact ⟨g • x, hg⟩
  · intro x
    by_cases hx : x ∈ fixedPoints G M
    · exact ⟨1, fun g _ => hx g⟩
    · obtain ⟨g, hg⟩ := h.exists_smul_stabilizer_eq hu hx
      refine ⟨g⁻¹, ?_⟩
      rw [← hg, ← stabilizer_smul_eq_stabilizer_map_conj, inv_smul_smul]

/-- The homogeneous space of the isotropy group of a unit vector has dimension `d`. -/
theorem coveringDim_quotient_vectorStabilizer [T2Space M] [CompactSpace G]
    [ContinuousSMul G M] {u : EuclideanSpace ℝ (Fin (d + 1))}
    (hu : ‖u‖ = 1) : coveringDim (G ⧸ vectorStabilizer ρ u) = d := by
  obtain ⟨x, hx⟩ := h.exists_notMem_fixedPoints
  obtain ⟨g, hg⟩ := h.exists_smul_stabilizer_eq hu hx
  obtain ⟨e, -⟩ := h.exists_orbit_homeomorph x hx
  rw [← hg]
  exact ((quotientStabilizerHomeomorphOrbit (G := G) (g • x)).trans
    ((Homeomorph.setCongr (orbit_smul g x)).trans e)).coveringDim_congr.trans (coveringDim_sphere d)

end Isotropy

section Section

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {d m : ℕ}
  {ρ : G →* Matrix.orthogonalGroup (Fin (d + 1)) ℝ} {M : Type} [TopologicalSpace M]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MulAction G M] [ContinuousSMul G M]
  (h : IsComplementaryAction ρ m M)
include h

/-- The facts on the nonfixed points, with the isotropy group of a unit vector. -/
theorem nonfixedSphere (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hm : m ≠ 0)
    {u : EuclideanSpace ℝ (Fin (d + 1))} (hu : ‖u‖ = 1) :
    NonfixedSphere G M (vectorStabilizer ρ u) d m := by
  have := hG.isTopologicalGroup
  obtain ⟨x₀, hx₀, hloc⟩ := h.exists_fixedPoint
  let := (nonempty_chartedSpace_of_isLocallyEuclideanAt h.isLocallyEuclideanAt).some
  exact nonfixedSphere_of_complementaryDimension hG h.isLocallySmooth h.isIntCohomologySphere
    (h.isPrincipalIsotropy hu) (h.coveringDim_quotient_vectorStabilizer hu) hm hx₀ hloc

/-- **Cross sections with given isotropy groups.** For a unit vector `u` there is a cross section
`s` of `M → M/G` such that `s(q)` is fixed by `G` if `q` is the image of a fixed point, and has
isotropy group `G_u` otherwise. -/
theorem exists_section (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hm : m ≠ 0)
    {u : EuclideanSpace ℝ (Fin (d + 1))} (hu : ‖u‖ = 1) :
    ∃ s : C(orbitRel.Quotient G M, M), (∀ q, Quotient.mk (orbitRel G M) (s q) = q) ∧
      (∀ q ∈ fixedOrbits G M, stabilizer G (s q) = ⊤) ∧
      ∀ q ∉ fixedOrbits G M, stabilizer G (s q) = vectorStabilizer ρ u := by
  have := hG.isTopologicalGroup
  have hnf := h.nonfixedSphere hG hm hu
  obtain ⟨x₀, hx₀, hloc⟩ := h.exists_fixedPoint
  let := (nonempty_chartedSpace_of_isLocallyEuclideanAt h.isLocallyEuclideanAt).some
  obtain ⟨s, hs, hsH⟩ := complementaryDimension_section hG h.isLocallySmooth
    h.isIntCohomologySphere (h.isPrincipalIsotropy hu)
    (h.coveringDim_quotient_vectorStabilizer hu) (by omega) hx₀
    (by rwa [show m + d + 1 - d - 1 = m by omega])
  refine ⟨s, hs, fun q hq => ?_, fun q hq => ?_⟩
  · rw [← hs q, mk_mem_fixedOrbits_iff] at hq
    exact (Subgroup.eq_top_iff' _).2 fun g => hq g
  · rw [← hs q, mk_mem_fixedOrbits_iff] at hq
    have hq' : s q ∈ nonFixed G M := by rwa [← SetLike.mem_coe, coe_nonFixed]
    have h₁ := stabilizer_eq_of_mem_fixedSubMulAction hnf.isOrbitOfType
      (x := (⟨s q, hq'⟩ : nonFixed G M)) fun g hg => Subtype.ext (hsH q ⟨g, hg⟩)
    rwa [SubMulAction.stabilizer_of_subMul] at h₁

/-- The orbit space is an `(m + 1)`-manifold with boundary the image of the fixed points. -/
theorem isManifoldWithBoundaryOfDim_and_boundary
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hm : m ≠ 0) :
    IsManifoldWithBoundaryOfDim (orbitRel.Quotient G M) m ∧
      manifoldBoundary (orbitRel.Quotient G M) m = fixedOrbits G M := by
  have hu : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := by simp
  exact (h.nonfixedSphere hG hm hu).isManifoldWithBoundaryOfDim_and_boundary

/-- **Uniqueness in Theorem V.2.1** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.2.1, p. 230). Let the compact Lie group `G` act on `M` and `N` with the same orthogonal
action of `G` on `Sᵈ` and fixed point sets of complementary dimension `m ≥ 1`. Then every
homeomorphism `f : M/G ≃ₜ N/G` is covered by an equivariant homeomorphism `M ≃ₜ N`. -/
theorem exists_homeomorph (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hm : m ≠ 0)
    {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [MulAction G N] [ContinuousSMul G N] (h' : IsComplementaryAction ρ m N)
    (f : orbitRel.Quotient G M ≃ₜ orbitRel.Quotient G N) :
    ∃ F : M ≃ₜ N, (∀ (g : G) (x : M), F (g • x) = g • F x) ∧
      ∀ x, Quotient.mk (orbitRel G N) (F x) = f (Quotient.mk (orbitRel G M) x) := by
  have hu : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := by simp
  obtain ⟨s, hs, hs₁, hs₂⟩ := h.exists_section hG hm hu
  obtain ⟨t, ht, ht₁, ht₂⟩ := h'.exists_section hG hm hu
  have := hG.isTopologicalGroup
  have hf : ∀ q, f q ∈ fixedOrbits G N ↔ q ∈ fixedOrbits G M := fun q => by
    rw [← (h.isManifoldWithBoundaryOfDim_and_boundary hG hm).2,
      ← (h'.isManifoldWithBoundaryOfDim_and_boundary hG hm).2,
      ← preimage_manifoldBoundary_of_homeomorph f]
    rfl
  refine exists_homeomorph_of_sections f s hs t ht fun q => ?_
  by_cases hq : q ∈ fixedOrbits G M
  · rw [hs₁ q hq, ht₁ _ ((hf q).2 hq)]
  · rw [hs₂ q hq, ht₂ _ (mt (hf q).1 hq)]

end Section

end IsComplementaryAction

end TopComb
