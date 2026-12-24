module

public import TopComb.TransformationGroups.SmoothSpecial.SlicePieces

/-!
# Special pieces at boundary points

Let `φ : M → X` be the orbit map of a `G`-space over a smooth manifold `X` with boundary, let `x` be
a point over the boundary, and let a neighbourhood of the orbit of `x` be equivariantly homeomorphic
to a smooth special `G`-manifold. If the orbit type is constant over the interior of `X` and over
the components of the boundary, there is a special piece over a neighbourhood of `φ(x)`
(`TopComb.exists_specialPiece_boundary`): a slice of the smooth special `G`-manifold is changed by a
homeomorphism such that its coordinates in `X` are given by a smooth parametrization of `X`. This is
used for Theorem VI.6.3 of G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic
Press, 1972.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology Filter TauCeti TopologicalSpace

open scoped ContDiff Manifold

namespace TopComb

open Whitney

universe u v

/-- In a parametrization by `ℝ₊ × ℝᵐ`, the boundary points are the points of `0 × ℝᵐ`. -/
theorem SmoothParam.isBoundaryPoint_iff {X : Type*} [TopologicalSpace X] {m : ℕ}
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
    (χ : SmoothParam (𝓡∂ (m + 1)) X (halfSpace (EuclideanSpace ℝ (Fin m))))
    {p : ℝ × EuclideanSpace ℝ (Fin m)} (hp : 0 ≤ p.1) :
    (𝓡∂ (m + 1)).IsBoundaryPoint (χ.toFun p) ↔ p.1 = 0 := by
  have hz (w : EuclideanHalfSpace (m + 1)) :
      splitFirst m ((𝓡∂ (m + 1)) w) ∈ halfSpace (EuclideanSpace ℝ (Fin m)) := splitFirst_nonneg w
  have hinv : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞
      fun w ↦ χ.toFun (splitFirst m ((𝓡∂ (m + 1)) w)) :=
    χ.contMDiffOn_toFun.comp_contMDiff contMDiff_splitFirst hz
  have hsm : ContMDiffOn (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (fun x ↦ halfSpacePoint (χ.invFun x))
      (χ.toFun '' halfSpace _) := by
    refine ((𝓡∂ (m + 1)).contMDiffOn_symm.comp
      ((splitFirst m).symm.contDiff.contMDiff.comp_contMDiffOn χ.contMDiffOn_invFun)
      fun x hx ↦ ?_).congr fun x hx ↦ ?_
    · rw [mem_preimage, comp_apply, ← coe_halfSpacePoint (χ.invFun_mem hx)]
      exact mem_range_self _
    · rw [comp_apply, comp_apply, ← coe_halfSpacePoint (χ.invFun_mem hx)]
      exact ((𝓡∂ (m + 1)).left_inv _).symm
  let e : OpenPartialHomeomorph X (EuclideanHalfSpace (m + 1)) :=
    { toFun := fun x ↦ halfSpacePoint (χ.invFun x)
      invFun := fun w ↦ χ.toFun (splitFirst m ((𝓡∂ (m + 1)) w))
      source := χ.toFun '' halfSpace _
      target := univ
      map_source' := fun _ _ ↦ mem_univ _
      map_target' := fun w _ ↦ mem_image_of_mem _ (hz w)
      left_inv' := fun x hx ↦ by
        rw [splitFirst_halfSpacePoint (χ.invFun_mem hx), χ.right_inv hx]
      right_inv' := fun w _ ↦ by rw [χ.left_inv _ (hz w), halfSpacePoint_splitFirst]
      open_source := χ.isOpen_image
      open_target := isOpen_univ
      continuousOn_toFun := hsm.continuousOn
      continuousOn_invFun := hinv.continuous.continuousOn }
  have he : e ∈ IsManifold.maximalAtlas (𝓡∂ (m + 1)) ∞ X :=
    e.mem_maximalAtlas_of_contMDiffOn hsm hinv.contMDiffOn
  rw [ModelWithCorners.isBoundaryPoint_iff_mem_frontier_range (k := ∞) (by simp) he
    (mem_image_of_mem _ hp), frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0 = (𝓡∂ (m + 1)) (halfSpacePoint (χ.invFun (χ.toFun p))) 0 ↔ _
  rw [χ.left_inv p hp, coe_halfSpacePoint hp, splitFirst_symm_apply_zero, eq_comm]

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G]
  [CompactSpace G] [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [T2Space M] [MulAction G M] [ContinuousSMul G M]
  {X : Type*} [TopologicalSpace X] {φ : M → X} {m D : ℕ}
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
  {C : Type v} [TopologicalSpace C] [ChartedSpace (EuclideanSpace ℝ (Fin D)) C]
  [IsManifold (𝓡 D) ∞ C] [T2Space C] [MulAction G C] [ContMDiffSMul I (𝓡 D) ∞ G C]

omit [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless] [T2Space M] [ContinuousSMul G M]
  [IsManifold (𝓡 D) ∞ C] in
/-- **Smooth coordinates of `X` in a slice.** Let `κ : C → M` be an equivariant open embedding of a
smooth `G`-manifold and let `σ` be a slice of `C`, with a transitive representation on `ℝⁿ`, over a
neighbourhood of a boundary point. There are a smooth parametrization `χ` of an open subset of `X`
and points `s(t, y)` such that `σ(s(t, y))` lies over `χ(t, y)`, the coordinates `(‖v‖, y')` of
`s(t, y) = (v, y')` are continuous, and `v = 0` if and only if `t = 0`. -/
theorem exists_boundaryCoordinates (hφ : IsOrbitMap G φ) {κ : C → M} (hκ : IsOpenEmbedding κ)
    (hκG : ∀ (g : G) c, κ (g • c) = g • κ c) {c : C} {n : ℕ}
    {ρ : stabilizer G c →* Matrix.orthogonalGroup (Fin n) ℝ} (hn : 0 < n)
    (ht : IsSphereTransitive ρ)
    {σ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → C}
    (hσ : letI := orthogonalDistribMulAction ρ; IsProductSlice I (𝓡 D) (stabilizer G c) σ)
    (hσc : σ (0, 0) = c) (hb : (𝓡∂ (m + 1)).IsBoundaryPoint (φ (κ c)))
    (hint : ∀ p p', (𝓡∂ (m + 1)).IsInteriorPoint (φ p) → (𝓡∂ (m + 1)).IsInteriorPoint (φ p') →
      orbitTypeOf G p = orbitTypeOf G p')
    (hbd : ∀ p, φ p ∈ connectedComponentIn ((𝓡∂ (m + 1)).boundary X) (φ (κ c)) →
      orbitTypeOf G p = orbitTypeOf G (κ c)) :
    ∃ (χ : SmoothParam (𝓡∂ (m + 1)) X (halfSpace (EuclideanSpace ℝ (Fin m))))
      (s : ℝ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
      χ.toFun (0, 0) = φ (κ c) ∧ (∀ t, 0 ≤ t.1 → φ (κ (σ (s t))) = χ.toFun t) ∧
        ContinuousOn (fun t ↦ (‖(s t).1‖, (s t).2)) (halfSpace _) ∧
          (∀ y, (s (0, y)).1 = 0) ∧ ∀ t, 0 < t.1 → (s t).1 ≠ 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ := orthogonalDistribMulAction ρ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hnorm : ∀ (k : stabilizer G c) (v : EuclideanSpace ℝ (Fin n)), ‖k • v‖ = ‖v‖ :=
    fun k v ↦ norm_orthogonalOp_apply ρ k v
  have hsmul : ∀ (k : stabilizer G c) (r : ℝ) (v : EuclideanSpace ℝ (Fin n)),
      k • r • v = r • k • v := fun k r v ↦ map_smul (orthogonalOp ρ k) r v
  -- the points of `X` given by the slice
  let p₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → X := fun q ↦ φ (κ (σ q))
  have hp₀ : ∀ q q', p₀ q = p₀ q' ↔ ‖q.1‖ = ‖q'.1‖ ∧ q.2 = q'.2 := fun q q' ↦ by
    constructor
    · intro h
      obtain ⟨g, hg⟩ := hφ.exists_smul_eq h
      obtain ⟨k, -, hk⟩ := hσ.inj g q' q (hκ.injective (by rw [hκG]; exact hg))
      rw [← hk]
      exact ⟨hnorm k _, rfl⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨k, hk⟩ := ht.exists_eq h1.symm
      have hk' : (k • q'.1, q'.2) = q := Prod.ext hk h2.symm
      change φ (κ (σ q)) = φ (κ (σ q'))
      rw [← hk', hσ.smul, hκG, hφ.map_smul]
  have hp₀o : ∀ A, IsOpen A → IsOpen (p₀ '' A) := fun A hA ↦ by
    convert hφ.isOpenQuotientMap.isOpenMap _ (hκ.isOpenMap _ (hσ.isOpen_saturation hA)) using 1
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, ⟨_, ⟨1, q, hq, one_smul G _⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨g, q, hq, rfl⟩, rfl⟩, rfl⟩
      exact ⟨q, hq, by rw [hκG, hφ.map_smul]⟩
  have hp₀c : p₀ (0, 0) = φ (κ c) := congrArg (fun z ↦ φ (κ z)) hσc
  have hp₀r : range p₀ ∈ 𝓝 (φ (κ c)) := by
    rw [← image_univ]
    exact (hp₀o _ isOpen_univ).mem_nhds ⟨_, mem_univ _, hp₀c⟩
  obtain ⟨χ, hχ, hχ0⟩ := exists_smoothParam_boundary hb hp₀r
  -- the coordinates of the slice as functions of the coordinates of `χ`
  have hex : ∀ t : ℝ × EuclideanSpace ℝ (Fin m), ∃ q, 0 ≤ t.1 → p₀ q = χ.toFun t := fun t ↦ by
    by_cases h : 0 ≤ t.1
    · obtain ⟨q, hq⟩ := hχ (mem_image_of_mem _ h)
      exact ⟨q, fun _ ↦ hq⟩
    · exact ⟨(0, 0), fun h' ↦ (h h').elim⟩
  choose s hs using hex
  have hscont : ContinuousOn (fun t ↦ (‖(s t).1‖, (s t).2)) (halfSpace _) := fun t ht ↦ by
    refine fun B hB ↦ mem_map.2 ?_
    have hA : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ (‖q.1‖, q.2)) ⁻¹'
        interior B ∈ 𝓝 (s t) :=
      (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        (‖q.1‖, q.2)).continuousAt.preimage_mem_nhds (interior_mem_nhds.2 hB)
    have h1 : p₀ '' interior _ ∈ 𝓝 (χ.toFun t) :=
      (hp₀o _ isOpen_interior).mem_nhds ⟨s t, mem_interior_iff_mem_nhds.2 hA, hs t ht⟩
    filter_upwards [(χ.contMDiffOn_toFun.continuousOn t ht) h1, self_mem_nhdsWithin] with t' h2 ht'
    obtain ⟨a, ha, hat⟩ := h2
    obtain ⟨h3, h4⟩ := (hp₀ a (s t')).1 (hat.trans (hs t' ht').symm)
    have h5 : (‖a.1‖, a.2) ∈ interior B := (interior_subset ha :)
    rw [h3, h4] at h5
    exact (interior_subset h5 :)
  -- orbits of the type of the orbit of `c`
  have hκs : ∀ z, stabilizer G (κ z) = stabilizer G z := fun z ↦ by
    ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hκG, hκ.injective.eq_iff]
  have hstab : ∀ q, orbitTypeOf G (κ (σ q)) = orbitTypeOf G (κ c) → q.1 = 0 := fun q hq ↦ by
    have h1 : OrbitType.mk (stabilizer G (κ (σ q))) = OrbitType.mk (stabilizer G (κ c)) := hq
    rw [hκs, hκs] at h1
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 h1.symm
    have hle : stabilizer G (σ q) ≤ stabilizer G c := fun g hg ↦ by
      obtain ⟨k, rfl, -⟩ := (hσ.mem_stabilizer_iff g q.1 q.2).1 hg
      exact k.2
    have heq : stabilizer G c = stabilizer G (σ q) :=
      eq_of_le_of_map_conj_eq (isClosed_stabilizer_of_contMDiffSMul I (𝓡 D) _) hle ha
    obtain ⟨k, hk⟩ := ht.exists_eq (norm_neg q.1).symm
    have h2 : k • q.1 = q.1 := (hσ.coe_mem_stabilizer_iff k q.1 q.2).1 (heq ▸ k.2)
    have h3 : (2 : ℝ) • q.1 = 0 := by
      rw [two_smul]
      exact (congrArg (q.1 + ·) (h2.symm.trans hk)).trans (add_neg_cancel _)
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  have hs0 : ∀ y, (s (0, y)).1 = 0 := fun y ↦ by
    refine hstab _ (hbd _ ?_)
    change p₀ (s (0, y)) ∈ _
    rw [hs (0, y) le_rfl, ← hχ0]
    have hcont : Continuous fun y ↦ χ.toFun (0, y) :=
      χ.contMDiffOn_toFun.continuousOn.comp_continuous (by fun_prop) fun y ↦ le_refl (0 : ℝ)
    refine (isPreconnected_range hcont).subset_connectedComponentIn (mem_range_self 0) ?_
      (mem_range_self y)
    rintro _ ⟨y', rfl⟩
    exact (χ.isBoundaryPoint_iff le_rfl).2 rfl
  have hspos : ∀ t, 0 < t.1 → (s t).1 ≠ 0 := fun t ht0 h0 ↦ by
    have hinter : ∀ t', 0 < t'.1 → (𝓡∂ (m + 1)).IsInteriorPoint (φ (κ (σ (s t')))) := fun t' h ↦ by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, show φ (κ (σ (s t'))) = _ from
        hs t' h.le, χ.isBoundaryPoint_iff h.le]
      exact h.ne'
    have h1 : orbitTypeOf G (κ (σ (s t))) = orbitTypeOf G (κ c) := by
      have h2 : stabilizer G (σ (s t)) = stabilizer G c := by
        ext g
        rw [show s t = (0, (s t).2) from Prod.ext h0 rfl, hσ.mem_stabilizer_iff]
        exact ⟨fun ⟨k, hk, _⟩ ↦ hk ▸ k.2, fun hg ↦ ⟨⟨g, hg⟩, rfl, smul_zero _⟩⟩
      change OrbitType.mk _ = OrbitType.mk _
      rw [hκs, hκs, h2]
    have h2 : ∀ t', 0 ≤ t'.1 → (s t').1 = 0 := fun t' ht' ↦ by
      rcases ht'.eq_or_lt with h | h
      · rw [show t' = (0, t'.2) from Prod.ext h.symm rfl]
        exact hs0 _
      · exact hstab _ ((hint _ _ (hinter t' h) (hinter t ht0)).trans h1)
    obtain ⟨e, he⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) zero_le_one
    have h3 : Tendsto (fun r : ℝ ↦ p₀ (r • e, 0)) (𝓝 0) (𝓝 (φ (κ c))) := by
      have h4 : Continuous fun r : ℝ ↦ p₀ (r • e, 0) :=
        hφ.continuous.comp (hκ.continuous.comp (hσ.contMDiff.continuous.comp (by fun_prop)))
      have h5 := h4.tendsto 0
      rwa [zero_smul, hp₀c] at h5
    have h4 := h3.eventually (χ.isOpen_image.mem_nhds ⟨(0, 0), le_refl (0 : ℝ), hχ0⟩)
    obtain ⟨r, ⟨t', ht', htr⟩, hr⟩ := ((h4.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioi 0)).exists
    have h5 := ((hp₀ _ _).1 ((hs t' ht').trans htr)).1
    rw [h2 t' ht', norm_zero, norm_smul, he, mul_one, Real.norm_of_nonneg (le_of_lt hr)] at h5
    exact (ne_of_gt hr) h5.symm
  exact ⟨χ, s, hχ0, hs, hscont, hs0, hspos⟩

omit [LieGroup I ∞ G] [CompactSpace G] [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless]
  [T2Space M] [ContinuousSMul G M] [IsManifold (𝓡∂ (m + 1)) ∞ X] [IsManifold (𝓡 D) ∞ C] [T2Space C]
  [ContMDiffSMul I (𝓡 D) ∞ G C] in
/-- **The slice with smooth coordinates in `X`.** -/
theorem exists_isTopologicalSlice (hφ : IsOrbitMap G φ) {κ : C → M} (hκ : IsOpenEmbedding κ)
    (hκG : ∀ (g : G) c, κ (g • c) = g • κ c) {c : C} {n : ℕ}
    {ρ : stabilizer G c →* Matrix.orthogonalGroup (Fin n) ℝ} (hn : 0 < n)
    (ht : IsSphereTransitive ρ)
    {σ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → C}
    (hσ : letI := orthogonalDistribMulAction ρ; IsProductSlice I (𝓡 D) (stabilizer G c) σ)
    {χ : SmoothParam (𝓡∂ (m + 1)) X (halfSpace (EuclideanSpace ℝ (Fin m)))}
    {s : ℝ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    (hs : ∀ t, 0 ≤ t.1 → φ (κ (σ (s t))) = χ.toFun t)
    (hscont : ContinuousOn (fun t ↦ (‖(s t).1‖, (s t).2)) (halfSpace _))
    (hs0 : ∀ y, (s (0, y)).1 = 0) (hspos : ∀ t, 0 < t.1 → (s t).1 ≠ 0) :
    letI := orthogonalDistribMulAction ρ
    ∃ σ₁ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → M,
      IsTopologicalSlice φ (stabilizer G c) σ₁ ∧ ∀ q, φ (σ₁ q) = χ.toFun (normSqMap q) := by
  let _ := orthogonalDistribMulAction ρ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hnorm : ∀ (k : stabilizer G c) (v : EuclideanSpace ℝ (Fin n)), ‖k • v‖ = ‖v‖ :=
    fun k v ↦ norm_orthogonalOp_apply ρ k v
  have hsmul : ∀ (k : stabilizer G c) (r : ℝ) (v : EuclideanSpace ℝ (Fin n)),
      k • r • v = r • k • v := fun k r v ↦ map_smul (orthogonalOp ρ k) r v
  let N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ := fun q ↦ ‖(s (normSqMap q)).1‖
  have hNY : Continuous fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      (N q, (s (normSqMap q)).2) :=
    hscont.comp_continuous contDiff_normSqMap.continuous normSqMap_nonneg
  have hN0 : ∀ q, N q = 0 ↔ q.1 = 0 := fun q ↦ by
    refine norm_eq_zero.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · by_contra hq
      exact hspos _ (pow_pos (norm_pos_iff.2 hq) 2) h
    · rw [show normSqMap q = (0, q.2) from Prod.ext (by simp [normSqMap, h]) rfl]
      exact hs0 _
  let w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) :=
    fun q ↦ (N q * ‖q.1‖⁻¹) • q.1
  have hwn : ∀ q, ‖w q‖ = N q := fun q ↦ by
    by_cases hq : q.1 = 0
    · rw [(hN0 q).2 hq]
      simp [w, hq]
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hq), mul_one]
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun q ↦ by
    have hNc : Continuous N := hNY.fst
    by_cases hq : q.1 = 0
    · have h1 : w q = 0 := by rw [← norm_eq_zero, hwn, hN0, hq]
      rw [ContinuousAt, h1, tendsto_zero_iff_norm_tendsto_zero]
      simp only [hwn]
      rw [← (hN0 q).2 hq]
      exact hNc.continuousAt
    · exact (hNc.continuousAt.mul (continuousAt_fst.norm.inv₀ (norm_ne_zero_iff.2 hq))).smul
        continuousAt_fst
  let σ₁ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → M :=
    fun q ↦ κ (σ (w q, (s (normSqMap q)).2))
  have hφσ₁ : ∀ q, φ (σ₁ q) = χ.toFun (normSqMap q) := fun q ↦
by
    obtain ⟨k, hk⟩ := ht.exists_eq (hwn q).symm
    rw [← hs _ (normSqMap_nonneg q), ← hφ.map_smul (k : G) (κ (σ (s (normSqMap q)))), ← hκG]
    refine congrArg (fun z ↦ φ (κ z)) ((congrArg (fun v ↦ σ (v, _)) hk.symm).trans ?_)
    exact hσ.smul k _ _
  have hσ₁c : Continuous σ₁ :=
    hκ.continuous.comp (hσ.contMDiff.continuous.comp (hwc.prodMk hNY.snd))
  refine ⟨σ₁, ⟨hσ₁c, fun k v y ↦ ?_, fun g q q' h ↦ ?_, IsOpenMap.of_nhds_le fun q A hA ↦ ?_⟩,
    hφσ₁⟩
  · have h1 : normSqMap (k • v, y) = normSqMap (v, y) := by simp only [normSqMap, hnorm]
    have h2 : w (k • v, y) = k • w (v, y) := by
      simp only [w, N, h1, hnorm, hsmul]
    change κ (σ (w (k • v, y), (s (normSqMap (k • v, y))).2)) = _
    rw [h1, h2, hσ.smul, hκG]
  · have h1 : normSqMap q = normSqMap q' :=
      χ.injOn (normSqMap_nonneg q) (normSqMap_nonneg q') (by
        rw [← hφσ₁, ← hφσ₁, ← h, hφ.map_smul])
    have h2 : ‖q.1‖ = ‖q'.1‖ :=
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (congrArg Prod.fst h1)
    have h3 : N q = N q' := congrArg (fun t ↦ ‖(s t).1‖) h1
    obtain ⟨k, hk, hkq⟩ := hσ.inj g _ _ (hκ.injective (by rw [hκG]; exact h))
    refine ⟨k, hk, Prod.ext ?_ (Prod.ext_iff.1 h1).2⟩
    have h4 : k • w q = w q' := congrArg Prod.fst hkq
    by_cases hq : q.1 = 0
    · have hq' : q'.1 = 0 := by rw [← norm_eq_zero, ← h2, hq, norm_zero]
      change k • q.1 = q'.1
      rw [hq, hq', smul_zero]
    · have h5 : (N q * ‖q.1‖⁻¹) • k • q.1 = (N q * ‖q.1‖⁻¹) • q'.1 := by
        rw [← hsmul]
        refine h4.trans ?_
        change (N q' * ‖q'.1‖⁻¹) • q'.1 = _
        rw [h3, h2]
      exact smul_right_injective _ (mul_ne_zero (mt (hN0 q).1 hq)
        (inv_ne_zero (norm_ne_zero_iff.2 hq))) h5
  · obtain ⟨e, he, heq⟩ : ∃ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 ∧ ‖q.1‖ • e = q.1 := by
      by_cases hq : q.1 = 0
      · obtain ⟨e, he⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) zero_le_one
        exact ⟨e, he, by simp [hq]⟩
      · exact ⟨‖q.1‖⁻¹ • q.1, norm_smul_inv_norm hq,
          smul_inv_smul₀ (norm_ne_zero_iff.2 hq) _⟩
    have hq0 : (φ ∘ σ₁) q ∈ χ.toFun '' halfSpace _ :=
      ⟨_, normSqMap_nonneg q, (hφσ₁ q).symm⟩
    have h1 : ContinuousAt (fun b ↦ (√(χ.invFun b).1 • e, (χ.invFun b).2)) ((φ ∘ σ₁) q) := by
      have h2 := χ.contMDiffOn_invFun.continuousOn.continuousAt (χ.isOpen_image.mem_nhds hq0)
      exact (h2.fst.sqrt.smul continuousAt_const).prodMk h2.snd
    have h2 : (√(χ.invFun ((φ ∘ σ₁) q)).1 • e, (χ.invFun ((φ ∘ σ₁) q)).2) = q := by
      rw [comp_apply, hφσ₁, χ.left_inv _ (normSqMap_nonneg q)]
      exact Prod.ext (by simp only [normSqMap, Real.sqrt_sq (norm_nonneg _), heq]) rfl
    rw [ContinuousAt, h2] at h1
    filter_upwards [h1 hA, χ.isOpen_image.mem_nhds hq0] with b hb hb'
    have h3 : (φ ∘ σ₁) (√(χ.invFun b).1 • e, (χ.invFun b).2) = b := by
      rw [comp_apply, hφσ₁, normSqMap, norm_smul, he, mul_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (χ.invFun_mem hb')]
      exact χ.right_inv hb'
    rw [← h3]
    exact hb

/-- **Special pieces at boundary points.** -/
theorem exists_specialPiece_boundary (hφ : IsOrbitMap G φ) {κ : C → M} (hκ : IsOpenEmbedding κ)
    (hκG : ∀ (g : G) c, κ (g • c) = g • κ c) (hC : IsRigidSpecialManifold I G (𝓡 D) C m) {c : C}
    (hc : IsRigidSpecialOrbitPoint I G (𝓡 D) m c) (hb : (𝓡∂ (m + 1)).IsBoundaryPoint (φ (κ c)))
    (hint : ∀ p p', (𝓡∂ (m + 1)).IsInteriorPoint (φ p) → (𝓡∂ (m + 1)).IsInteriorPoint (φ p') →
      orbitTypeOf G p = orbitTypeOf G p')
    (hbd : ∀ p, φ p ∈ connectedComponentIn ((𝓡∂ (m + 1)).boundary X) (φ (κ c)) →
      orbitTypeOf G p = orbitTypeOf G (κ c)) :
    ∃ U, IsOpen U ∧ φ (κ c) ∈ U ∧ Nonempty (SpecialPiece.{u, v} I G m φ D U) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨n, ρ, hρ, hn, ht, -, σ, hσ, hσc⟩ := hc.exists_isProductSlice rfl
  obtain ⟨χ, s, hχ0, hs, hscont, hs0, hspos⟩ :=
    exists_boundaryCoordinates hφ hκ hκG hn ht hσ hσc hb hint hbd
  obtain ⟨σ₁, hσ₁, hφσ₁⟩ := exists_isTopologicalSlice hφ hκ hκG hn ht hσ hs hscont hs0 hspos
  let _ := orthogonalDistribMulAction ρ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hφσ₁' : φ ∘ σ₁ = χ.toFun ∘ normSqMap := funext hφσ₁
  refine ⟨range (φ ∘ σ₁), hσ₁.isOpenMap.isOpen_range, ⟨(0, 0), ?_⟩,
    hσ.nonempty_specialPiece hC hσ₁ hφ fun O hO hOo f ↦ ?_⟩
  · rw [comp_apply, hφσ₁, ← hχ0]
    simp [normSqMap]
  · obtain ⟨O', hO', hOO'⟩ := continuousOn_iff'.1 χ.contMDiffOn_toFun.continuousOn O hOo
    have h1 : (φ ∘ σ₁) ⁻¹' O = normSqMap ⁻¹' O' := by
      rw [hφσ₁', preimage_comp]
      ext q
      have h2 := Set.ext_iff.1 hOO' (normSqMap q)
      simpa [mem_halfSpace, normSqMap_nonneg q] using h2
    rw [h1, hφσ₁', ← comp_assoc, ← smoothOnHalf_iff_contDiffOn_comp hO']
    have hOim : O ⊆ χ.toFun '' halfSpace _ := hO.trans (by
      rw [hφσ₁']
      rintro _ ⟨q, rfl⟩
      exact ⟨_, normSqMap_nonneg q, rfl⟩)
    constructor
    · intro h
      rw [smoothOnHalf_iff_contDiffOn_comp (V := EuclideanSpace ℝ (Fin n)) hO', ← h1,
        ← contMDiffOn_iff_contDiffOn, comp_assoc]
      refine h.comp (χ.contMDiffOn_toFun.comp contDiff_normSqMap.contMDiff.contMDiffOn
        fun q _ ↦ normSqMap_nonneg q) fun q hq ↦ ?_
      rw [← hφσ₁']
      exact hq
    · intro h
      refine ((h.contDiffOn hO').contMDiffOn.comp (χ.contMDiffOn_invFun.mono hOim)
        fun x hx ↦ ?_).congr fun x hx ↦ congrArg f (χ.right_inv (hOim hx)).symm
      refine (hOO'.subset ⟨?_, χ.invFun_mem (hOim hx)⟩ :)
      rw [mem_preimage, χ.right_inv (hOim hx)]
      exact hx

end TopComb
