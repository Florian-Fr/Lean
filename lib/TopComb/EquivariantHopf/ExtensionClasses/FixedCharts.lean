module

public import TopComb.EquivariantHopf.ExtensionClasses.ComponentOrbits
public import TopComb.AdditiveInvariant.GComplex.OrbitEuler
public import TopComb.EquivariantRetracts.Basic
public import TopComb.GCW.HopfTheorem.WeylPair
public import TopComb.TransformationGroups.ClosedSubgroupInduction
public import TopComb.TransformationGroups.StrataDimension

/-!
# The components of the principal part of a fixed point set

Let a compact Lie group `G` act locally smoothly on `X`, and let `H` be a closed subgroup with
finite Weyl group `W(H) = N(H)/H`. We study the action of `W(H)` on the path components of
`X^H ∖ X^{>H}`, where `X^{>H}` is the set of the points of `X^H` with isotropy group different from
`H`.

* `TopComb.finite_fixedPoints_quotient_of_finite`: the sets `(G/K)^H` are finite.
* `TopComb.IsLocallySmooth.exists_fixedChart`: charts of `X^H` at a point `z` which are given by a
  linear slice; the points with isotropy group `G_z` form a linear subspace.
* `TopComb.IsLocallySmooth.isENR_fixedAbove`: if `X^H` is a Euclidean neighbourhood retract, so is
  `X^{>H}`.
* `TopComb.IsLocallySmooth.exists_joinedIn_fixedAbove`: suppose that `N(H) ∩ G_z ≠ H` for the points
  `z ∈ X^{>H}` at which `X^{G_z}` has codimension one in `X^H`. Then points of `X^H ∖ X^{>H}` in the
  same path component of `X^H` can be joined in `X^H ∖ X^{>H}` after a translation by an element of
  `W(H)`.

This is the first step of the proof of Remark 5.6 in A. Kushkuley and Z. Balanov, *Geometric Methods
in Degree Theory for Equivariant Maps*, Lecture Notes in Math. 1632, Springer, 1996, p. 107.
-/

@[expose] public section

open Set Filter Topology Module MulAction

namespace TopComb

section Reflection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A linear isometry which fixes a hyperplane `F` pointwise and is not the identity is the
reflection in `F`: a linear form with kernel `F` changes its sign. -/
theorem exists_linearForm_neg {F : Submodule ℝ V} (hF : finrank ℝ F + 1 = finrank ℝ V)
    (L : V →ₗᵢ[ℝ] V) (hL : ∀ a ∈ F, L a = a) (hne : ∃ v, L v ≠ v) :
    ∃ φ : V →L[ℝ] ℝ, φ ≠ 0 ∧ LinearMap.ker φ.toLinearMap = F ∧ ∀ v, φ (L v) = -φ v := by
  have h1 : finrank ℝ Fᗮ = 1 := by
    have := F.finrank_add_finrank_orthogonal
    omega
  obtain ⟨⟨n, hn⟩, hn0, hspan⟩ := finrank_eq_one_iff'.1 h1
  have hn0' : n ≠ 0 := fun h ↦ hn0 (Subtype.ext h)
  have hker (v : V) : inner ℝ n v = 0 ↔ v ∈ F := by
    constructor
    · intro h
      rw [← F.orthogonal_orthogonal]
      refine (Submodule.mem_orthogonal _ _).2 fun u hu ↦ ?_
      obtain ⟨c, hc⟩ := hspan ⟨u, hu⟩
      have hc' : c • n = u := congrArg Subtype.val hc
      rw [← hc', inner_smul_left, h, mul_zero]
    · intro h
      rw [real_inner_comm]
      exact hn v h
  have hLn : L n ∈ Fᗮ := fun f hf ↦ by
    rw [← hL f hf, L.inner_map_map]
    exact hn f hf
  obtain ⟨c, hc⟩ := hspan ⟨L n, hLn⟩
  have hc : c • n = L n := congrArg Subtype.val hc
  have hdec (v : V) : ∃ f ∈ F, ∃ r : ℝ, v = f + r • n := by
    obtain ⟨f, hf, g, hg, rfl⟩ := F.exists_add_mem_mem_orthogonal v
    obtain ⟨r, hr⟩ := hspan ⟨g, hg⟩
    exact ⟨f, hf, r, by rw [show g = r • n from (congrArg Subtype.val hr).symm]⟩
  have habs : |c| = 1 := by
    have h := L.norm_map n
    rw [← hc, norm_smul, Real.norm_eq_abs] at h
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 hn0') (h.trans (one_mul _).symm)
  have hc1 : c = -1 := by
    rcases (abs_eq zero_le_one).1 habs with h | h
    · obtain ⟨v, hv⟩ := hne
      obtain ⟨f, hf, r, rfl⟩ := hdec v
      refine absurd ?_ hv
      rw [map_add, map_smul, hL f hf, ← hc, h, one_smul]
    · exact h
  refine ⟨innerSL ℝ n, fun h ↦ ?_, ?_, fun v ↦ ?_⟩
  · exact hn0' (inner_self_eq_zero.1 (congrArg (fun φ : V →L[ℝ] ℝ ↦ φ n) h))
  · ext v
    exact hker v
  · obtain ⟨f, hf, r, rfl⟩ := hdec v
    change inner ℝ n (L (f + r • n)) = -inner ℝ n (f + r • n)
    rw [map_add, map_smul, hL f hf, ← hc, hc1, inner_add_right, inner_add_right,
      (hker f).2 hf, inner_smul_right, inner_smul_right, inner_smul_right]
    ring

end Reflection

section FixedSet

variable {G : Type} [Group G] [TopologicalSpace G]

/-- For a closed subgroup `H` with finite `N(H)/H` the sets `(G/K)^H` are finite. -/
theorem finite_fixedPoints_quotient_of_finite [FiniteFixedOrbits G] {H K : Subgroup G}
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) [Finite (NormalizerQuotient H)] :
    Finite (fixedPoints H (G ⧸ K)) := by
  have := FiniteFixedOrbits.finite H K hH hK
  let f : orbitRel.Quotient (Subgroup.normalizer (H : Set G)) (fixedPointsNormalizer H K) ×
      NormalizerQuotient H → fixedPoints H (G ⧸ K) :=
    fun p ↦ p.2 • ⟨(Quotient.out p.1 : fixedPointsNormalizer H K).1,
      fun h ↦ (Quotient.out p.1).2 h h.2⟩
  refine Finite.of_surjective f fun q ↦ ?_
  let q' : fixedPointsNormalizer H K := ⟨q.1, fun h hh ↦ q.2 ⟨h, hh⟩⟩
  obtain ⟨n, hn⟩ := (orbitRel (Subgroup.normalizer (H : Set G)) (fixedPointsNormalizer H K)).symm
    (Quotient.mk_out q')
  have hn : n • (Quotient.out (Quotient.mk (orbitRel (Subgroup.normalizer (H : Set G))
    (fixedPointsNormalizer H K)) q') : fixedPointsNormalizer H K) = q' := hn
  have h1 := congrArg Subtype.val hn
  exact ⟨(Quotient.mk _ q', (n : NormalizerQuotient H)), Subtype.ext h1⟩

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [FiniteFixedOrbits G] {X : Type}
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]

omit [CompactSpace G] [T2Space G] in
/-- **Charts of a fixed point set.** Let `G` act locally smoothly on `X`, let `H` be a closed
subgroup with finite `W(H)`, and let `z ∈ X^H`. A linear slice at `z` gives a chart `e : V → X^H`
with `e(0) = z`, for a finite-dimensional real vector space `V`. The isotropy groups of the points
of the chart are contained in `G_z` and constant along the lines through `0`, except for the point
`0`; the points with isotropy group `G_z` form a linear subspace `F`. The elements of
`N(H) ∩ G_z` act on the chart by linear isometries. -/
theorem IsLocallySmooth.exists_fixedChart (hX : IsLocallySmooth G X) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) [Finite (NormalizerQuotient H)] (z : fixedPoints H X) :
    ∃ (m : ℕ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin m))) (F : Submodule ℝ V)
      (e : V → fixedPoints H X), IsOpenEmbedding e ∧ e 0 = z ∧
      (∀ p, stabilizer G (e p : X) ≤ stabilizer G (z : X)) ∧
      (∀ p, p ∈ F ↔ stabilizer G (e p : X) = stabilizer G (z : X)) ∧
      (∀ t : ℝ, t ≠ 0 → ∀ p, stabilizer G (e (t • p) : X) = stabilizer G (e p : X)) ∧
      ∀ n : Subgroup.normalizer (H : Set G), (n : G) ∈ stabilizer G (z : X) →
        ∃ L : V →ₗᵢ[ℝ] V, ∀ p, e (L p) = (n : NormalizerQuotient H) • e p := by
  obtain ⟨S, hSl⟩ := hX z
  have hS := hSl.1
  obtain ⟨m, ρ, ψ, -, hψ, hψ0⟩ := hSl.exists_zero
  have hle : H ≤ stabilizer G (z : X) := fun h hh ↦ z.2 ⟨h, hh⟩
  let V := orthogonalFixed (ρ.comp (Subgroup.inclusion hle))
  have hV {v : EuclideanSpace ℝ (Fin m)} : v ∈ V ↔ ∀ h : H,
      orthogonalOp ρ (Subgroup.inclusion hle h) v = v := mem_orthogonalFixed
  let e (p : V) : fixedPoints H X := ⟨ψ.symm p, fun h ↦ by
    have h1 := hψ (Subgroup.inclusion hle h) p
    rw [hV.1 p.2 h] at h1
    exact h1.symm⟩
  have hst (p : V) (g : stabilizer G (z : X)) :
      (g : G) ∈ stabilizer G (e p : X) ↔ orthogonalOp ρ g p = p := by
    have h1 := orthogonalOp_apply_eq_iff hψ g (ψ.symm p)
    rw [ψ.apply_symm_apply] at h1
    exact h1.symm
  have hstle (p : V) : stabilizer G (e p : X) ≤ stabilizer G (z : X) := fun g hg ↦
    hS.mem_stabilizer (ψ.symm p).2 (by
      rw [show g • ((ψ.symm p : S) : X) = (ψ.symm p : S) from hg]
      exact (ψ.symm p).2)
  have hemb : IsEmbedding e := by
    have h : IsEmbedding fun p : V ↦ ((ψ.symm p : S) : X) :=
      IsEmbedding.subtypeVal.comp (ψ.symm.isEmbedding.comp IsEmbedding.subtypeVal)
    exact .of_comp (by fun_prop) continuous_subtype_val h
  -- the tube around the orbit of `z`
  obtain ⟨f, hfG, hfz, hfS⟩ := hS.exists_retraction
  let O : Set (fixedPoints H X) := Subtype.val ⁻¹' saturation G S
  have hO : IsOpen O := (isOpen_univ_smul_of_isSlice hS).preimage continuous_subtype_val
  let f' : O → orbit G (z : X) := fun y ↦ f ⟨y.1.1, y.2⟩
  have hf' : Continuous f' := by fun_prop
  have hfin : (range f').Finite := by
    have hK : IsClosed (stabilizer G (z : X) : Set G) :=
      isClosed_stabilizer_of_continuousSMul (z : X)
    have := finite_fixedPoints_quotient_of_finite hH hK
    let q : fixedPoints H (G ⧸ stabilizer G (z : X)) → orbit G (z : X) :=
      fun a ↦ ⟨ofQuotientStabilizer G (z : X) a.1, ofQuotientStabilizer_mem_orbit G (z : X) a.1⟩
    refine (finite_range q).subset ?_
    rintro _ ⟨y, rfl⟩
    obtain ⟨g, hg⟩ := (f' y).2
    refine ⟨⟨g, fun h ↦ injective_ofQuotientStabilizer G (z : X) ?_⟩, Subtype.ext hg⟩
    change ofQuotientStabilizer G (z : X) ((h : G) • (g : G ⧸ _)) = g • (z : X)
    rw [ofQuotientStabilizer_smul]
    change (h : G) • g • (z : X) = g • (z : X)
    have h1 := congrArg Subtype.val (hfG h ⟨y.1.1, y.2⟩)
    have h2 : (h : G) • (⟨y.1.1, y.2⟩ : saturation G S) = ⟨y.1.1, y.2⟩ := Subtype.ext (y.1.2 h)
    rw [h2] at h1
    have hg' : g • (z : X) = (f ⟨y.1.1, y.2⟩ : X) := hg
    rw [hg']
    exact h1.symm
  have hrange : range e = Subtype.val '' {y : O | f' y = ⟨z, mem_orbit_self _⟩} := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨⟨e p, subset_saturation S (ψ.symm p).2⟩, (hfS _).2 (ψ.symm p).2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have hyS : (y.1 : X) ∈ S := (hfS ⟨y.1.1, y.2⟩).1 hy
      have hyV : ψ ⟨y.1.1, hyS⟩ ∈ V := hV.2 fun h ↦
        (orthogonalOp_apply_eq_iff hψ _ ⟨y.1.1, hyS⟩).2 (y.1.2 h)
      refine ⟨⟨_, hyV⟩, Subtype.ext ?_⟩
      change ((ψ.symm (ψ ⟨y.1.1, hyS⟩) : S) : X) = _
      rw [ψ.symm_apply_apply]
  have hopen : IsOpen (range e) := by
    rw [hrange]
    refine hO.isOpenMap_subtype_val _ ?_
    have h1 : {y : O | f' y = ⟨z, mem_orbit_self _⟩} =
        (f' ⁻¹' (range f' \ {⟨z, mem_orbit_self _⟩}))ᶜ := by
      ext y
      simp
    rw [h1]
    exact ((hfin.subset sdiff_subset).isClosed.preimage hf').isOpen_compl
  refine ⟨m, V, (orthogonalFixed ρ).comap V.subtype, e, ⟨hemb, hopen⟩, ?_, hstle, fun p ↦ ?_,
    fun t ht p ↦ ?_, fun n hn ↦ ?_⟩
  · refine Subtype.ext ?_
    change ((ψ.symm 0 : S) : X) = z
    rw [← hψ0, ψ.symm_apply_apply]
  · change (p : EuclideanSpace ℝ (Fin m)) ∈ orthogonalFixed ρ ↔ _
    rw [mem_orthogonalFixed]
    exact ⟨fun h ↦ le_antisymm (hstle p) fun g hg ↦ (hst p ⟨g, hg⟩).2 (h ⟨g, hg⟩),
      fun h g ↦ (hst p g).1 (h.ge g.2)⟩
  · ext g
    have key (p : V) : g ∈ stabilizer G (e p : X) ↔
        ∃ hg : g ∈ stabilizer G (z : X), orthogonalOp ρ ⟨g, hg⟩ p = p :=
      ⟨fun h ↦ ⟨hstle p h, (hst p ⟨g, hstle p h⟩).1 h⟩, fun ⟨hg, h⟩ ↦ (hst p ⟨g, hg⟩).2 h⟩
    rw [key, key]
    refine exists_congr fun hg ↦ ?_
    rw [Submodule.coe_smul, map_smul]
    exact (smul_right_injective _ ht).eq_iff
  · let g : stabilizer G (z : X) := ⟨n, hn⟩
    have hmem (v : EuclideanSpace ℝ (Fin m)) (hv : v ∈ V) : orthogonalOp ρ g v ∈ V := by
      refine hV.2 fun h ↦ ?_
      have hh : (n : G)⁻¹ * h * n ∈ H := (Subgroup.mem_normalizer_iff''.1 n.2 h).1 h.2
      have h1 : Subgroup.inclusion hle h * g = g * Subgroup.inclusion hle ⟨_, hh⟩ :=
        Subtype.ext (by change (h : G) * n = n * ((n : G)⁻¹ * h * n); group)
      have h2 := hV.1 hv ⟨_, hh⟩
      rw [← orthogonalOp_mul_apply, h1, orthogonalOp_mul_apply, h2]
    refine ⟨⟨(orthogonalOp ρ g).toLinearMap.restrict hmem, fun p ↦ norm_orthogonalOp_apply ρ g p⟩,
      fun p ↦ Subtype.ext (hψ g p)⟩

omit [T2Space G] [CompactSpace G] [IsTopologicalGroup G] [FiniteFixedOrbits G] [TopologicalSpace G]
  [ContinuousSMul G X] [TopologicalSpace X] [T2Space X] in
theorem stabilizer_eq_iff_notMem_fixedAbove {H : Subgroup G} (z : fixedPoints H X) :
    (z : X) ∉ fixedAbove H X ↔ stabilizer G (z : X) = H :=
  ⟨fun h ↦ by_contra fun h' ↦ h ⟨z.2, h'⟩, fun h h' ↦ h'.2 h⟩

omit [T2Space G] [CompactSpace G] [IsTopologicalGroup G] [FiniteFixedOrbits G] [TopologicalSpace G]
  [ContinuousSMul G X] [TopologicalSpace X] [T2Space X] in
theorem le_stabilizer_of_mem_fixedPoints {H : Subgroup G} (z : fixedPoints H X) :
    H ≤ stabilizer G (z : X) :=
  fun h hh ↦ z.2 ⟨h, hh⟩

omit [CompactSpace G] [T2Space G] in
/-- The set `X^{>H}` is closed in `X^H`, for a locally smooth action and finite `W(H)`. -/
theorem IsLocallySmooth.isClosed_fixedAbove (hX : IsLocallySmooth G X) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) [Finite (NormalizerQuotient H)] :
    IsClosed ((↑) ⁻¹' fixedAbove H X : Set (fixedPoints H X)) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz ↦ ?_)
  obtain ⟨m, V, F, e, he, h0, hle, -⟩ := hX.exists_fixedChart hH z
  filter_upwards [he.isOpen_range.mem_nhds ⟨0, h0⟩]
  rintro _ ⟨p, rfl⟩
  refine (stabilizer_eq_iff_notMem_fixedAbove _).2
    (le_antisymm ?_ (le_stabilizer_of_mem_fixedPoints _))
  exact (hle p).trans ((stabilizer_eq_iff_notMem_fixedAbove z).1 hz).le

omit [CompactSpace G] [T2Space G] in
/-- If the fixed point set `X^H` is a Euclidean neighbourhood retract, so is `X^{>H}`, for a locally
smooth action and finite `W(H)`: in the charts it is a cone. -/
theorem IsLocallySmooth.isENR_fixedAbove (hX : IsLocallySmooth G X) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) [Finite (NormalizerQuotient H)] (hE : IsENR (fixedPoints H X)) :
    IsENR ((↑) ⁻¹' fixedAbove H X : Set (fixedPoints H X)) := by
  have := hE.metrizableSpace
  have := hE.separableSpace
  have := hE.locallyCompactSpace
  obtain ⟨n, hn⟩ := hE.exists_hasCoveringDimLE
  have hcl := hX.isClosed_fixedAbove hH
  refine isENR_iff.2 ⟨inferInstance, ?_, hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace,
    ⟨n, IsEmbedding.subtypeVal.hasCoveringDimLE hn⟩, fun z U hU ↦ ?_⟩
  · let _ := TopologicalSpace.metrizableSpaceMetric (fixedPoints H X)
    have := UniformSpace.secondCountable_of_separable (fixedPoints H X)
    infer_instance
  obtain ⟨m, V, F, e, he, h0, -, -, ht, -⟩ := hX.exists_fixedChart hH z.1
  obtain ⟨U₀, hU₀, hU₀U⟩ := mem_nhds_subtype _ _ _ |>.1 hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (he.continuous.continuousAt.preimage_mem_nhds
    (x := 0) (h0.symm ▸ hU₀))
  -- the cone over the points of `X^{>H}` in a ball
  have hcone (p : V) (hp : e p ∈ ((↑) ⁻¹' fixedAbove H X : Set (fixedPoints H X))) (t : ℝ) :
      e (t • p) ∈ ((↑) ⁻¹' fixedAbove H X : Set (fixedPoints H X)) := by
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [zero_smul, h0]
      exact z.2
    · exact ⟨(e (t • p)).2, (ht t ht0 p).symm ▸ hp.2⟩
  let O : Set (fixedPoints H X) := e '' Metric.ball 0 ε
  have hO : IsOpen O := he.isOpenMap _ Metric.isOpen_ball
  let C : Set ((↑) ⁻¹' fixedAbove H X : Set (fixedPoints H X)) := (↑) ⁻¹' O
  let h := he.isEmbedding.toHomeomorph
  let c (y : C) : V := h.symm ⟨y.1.1, image_subset_range _ _ y.2⟩
  have hc : Continuous c := by fun_prop
  have hec (y : C) : e (c y) = y.1.1 := congrArg Subtype.val (h.apply_symm_apply _)
  have hcε (y : C) : c y ∈ Metric.ball 0 ε := by
    obtain ⟨p, hp, hpy⟩ := y.2
    rwa [he.injective ((hec y).trans hpy.symm)]
  have hCU (y : C) (t : unitInterval) : (⟨e ((t : ℝ) • c y), hcone _ (by
      rw [hec]; exact y.1.2) t⟩ : ((↑) ⁻¹' fixedAbove H X : Set (fixedPoints H X))) ∈ U := by
    refine hU₀U (hεU ?_)
    have h1 := hcε y
    rw [mem_ball_zero_iff] at h1 ⊢
    rw [norm_smul, Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans_lt h1
  have hCsub : C ⊆ U := fun y hy ↦ by
    have h1 := hCU ⟨y, hy⟩ 1
    simp only [Set.Icc.coe_one, one_smul] at h1
    convert h1 using 1
    exact Subtype.ext (hec ⟨y, hy⟩).symm
  refine ⟨C, hCsub, (hO.preimage continuous_subtype_val).mem_nhds
    ⟨0, Metric.mem_ball_self hε, h0⟩, ⟨⟨z, mem_of_mem_nhds hU⟩, ?_⟩⟩
  refine ContinuousMap.Homotopic.symm ⟨?_⟩
  exact
    { toFun := fun p ↦ ⟨_, hCU p.2 p.1⟩
      continuous_toFun := by
        have := he.continuous
        fun_prop
      map_zero_left := fun y ↦ Subtype.ext (Subtype.ext (by
        change e (((0 : unitInterval) : ℝ) • c y) = z.1
        rw [Set.Icc.coe_zero, zero_smul, h0]))
      map_one_left := fun y ↦ Subtype.ext (Subtype.ext (by
        change e (((1 : unitInterval) : ℝ) • c y) = y.1.1
        rw [Set.Icc.coe_one, one_smul, hec])) }

omit [T2Space G] [CompactSpace G] [IsTopologicalGroup G] [FiniteFixedOrbits G] [TopologicalSpace G]
  [ContinuousSMul G X] [TopologicalSpace X] [T2Space X] in
/-- The Weyl group `W(H)` preserves `X^{>H}`. -/
theorem weyl_smul_mem_fixedAbove {H : Subgroup G} (w : NormalizerQuotient H)
    (x : fixedPoints H X) (hx : (x : X) ∈ fixedAbove H X) :
    ((w • x : fixedPoints H X) : X) ∈ fixedAbove H X := by
  induction w using QuotientGroup.induction_on with | H n =>
  refine ⟨((n : NormalizerQuotient H) • x : fixedPoints H X).2,
    fun h ↦ hx.2 (Subgroup.ext fun g ↦ ?_)⟩
  have h1 : (n : G) * g * (n : G)⁻¹ ∈ stabilizer G ((n : G) • (x : X)) ↔
      g ∈ stabilizer G (x : X) := by
    rw [mem_stabilizer_iff, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul,
      smul_left_cancel_iff]
  rw [← h1, show stabilizer G ((n : G) • (x : X)) = H from h]
  exact (Subgroup.mem_normalizer_iff.1 n.2 g).symm

omit [T2Space G] in
/-- **Transitivity of `W(H)` on the components of `X^H ∖ X^{>H}`.** Let the compact Lie group `G`
act locally smoothly on `X`, and let `H` be a closed subgroup with finite `W(H)`. Consider the
points `z ∈ X^{>H}` at which the fixed point set `X^K` of the isotropy group `K = G_z` has
codimension one in `X^H`, and suppose that for all such points there is an element of `N(H) ∩ K`
which is not in `H`. Then two points of `X^H ∖ X^{>H}` in the same path component of `X^H` can be
joined in `X^H ∖ X^{>H}` after a translation by an element of `W(H)`. -/
theorem IsLocallySmooth.exists_joinedIn_fixedAbove
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) [Finite (NormalizerQuotient H)]
    [LocallyPathConnectedSpace (fixedPoints H X)]
    (hcod : ∀ z : fixedPoints H X, (z : X) ∈ fixedAbove H X → ∀ d, IsLocallyEuclideanAt z (d + 1) →
      IsLocallyEuclideanAt (⟨z, fun k ↦ k.2⟩ : fixedPoints (stabilizer G (z : X)) X) d →
        ∃ g ∈ Subgroup.normalizer (H : Set G), g ∈ stabilizer G (z : X) ∧ g ∉ H)
    {x y : fixedPoints H X} (hx : (x : X) ∉ fixedAbove H X) (hy : (y : X) ∉ fixedAbove H X)
    (hxy : Joined x y) : ∃ w : NormalizerQuotient H,
      JoinedIn ((↑) ⁻¹' fixedAbove H X : Set (fixedPoints H X))ᶜ (w • x) y := by
  set B : Set (fixedPoints H X) := (↑) ⁻¹' fixedAbove H X
  have hB : ∀ w : NormalizerQuotient H, ∀ x ∈ B, w • x ∈ B := weyl_smul_mem_fixedAbove
  have hBc : IsClosed B := hX.isClosed_fixedAbove hH
  have hcst (x : X) : IsClosed (stabilizer G x : Set G) := isClosed_stabilizer_of_continuousSMul x
  have : ContinuousConstSMul (NormalizerQuotient H) (fixedPoints H X) := ⟨fun w ↦ by
    induction w using QuotientGroup.induction_on with | H n =>
    exact ((continuous_const_smul (n : G)).comp continuous_subtype_val).subtype_mk _⟩
  suffices h : ∀ K : Subgroup G, ∀ z : fixedPoints H X, stabilizer G (z : X) = K →
      IsLocallyTransitive (NormalizerQuotient H) B z from
    exists_joinedIn_of_isLocallyTransitive hB (fun z ↦ h _ z rfl) hx hy hxy
  intro K
  induction K using (wellFounded_isClosed_lt hG).induction with | h K ih
  rintro z rfl
  by_cases hz : z ∈ B
  swap
  · exact .of_notMem hBc hz
  obtain ⟨m, V, F, e, he, h0, hle, hF, -, hact⟩ := hX.exists_fixedChart hH z
  by_cases hall : range e ⊆ B
  · left
    filter_upwards [he.isOpen_range.mem_nhds ⟨0, h0⟩] with y hy using hall hy
  rw [← h0]
  refine .of_chart hB he (F := F) (fun a ha ↦ ⟨(e a).2, ((hF a).1 ha).symm ▸ hz.2⟩) ?_
    (fun p hp ↦ ih _ ⟨hcst _, lt_of_le_of_ne (hle p) (mt (hF p).2 hp)⟩ (e p) rfl) 0
  by_cases hFt : F = ⊤
  · exact .inl hFt
  right
  by_cases h2 : finrank ℝ F + 2 ≤ finrank ℝ V
  · exact .inl h2
  right
  have hd : finrank ℝ F + 1 = finrank ℝ V := by
    have := Submodule.finrank_lt hFt
    omega
  -- the element of `N(H) ∩ K`
  obtain ⟨g, hgN, hgz, hgH⟩ := hcod z hz (finrank ℝ F) (by
    let l : EuclideanSpace ℝ (Fin (finrank ℝ F + 1)) ≃L[ℝ] V :=
      ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin.trans hd)
    exact ⟨e ∘ l, he.comp l.toHomeomorph.isOpenEmbedding, 0, by
      rw [Function.comp_apply, map_zero, h0]⟩) (by
    let l : EuclideanSpace ℝ (Fin (finrank ℝ F)) ≃L[ℝ] F :=
      ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
    let j (a : F) : fixedPoints (stabilizer G (z : X)) X :=
      ⟨e a, fun k ↦ ((hF a).1 a.2).ge k.2⟩
    have hj : IsOpenEmbedding j := by
      refine ⟨?_, ?_⟩
      · have h1 : IsEmbedding fun a : F ↦ (e a : X) :=
          IsEmbedding.subtypeVal.comp (he.isEmbedding.comp IsEmbedding.subtypeVal)
        have := he.continuous
        exact .of_comp (by fun_prop) continuous_subtype_val h1
      · let i (x : fixedPoints (stabilizer G (z : X)) X) : fixedPoints H X :=
          ⟨x, fun h ↦ x.2 ⟨h, le_stabilizer_of_mem_fixedPoints z h.2⟩⟩
        have hi : Continuous i := by fun_prop
        convert he.isOpen_range.preimage hi using 1
        ext x
        constructor
        · rintro ⟨a, rfl⟩
          exact ⟨a, rfl⟩
        · rintro ⟨p, hp⟩
          have hpx : (e p : X) = x := congrArg Subtype.val hp
          refine ⟨⟨p, (hF p).2 (le_antisymm (hle p) fun k hk ↦ ?_)⟩, Subtype.ext hpx⟩
          rw [hpx]
          exact x.2 ⟨k, hk⟩
    exact ⟨j ∘ l, hj.comp l.toHomeomorph.isOpenEmbedding, 0, by
      rw [Function.comp_apply, map_zero]
      exact Subtype.ext (congrArg (fun x : fixedPoints H X ↦ (x : X)) h0)⟩)
  obtain ⟨L, hL⟩ := hact ⟨g, hgN⟩ hgz
  obtain ⟨φ, hφ, hφF, hφL⟩ := exists_linearForm_neg hd L (fun a ha ↦ he.injective (by
    rw [hL]
    exact Subtype.ext (((hF a).1 ha).ge hgz))) (by
    by_contra hcon
    push Not at hcon
    refine hall ?_
    rintro _ ⟨p, rfl⟩
    refine ⟨(e p).2, fun h ↦ hgH (h.le ?_)⟩
    have h1 := hL p
    rw [hcon] at h1
    exact (congrArg Subtype.val h1).symm)
  exact ⟨φ, hφ, hφF, (⟨g, hgN⟩ : Subgroup.normalizer (H : Set G)), fun p hp ↦
    ⟨L p, by rw [hφL]; exact neg_neg_of_pos hp, hL p⟩⟩

end FixedSet

end TopComb
