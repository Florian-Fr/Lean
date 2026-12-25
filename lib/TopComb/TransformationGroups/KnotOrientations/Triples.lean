module

public import TopComb.TransformationGroups.KnotOrientations.Orientations

/-!
# Oriented `O(n)`-knot manifolds and oriented pairs

G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, p. 337.

* `TopComb.IsKnotOrbitMap.nonempty_fixedSetOrientation`: the fixed point set has an orientation;
* `TopComb.KnotOrientation`: the orientations of an `O(n)`-knot manifold, that is, orientations of
  `M`, `M^G` and `X` such that the one of `M` is induced by that of `M^G` for `n` even, and by that
  of `X` for `n` odd;
* `TopComb.IsKnotOrbitMap.bijective_orbit_fixedSet`: they correspond to the orientations of the pair
  `(X, Σ)`;
* `TopComb.IsKnotOrbitMap.card_knotOrientation`: there are four of them.
-/

@[expose] public section

noncomputable section

open Set Filter Function Matrix MulAction Manifold Topology Module Bundle

open scoped ContDiff Manifold

namespace TopComb

/-- **A connected manifold has two orientations**, if it has one. -/
theorem FixedOrientation.card_eq_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {A : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I 1 A] {T : A → A} {m : ℕ}
    [NeZero m] (hT : IsConnected {x | T x = x}) (h : Nonempty (FixedOrientation I T m)) :
    Nat.card (FixedOrientation I T m) = 2 := by
  obtain ⟨o⟩ := h
  obtain ⟨x, hx⟩ := hT.nonempty
  obtain ⟨b, hb⟩ := o.exists_positive hx
  have key : ∀ o' : FixedOrientation I T m,
      o'.Positive x (flipFrame b) ↔ ¬o'.Positive x b := fun o' ↦
    o'.positive_flipFrame_iff hx hb.isFixedFrame
  refine Nat.card_eq_two_iff.2 ⟨o, o.reverse, fun h ↦ ?_, eq_univ_of_forall fun o' ↦ ?_⟩
  · have h1 : o.reverse.Positive x b := h ▸ hb
    exact (key o).1 h1 hb
  · by_cases h1 : o'.Positive x b
    · exact .inl (eq_of_isPreconnected hT.isPreconnected h1 hb)
    · refine .inr (eq_of_isPreconnected hT.isPreconnected ((key o').2 h1) ?_)
      rwa [reverse_positive, flipFrame_flipFrame]

variable {n k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X]
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M] [IsManifold (𝓡 (2 * n + k)) ∞ M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M] {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)} {φ : M → X}

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X] [T2Space M] [CompactSpace M] in
/-- Frames of `M^G` at one point of a tube have the same sign as frames of `M` if and only if they
are on the same side. -/
theorem KnotTubePoint.positive_iff_iff_sameSide (hn : 2 ≤ n) (o : TotalOrientation n k M)
    (t : KnotTubePoint n Z φ) {y : t.Base} {c c' : Fin k → TangentSpace (𝓡 k) y}
    (hc : LinearIndependent (M := EuclideanSpace ℝ (Fin k)) ℝ c)
    (hc' : LinearIndependent (M := EuclideanSpace ℝ (Fin k)) ℝ c') :
    (o.Positive (t.tube (0, y)) (tubeFrame t.tube y c) ↔
      o.Positive (t.tube (0, y)) (tubeFrame t.tube y c')) ↔
        SameSide (E := EuclideanSpace ℝ (Fin k)) c c' := by
  have : NeZero (2 * n + k) := ⟨by omega⟩
  refine (o.positive_iff_positive_iff rfl rfl (t.move y c hc).isFixedFrame_totalFrame
    (t.move y c' hc').isFixedFrame_totalFrame).trans ?_
  have h1 : Submodule.span ℝ (range (c' : Fin k → EuclideanSpace ℝ (Fin k))) = ⊤ :=
    hc'.span_eq_top_of_card_eq_finrank' (by simp)
  have h2 : LinearIndependent ℝ (c' : Fin k → EuclideanSpace ℝ (Fin k)) := hc'
  refine Iff.trans ?_ (sameSide_joinFrame_iff (c := (c : Fin k → EuclideanSpace ℝ (Fin k)))
    (linearIndependent_complexFrame (n := n)) h2 fun i ↦ h1 ▸ Submodule.mem_top)
  exact sameSide_map_iff (L := (mfderiv (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓡 (2 * n + k)) t.tube
    (0, y) : FramePair n × EuclideanSpace ℝ (Fin k) →L[ℝ]
      EuclideanSpace ℝ (Fin (2 * n + k))).toLinearMap) (t.isKnotTube.injective_mfderiv y)

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X] [T2Space M] [CompactSpace M]
  [IsManifold (𝓡 (2 * n + k)) ∞ M] in
/-- **The fixed points of `-1 ∈ O(n)`** in a knot manifold are the fixed points of `O(n)`. -/
theorem IsKnotOrbitMap.neg_smul_eq_iff (hφ : IsKnotOrbitMap n Z φ) (hn : 2 ≤ n) {x : M} :
    (-1 : orthogonalGroup (Fin n) ℝ) • x = x ↔ x ∈ fixedPoints (orthogonalGroup (Fin n) ℝ) M := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx _⟩
  have h0 : (-1 : orthogonalGroup (Fin n) ℝ) ∈ stabilizer (orthogonalGroup (Fin n) ℝ) x := hx
  -- `-1` is not conjugate into `O(n - i)` for `i ≥ 1`.
  have h1 : ∀ i, 1 ≤ i → OrbitType.mk (stabilizer (orthogonalGroup (Fin n) ℝ) x) ≠
      OrbitType.mk (orthogonalStabilizer n i) := by
    intro i hi h
    obtain ⟨g, hg⟩ := OrbitType.mk_eq_mk_iff.1 h
    have h3 : (-1 : orthogonalGroup (Fin n) ℝ) ∈ orthogonalStabilizer n i := by
      rw [← hg, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      simpa using h0
    let j : Fin n := ⟨0, by omega⟩
    simp only [orthogonalStabilizer, Subgroup.mem_iInf, mem_stabilizer_iff] at h3
    have h4 := framePair_eq_zero_of_neg (z := (EuclideanSpace.single j (1 : ℝ), 0))
      (Prod.ext (h3 j (by change 0 < i; omega)) (smul_zero _))
    simpa using congrArg (fun v : FramePair n ↦ v.1 j) h4
  have h2 := hφ.orbitTypeOf_eq x
  suffices h3 : stabilizer (orthogonalGroup (Fin n) ℝ) x = ⊤ from
    fun g ↦ mem_stabilizer_iff.1 (h3 ▸ Subgroup.mem_top g)
  unfold knotStructure at h2
  split_ifs at h2
  · exact orbitType_mk_eq_top_iff.1 h2
  · exact absurd h2 (h1 1 le_rfl)
  · exact absurd h2 (h1 2 one_le_two)

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X] [T2Space M] [CompactSpace M] in
/-- **The orientation of `M^G` given by a tube** and an orientation of `M`: the frame `c` of `M^G`
is positive if and only if the frame `(e₁, i e₁, …, eₙ, i eₙ, c)` of `M` is. -/
theorem IsKnotOrbitMap.nonempty_fixedSetOrientation (hφ : IsKnotOrbitMap n Z φ) (hk : k ≠ 0)
    (hn : 2 ≤ n) (o : TotalOrientation n k M) (t : KnotTubePoint n Z φ) :
    Nonempty (FixedSetOrientation n k M) := by
  have : NeZero k := ⟨hk⟩
  have hτ := t.isKnotTube
  -- The positive frames in `ℂⁿ × N` and in `M`.
  let P' : ∀ q : FramePair n × t.Base,
      (Fin k → TangentSpace (𝓘(ℝ, FramePair n).prod (𝓡 k)) q) → Prop := fun q b ↦
    ∃ c : Fin k → TangentSpace (𝓡 k) q.2, LinearIndependent (M := EuclideanSpace ℝ (Fin k)) ℝ c ∧
      (b = fun i ↦ ((0 : FramePair n), (c i : EuclideanSpace ℝ (Fin k)))) ∧
      o.Positive (t.tube (0, q.2)) (tubeFrame t.tube q.2 c)
  let P : ∀ x : M, (Fin k → TangentSpace (𝓡 (2 * n + k)) x) → Prop := fun x b ↦
    ∃ y, t.tube (0, y) = x ∧ ∃ c : Fin k → TangentSpace (𝓡 k) y,
      LinearIndependent (M := EuclideanSpace ℝ (Fin k)) ℝ c ∧
      (∀ i, (b i : EuclideanSpace ℝ (Fin (2 * n + k))) = zeroFrame t.tube y c i) ∧
      o.Positive (t.tube (0, y)) (tubeFrame t.tube y c)
  have hP' : ∀ y₀, OrientsNear (𝓘(ℝ, FramePair n).prod (𝓡 k)) (fun q : FramePair n × t.Base ↦
      ((-1 : orthogonalGroup (Fin n) ℝ) • q.1, q.2)) P' (0, y₀) := by
    intro y₀
    have key := fun y c c' hc hc' ↦ t.positive_iff_iff_sameSide hn o (y := y) (c := c) (c' := c')
      hc hc'
    -- A field of positive frames.
    obtain ⟨b₀, hb₀, hpos⟩ : ∃ b₀ : Fin k → TangentSpace (𝓡 k) y₀,
        LinearIndependent (M := EuclideanSpace ℝ (Fin k)) ℝ b₀ ∧
          o.Positive (t.tube (0, y₀)) (tubeFrame t.tube y₀ b₀) := by
      let B : Fin k → EuclideanSpace ℝ (Fin k) := EuclideanSpace.basisFun (Fin k) ℝ
      have hB : LinearIndependent ℝ B :=
        (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.linearIndependent
      by_cases h1 : o.Positive (t.tube (0, y₀)) (tubeFrame t.tube y₀ B)
      · exact ⟨B, hB, h1⟩
      · have hB' : LinearIndependent ℝ (flipFrame B) := linearIndependent_flipFrame hB
        refine ⟨flipFrame B, hB', ?_⟩
        by_contra h2
        have h3 := (key y₀ _ _ hB' hB).1 (iff_of_false h2 h1)
        exact (sameSide_flipFrame_iff hB hB fun i ↦ Submodule.subset_span ⟨i, rfl⟩).1 h3 (.refl _)
    obtain ⟨c, hcy, hc, hcc⟩ := exists_frame_continuousAt (I := 𝓡 k) hb₀
    have hγ : ContinuousAt (fun y ↦ t.tube (0, y)) y₀ :=
      (hτ.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)).continuousAt
    have h1 := o.eventually_positive_iff hγ ((t.move y₀ b₀ hb₀).continuousAt_totalFrame hcc)
      (.of_forall fun y ↦ ⟨rfl, (t.move y (c y) (hc y)).isFixedFrame_totalFrame⟩)
    refine ⟨fun q i ↦ ((0 : FramePair n), (c q.2 i : EuclideanSpace ℝ (Fin k))), fun i ↦ ?_, ?_⟩
    · have h2 : ContinuousAt (fun q : FramePair n × t.Base ↦
          (⟨q.2, c q.2 i⟩ : TangentBundle (𝓡 k) t.Base)) (0, y₀) :=
        ContinuousAt.comp (g := fun y ↦ (⟨y, c y i⟩ : TangentBundle (𝓡 k) t.Base)) (f := Prod.snd)
          (hcc i) continuous_snd.continuousAt
      exact (contMDiff_equivTangentBundleProd_symm (n := 0) (I := 𝓘(ℝ, FramePair n))
        (M := FramePair n) (I' := 𝓡 k) (M' := t.Base)).continuous.continuousAt.comp
          (f := fun q : FramePair n × t.Base ↦ ((⟨q.1, (0 : FramePair n)⟩, ⟨q.2, c q.2 i⟩) :
            TangentBundle 𝓘(ℝ, FramePair n) (FramePair n) × TangentBundle (𝓡 k) t.Base))
          ((continuousAt_zero_field continuous_fst.continuousAt).prodMk h2)
    · filter_upwards [continuous_snd.continuousAt.eventually h1] with q hq hTq
      obtain ⟨z, u⟩ := q
      obtain rfl : z = 0 := framePair_eq_zero_of_neg (congrArg Prod.fst hTq)
      have hu : o.Positive (t.tube (0, u)) (tubeFrame t.tube u (c u)) :=
        hq.2 (hcy ▸ hpos)
      refine ⟨isFixedFrame_slice (hc u), fun b ↦ ⟨?_, fun hb ↦ ?_⟩⟩
      · rintro ⟨c₁, hc₁, rfl, h2⟩
        exact (sameSide_map_iff (L := LinearMap.inr ℝ (FramePair n) (EuclideanSpace ℝ (Fin k)))
          LinearMap.inr_injective).2 ((key u _ _ hc₁ (hc u)).1 (iff_of_true h2 hu))
      · obtain ⟨A, hA, hAb⟩ := hb
        have h3 : ∀ i, (b i : FramePair n × EuclideanSpace ℝ (Fin k)) =
            (0, ∑ j, A i j • (c u j : EuclideanSpace ℝ (Fin k))) := fun i ↦ by
          have h6 := map_sum (LinearMap.inr ℝ (FramePair n) (EuclideanSpace ℝ (Fin k)))
            (fun j ↦ A i j • (c u j : EuclideanSpace ℝ (Fin k))) Finset.univ
          exact (hAb i).trans (h6.trans (Finset.sum_congr rfl fun j _ ↦
            (LinearMap.inr ℝ (FramePair n) (EuclideanSpace ℝ (Fin k))).map_smul (A i j)
              (c u j : EuclideanSpace ℝ (Fin k)))).symm
        have h4 : SameSide (E := EuclideanSpace ℝ (Fin k))
            (fun i ↦ ∑ j, A i j • (c u j : EuclideanSpace ℝ (Fin k))) (c u) := ⟨A, hA, fun i ↦ rfl⟩
        have h5 := h4.linearIndependent (hc u)
        exact ⟨fun i ↦ ∑ j, A i j • (c u j : EuclideanSpace ℝ (Fin k)), h5, funext h3,
          ((key u _ _ h5 (hc u)).2 h4).2 hu⟩
  refine ⟨⟨P, ?_, fun x hx ↦ ?_⟩⟩
  · rintro x b ⟨y, rfl, -⟩
    exact (t.move y _ (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.linearIndependent).neg_smul_point
  · obtain ⟨y₀, rfl⟩ : x ∈ range fun y ↦ t.tube (0, y) := by
      rw [hτ.range_zero_section hφ hn]
      exact (hφ.neg_smul_eq_iff hn).1 hx
    refine (hP' y₀).map (by simp) (hτ.isLocalDiffeomorph (0, y₀))
      (.of_forall fun q ↦ mdifferentiableAt_smul_prod _ q)
      (.of_forall fun q ↦ t.mdifferentiableAt_neg q) (.of_forall fun q ↦ hτ.map_smul _ _ _)
      (.of_forall fun q hq b ↦ ?_)
    obtain ⟨z, u⟩ := q
    obtain rfl : z = 0 := framePair_eq_zero_of_neg (congrArg Prod.fst hq)
    constructor
    · rintro ⟨c, hc, rfl, h1⟩
      exact ⟨u, rfl, c, hc, fun i ↦ rfl, h1⟩
    · rintro ⟨y', hy', c, hc, hb, h1⟩
      obtain rfl : y' = u := congrArg Prod.snd (hτ.injective hy')
      exact ⟨c, hc, funext fun i ↦ hτ.injective_mfderiv y' (hb i), h1⟩

/-! ### The orientations of a knot manifold -/

variable (n Z φ) in
/-- **The orientations of an `O(n)`-knot manifold** (Bredon, *Introduction to Compact Transformation
Groups*, p. 337): orientations of `M`, of the fixed point set `M^G ≅ Σ` and of the orbit space
`M/G ≅ X`. For `n` even the orientation of `M` is the one induced by that of `M^G`, and for `n` odd
the one induced by that of `X`. The orientation of `X` amounts to an orientation of `∂X`. -/
structure KnotOrientation where
  /-- The orientation of `M`. -/
  total : TotalOrientation n k M
  /-- The orientation of `M^G ≅ Σ`. -/
  fixedSet : FixedSetOrientation n k M
  /-- The orientation of `M/G ≅ X`. -/
  orbit : OrbitOrientation k X
  total_iff_of_even : Even n → ∀ t : KnotTubePoint n Z φ,
    total.Positive t.point t.totalFrame ↔ fixedSet.Positive t.point t.fixedFrame
  total_iff_of_odd : Odd n → ∀ t : KnotTubePoint n Z φ,
    total.Positive t.point t.totalFrame ↔ orbit.Positive t.basePoint t.orbitFrame

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
  [ChartedSpace HG (orthogonalGroup (Fin n) ℝ)] [LieGroup I ∞ (orthogonalGroup (Fin n) ℝ)]
  [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M]

include I

/-- **The orientations of a knot manifold are the orientations of its pair** (Bredon, *Introduction
to Compact Transformation Groups*, p. 337): for given orientations of `X` and of `Σ ≅ M^G` there is
exactly one orientation of the `O(n)`-knot manifold. -/
theorem IsKnotOrbitMap.bijective_orbit_fixedSet (hφ : IsKnotOrbitMap n Z φ) (h : IsKnotPair Z)
    (hk : k ≠ 0) (hn : 2 ≤ n) :
    Bijective fun o : KnotOrientation n Z φ ↦ (o.orbit, o.fixedSet) := by
  constructor
  · rintro ⟨o, oF, oX, he, ho⟩ ⟨o', oF', oX', he', ho'⟩ hoo
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hoo
    obtain rfl : o = o' := by
      rcases Nat.even_or_odd n with h1 | h1
      · exact (hφ.existsUnique_orientation_of_even I h hk hn h1 oF).unique (he h1) (he' h1)
      · exact (hφ.existsUnique_orientation_of_odd I h hk hn h1 oX).unique (ho h1) (ho' h1)
    rfl
  · rintro ⟨oX, oF⟩
    rcases Nat.even_or_odd n with h1 | h1
    · obtain ⟨o, ho, -⟩ := hφ.existsUnique_orientation_of_even I h hk hn h1 oF
      exact ⟨⟨o, oF, oX, fun _ ↦ ho, fun h2 ↦ absurd h1 (Nat.not_even_iff_odd.2 h2)⟩, rfl⟩
    · obtain ⟨o, ho, -⟩ := hφ.existsUnique_orientation_of_odd I h hk hn h1 oX
      exact ⟨⟨o, oF, oX, fun h2 ↦ absurd h2 (Nat.not_even_iff_odd.2 h1), fun _ ↦ ho⟩, rfl⟩

/-- **The four orientations** (Bredon, *Introduction to Compact Transformation Groups*, p. 337). An
`O(n)`-knot manifold has exactly four orientations. The orbit space `X` is contractible, hence
orientable. -/
theorem IsKnotOrbitMap.card_knotOrientation (hφ : IsKnotOrbitMap n Z φ) (h : IsKnotPair Z)
    (hk : k ≠ 0) (hn : 2 ≤ n) : Nat.card (KnotOrientation n Z φ) = 4 := by
  have : NeZero k := ⟨hk⟩
  have : NeZero (3 + k) := ⟨by omega⟩
  have := h.contractible
  have hX : Nonempty (OrbitOrientation k X) :=
    nonempty_orientation_of_contractible (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨t⟩ := hφ.nonempty_tubePoint h
  obtain ⟨o⟩ := hφ.nonempty_orientation I h hk hn
  have h1 : IsConnected {x : M | (-1 : orthogonalGroup (Fin n) ℝ) • x = x} := by
    have : ConnectedSpace t.Base := (t.isKnotTube.isBaseTube hφ hn).connectedSpace
      (h.connected.image _ continuous_subtype_val.continuousOn)
    have h2 : {x : M | (-1 : orthogonalGroup (Fin n) ℝ) • x = x} =
        range fun y ↦ t.tube (0, y) := by
      rw [t.isKnotTube.range_zero_section hφ hn]
      exact Set.ext fun x ↦ hφ.neg_smul_eq_iff hn
    rw [h2]
    exact isConnected_range (t.isKnotTube.isLocalDiffeomorph.contMDiff.continuous.comp
      (by fun_prop))
  have h3 : IsConnected {x : X | id x = x} := by
    simpa only [id, ofPred_true] using isConnected_univ
  rw [Nat.card_congr (Equiv.ofBijective _ (hφ.bijective_orbit_fixedSet I h hk hn)), Nat.card_prod,
    FixedOrientation.card_eq_two h3 hX,
    FixedOrientation.card_eq_two h1 (hφ.nonempty_fixedSetOrientation hk hn o t)]

end TopComb
