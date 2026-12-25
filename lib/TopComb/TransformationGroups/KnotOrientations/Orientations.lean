module

public import TopComb.TransformationGroups.KnotOrientations.TubePoints

/-!
# The orientations of an `O(n)`-knot manifold

Let `φ : M → X` be the orbit map of an `O(n)`-knot manifold over the pair `(X, Σ)` (G. E. Bredon,
*Introduction to Compact Transformation Groups*, Academic Press, 1972, p. 337).

* `TopComb.IsKnotOrbitMap.existsUnique_orientation`: a rule for the signs of the frames of `M`
  that is compatible with the changes of the tubes comes from exactly one orientation of `M`;
* `TopComb.IsKnotOrbitMap.existsUnique_orientation_of_even`: for `n` even an orientation of `Σ`
  induces an orientation of `M`;
* `TopComb.IsKnotOrbitMap.existsUnique_orientation_of_odd`: for `n` odd an orientation of `X`
  induces an orientation of `M`.
-/

@[expose] public section

noncomputable section

open Set Filter Function Matrix MulAction Manifold Topology Module Bundle

open scoped ContDiff Manifold

namespace TopComb

variable {n k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X]
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M] [IsManifold (𝓡 (2 * n + k)) ∞ M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M] {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)} {φ : M → X}

variable (n k M) in
/-- **The orientations of `M`**, a manifold of dimension `2n + k`. -/
abbrev TotalOrientation : Type := FixedOrientation (𝓡 (2 * n + k)) (id : M → M) (2 * n + k)

variable (n k M) in
/-- **The orientations of `M^G`**, `G = O(n)`, a manifold of dimension `k`. The fixed points of `G`
are the fixed points of `-1 ∈ O(n)`. -/
abbrev FixedSetOrientation : Type :=
  FixedOrientation (𝓡 (2 * n + k)) (fun x : M ↦ (-1 : orthogonalGroup (Fin n) ℝ) • x) k

variable (k X) in
/-- **The orientations of `X`**, a manifold with boundary of dimension `k + 3`. -/
abbrev OrbitOrientation : Type := FixedOrientation (𝓡∂ (k + 2 + 1)) (id : X → X) (3 + k)

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X] [T2Space M] [CompactSpace M]
  [IsManifold (𝓡 (2 * n + k)) ∞ M] in
/-- A tube meets all fixed points. -/
theorem IsKnotOrbitMap.exists_tube_eq (hφ : IsKnotOrbitMap n Z φ) (hn : 2 ≤ n)
    (t t' : KnotTubePoint n Z φ) : ∃ y : t.Base, t.tube (0, y) = t'.point := by
  have h : t'.point ∈ range fun y ↦ t.tube (0, y) := by
    rw [t.isKnotTube.range_zero_section hφ hn, ← t'.isKnotTube.range_zero_section hφ hn]
    exact ⟨t'.pt, rfl⟩
  exact h

omit [CompactSpace X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X] [T2Space M] [CompactSpace M]
  [IsManifold (𝓡 (2 * n + k)) ∞ M] in
theorem IsKnotOrbitMap.nonempty_tubePoint (hφ : IsKnotOrbitMap n Z φ) (h : IsKnotPair Z) :
    Nonempty (KnotTubePoint n Z φ) := by
  obtain ⟨N, _, _, _, τ, κ, hτ⟩ := hφ.exists_tube
  obtain ⟨z, hz⟩ := h.connected.nonempty
  have h1 : (z : X) ∈ range fun y ↦ κ (0, y) := hτ.range_zero ▸ ⟨z, hz, rfl⟩
  obtain ⟨y, -⟩ := h1
  exact ⟨⟨N, τ, κ, hτ, y, (EuclideanSpace.basisFun (Fin k) ℝ).toBasis,
    (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.linearIndependent⟩⟩

omit [CompactSpace X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X] [T2Space M] [CompactSpace M]
  [IsManifold (𝓡 (2 * n + k)) ∞ M] in
/-- **Signs that do not depend on the tube.** Let `Q` be a property of the frames in the tubes that
does not depend on the tube and the frame at a point of `M^G`, and is locally constant along the
fixed point set for continuous frames. Then it holds for all frames in tubes or for none. -/
theorem IsKnotOrbitMap.iff_of_locally (hφ : IsKnotOrbitMap n Z φ) (h : IsKnotPair Z) (hn : 2 ≤ n)
    {Q : KnotTubePoint n Z φ → Prop} (h1 : ∀ t t', t.point = t'.point → (Q t ↔ Q t'))
    (h2 : ∀ (t : KnotTubePoint n Z φ) (c : ∀ y : t.Base, Fin k → TangentSpace (𝓡 k) y)
      (hc : ∀ y, LinearIndependent (M := EuclideanSpace ℝ (Fin k)) ℝ (c y)),
      (∀ i, ContinuousAt (fun y ↦ (⟨y, c y i⟩ : TangentBundle (𝓡 k) t.Base)) t.pt) →
      ∀ᶠ y in 𝓝 t.pt, (Q (t.move y (c y) (hc y)) ↔ Q (t.move t.pt (c t.pt) (hc t.pt))))
    (t t' : KnotTubePoint n Z φ) : Q t ↔ Q t' := by
  have : ConnectedSpace t.Base := (t.isKnotTube.isBaseTube hφ hn).connectedSpace
    (h.connected.image _ continuous_subtype_val.continuousOn)
  let B := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  let f : t.Base → Prop := fun y ↦ Q (t.move y B B.linearIndependent)
  have hf : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq _).2 fun y₀ ↦ by
    obtain ⟨c, -, hc, hcc⟩ := exists_frame_continuousAt (I := 𝓡 k)
      (y₀ := y₀) (b := B) B.linearIndependent
    have h3 := h2 (t.move y₀ B B.linearIndependent) c hc hcc
    filter_upwards [h3] with y hy
    exact propext (((h1 (t.move y B B.linearIndependent) (t.move y (c y) (hc y)) rfl).trans
      hy).trans (h1 (t.move y₀ (c y₀) (hc y₀)) (t.move y₀ B B.linearIndependent) rfl))
  obtain ⟨y, hy⟩ := hφ.exists_tube_eq hn t t'
  exact ((h1 t (t.move t.pt B B.linearIndependent) rfl).trans
    (iff_of_eq (hf.apply_eq_of_preconnectedSpace t.pt y))).trans
      (h1 (t.move y B B.linearIndependent) t' hy)

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
  [ChartedSpace HG (orthogonalGroup (Fin n) ℝ)] [LieGroup I ∞ (orthogonalGroup (Fin n) ℝ)]
  [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M]

include I

/-- **Orientations of `M` from signs of frames.** Let `P` be a sign for the frames in the tubes that
changes with the tube as the frames of `M` do, and that is locally constant along the fixed point
set for continuous frames. There is exactly one orientation of `M` for which the frame
`(e₁, i e₁, …, eₙ, i eₙ, c)` is positive if and only if `P` holds. -/
theorem IsKnotOrbitMap.existsUnique_orientation (hφ : IsKnotOrbitMap n Z φ) (h : IsKnotPair Z)
    (hk : k ≠ 0) (hn : 2 ≤ n) {P : KnotTubePoint n Z φ → Prop}
    (h1 : ∀ t t', t.point = t'.point → ((P t ↔ P t') ↔
      SameSide (E := EuclideanSpace ℝ (Fin (2 * n + k))) t.totalFrame t'.totalFrame))
    (h2 : ∀ (t : KnotTubePoint n Z φ) (c : ∀ y : t.Base, Fin k → TangentSpace (𝓡 k) y)
      (hc : ∀ y, LinearIndependent (M := EuclideanSpace ℝ (Fin k)) ℝ (c y)),
      (∀ i, ContinuousAt (fun y ↦ (⟨y, c y i⟩ : TangentBundle (𝓡 k) t.Base)) t.pt) →
      ∀ᶠ y in 𝓝 t.pt, (P (t.move y (c y) (hc y)) ↔ P (t.move t.pt (c t.pt) (hc t.pt)))) :
    ∃! o : TotalOrientation n k M, ∀ t : KnotTubePoint n Z φ,
      o.Positive t.point t.totalFrame ↔ P t := by
  have : NeZero (2 * n + k) := ⟨by omega⟩
  have hsc := hφ.simplyConnectedSpace I h hk hn
  have hM : IsPreconnected {x : M | id x = x} := by
    simpa only [id, ofPred_true] using isPreconnected_univ
  obtain ⟨t₀⟩ := hφ.nonempty_tubePoint h
  have hQ : ∀ (o : TotalOrientation n k M) (t t' : KnotTubePoint n Z φ),
      (o.Positive t.point t.totalFrame ↔ P t) ↔ (o.Positive t'.point t'.totalFrame ↔ P t') := by
    intro o
    refine hφ.iff_of_locally h hn (fun t t' ht ↦ ?_) fun t c hc hcc ↦ ?_
    · have h3 := h1 t t' ht
      have h4 := o.positive_iff_positive_iff ht rfl t.isFixedFrame_totalFrame
        t'.isFixedFrame_totalFrame
      tauto
    · have hγ : ContinuousAt (fun y ↦ t.tube (0, y)) t.pt :=
        (t.isKnotTube.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)).continuousAt
      filter_upwards [h2 t c hc hcc, o.eventually_positive_iff hγ (t.continuousAt_totalFrame hcc)
        (.of_forall fun y ↦ ⟨rfl, (t.move y (c y) (hc y)).isFixedFrame_totalFrame⟩)] with y h3 h4
      exact iff_congr h4 h3
  obtain ⟨o₀⟩ := hφ.nonempty_orientation I h hk hn
  have hflip : ∀ o : TotalOrientation n k M, o.Positive t₀.point (flipFrame t₀.totalFrame) ↔
      ¬o.Positive t₀.point t₀.totalFrame := fun o ↦
    o.positive_flipFrame_iff rfl t₀.isFixedFrame_totalFrame
  refine existsUnique_of_exists_of_unique ?_ fun o o' ho ho' ↦ ?_
  · by_cases h3 : o₀.Positive t₀.point t₀.totalFrame ↔ P t₀
    · exact ⟨o₀, fun t ↦ (hQ o₀ t t₀).2 h3⟩
    · refine ⟨o₀.reverse, fun t ↦ (hQ o₀.reverse t t₀).2 ?_⟩
      rw [FixedOrientation.reverse_positive, hflip]
      tauto
  · by_cases h3 : P t₀
    · exact FixedOrientation.eq_of_isPreconnected hM ((ho t₀).2 h3) ((ho' t₀).2 h3)
    · exact FixedOrientation.eq_of_isPreconnected hM ((hflip o).2 fun h4 ↦ h3 ((ho t₀).1 h4))
        ((hflip o').2 fun h4 ↦ h3 ((ho' t₀).1 h4))

/-- **An orientation of `Σ` induces an orientation of `M` if `n` is even** (Bredon, *Introduction to
Compact Transformation Groups*, p. 337). Let `n` be even and let `M^G ≅ Σ` be oriented. There is
exactly one orientation of `M` such that, for all tubes `ℂⁿ × N → M` of `M^G`, the frame
`(e₁, i e₁, …, eₙ, i eₙ, c)` of `M` is positive if and only if the frame `c` of `M^G` is. -/
theorem IsKnotOrbitMap.existsUnique_orientation_of_even (hφ : IsKnotOrbitMap n Z φ)
    (h : IsKnotPair Z) (hk : k ≠ 0) (hn : 2 ≤ n) (he : Even n) (oF : FixedSetOrientation n k M) :
    ∃! o : TotalOrientation n k M, ∀ t : KnotTubePoint n Z φ,
      o.Positive t.point t.totalFrame ↔ oF.Positive t.point t.fixedFrame := by
  have : NeZero k := ⟨hk⟩
  refine hφ.existsUnique_orientation I h hk hn (fun t t' ht ↦ ?_) fun t c hc hcc ↦ ?_
  · obtain ⟨s, hs, -⟩ := t.isKnotTube.exists_sign t'.isKnotTube hn ht t.linearIndependent
      t'.linearIndependent
    rw [oF.positive_iff_positive_iff ht t.neg_smul_point t.isFixedFrame_fixedFrame
      t'.isFixedFrame_fixedFrame]
    exact (hs.trans ⟨fun h3 ↦ h3.1 (.inl he), fun h3 ↦ iff_of_true (.inl he) h3⟩).symm
  · have hγ : ContinuousAt (fun y ↦ t.tube (0, y)) t.pt :=
      (t.isKnotTube.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)).continuousAt
    exact oF.eventually_positive_iff hγ (t.continuousAt_fixedFrame hcc)
      (.of_forall fun y ↦ ⟨(t.move y (c y) (hc y)).neg_smul_point,
        (t.move y (c y) (hc y)).isFixedFrame_fixedFrame⟩)

/-- **An orientation of `X` induces an orientation of `M` if `n` is odd** (Bredon, *Introduction to
Compact Transformation Groups*, p. 337, where `X = D^{k+3}`). Let `n` be odd and let `X` be
oriented. There is exactly one orientation of `M` such that, for all tubes `ℂⁿ × N → M`,
`(ℝ₊ × ℂ) × N → X`, the frame `(e₁, i e₁, …, eₙ, i eₙ, c)` of `M` is positive if and only if the
frame `(∂/∂p₀, 1, i, c)` of `X` is. -/
theorem IsKnotOrbitMap.existsUnique_orientation_of_odd (hφ : IsKnotOrbitMap n Z φ)
    (h : IsKnotPair Z) (hk : k ≠ 0) (hn : 2 ≤ n) (ho : Odd n) (oX : OrbitOrientation k X) :
    ∃! o : TotalOrientation n k M, ∀ t : KnotTubePoint n Z φ,
      o.Positive t.point t.totalFrame ↔ oX.Positive t.basePoint t.orbitFrame := by
  have : NeZero (3 + k) := ⟨by omega⟩
  refine hφ.existsUnique_orientation I h hk hn (fun t t' ht ↦ ?_) fun t c hc hcc ↦ ?_
  · obtain ⟨s, hs, hs'⟩ := t.isKnotTube.exists_sign t'.isKnotTube hn ht t.linearIndependent
      t'.linearIndependent
    rw [oX.positive_iff_positive_iff (t.basePoint_eq ht) rfl t.isFixedFrame_orbitFrame
      t'.isFixedFrame_orbitFrame]
    exact hs'.trans ((hs.trans (iff_congr (or_iff_right (Nat.not_even_iff_odd.2 ho))
      Iff.rfl)).symm)
  · have hγ : ContinuousAt (fun y ↦ t.baseTube (0, y)) t.pt :=
      (continuousOn_univ.1 (t.isKnotTube.contMDiffOn_base.continuousOn.comp
        (f := fun y ↦ ((0 : ℝ × ℂ), y)) (by fun_prop) fun y _ ↦ le_refl (0 : ℝ))).continuousAt
    exact oX.eventually_positive_iff hγ (t.continuousAt_orbitFrame hcc)
      (.of_forall fun y ↦ ⟨rfl, (t.move y (c y) (hc y)).isFixedFrame_orbitFrame⟩)

end TopComb
