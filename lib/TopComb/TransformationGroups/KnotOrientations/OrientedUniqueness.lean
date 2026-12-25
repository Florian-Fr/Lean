module

public import TopComb.TransformationGroups.KnotOrientations.BaseTubeSigns
public import TopComb.TransformationGroups.SmoothKnots.Uniqueness

/-!
# Oriented `O(n)`-knot manifolds over the same oriented pair

G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, Theorem VI.7.2
(p. 335) and p. 337.

* `TopComb.IsKnotOrbitMap.exists_diffeomorph_preserving`: two `O(n)`-knot manifolds over the same
  pair `(X, Σ)` are equivariantly diffeomorphic by a map that induces on `X` a diffeomorphism that
  fixes the points of `Σ` and preserves the orientation of `X`. The last property is not contained
  in `TopComb.IsKnotOrbitMap.exists_diffeomorph`.
-/

@[expose] public section

noncomputable section

open Set Filter Function Matrix MulAction Manifold Topology Module

open scoped ContDiff Manifold ComplexConjugate

namespace TopComb

theorem iff_of_iff_iff_iff {a b c : Prop} (h : (a ↔ b) ↔ (c ↔ b)) : a ↔ c := by tauto

variable {n k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X]
  {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG) [I.Boundaryless]
  [ChartedSpace HG (orthogonalGroup (Fin n) ℝ)] [LieGroup I ∞ (orthogonalGroup (Fin n) ℝ)]
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M] [IsManifold (𝓡 (2 * n + k)) ∞ M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M]
  [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M] {φ : M → X}
  {M' : Type} [TopologicalSpace M'] [T2Space M'] [CompactSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M'] [IsManifold (𝓡 (2 * n + k)) ∞ M']
  [MulAction (orthogonalGroup (Fin n) ℝ) M']
  [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M'] {φ' : M' → X}

omit [T2Space X] [CompactSpace X] [T2Space M] [CompactSpace M] [IsManifold (𝓡 (2 * n + k)) ∞ M]
  [T2Space M'] [CompactSpace M'] [IsManifold (𝓡 (2 * n + k)) ∞ M'] in
/-- Let `g` be a diffeomorphism of `X` that fixes the points of `Σ`, with
`g(κ(p₀, w, y)) = κ'(p₀, c w, y')` near `Σ` for a point `y`, where the change of `κ` and `κ'`
preserves the orientation of the fibre `ℂ` at `y`. Then `g` preserves the orientation of `X`. -/
theorem IsKnotOrbitMap.preservesOrientation_of_rotation [PreconnectedSpace X]
    (hφ : IsKnotOrbitMap n Z φ) (hφ' : IsKnotOrbitMap n Z φ') (hn : 2 ≤ n)
    (oX : OrbitOrientation k X)
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
    [IsManifold (𝓡 k) ∞ N] {τ : FramePair n × N → M} {κ : (ℝ × ℂ) × N → X}
    {N' : Type} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N']
    [IsManifold (𝓡 k) ∞ N'] {τ' : FramePair n × N' → M'} {κ' : (ℝ × ℂ) × N' → X}
    (hτ : IsKnotTube Z φ τ κ) (hτ' : IsKnotTube Z φ' τ' κ') {κi : X → (ℝ × ℂ) × N'}
    (hκs : ContMDiffOn (𝓡∂ (k + 2 + 1)) (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) ∞ κi (κ' '' {p | 0 ≤ p.1.1}))
    (hκi : ∀ q : (ℝ × ℂ) × N', 0 ≤ q.1.1 → κi (κ' q) = q) {y : N}
    {D : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)}
    (hD : HasFDerivWithinAt (fun p : ℝ × ℂ ↦ (κi (κ (p, y))).1) D {p | 0 ≤ p.1} 0)
    (hlt : ‖conjCoeff D‖ < ‖linCoeff D‖) (g : X ≃ₘ⟮𝓡∂ (k + 2 + 1), 𝓡∂ (k + 2 + 1)⟯ X)
    (hgZ : ∀ x ∈ (Subtype.val '' Z : Set X), g x = x) {c : ℂ} (hc : ‖c‖ = 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hκ : ∀ p : ℝ × ℂ, ‖p‖ < ρ → 0 ≤ p.1 → ∃ y', g (κ (p, y)) = κ' ((p.1, c * p.2), y')) :
    PreservesOrientation g oX oX := by
  have : NeZero (3 + k) := ⟨by omega⟩
  have hb := hτ.isBaseTube hφ hn
  have hb' := hτ'.isBaseTube hφ' hn
  have hg : g '' (Subtype.val '' Z) = Subtype.val '' Z :=
    (image_congr hgZ).trans (image_id' _)
  have hφ₁ := hφ.comp_diffeomorph g hg
  have hτ₁ := hτ.comp_diffeomorph g hg
  have hb₁ := hτ₁.isBaseTube hφ₁ hn
  -- The frames of `X` given by the three tubes at a point.
  have hgy : ∀ u, g (κ (0, u)) = κ (0, u) := fun u ↦ hgZ _ (hb.mem_zero u)
  obtain ⟨y', hy'⟩ : κ (0, y) ∈ range fun y' ↦ κ' (0, y') := by
    rw [hb'.range_zero]
    exact hb.mem_zero y
  replace hy' : κ (0, y) = κ' (0, y') := hy'.symm
  let B := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  have hB := B.linearIndependent
  have h1 := hτ.sameSide_baseFrame_iff hτ' hb hb' hy' hκs hκi hD (c := B) (c' := B) hB hB
  have h2 := hτ₁.sameSide_baseFrame_iff hτ' hb₁ hb' ((hgy y).trans hy') hκs hκi
    (D := fibreRotation c) (by
      have h3 : ∀ p : ℝ × ℂ, ‖p‖ < ρ → 0 ≤ p.1 →
          (κi ((g ∘ κ) (p, y))).1 = fibreRotation c p := fun p hp hp0 ↦ by
        obtain ⟨u, hu⟩ := hκ p hp hp0
        exact congrArg Prod.fst ((congrArg κi hu).trans (hκi _ hp0))
      refine (fibreRotation c).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq ?_
        (h3 0 (by rwa [norm_zero]) (le_refl (0 : ℝ)))
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ × ℂ) hρ),
        self_mem_nhdsWithin] with p hp hp0
      exact h3 p (mem_ball_zero_iff.1 hp) hp0) (c := B) (c' := B) hB hB
  have h4 : (baseZeroFrame (g ∘ κ) y B : Fin k → EuclideanSpace ℝ (Fin (k + 2 + 1))) =
      baseZeroFrame κ y B := funext fun i ↦ by
    refine (hb₁.baseZeroFrame_eq y B i).trans (Eq.trans ?_ (hb.baseZeroFrame_eq y B i).symm)
    exact congrArg (fun F : N → X ↦ (mfderiv (𝓡 k) (𝓡∂ (k + 2 + 1)) F y (B i) :
      EuclideanSpace ℝ (Fin (k + 2 + 1)))) (funext hgy)
  rw [h4] at h2
  let t : KnotTubePoint n Z φ := ⟨N, τ, κ, hτ, y, B, hB⟩
  let t₁ : KnotTubePoint n Z (g ∘ φ) := ⟨N, τ, g ∘ κ, hτ₁, y, B, hB⟩
  let t' : KnotTubePoint n Z φ' := ⟨N', τ', κ', hτ', y', B, hB⟩
  have h5 := (oX.positive_iff_positive_iff hy' rfl t.isFixedFrame_orbitFrame
    t'.isFixedFrame_orbitFrame).trans h1
  have h6 := (oX.positive_iff_positive_iff ((hgy y).trans hy') rfl t₁.isFixedFrame_orbitFrame
    t'.isFixedFrame_orbitFrame).trans h2
  refine preservesOrientation_of_positive_iff g t.isFixedFrame_orbitFrame ?_
  rw [← funext (t.baseFrame_comp g)]
  have h8 : (oX.Positive t.basePoint t.orbitFrame ↔ oX.Positive t'.basePoint t'.orbitFrame) ↔
      (oX.Positive t₁.basePoint t₁.orbitFrame ↔ oX.Positive t'.basePoint t'.orbitFrame) :=
    h5.trans ((iff_congr (iff_of_true hlt (norm_conjCoeff_fibreRotation_lt hc)) Iff.rfl).trans
      h6.symm)
  exact iff_of_iff_iff_iff h8

include I

/-- **Knot manifolds whose base tubes agree up to a rotation.** If near `Σ`
`κ(p₀, w, y) = κ'(p₀, c(y) w, y')`, there is an equivariant diffeomorphism `f` with
`φ' f = φ`. Here the induced map of `X` is the identity;
`TopComb.IsKnotOrbitMap.exists_diffeomorph_of_rotation` does not specify it. -/
theorem IsKnotOrbitMap.exists_diffeomorph_over (hφ : IsKnotOrbitMap n Z φ)
    (hφ' : IsKnotOrbitMap n Z φ') (h : IsKnotPair Z) (hk : k ≠ 0) (hn : 2 ≤ n)
    {N : Type} [TopologicalSpace N] [CompactSpace N] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] {τ : FramePair n × N → M} {κ : (ℝ × ℂ) × N → X}
    {N' : Type} [TopologicalSpace N'] [Nonempty N'] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N']
    {τ' : FramePair n × N' → M'} {κ' : (ℝ × ℂ) × N' → X} (hτ : IsKnotTube Z φ τ κ)
    (hτ' : IsKnotTube Z φ' τ' κ') {c : N → ℂ} {r : ℝ} (hc : ContMDiff (𝓡 k) 𝓘(ℝ, ℂ) ∞ c)
    (hc1 : ∀ y, ‖c y‖ = 1) (hr : 0 < r) (hκ : ∀ (p : ℝ × ℂ) (y : N), ‖p‖ < r → 0 ≤ p.1 →
      ∃ y', κ (p, y) = κ' ((p.1, c y * p.2), y')) :
    ∃ f : M ≃ₘ⟮𝓡 (2 * n + k), 𝓡 (2 * n + k)⟯ M',
      (∀ (g : orthogonalGroup (Fin n) ℝ) p, f (g • p) = g • f p) ∧ ∀ p, φ' (f p) = φ p := by
  obtain ⟨u, hu⟩ := hφ.exists_isHomeoOver I hφ' h hk hn
  obtain ⟨u', A, hu', hA, hZA, huA, v, hv, hvu⟩ := hτ.exists_isMapOver_near hτ'
    hφ.toIsOrbitMap hφ'.toIsOrbitMap hn hu.toIsMapOver hc hc1 hr hκ
  have hu₁ := hu.of_isMapOver I (𝓡 (2 * n + k)) hφ.toIsOrbitMap hφ'.toIsOrbitMap hu'
  refine hφ.exists_diffeomorph_of_near I hφ' h.isClosed hn hu₁ hA hZA huA fun v' hv' ↦ ?_
  obtain ⟨v₁, -, hv₁, hv₂⟩ := hu₁.exists_inverse
  refine hv.congr fun x hx ↦ ?_
  have h1 : v' x = v₁ x := by rw [← hv₂ x, hv', hv₂]
  have h2 : φ (v₁ x) ∈ A := by
    have h3 := hu₁.comp_eq (v₁ x)
    rw [hv₂] at h3
    exact h3 ▸ hx
  have h3 := hvu _ h2
  rw [hv₂] at h3
  rw [h1, h3]

/-- The case in which the change of the base tubes preserves the orientation of the fibres `ℂ`. -/
theorem IsKnotOrbitMap.exists_diffeomorph_preserving_of_lt (hφ : IsKnotOrbitMap n Z φ)
    (hφ' : IsKnotOrbitMap n Z φ') (h : IsKnotPair Z) (hk : k ≠ 0) (hn : 2 ≤ n)
    (oX : OrbitOrientation k X)
    {N : Type} [TopologicalSpace N] [CompactSpace N] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] [IsManifold (𝓡 k) ∞ N]
    {τ : FramePair n × N → M} {κ : (ℝ × ℂ) × N → X}
    {N' : Type} [TopologicalSpace N'] [Nonempty N'] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N']
    [IsManifold (𝓡 k) ∞ N'] {τ' : FramePair n × N' → M'} {κ' : (ℝ × ℂ) × N' → X}
    (hτ : IsKnotTube Z φ τ κ) (hτ' : IsKnotTube Z φ' τ' κ') {κi : X → (ℝ × ℂ) × N'}
    (hκs : ContMDiffOn (𝓡∂ (k + 2 + 1)) (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) ∞ κi (κ' '' {p | 0 ≤ p.1.1}))
    (hκi : ∀ q : (ℝ × ℂ) × N', 0 ≤ q.1.1 → κi (κ' q) = q)
    {Ψ : (ℝ × ℂ) × N → ℝ × ℂ} (hΨ : ContMDiff (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) 𝓘(ℝ, ℝ × ℂ) ∞ Ψ) {r : ℝ}
    (hr : 0 < r) (hΨκ : ∀ p y, ‖p‖ < r → 0 ≤ p.1 → Ψ (p, y) = (κi (κ (p, y))).1)
    (hmem : ∀ (p : ℝ × ℂ) (y : N), ‖p‖ < r → 0 ≤ p.1 → κ (p, y) ∈ κ' '' {q | 0 ≤ q.1.1})
    (hlt : ∀ y, ‖conjCoeff (fderiv ℝ (fun p ↦ Ψ (p, y)) 0)‖ <
      ‖linCoeff (fderiv ℝ (fun p ↦ Ψ (p, y)) 0)‖) :
    ∃ f : M ≃ₘ⟮𝓡 (2 * n + k), 𝓡 (2 * n + k)⟯ M',
      (∀ (g : orthogonalGroup (Fin n) ℝ) p, f (g • p) = g • f p) ∧
      ∃ g : X ≃ₘ⟮𝓡∂ (k + 2 + 1), 𝓡∂ (k + 2 + 1)⟯ X,
        (∀ x ∈ (Subtype.val '' Z : Set X), g x = x) ∧ (∀ p, φ' (f p) = g (φ p)) ∧
          PreservesOrientation g oX oX := by
  have hb := hτ.isBaseTube hφ hn
  have hb' := hτ'.isBaseTube hφ' hn
  obtain ⟨g, c, ρ, hgZ, hc, hc1, hρ, hκ⟩ := hb.agreesUpToRotation hb' hκi hΨ hr hΨκ hmem hlt
  have hg : g '' (Subtype.val '' Z) = Subtype.val '' Z :=
    (image_congr hgZ).trans (image_id' _)
  have hφ₁ := hφ.comp_diffeomorph g hg
  have hτ₁ := hτ.comp_diffeomorph g hg
  have := h.contractible
  obtain ⟨f, hf, hfφ⟩ := hφ₁.exists_diffeomorph_over I hφ' h hk hn hτ₁ hτ' hc hc1 hρ hκ
  refine ⟨f, hf, g, hgZ, hfφ, ?_⟩
  obtain ⟨y⟩ : Nonempty N := inferInstance
  refine hφ.preservesOrientation_of_rotation hφ' hn oX hτ hτ' hκs hκi (y := y) ?_ (hlt y) g hgZ
    (hc1 y) hρ fun p ↦ hκ p y
  refine (((hΨ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)
    0).hasFDerivAt.hasFDerivWithinAt).congr_of_eventuallyEq ?_
      (hΨκ 0 y (by rwa [norm_zero]) (le_refl (0 : ℝ))).symm
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ × ℂ) hr),
    self_mem_nhdsWithin] with p hp hp0
  exact (hΨκ p y (mem_ball_zero_iff.1 hp) hp0).symm

/-- **Uniqueness of knot manifolds over an oriented pair** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem VI.7.2 (p. 335) and p. 337). Two `O(n)`-knot manifolds over the pair
`(X, Σ)` are equivariantly diffeomorphic by a diffeomorphism that induces on `X` a diffeomorphism
that fixes the points of `Σ` and preserves the orientation of `X`. -/
theorem IsKnotOrbitMap.exists_diffeomorph_preserving (hφ : IsKnotOrbitMap n Z φ)
    (hφ' : IsKnotOrbitMap n Z φ') (h : IsKnotPair Z) (hk : k ≠ 0) (hn : 2 ≤ n)
    (oX : OrbitOrientation k X) :
    ∃ f : M ≃ₘ⟮𝓡 (2 * n + k), 𝓡 (2 * n + k)⟯ M',
      (∀ (g : orthogonalGroup (Fin n) ℝ) p, f (g • p) = g • f p) ∧
      ∃ g : X ≃ₘ⟮𝓡∂ (k + 2 + 1), 𝓡∂ (k + 2 + 1)⟯ X,
        (∀ x ∈ (Subtype.val '' Z : Set X), g x = x) ∧ (∀ p, φ' (f p) = g (φ p)) ∧
          PreservesOrientation g oX oX := by
  obtain ⟨N, _, _, _, τ, κ, hτ⟩ := hφ.exists_tube
  obtain ⟨N', _, _, _, τ', κ', hτ'⟩ := hφ'.exists_tube
  have hb := hτ.isBaseTube hφ hn
  have hb' := hτ'.isBaseTube hφ' hn
  have hZc : IsCompact (Subtype.val '' Z : Set X) :=
    (((𝓡∂ (k + 2 + 1)).isClosed_boundary_of_finiteDimensional
      (M := X)).isClosedEmbedding_subtypeVal.isClosedMap _ h.isClosed).isCompact
  have hZ : IsConnected (Subtype.val '' Z : Set X) :=
    h.connected.image _ continuous_subtype_val.continuousOn
  have := hb.compactSpace hZc
  have := hb.connectedSpace hZ
  have := hb'.connectedSpace hZ
  have := hb.t2Space
  -- The change of the base tubes.
  obtain ⟨κi, hκi, hκκ⟩ := hb'.exists_inverse
  obtain ⟨r, hr, hmem⟩ := hb.exists_mem_image hb'
  obtain ⟨Ψ, hΨ, hΨκ⟩ := exists_contMDiff_extension_halfSpace (J := 𝓡 k)
    (f := fun q : (ℝ × ℂ) × N ↦ (κi (κ q)).1) (half_lt_self hr) (by
      refine contMDiff_fst.comp_contMDiffOn (hκi.comp (hb.contMDiffOn.mono fun q hq ↦ hq.2) ?_)
      exact fun q hq ↦ hmem q.1 q.2 hq.1 hq.2)
  have hr2 := half_pos hr
  replace hΨκ : ∀ p y, ‖p‖ < r / 2 → 0 ≤ p.1 → Ψ (p, y) = (κi (κ (p, y))).1 := fun p y hp ↦
    hΨκ p y hp.le
  replace hmem : ∀ (p : ℝ × ℂ) (y : N), ‖p‖ < r / 2 → 0 ≤ p.1 →
      κ (p, y) ∈ κ' '' {q | 0 ≤ q.1.1} := fun p y hp ↦ hmem p y (hp.trans (half_lt_self hr))
  let D : N → (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) := fun y ↦ fderiv ℝ (fun p ↦ Ψ (p, y)) 0
  have hDs : ContMDiff (𝓡 k) 𝓘(ℝ, (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) ∞ D := fun y ↦
    ContMDiffAt.comp y (contMDiffAt_fderiv_fst (hΨ (0, y)))
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have hd : ∀ y, HasFDerivAt (fun p ↦ Ψ (p, y)) (D y) 0 := fun y ↦
    ((hΨ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)
      0).hasFDerivAt
  have hne : ∀ y, ‖linCoeff (D y)‖ ≠ ‖conjCoeff (D y)‖ := fun y ↦ by
    have hinj : Injective (D y) := LinearMap.injective_iff_surjective.2
      (hb.surjective_fderiv hb' hκκ hΨ hr2 hΨκ y)
    refine norm_ne_norm_of_injective fun w hw ↦ ?_
    rw [← snd_eq_linCoeff_add_conjCoeff] at hw
    exact congrArg Prod.snd (hinj ((Prod.ext (fst_fderiv_eq_zero (hd y) hr2 (fun w hw ↦
      hb.fst_change_eq_zero hb' hκκ hΨκ hmem w y hw) w) hw).trans (map_zero (D y)).symm))
  -- The sign of the change is constant.
  have hα : Continuous fun y ↦ ‖linCoeff (D y)‖ := by
    have := hDs.continuous
    unfold linCoeff
    fun_prop
  have hβ : Continuous fun y ↦ ‖conjCoeff (D y)‖ := by
    have := hDs.continuous
    unfold conjCoeff
    fun_prop
  have hcl : IsClopen {y | ‖conjCoeff (D y)‖ < ‖linCoeff (D y)‖} := by
    refine ⟨?_, isOpen_lt hβ hα⟩
    rw [show {y | ‖conjCoeff (D y)‖ < ‖linCoeff (D y)‖} =
      {y | ‖conjCoeff (D y)‖ ≤ ‖linCoeff (D y)‖} from
        Set.ext fun y ↦ (lt_iff_le_and_ne.trans (and_iff_left (hne y).symm) :)]
    exact isClosed_le hβ hα
  rcases isClopen_iff.1 hcl with h0 | h0
  · let C : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
    have hCC : ∀ p, C (C p) = p := fun p ↦ Prod.ext rfl (Complex.conj_conj p.2)
    refine hφ.exists_diffeomorph_preserving_of_lt I hφ' h hk hn oX hτ (hτ'.comp_conj hb')
      (κi := fun x ↦ (C (κi x).1, (κi x).2)) (Ψ := fun q ↦ C (Ψ q)) ?_ (fun q hq ↦ ?_)
      (C.contDiff.contMDiff.comp hΨ) hr2 (fun p y hp hp0 ↦ congrArg C (hΨκ p y hp hp0))
      (fun p y hp hp0 ↦ ?_) fun y ↦ ?_
    · refine ((C.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).comp_contMDiffOn
        (hκi.mono ?_)
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨(C q.1, q.2), hq, rfl⟩
    · change (C (κi (κ' (C q.1, q.2))).1, (κi (κ' (C q.1, q.2))).2) = q
      rw [hκκ (C q.1, q.2) hq, hCC]
    · obtain ⟨q, hq, hqy⟩ := hmem p y hp hp0
      refine ⟨(C q.1, q.2), hq, ?_⟩
      change κ' (C (C q.1), q.2) = _
      rw [hCC, ← hqy]
    · rw [show fderiv ℝ (fun p ↦ C (Ψ (p, y))) 0 = C.comp (D y) from
        (C.hasFDerivAt.comp (0 : ℝ × ℂ) (hd y)).fderiv]
      have h2 : linCoeff (C.comp (D y)) = conj (conjCoeff (D y)) := by
        change (conj (D y (0, 1)).2 - Complex.I * conj (D y (0, Complex.I)).2) / 2 = conj (_ / 2)
        rw [map_div₀, map_add, map_mul, Complex.conj_I, map_ofNat]
        ring
      have h3 : conjCoeff (C.comp (D y)) = conj (linCoeff (D y)) := by
        change (conj (D y (0, 1)).2 + Complex.I * conj (D y (0, Complex.I)).2) / 2 = conj (_ / 2)
        rw [map_div₀, map_sub, map_mul, Complex.conj_I, map_ofNat]
        ring
      rw [h2, h3, RCLike.norm_conj, RCLike.norm_conj]
      exact lt_of_le_of_ne (not_lt.1 fun h1 ↦ notMem_empty y (h0 ▸ h1)) (hne y)
  · exact hφ.exists_diffeomorph_preserving_of_lt I hφ' h hk hn oX hτ hτ' hκi hκκ hΨ hr2 hΨκ hmem
      fun y ↦ eq_univ_iff_forall.1 h0 y

end TopComb
