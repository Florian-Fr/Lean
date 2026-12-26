module

public import TopComb.FixedSetClosing.EndSums
public import TopComb.MiddleDimension.LevelManifold
public import TopComb.TransformationGroups.HomotopySphereInvolutions.SumFixedPoints
public import TopComb.TransformationGroups.InvolutionOrder.SumsInvolutions

@[expose] public section

/-!
# The fixed set of a smooth involution as a manifold

* `TopComb.FixedSetClosing.exists_fixedStructure`: the fixed set of a smooth involution, if it has
  the same dimension `d` at all points, is a smoothly embedded manifold of dimension `d`;
* `TopComb.FixedSetClosing.isLocalDiffeomorphAt_restrict`: local diffeomorphisms restrict to local
  diffeomorphisms of embedded manifolds;
* `TopComb.FixedSetClosing.exists_isSumGluing_fixed`: the fixed set of a connected sum of
  involutions is the connected sum of the fixed sets, as a smooth manifold (Bredon, *Introduction to
  Compact Transformation Groups*, p. 338).
-/

noncomputable section

open Set Function Filter Topology Manifold TauCeti Module

open scoped ContDiff Manifold

namespace TopComb.FixedSetClosing

open TopComb.SphereInvolution TopComb.MiddleDimension

section Structure

variable {F H M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : M → M} {d : ℕ}

/-- **The fixed set of a smooth involution** of a manifold is a smoothly embedded manifold of
dimension `d`, if the tangent space of the fixed set has dimension `d` at each point. -/
theorem exists_fixedStructure (hT : Involutive T) (hs : ContMDiff I I ∞ T)
    (hd : ∀ x, T x = x → ∃ b : Fin d → TangentSpace I x, IsFixedFrame I T x b) :
    ∃ _ : ChartedSpace (Euc d) {x | T x = x}, IsManifold (𝓡 d) ∞ {x | T x = x} ∧
      IsSmoothlyEmbedded (Euc d) I (Subtype.val : {x | T x = x} → M) := by
  refine exists_chartedSpace_of_isSubmanifoldAt fun x hx ↦ ?_
  have := FiniteDimensional.completeSpace ℝ F
  obtain ⟨ε, h1, h2, h3, h4, h5, -⟩ := exists_linearizing_chart hT hs hx
  obtain ⟨b, hb, hb'⟩ := hd x hx
  let L : Submodule ℝ F := LinearMap.eqLocus (mfderiv I I T x : F →L[ℝ] F).toLinearMap .id
  refine ⟨ε, L, ?_, ?_, ?_⟩
  · let Φ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞ :=
      ⟨ε.toPartialEquiv, ε.open_source, ε.open_target, h3, h4⟩
    exact Φ.isLocalDiffeomorphAt I 𝓘(ℝ, F) ∞ h1
  · have h6 : Submodule.span ℝ (range b) = (L : Submodule ℝ F) := Submodule.ext fun v ↦ hb' v
    have h7 := finrank_span_eq_card (R := ℝ) (M := F) hb
    rw [Fintype.card_fin] at h7
    exact (congrArg (fun W : Submodule ℝ F ↦ finrank ℝ W) h6).symm.trans h7
  · filter_upwards [ε.open_source.mem_nhds h1] with z hz
    obtain ⟨h6, h7⟩ := h5 z hz
    change T z = z ↔ (mfderiv I I T x (ε z) : F) = ε z
    rw [← h7]
    exact ⟨fun h ↦ congrArg ε h, fun h ↦ ε.injOn h6 hz h⟩

end Structure

/-- **Local diffeomorphisms of embedded manifolds.** Let `i : X → M` be an immersion at `x`, let `Y`
be smoothly embedded in `N`, and let `G : M → N` be a local diffeomorphism at `i(x)`. A map
`g : X → Y` that is given by `G` near `x` is a local diffeomorphism at `x`, if `X` and `Y` have the
same dimension. -/
theorem isLocalDiffeomorphAt_restrict {F F' H' H K M N X : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup K]
    [NormedSpace ℝ K] [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ F H} {I' : ModelWithCorners ℝ F' H'}
    [FiniteDimensional ℝ F']
    {d : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Euc d) Y] [IsManifold (𝓡 d) ∞ Y]
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace K N]
    [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X] [I'.Boundaryless]
    (hd : finrank ℝ F' = d) {i : X → M} (hi : ContMDiff I' I ∞ i) {x : X}
    (hi' : Injective (mfderiv I' I i x)) {jY : Y → N} (hj : IsSmoothlyEmbedded (Euc d) 𝓘(ℝ, K) jY)
    {G : M → N} (hG : IsLocalDiffeomorphAt I 𝓘(ℝ, K) ∞ G (i x)) {g : X → Y}
    (h : jY ∘ g =ᶠ[𝓝 x] G ∘ i) : IsLocalDiffeomorphAt I' (𝓡 d) ∞ g x := by
  have : IsManifold I' 1 X := .of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 d) 1 Y := .of_le (n := ∞) (by simp)
  have h1 : ∀ᶠ y in 𝓝 x, ContMDiffAt I' (𝓡 d) ∞ g y := by
    filter_upwards [h.eventuallyEq_nhds, (hi.continuous.tendsto x).eventually hG.eventually]
      with y h2 h3
    exact hj.contMDiffAt_iff.2 ((h3.contMDiffAt.comp y (hi y)).congr_of_eventuallyEq h2)
  obtain ⟨s, hs, hso, hxs⟩ := eventually_nhds_iff.1 h1
  refine isLocalDiffeomorphAt_of_injective_mfderiv (s := s)
    (fun y hy ↦ (hs y hy).contMDiffWithinAt) hso hxs
    BoundarylessManifold.isInteriorPoint (by simp) ?_ (by simpa using hd)
  have h2 := mfderiv_comp x (hG.mdifferentiableAt (by simp)) ((hi x).mdifferentiableAt (by simp))
  have h3 := mfderiv_comp x (hj.contMDiff.contMDiffAt.mdifferentiableAt (x := g x) (by simp))
    ((hs x hxs).mdifferentiableAt (by simp))
  have h4 : Injective (mfderiv I' 𝓘(ℝ, K) (G ∘ i) x) := by
    rw [h2]
    have h5 : Injective (mfderiv I 𝓘(ℝ, K) G (i x)) := by
      rw [← hG.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact ContinuousLinearEquiv.injective _
    exact h5.comp hi'
  have h5 : ∀ a : F', (mfderiv I' 𝓘(ℝ, K) (G ∘ i) x a : K) =
      mfderiv (𝓡 d) 𝓘(ℝ, K) jY (g x) (mfderiv I' (𝓡 d) g x a) := fun a ↦
    (congrArg (fun T : F' →L[ℝ] K ↦ T a) h.mfderiv_eq).symm.trans
      (congrArg (fun T : F' →L[ℝ] K ↦ T a) h3)
  exact fun a b hab ↦ h4 ((h5 a).trans ((congrArg (fun v : Euc d ↦
    (mfderiv (𝓡 d) 𝓘(ℝ, K) jY (g x) v : K)) hab).trans (h5 b).symm))

/-! ### Fixed sets of connected sums -/

section Sums

variable {n d : ℕ}

theorem norm_fixedInclusion (hd : d ≤ n) (w : Euc d) : ‖fixedInclusion n d w‖ = ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Fin.sum_univ_add]
  simp [fixedInclusion_apply]

/-- The inclusion of `ℝᵈ` in `ℝⁿ` as a linear map. -/
def fixedInclusionL (n d : ℕ) : Euc d →L[ℝ] Euc n :=
  LinearMap.toContinuousLinearMap
    { toFun := fixedInclusion n d
      map_add' := fun v w ↦ PiLp.ext fun i ↦ by
        rw [PiLp.add_apply, fixedInclusion_apply, fixedInclusion_apply, fixedInclusion_apply]
        split_ifs <;> simp
      map_smul' := fun c v ↦ PiLp.ext fun i ↦ by
        rw [RingHom.id_apply, PiLp.smul_apply, fixedInclusion_apply, fixedInclusion_apply]
        split_ifs <;> simp }

theorem fixedInclusionL_apply (w : Euc d) : fixedInclusionL n d w = fixedInclusion n d w := rfl

theorem injective_fixedInclusion (hd : d ≤ n) : Injective (fixedInclusion n d) := by
  have h := fun w ↦ norm_fixedInclusion hd w
  exact (injective_iff_map_eq_zero (fixedInclusionL n d)).2 fun w hw ↦
    norm_eq_zero.1 ((h w).symm.trans (norm_eq_zero.2 hw))

theorem linInvolution_fixedInclusion (w : Euc d) :
    linInvolution n d (fixedInclusion n d w) = fixedInclusion n d w := PiLp.ext fun i ↦ by
  rw [linInvolution_apply, fixedInclusion_apply]
  split_ifs <;> simp

theorem ballParam_fixedInclusion (hd : d ≤ n) (c w : Euc d) :
    ballParam (fixedInclusion n d c) 1 (fixedInclusion n d w) =
      fixedInclusion n d (ballParam c 1 w) := by
  rw [ballParam_apply _ one_pos, ballParam_apply _ one_pos, norm_fixedInclusion hd,
    ← fixedInclusionL_apply, ← fixedInclusionL_apply, ← fixedInclusionL_apply, map_add, map_smul,
    map_smul]

variable {M N P : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
  [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
  [TopologicalSpace P] [ChartedSpace (Euc n) P] [IsManifold (𝓡 n) ∞ P]
  {A : SmoothInvolution n d M} {B : SmoothInvolution n d N} {C : SmoothInvolution n d P}

/-- The fixed set of an involution of a manifold with orientations. -/
theorem exists_fixedStructure_involution (A : SmoothInvolution n d M) :
    ∃ _ : ChartedSpace (Euc d) {x | A x = x}, IsManifold (𝓡 d) ∞ {x | A x = x} ∧
      IsSmoothlyEmbedded (Euc d) (𝓡 n) (Subtype.val : {x | A x = x} → M) :=
  exists_fixedStructure A.involutive A.contMDiff fun _ hx ↦
    (A.fixedOrientation.exists_positive hx).imp fun _ hb ↦ hb.isFixedFrame

section Charts

variable [ChartedSpace (Euc d) {x | A x = x}] [IsManifold (𝓡 d) ∞ {x | A x = x}]
  (hA : IsSmoothlyEmbedded (Euc d) (𝓡 n) (Subtype.val : {x | A x = x} → M))

include hA

/-- An invariant chart restricts to a local diffeomorphism of `ℝᵈ` and the fixed set. -/
theorem isLocalDiffeomorph_of_isPositiveChart (hd : d ≤ n) {φ : Euc n → M}
    (hφ : A.IsPositiveChart φ) {ε : Euc d → {x | A x = x}}
    (hε : ∀ w, (ε w : M) = φ (fixedInclusion n d w)) : IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ ε := by
  intro w
  refine isLocalDiffeomorphAt_restrict (I := 𝓡 n) (K := Euc n) (by simp)
    (i := fixedInclusionL n d) (fixedInclusionL n d).contMDiff ?_ hA (hφ.isLocalDiffeomorph _)
    (.of_forall hε)
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  exact injective_fixedInclusion hd

/-- An equivariant local diffeomorphism restricts to a local diffeomorphism of the fixed sets. -/
theorem isLocalDiffeomorphAt_of_eq [ChartedSpace (Euc d) {x | C x = x}]
    [IsManifold (𝓡 d) ∞ {x | C x = x}]
    (hC : IsSmoothlyEmbedded (Euc d) (𝓡 n) (Subtype.val : {x | C x = x} → P)) {j : M → P}
    {l : {x | A x = x} → {x | C x = x}} {x : {x | A x = x}}
    (hj : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ j x) (hl : ∀ᶠ y in 𝓝 x, (l y : P) = j y) :
    IsLocalDiffeomorphAt (𝓡 d) (𝓡 d) ∞ l x :=
  isLocalDiffeomorphAt_restrict (I := 𝓡 n) (K := Euc n) (by simp) hA.contMDiff
    (injective_mfderiv_level hA x) hC hj hl

end Charts

/-- **The fixed set of a connected sum of involutions** is the connected sum of the fixed sets, as a
smooth manifold (Bredon, *Introduction to Compact Transformation Groups*, p. 338). -/
theorem exists_isSumGluing_fixed [T2Space M] [T2Space N]
    [ChartedSpace (Euc d) {x | A x = x}] [IsManifold (𝓡 d) ∞ {x | A x = x}]
    [ChartedSpace (Euc d) {x | B x = x}] [IsManifold (𝓡 d) ∞ {x | B x = x}]
    [ChartedSpace (Euc d) {x | C x = x}] [IsManifold (𝓡 d) ∞ {x | C x = x}]
    (hA : IsSmoothlyEmbedded (Euc d) (𝓡 n) (Subtype.val : {x | A x = x} → M))
    (hB : IsSmoothlyEmbedded (Euc d) (𝓡 n) (Subtype.val : {x | B x = x} → N))
    (hC : IsSmoothlyEmbedded (Euc d) (𝓡 n) (Subtype.val : {x | C x = x} → P)) (hd0 : d ≠ 0)
    (hd : d ≤ n) {φ₁ : Euc n → M} {φ₂ : Euc n → N} {j₁ : M → P} {j₂ : N → P}
    (h : A.IsSumAlong B C φ₁ φ₂ j₁ j₂) :
    ∃ (e₁ : Euc d → {x | A x = x}) (e₂ : Euc d → {x | B x = x})
      (l₁ : {x | A x = x} → {x | C x = x}) (l₂ : {x | B x = x} → {x | C x = x}),
      (∀ w, (e₁ w : M) = φ₁ (fixedInclusion n d w)) ∧
      (∀ w, (e₂ w : N) = φ₂ (fixedInclusion n d w)) ∧
      (∀ y, y ≠ e₂ 0 → (l₂ y : P) = j₂ y) ∧ IsSumGluing e₁ e₂ l₁ l₂ := by
  obtain ⟨e₁, e₂, l₁, l₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h.exists_fixed hd0 hd
  have hz : fixedInclusion n d 0 = 0 := (fixedInclusionL n d).map_zero
  refine ⟨e₁, e₂, l₁, l₂, h1, h2, h4, isLocalDiffeomorph_of_isPositiveChart hA hd h.chart₁ h1,
    isLocalDiffeomorph_of_isPositiveChart hB hd h.chart₂ h2, h5.injective, h6.injective,
    fun x hx ↦ ?_, fun x hx ↦ ?_, injOn_iff_injective.2 h7.injective,
    injOn_iff_injective.2 h8.injective, h9, h10, h11⟩
  · refine isLocalDiffeomorphAt_of_eq hA hC (h.emb₁.isLocalDiffeomorphAt x fun h' ↦ hx
      (Subtype.ext (h'.trans (by rw [h1, hz])))) ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy using h3 y hy
  · refine isLocalDiffeomorphAt_of_eq hB hC (h.emb₂.isLocalDiffeomorphAt x fun h' ↦ hx
      (Subtype.ext (h'.trans (by rw [h2, hz])))) ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy using h4 y hy

end Sums

end TopComb.FixedSetClosing
