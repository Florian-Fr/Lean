module

public import TopComb.TransformationGroups.SmoothKnots.TubeComparison
public import TopComb.TransformationGroups.SmoothKnots.NearFixedPoints
public import TopComb.TransformationGroups.SmoothKnots.SpecialPart

/-!
# The pair of a knot manifold is well defined

The differentiable structure of `M/G` near `M^G` is defined in G. E. Bredon, *Introduction to
Compact Transformation Groups*, Academic Press, 1972, p. 334, by means of a tubular neighbourhood
of `M^G`. Up to a diffeomorphism the pair `(X, Σ)` does not depend on the choice.

* `TopComb.IsKnotOrbitMap.comp_equivariant`: transport along equivariant diffeomorphisms;
* `TopComb.IsKnotOrbitMap.exists_diffeomorph_pair`: if `M` lies over `(X, Σ)` and over `(X', Σ')`,
  then these pairs are diffeomorphic.
-/

@[expose] public section

noncomputable section

open Set Function Matrix MulAction Manifold Topology Filter TauCeti TopologicalSpace

open scoped ContDiff Manifold ComplexConjugate

namespace TopComb

section Transport

variable {n k : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X]
  {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M] {φ : M → X}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M']
  [MulAction (orthogonalGroup (Fin n) ℝ) M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  {τ : FramePair n × N → M} {κ : (ℝ × ℂ) × N → X}

/-- Transport of tubes along an equivariant diffeomorphism. -/
theorem IsKnotTube.comp_equivariant (h : IsKnotTube Z φ τ κ)
    (E : M' ≃ₘ⟮𝓡 (2 * n + k), 𝓡 (2 * n + k)⟯ M)
    (hE : ∀ (g : orthogonalGroup (Fin n) ℝ) x, E (g • x) = g • E x) :
    IsKnotTube Z (φ ∘ E) (E.symm ∘ τ) κ := by
  refine ⟨fun q ↦ IsLocalDiffeomorphAt.comp (hg := E.symm.isLocalDiffeomorph _)
    (hf := h.isLocalDiffeomorph q), E.symm.injective.comp h.injective, fun g v y ↦ ?_,
    h.contMDiffOn_base, h.isOpen_base, h.exists_base_inverse, fun v y ↦ ?_, h.range_zero⟩
  · refine E.injective ?_
    change E (E.symm _) = E (g • E.symm _)
    rw [hE, E.apply_symm_apply, E.apply_symm_apply, h.map_smul]
  · change φ (E (E.symm _)) = _
    rw [E.apply_symm_apply, h.proj_eq]

/-- Change of the parameter manifold of a tube. -/
theorem IsKnotTube.reparam (h : IsKnotTube Z φ τ κ) {N' : Type*} [TopologicalSpace N']
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N'] (j : N' ≃ₘ⟮𝓡 k, 𝓡 k⟯ N) :
    IsKnotTube Z φ (fun q : FramePair n × N' ↦ τ (q.1, j q.2)) fun q ↦ κ (q.1, j q.2) := by
  let e : (FramePair n × N') ≃ₘ⟮𝓘(ℝ, FramePair n).prod (𝓡 k), 𝓘(ℝ, FramePair n).prod (𝓡 k)⟯
      (FramePair n × N) := (Diffeomorph.refl 𝓘(ℝ, FramePair n) (FramePair n) ∞).prodCongr j
  have himg : (fun q : (ℝ × ℂ) × N' ↦ κ (q.1, j q.2)) '' {p | 0 ≤ p.1.1} =
      κ '' {p | 0 ≤ p.1.1} := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(q.1, j.symm q.2), hq, congrArg κ (Prod.ext rfl (j.apply_symm_apply _))⟩
  refine ⟨fun q ↦ IsLocalDiffeomorphAt.comp (f := e) (g := τ) (hg := h.isLocalDiffeomorph _)
    (hf := e.isLocalDiffeomorph q), h.injective.comp e.injective, fun g v y ↦ h.map_smul g v _,
    h.contMDiffOn_base.comp (contMDiff_fst.prodMk (j.contMDiff.comp contMDiff_snd)).contMDiffOn
      fun _ hq ↦ hq, by rw [himg]; exact h.isOpen_base, ?_, fun v y ↦ h.proj_eq v _, ?_⟩
  · obtain ⟨κ', hκ', hκκ⟩ := h.exists_base_inverse
    rw [himg]
    refine ⟨fun x ↦ ((κ' x).1, j.symm (κ' x).2), (contMDiff_fst.comp_contMDiffOn hκ').prodMk
      ((j.symm.contMDiff.comp contMDiff_snd).comp_contMDiffOn hκ'), fun p hp ↦ ?_⟩
    beta_reduce
    rw [hκκ (p.1, j p.2) hp]
    exact Prod.ext rfl (j.symm_apply_apply _)
  · rw [← h.range_zero]
    exact j.surjective.range_comp fun y ↦ κ (0, y)

/-- **Transport of the pair along an equivariant diffeomorphism** `E : M' ≅ M`. -/
theorem IsKnotOrbitMap.comp_equivariant (hφ : IsKnotOrbitMap n Z φ)
    (E : M' ≃ₘ⟮𝓡 (2 * n + k), 𝓡 (2 * n + k)⟯ M)
    (hE : ∀ (g : orthogonalGroup (Fin n) ℝ) x, E (g • x) = g • E x) :
    IsKnotOrbitMap n Z (φ ∘ E) := by
  have hinj : Injective E := E.injective
  refine ⟨⟨⟨hφ.isOpenQuotientMap.comp E.toHomeomorph.isOpenQuotientMap, fun x y ↦ ?_⟩, ?_⟩,
    fun p ↦ ?_, ?_⟩
  · refine (hφ.eq_iff _ _).trans (exists_congr fun g ↦ ?_)
    change g • E y = E x ↔ g • y = x
    rw [← hE, hinj.eq_iff]
  · intro U hU hUZ f
    refine (hφ.smooth_iff U hU hUZ f).trans
      ⟨fun h ↦ h.comp E.contMDiff_toFun.contMDiffOn fun x hx ↦ hx, fun h ↦ ?_⟩
    have h2 := h.comp (s := φ ⁻¹' U) (t := (φ ∘ E) ⁻¹' U) E.contMDiff_invFun.contMDiffOn
      fun x hx ↦ by
        change φ (E (E.symm x)) ∈ U
        rwa [E.apply_symm_apply]
    refine h2.congr fun x _ ↦ ?_
    change f (φ x) = f (φ (E (E.symm x)))
    rw [E.apply_symm_apply]
  · rw [Function.comp_apply, ← hφ.orbitTypeOf_eq]
    refine congrArg OrbitType.mk (Subgroup.ext fun g ↦ ?_)
    rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hE, hinj.eq_iff]
  · obtain ⟨N, i₁, i₂, i₃, τ, κ, h⟩ := hφ.exists_tube
    exact ⟨N, i₁, i₂, i₃, _, κ, h.comp_equivariant E hE⟩

end Transport

section ZeroSection

variable {n k : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X]
  {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)}
  {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X']
  {Z' : Set ((𝓡∂ (k + 2 + 1)).boundary X')}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M] {φ : M → X} {φ' : M → X'}

/-- The zero section of a tube is mapped onto the fixed point set. -/
theorem IsKnotTube.range_zero_section {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] {τ : FramePair n × N → M} {κ : (ℝ × ℂ) × N → X}
    (h : IsKnotTube Z φ τ κ) (hφ : IsKnotOrbitMap n Z φ) (hn : 2 ≤ n) :
    range (fun y ↦ τ (0, y)) = fixedPoints (orthogonalGroup (Fin n) ℝ) M := by
  have h0 : ∀ y, τ (0, y) ∈ fixedPoints (orthogonalGroup (Fin n) ℝ) M := fun y g ↦ by
    rw [← h.map_smul, smul_zero]
  refine Subset.antisymm (by rintro _ ⟨y, rfl⟩; exact h0 y) fun p hp ↦ ?_
  have h1 := (hφ.mem_fixedPoints_iff hn p).1 hp
  rw [← h.range_zero] at h1
  obtain ⟨y, hy⟩ := h1
  have h2 : φ p = φ (τ (0, y)) := by
    rw [h.proj_eq, gramTheta_eq_zero_iff.2 rfl]
    exact hy.symm
  obtain ⟨g, hg⟩ := (hφ.eq_iff _ _).1 h2
  exact ⟨y, (h0 y g).symm.trans hg⟩

/-- Two tubes of the fixed point set, with parameter manifolds `N` and `N'`: there is a
diffeomorphism `j : N ≅ N'` with `τ'(0, j(y)) = τ(0, y)`. -/
theorem IsKnotTube.exists_param {N : Type*} [TopologicalSpace N] [Nonempty N]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] {τ : FramePair n × N → M} {κ : (ℝ × ℂ) × N → X}
    {N' : Type*} [TopologicalSpace N'] [Nonempty N'] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N']
    {τ' : FramePair n × N' → M} {κ' : (ℝ × ℂ) × N' → X'} (h : IsKnotTube Z φ τ κ)
    (h' : IsKnotTube Z' φ' τ' κ')
    (hr : range (fun y ↦ τ (0, y)) = range fun y ↦ τ' (0, y)) :
    ∃ j : N ≃ₘ⟮𝓡 k, 𝓡 k⟯ N', ∀ y, τ' (0, j y) = τ (0, y) := by
  obtain ⟨τi, hττ, hτi⟩ := h.isLocalDiffeomorph.exists_leftInverse h.injective
  obtain ⟨τi', hττ', hτi'⟩ := h'.isLocalDiffeomorph.exists_leftInverse h'.injective
  let j : N → N' := fun y ↦ (τi' (τ (0, y))).2
  let ji : N' → N := fun y ↦ (τi (τ' (0, y))).2
  have hj : ∀ y, τ' (0, j y) = τ (0, y) := fun y ↦ by
    obtain ⟨y', hy'⟩ : τ (0, y) ∈ range fun y ↦ τ' (0, y) := hr ▸ mem_range_self y
    change τ' (0, (τi' (τ (0, y))).2) = _
    rw [← hy', hττ']
  have hji : ∀ y, τ (0, ji y) = τ' (0, y) := fun y ↦ by
    obtain ⟨y', hy'⟩ : τ' (0, y) ∈ range fun y ↦ τ (0, y) := hr ▸ mem_range_self y
    change τ (0, (τi (τ' (0, y))).2) = _
    rw [← hy', hττ]
  have h1 : ContMDiff (𝓡 k) (𝓡 (2 * n + k)) ∞ fun y ↦ τ (0, y) :=
    h.isLocalDiffeomorph.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have h2 : ContMDiff (𝓡 k) (𝓡 (2 * n + k)) ∞ fun y ↦ τ' (0, y) :=
    h'.isLocalDiffeomorph.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  exact ⟨{
    toFun := j
    invFun := ji
    left_inv := fun y ↦ congrArg Prod.snd (h.injective ((hji (j y)).trans (hj y)))
    right_inv := fun y ↦ congrArg Prod.snd (h'.injective ((hj (ji y)).trans (hji y)))
    contMDiff_toFun := contMDiff_snd.comp (hτi'.comp_contMDiff h1 fun y ↦ ⟨_, hj y⟩)
    contMDiff_invFun := contMDiff_snd.comp (hτi.comp_contMDiff h2 fun y ↦ ⟨_, hji y⟩) }, hj⟩

end ZeroSection

section Smooth

variable {n k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X]
  {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)}
  {X' : Type} [TopologicalSpace X'] [T2Space X']
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X'] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X']
  {Z' : Set ((𝓡∂ (k + 2 + 1)).boundary X')}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M]
  [IsManifold (𝓡 (2 * n + k)) ∞ M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
  {φ : M → X} {φ' : M → X'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  {τ τ' : FramePair n × N → M} {κ : (ℝ × ℂ) × N → X} {κ' : (ℝ × ℂ) × N → X'}

omit [T2Space X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X] [T2Space X']
  [IsManifold (𝓡 (2 * n + k)) ∞ M] in
/-- **Smoothness of the comparison map** `h : X → X'`, `h ∘ φ = φ'`, for two pairs of the same knot
manifold, if the two tubes differ by equivariant isometries of the fibres. -/
theorem IsKnotOrbitMap.contMDiff_of_comp_eq (hφ : IsKnotOrbitMap n Z φ)
    (hφ' : IsKnotOrbitMap n Z' φ') (hn : 2 ≤ n) (hZ : IsClosed (Subtype.val '' Z : Set X))
    (hZ' : IsClosed (Subtype.val '' Z' : Set X')) (hτ : IsKnotTube Z φ τ κ)
    (hτ' : IsKnotTube Z' φ' τ' κ') {a b : N → ℂ} (ha : ContMDiff (𝓡 k) 𝓘(ℝ, ℂ) ∞ a)
    (hb : ContMDiff (𝓡 k) 𝓘(ℝ, ℂ) ∞ b)
    (hab : ∀ y, Complex.normSq (a y) + Complex.normSq (b y) = 1) (hab' : ∀ y, a y * b y = 0)
    (hττ : ∀ z y, ‖gramTheta z‖ ≤ 1 → τ (z, y) = τ' (frameRight (a y) (b y) z, y)) {h : X → X'}
    (hh : ∀ p, h (φ p) = φ' p) : ContMDiff (𝓡∂ (k + 2 + 1)) (𝓡∂ (k + 2 + 1)) ∞ h := by
  intro x
  by_cases hx : x ∈ (Subtype.val '' Z : Set X)
  · obtain ⟨κi, hκi, hκκ⟩ := hτ.exists_base_inverse
    have hnear : ∀ p y, 0 ≤ p.1 → ‖p‖ ≤ 1 → h (κ (p, y)) = κ' (planeTurn (a y) (b y) p, y) := by
      intro p y hp hp1
      obtain ⟨z, rfl⟩ := exists_gramTheta_eq hn hp
      rw [← hτ.proj_eq, hh, hττ z y hp1, hτ'.proj_eq,
        gramTheta_frameRight_of_isometry (hab y) (hab' y)]
    let A : Set X := κ '' {p | 0 ≤ p.1.1} ∩ κi ⁻¹' (Prod.fst ⁻¹' Metric.ball 0 1)
    have hA : IsOpen A := hκi.continuousOn.isOpen_inter_preimage hτ.isOpen_base
      (Metric.isOpen_ball.preimage continuous_fst)
    have hxA : x ∈ A := by
      rw [← hτ.range_zero] at hx
      obtain ⟨y, rfl⟩ := hx
      refine ⟨⟨(0, y), le_refl (0 : ℝ), rfl⟩, ?_⟩
      rw [mem_preimage, hκκ (0, y) (le_refl (0 : ℝ))]
      exact Metric.mem_ball_self one_pos
    have hturn : ContDiff ℝ ∞ fun q : (ℂ × ℂ) × (ℝ × ℂ) ↦ planeTurn q.1.1 q.1.2 q.2 := by
      have h1 : ContDiff ℝ ∞ fun q : (ℂ × ℂ) × (ℝ × ℂ) ↦ conj q.1.1 :=
        Complex.conjCLE.contDiff.comp (contDiff_fst.comp contDiff_fst)
      have h2 : ContDiff ℝ ∞ fun q : (ℂ × ℂ) × (ℝ × ℂ) ↦ conj q.2.2 :=
        Complex.conjCLE.contDiff.comp (contDiff_snd.comp contDiff_snd)
      have h3 : ContDiff ℝ ∞ fun q : (ℂ × ℂ) × (ℝ × ℂ) ↦ q.1.2 := contDiff_snd.comp contDiff_fst
      have h4 : ContDiff ℝ ∞ fun q : (ℂ × ℂ) × (ℝ × ℂ) ↦ q.2.2 := contDiff_snd.comp contDiff_snd
      exact (contDiff_fst.comp contDiff_snd).prodMk
        (((h1.pow 2).mul h4).add ((h3.pow 2).mul h2))
    have hsm : ContMDiff (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) ∞
        fun q : (ℝ × ℂ) × N ↦ (planeTurn (a q.2) (b q.2) q.1, q.2) :=
      (hturn.contMDiff.comp (((ha.comp contMDiff_snd).prodMk_space
        (hb.comp contMDiff_snd)).prodMk_space contMDiff_fst)).prodMk contMDiff_snd
    have h1 : ContMDiffOn (𝓡∂ (k + 2 + 1)) (𝓡∂ (k + 2 + 1)) ∞ h A := by
      refine (hτ'.contMDiffOn_base.comp (hsm.comp_contMDiffOn (hκi.mono inter_subset_left))
        ?_).congr ?_
      · rintro _ ⟨⟨q, hq, rfl⟩, -⟩
        change 0 ≤ (κi (κ q)).1.1
        rw [hκκ q hq]
        exact hq
      · rintro _ ⟨⟨q, hq, rfl⟩, hq'⟩
        rw [mem_preimage, hκκ q hq] at hq'
        change h (κ (q.1, q.2)) = κ' (planeTurn (a (κi (κ q)).2) _ (κi (κ q)).1, (κi (κ q)).2)
        rw [hκκ q hq, hnear _ _ hq (mem_ball_zero_iff.1 hq').le]
    exact h1.contMDiffAt (hA.mem_nhds hxA)
  · let W : Opens X := ⟨(Subtype.val '' Z)ᶜ, hZ.isOpen_compl⟩
    let W' : Opens X' := ⟨(Subtype.val '' Z')ᶜ, hZ'.isOpen_compl⟩
    let O : Opens M := ⟨φ ⁻¹' W, W.2.preimage hφ.toIsOrbitMap.continuous⟩
    let _ := opensMulAction (G := orthogonalGroup (Fin n) ℝ) O fun g p hp ↦ by
      change φ (g • p) ∈ W
      rw [hφ.toIsOrbitMap.map_smul]
      exact hp
    have hOO : ∀ p, p ∈ O ↔ φ' p ∈ W' := fun p ↦
      not_congr ((hφ.mem_fixedPoints_iff hn p).symm.trans (hφ'.mem_fixedPoints_iff hn p))
    have hψ := hφ.toIsSmoothOrbitMapOff.isSmoothOrbitMap_restrict (W := W) disjoint_compl_left
      (O := O) fun p ↦ Iff.rfl
    have hψ' := hφ'.toIsSmoothOrbitMapOff.isSmoothOrbitMap_restrict (W := W') disjoint_compl_left
      (O := O) hOO
    have hhW : ∀ w : W, h w ∈ W' := fun w ↦ by
      obtain ⟨p, hp⟩ := hφ.toIsOrbitMap.surjective w.1
      rw [← hp, hh, ← hOO]
      change φ p ∈ W
      rw [hp]
      exact w.2
    have h1 := hψ.contMDiff_of_comp_eq hψ' (j := fun w : W ↦ (⟨h w, hhW w⟩ : W'))
      fun p ↦ Subtype.ext (hh p)
    have h2 : ContMDiffAt (𝓡∂ (k + 2 + 1)) (𝓡∂ (k + 2 + 1)) ∞ (fun w : W ↦ h w) ⟨x, hx⟩ :=
      contMDiff_subtype_val.contMDiffAt.comp _ (h1 ⟨x, hx⟩)
    exact contMDiffAt_subtype_iff.1 h2

end Smooth

section Invariance

variable {n k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X]
  {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)}
  {X' : Type} [TopologicalSpace X']
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X'] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X']
  {Z' : Set ((𝓡∂ (k + 2 + 1)).boundary X')}
  {EG : Type} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
  [ChartedSpace HG (orthogonalGroup (Fin n) ℝ)] [LieGroup I ∞ (orthogonalGroup (Fin n) ℝ)]
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M] [IsManifold (𝓡 (2 * n + k)) ∞ M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M]
  [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M]
  {φ : M → X} {φ' : M → X'}

include I in
/-- **The pair of a knot manifold is well defined** (compare Bredon, *Introduction to Compact
Transformation Groups*, p. 334): if the `O(n)`-knot manifold `M` lies over the pairs `(X, Σ)` and
`(X', Σ')`, then there is a diffeomorphism `X ≅ X'` that maps `Σ` onto `Σ'`. -/
theorem IsKnotOrbitMap.exists_diffeomorph_pair (hM : IsKnotManifold n k M) (hn : 2 ≤ n)
    (hφ : IsKnotOrbitMap n Z φ) (hφ' : IsKnotOrbitMap n Z' φ') (hZ : IsClosed Z)
    (hZ' : IsClosed Z') :
    ∃ h : X ≃ₘ⟮𝓡∂ (k + 2 + 1), 𝓡∂ (k + 2 + 1)⟯ X',
      h '' (Subtype.val '' Z) = Subtype.val '' Z' := by
  obtain ⟨N, _, _, _, τ, κ, hτ⟩ := hφ.exists_tube
  obtain ⟨N', _, _, _, τ', κ', hτ'⟩ := hφ'.exists_tube
  have hZc : IsClosed (Subtype.val '' Z : Set X) :=
    ((𝓡∂ (k + 2 + 1)).isClosed_boundary_of_finiteDimensional
      (M := X)).isClosedEmbedding_subtypeVal.isClosedMap _ hZ
  have hZc' : IsClosed (Subtype.val '' Z' : Set X') :=
    ((𝓡∂ (k + 2 + 1)).isClosed_boundary_of_finiteDimensional
      (M := X')).isClosedEmbedding_subtypeVal.isClosedMap _ hZ'
  have hb := hτ.isBaseTube hφ hn
  have := hb.compactSpace hZc.isCompact
  have := hb.t2Space
  have hr := hτ.range_zero_section hφ hn
  have hr' := hτ'.range_zero_section hφ' hn
  obtain ⟨p₀, hp₀⟩ := hM.connected.nonempty
  have : Nonempty N := (range_nonempty_iff_nonempty.1 ⟨p₀, hr.symm ▸ hp₀⟩)
  have : Nonempty N' := (range_nonempty_iff_nonempty.1 ⟨p₀, hr'.symm ▸ hp₀⟩)
  obtain ⟨j, hj⟩ := hτ.exists_param hτ' (hr.trans hr'.symm)
  have hτj := hτ'.reparam j
  obtain ⟨D, a, b, hD, ha, hb, hab, hab', hDτ⟩ := hM.exists_diffeomorph_tube I hn
    hτ.isLocalDiffeomorph hτ.injective hτ.map_smul hτj.isLocalDiffeomorph hτj.injective
    hτj.map_smul hj hr
  have hDs : ∀ (g : orthogonalGroup (Fin n) ℝ) x, D.symm (g • x) = g • D.symm x := fun g x ↦ by
    refine D.injective ?_
    change D _ = D _
    rw [hD, D.apply_symm_apply, D.apply_symm_apply]
  -- The orbit map `φ' ∘ D⁻¹` and its tube.
  have hφ₁ := hφ'.comp_equivariant D.symm hDs
  have hτ₁ := hτj.comp_equivariant D.symm hDs
  obtain ⟨e, he⟩ := hφ.toIsOrbitMap.exists_homeomorph
  obtain ⟨e₁, he₁⟩ := hφ₁.toIsOrbitMap.exists_homeomorph
  have hh : ∀ p, (e.symm.trans e₁) (φ p) = φ' (D.symm p) := fun p ↦ by
    rw [Homeomorph.trans_apply, ← he, e.symm_apply_apply, he₁]
    rfl
  have hh' : ∀ p, (e₁.symm.trans e) (φ' (D.symm p)) = φ p := fun p ↦ by
    rw [Homeomorph.trans_apply, ← he]
    refine congrArg e (e₁.symm_apply_eq.2 ?_)
    rw [he₁]
    rfl
  have h1 := hφ.contMDiff_of_comp_eq hφ₁ hn hZc hZc' hτ hτ₁ ha hb hab hab'
    (fun z y hz ↦ (hDτ z y hz).symm) hh
  have hinv : ∀ (z : FramePair n) y,
      frameRight (a y) (b y) (frameRight (conj (a y)) (b y) z) = z := fun z y ↦ by
    have h2 : conj (a y) * b y = 0 := by
      rcases mul_eq_zero.1 (hab' y) with h | h <;> simp [h]
    have h3 : conj (a y) * a y + b y * conj (b y) = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, hab,
        Complex.ofReal_one]
    rw [frameRight_frameRight, h3, mul_comm (b y), h2, add_zero, frameRight_one]
  have h2 := hφ₁.contMDiff_of_comp_eq hφ hn hZc' hZc hτ₁ hτ
    (Complex.conjCLE.contDiff.contMDiff.comp ha) hb
    (fun y ↦ by rw [Function.comp_apply, Complex.conjCLE_apply, Complex.normSq_conj, hab])
    (fun y ↦ by
      rw [Function.comp_apply, Complex.conjCLE_apply]
      rcases mul_eq_zero.1 (hab' y) with h | h <;> simp [h])
    (fun z y hz ↦ by
      have h3 := hDτ (frameRight (conj (a y)) (b y) z) y (by
        rw [gramTheta_frameRight_of_isometry (by rw [Complex.normSq_conj, hab]) (by
          rcases mul_eq_zero.1 (hab' y) with h | h <;> simp [h]),
          norm_planeTurn (by rw [Complex.normSq_conj, hab]) (by
            rcases mul_eq_zero.1 (hab' y) with h | h <;> simp [h])]
        exact hz)
      rw [hinv] at h3
      exact h3) hh'
  refine ⟨{ toEquiv := (e.symm.trans e₁).toEquiv
            contMDiff_toFun := h1
            contMDiff_invFun := h2 }, ?_⟩
  ext x
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨p, rfl⟩ := hφ.toIsOrbitMap.surjective x
    change (e.symm.trans e₁) (φ p) ∈ _
    rw [hh]
    exact (hφ₁.mem_fixedPoints_iff hn p).1 ((hφ.mem_fixedPoints_iff hn p).2 hx)
  · intro hx
    obtain ⟨p, rfl⟩ := hφ₁.toIsOrbitMap.surjective x
    exact ⟨φ p, (hφ.mem_fixedPoints_iff hn p).1 ((hφ₁.mem_fixedPoints_iff hn p).2 hx), hh p⟩

end Invariance

end TopComb
