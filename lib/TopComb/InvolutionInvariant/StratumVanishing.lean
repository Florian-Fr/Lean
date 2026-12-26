module

public import TopComb.InvolutionInvariant.InteriorSigns
public import TopComb.InvolutionInvariant.StratumIndex
public import TopComb.NormalFieldCuts.InteriorCut

@[expose] public section

/-!
# The index of the zeros over a part of the fixed set without middle cohomology

Let `F` be the part of the fixed set of `T` with a normal space of dimension `q`, in a compact
manifold `W` with boundary. If `Hᵈ(F; ℝ) = 0`, `d = dim W - 2q`, then the zero set of a transverse
normal field on `F` has the index zero, with the orientation induced from `W`.
-/

noncomputable section

open Set Topology Filter Function TauCeti Module Manifold ContDiff
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.NormalFieldCuts
open TopComb.InvolutionSignature hiding relCup res pairPull_relCup

namespace TopComb.InvolutionInvariant

section Embedding

variable {E H X V V' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']

/-- The composition of a smooth embedding with a linear map that has a left inverse. -/
theorem isSmoothEmbedding_linear_comp {θ : X → V} (hθ : IsSmoothEmbedding I 𝓘(ℝ, V) ∞ θ)
    (A : V →L[ℝ] V') (B : V' →L[ℝ] V) (h : ∀ v, B (A v) = v) :
    IsSmoothEmbedding I 𝓘(ℝ, V') ∞ (A ∘ θ) := by
  have h₁ : ContMDiff I 𝓘(ℝ, V') ∞ (A ∘ θ) := A.contDiff.contMDiff.comp hθ.contMDiff
  refine ⟨h₁.isImmersion_of_injective_mfderiv (by simp) fun x v v' hv ↦ ?_,
    (IsEmbedding.of_comp A.continuous B.continuous
      (by rw [show B ∘ A = id from funext h]; exact .id)).comp hθ.isEmbedding⟩
  have h₂ (v) := A.mvfderiv_comp_apply ((hθ.contMDiff x).mdifferentiableAt (n := ∞) (by simp)) v
  refine hθ.isImmersion.mfderiv_injective (by simp) x ?_
  have h₃ : A (mvfderiv I θ x v) = A (mvfderiv I θ x v') :=
    (h₂ v).symm.trans (Eq.trans hv (h₂ v'))
  exact (h _).symm.trans ((congrArg B h₃).trans (h _))

/-- Equivariant embeddings in a Euclidean space of a large dimension. -/
theorem exists_isSmoothEmbedding_ge {S : X → X} {n : ℕ} {θ : X → DoubleSpace n}
    (hθ : IsSmoothEmbedding I 𝓘(ℝ, DoubleSpace n) ∞ θ) (hθS : ∀ x, θ (S x) = exchange n (θ x))
    (k : ℕ) : ∃ (N : ℕ) (θ' : X → DoubleSpace N), k ≤ finrank ℝ (DoubleSpace N) ∧
      IsSmoothEmbedding I 𝓘(ℝ, DoubleSpace N) ∞ θ' ∧ ∀ x, θ' (S x) = exchange N (θ' x) := by
  obtain ⟨J⟩ : Nonempty ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (n + k))) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod])⟩
  let L (n : ℕ) := WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n))
  let i : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + k)) :=
    J.toContinuousLinearMap ∘L .inl ℝ _ (EuclideanSpace ℝ (Fin k))
  let p : EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    .fst ℝ _ (EuclideanSpace ℝ (Fin k)) ∘L J.symm.toContinuousLinearMap
  have hpi (v) : p (i v) = v := congrArg Prod.fst (J.symm_apply_apply (v, 0))
  let A : DoubleSpace n →L[ℝ] DoubleSpace (n + k) :=
    (L (n + k)).symm.toContinuousLinearMap ∘L i.prodMap i ∘L (L n).toContinuousLinearMap
  let B : DoubleSpace (n + k) →L[ℝ] DoubleSpace n :=
    (L n).symm.toContinuousLinearMap ∘L p.prodMap p ∘L (L (n + k)).toContinuousLinearMap
  refine ⟨n + k, A ∘ θ, ?_, isSmoothEmbedding_linear_comp hθ A B fun v ↦ ?_, fun x ↦ ?_⟩
  · rw [(L (n + k)).toLinearEquiv.finrank_eq, finrank_prod, finrank_euclideanSpace_fin]
    omega
  · exact (congrArg (L n).symm (Prod.ext (hpi _) (hpi _))).trans ((L n).symm_apply_apply v)
  · rw [comp_apply, hθS]
    rfl

end Embedding

section Retraction

/-- A space with a point has a nonzero cohomology class of degree zero. -/
theorem isEmpty_of_subsingleton_absH {K : Type} [TopologicalSpace K]
    (h : Subsingleton (AbsH ℝ K 0)) : IsEmpty K := by
  refine ⟨fun x ↦ ?_⟩
  let G := EuclideanSpace ℝ (Fin 0)
  obtain ⟨t, ht⟩ := exists_class_ne_zero G finrank_euclideanSpace_fin
  have h₀ : ({0}ᶜ : Set G) = ∅ := by
    ext y
    simpa using Subsingleton.elim y 0
  revert t
  rw [h₀]
  intro t ht
  refine ht ((bijective_toAbs_empty (k := ℝ) (X := G) 0).1 ?_)
  have h₁ : (ContinuousMap.const K (0 : G)).comp (ContinuousMap.const G x) = ContinuousMap.id G :=
    ContinuousMap.ext fun y ↦ Subsingleton.elim _ _
  have h₂ := absPull_absPull (k := ℝ) (ContinuousMap.const G x) (ContinuousMap.const K (0 : G)) 0
    (toAbs _ 0 t)
  rw [h₁, absPull_id, h.elim (absPull _ 0 _) 0, map_zero] at h₂
  rw [← h₂, map_zero]

variable {m : ℕ} {W M X : Type} [TopologicalSpace W] [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] {T : W → W} {τ : M → M}
  {i : M → W} {c : ClosedCollar W M} {e : X → W} {q : ℕ}

/-- **The homotopy that pushes the boundary into the interior** preserves the parts of the fixed
set. -/
theorem pushIn_mem_stratum (hc : IsSmoothCollar (𝓡∂ (m + 1)) (𝓡 m) T τ i c) (hT : Involutive T)
    (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T) {x : W}
    (hx : x ∈ stratum (𝓡∂ (m + 1)) T q) (s : unitInterval) :
    c.pushIn (s, x) ∈ stratum (𝓡∂ (m + 1)) T q := by
  have hf (s) : T (c.pushIn (s, x)) = c.pushIn (s, x) := by
    rcases le_total (c.dist x) (c.size / 2) with h | h
    · rw [c.pushIn_of_le s h]
      obtain ⟨h₁, h₂⟩ := c.pushIn_bounds s h
      set a := max (c.dist x) (s * (c.size / 2))
      have h₃ := c.dist_param a (c.proj x) h₁ h₂
      have h₄ : c.dist (T (c.param (a, c.proj x))) = a := (hc.dist_invol _).trans h₃
      have h₅ : τ (c.proj x) = c.proj x := by
        rw [← hc.proj_invol x (h.trans_lt (half_lt_self c.size_pos)), hx.1]
      have h₆ := hc.proj_invol (c.param (a, c.proj x)) (h₃.trans_lt h₂)
      rw [c.proj_param a _ h₁ h₂, h₅] at h₆
      rw [← c.param_dist (T (c.param (a, c.proj x))) (h₄.trans_lt h₂), h₄, h₆]
    · rw [c.pushIn_of_ge s h, hx.1]
  have h₀ := (isClopen_stratum (I := 𝓡∂ (m + 1)) hT hsm q).preimage
    (f := fun s : unitInterval ↦ (⟨c.pushIn (s, x), hf s⟩ : {x | T x = x}))
    ((c.continuous_pushIn.comp (by fun_prop : Continuous fun s ↦ (s, x))).subtype_mk _)
  have h₁ := h₀.eq_univ ⟨0, by
    change c.pushIn (0, x) ∈ stratum (𝓡∂ (m + 1)) T q
    rwa [c.pushIn_zero]⟩
  exact h₁.symm.subset (mem_univ s)

/-- **The part of a stratum outside of a collar** has no cohomology in the degrees in which the
stratum has none: it is a retract. -/
theorem subsingleton_absH_outside (hc : IsSmoothCollar (𝓡∂ (m + 1)) (𝓡 m) T τ i c)
    (hT : Involutive T) (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T)
    (he : IsOpenEmbedding e) (hr : range e = {x | 0 < c.dist x}) {d : ℕ}
    (h : Subsingleton (AbsH ℝ (stratum (𝓡∂ (m + 1)) T q) d)) {δ : ℝ} (hδ : 0 < δ)
    (hδc : δ + δ ≤ c.size) :
    Subsingleton (AbsH ℝ {x : X | e x ∈ stratum (𝓡∂ (m + 1)) T q ∧ δ ≤ c.dist (e x)} d) := by
  set K := {x : X | e x ∈ stratum (𝓡∂ (m + 1)) T q ∧ δ ≤ c.dist (e x)}
  let c' := c.shrink (add_pos hδ hδ) hδc
  have hc' : IsSmoothCollar (𝓡∂ (m + 1)) (𝓡 m) T τ i c' :=
    { contMDiff_dist := hc.contMDiff_dist
      contMDiffOn_proj := hc.contMDiffOn_proj.mono fun x hx ↦ lt_of_lt_of_le hx hδc
      contMDiffOn_param := hc.contMDiffOn_param.mono fun x hx ↦ ⟨hx.1, hx.2.trans_le hδc⟩
      param_zero := hc.param_zero
      dist_invol := hc.dist_invol
      proj_invol := fun x hx ↦ hc.proj_invol x (hx.trans_le hδc) }
  have h2 : c'.size / 2 = δ := add_self_div_two δ
  rcases isEmpty_or_nonempty X with hX | hX
  · have : IsEmpty K := ⟨fun x ↦ hX.elim x⟩
    have h₁ := subsingleton_pairH_of_isEmpty (k := ℝ) (∅ : Set K) d
    have h₂ : Surjective (toAbs (k := ℝ) (∅ : Set K) d) := (bijective_toAbs_empty d).2
    exact h₂.subsingleton
  let r : C(stratum (𝓡∂ (m + 1)) T q, K) :=
    ⟨fun x ↦ ⟨c'.squeeze he hr x, by
      constructor
      · rw [c'.apply_squeeze he hr]
        exact pushIn_mem_stratum hc' hT hsm x.2 1
      · rw [c'.apply_squeeze he hr]
        refine le_of_le_of_eq ?_ (c'.dist_pushIn 1 x).symm
        exact le_max_of_le_right (by simp [h2])⟩, by fun_prop⟩
  let j : C(K, stratum (𝓡∂ (m + 1)) T q) :=
    ⟨fun x ↦ ⟨e x, x.2.1⟩, by have := he.continuous; fun_prop⟩
  have hrj : r.comp j = ContinuousMap.id K := ContinuousMap.ext fun x ↦ Subtype.ext
    (he.injective ((c'.apply_squeeze he hr _).trans (c'.pushIn_of_ge 1 (h2.trans_le x.2.2))))
  refine ⟨fun a b ↦ ?_⟩
  have h₁ (a : AbsH ℝ K d) : a = absPull j d (absPull r d a) := by
    rw [absPull_absPull, hrj, absPull_id]
  rw [h₁ a, h₁ b, h.elim (absPull r d a) (absPull r d b)]

end Retraction

section Vanishing

variable {m : ℕ} {W M X : Type} [TopologicalSpace W] [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W] [CompactSpace W]
  [T2Space W] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] [IsManifold (𝓡 (m + 1)) ∞ X]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] {T : W → W} {τ : M → M}
  {S : X → X} {i : M → W} {c : ClosedCollar W M} {e : X → W} {q d k : ℕ}
  {ξ₁ : ∀ x : W, TangentSpace (𝓡∂ (m + 1)) x} {η : ∀ x : X, TangentSpace (𝓡 (m + 1)) x}

/-- **The index of a part of the zeros**, over a set `K` in the part of the fixed set with normal
spaces of dimension `q`, with `Hᵈ(K; ℝ) = 0`, `d = dim W - 2q`. The set `K` contains the points of
the fixed set in a neighbourhood `N₁` of the part `Y` of the zeros, and it contains no other zeros.
-/
theorem HasFamilySigns.cupIndex_eq_zero_of_subset (hX : IsInterior m T S e)
    (hr : ∀ x, mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x (η x) = ξ₁ (e x))
    (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T)
    (hξ : IsNormalField (𝓡∂ (m + 1)) T ξ₁) (hη : IsNormalField (𝓡 (m + 1)) S η)
    (ht : IsTransverseField (𝓡∂ (m + 1)) T ξ₁) (hT : Involutive T) {Y K N₁ : Set X}
    (hYc : IsCompact Y) (hYz : Y ⊆ zeroSet (𝓡 (m + 1)) S η) (hKq : K ⊆ stratum (𝓡 (m + 1)) S q)
    (hN₁ : IsOpen N₁) (hYN : Y ⊆ N₁) (hNK : N₁ ∩ stratum (𝓡 (m + 1)) S q ⊆ K)
    (hYq : Y ⊆ stratum (𝓡 (m + 1)) S q) (hKY : ∀ y ∈ K, y ∈ zeroSet (𝓡 (m + 1)) S η → y ∈ Y)
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y] (hK : Subsingleton (AbsH ℝ K d)) (hk : k + k = d)
    (hk₂ : Even k) (hq : Even q)
    {o : HomologicalOrientation X (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)}
    {h : d + (q + q) = m + 1} {φ : AbsH ℝ Y d →ₗ[ℝ] ℝ}
    (hφ : HasFamilySigns S η (pointFunctional o finrank_euclideanSpace_fin) h φ) :
    cupIndex hk φ = 0 := by
  have hYK : Y ⊆ K := fun x hx ↦ hNK ⟨hYN hx, hYq hx⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk₀
  · obtain rfl : d = 0 := by omega
    have h₁ := isEmpty_of_subsingleton_absH hK
    have : IsEmpty Y := ⟨fun x ↦ h₁.elim ⟨x, hYK x.2⟩⟩
    have h₂ := subsingleton_pairH_of_isEmpty (k := ℝ) (∅ : Set Y) 0
    have h₃ : Surjective (toAbs (k := ℝ) (∅ : Set Y) 0) := (bijective_toAbs_empty 0).2
    exact cupIndex_eq_zero_of_subsingleton hk _ h₃.subsingleton
  rcases Nat.eq_zero_or_pos q with rfl | hq₀
  · have hKY : K = Y := by
      refine Subset.antisymm (fun x hx ↦ hKY x hx ⟨(hKq hx).1, ?_⟩) hYK
      have h₁ : Subsingleton (normalSpace (𝓡 (m + 1)) S x) :=
        (finrank_eq_zero_iff_of_free ℝ _).1 (hKq hx).2
      exact congrArg Subtype.val (h₁.elim ⟨η x, hη.normal _ (hKq hx).1⟩ 0)
    exact cupIndex_eq_zero_of_subsingleton hk _ (hKY ▸ hK)
  rcases isEmpty_or_nonempty X with h₀ | h₀
  · have : IsEmpty Y := ⟨fun x ↦ h₀.elim x⟩
    have h₂ := subsingleton_pairH_of_isEmpty (k := ℝ) (∅ : Set Y) d
    have h₃ : Surjective (toAbs (k := ℝ) (∅ : Set Y) d) := (bijective_toAbs_empty d).2
    exact cupIndex_eq_zero_of_subsingleton hk _ h₃.subsingleton
  obtain ⟨n, θ, hθ, hθS⟩ := hX.exists_embedding hsm hT
  obtain ⟨N, θ, hN, hθ, hθS⟩ := exists_isSmoothEmbedding_ge hθ hθS (m + 1 + 2)
  obtain ⟨O, r, hO⟩ := exists_isOrthogonalRetraction hX.invol hX.contMDiff_invol (fun _ ↦ rfl)
    norm_exchange hθ hθS
  exact cupIndex_eq_zero_of_retraction (G₁ := EuclideanSpace ℝ (Fin d)) hO hθ.contMDiff
    (fun x _ _ h ↦ hθ.isImmersion.mfderiv_injective (by simp) x h) hθS (fun _ ↦ rfl) inner_exchange
    hX.invol hX.contMDiff_invol hη (isRegularZeroSet_interior hX hr hsm hξ hη ht hYz) hYc hYq hN₁
    hYN (fun y hy hy' ↦ hKY y (hNK ⟨hy', hy.2⟩) hy.1) hKq hNK hK
    finrank_euclideanSpace_fin hN finrank_euclideanSpace_fin
    (by obtain ⟨a, rfl⟩ := hq; omega) h hk₂ hk₀ hk
    (isOrientationFamily_pointFunctional o finrank_euclideanSpace_fin) hφ

/-- **The index of the zeros over a part of the fixed set without middle cohomology.** Let `F` be
the part of the fixed set with normal spaces of dimension `q`, and `Hᵈ(F; ℝ) = 0`,
`d = dim W - 2q`. Then the index of the zeros of `ξ₁` on `F` is zero. -/
theorem HasFamilySigns.cupIndex_eq_zero (hX : IsInterior m T S e)
    (hr : ∀ x, mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x (η x) = ξ₁ (e x))
    (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T)
    (hξ : IsNormalField (𝓡∂ (m + 1)) T ξ₁) (hη : IsNormalField (𝓡 (m + 1)) S η)
    (ht : IsTransverseField (𝓡∂ (m + 1)) T ξ₁) (hT : Involutive T)
    (hc : IsSmoothCollar (𝓡∂ (m + 1)) (𝓡 m) T τ i c) (hce : range e = {x | 0 < c.dist x}) {δ : ℝ}
    (hδ : 0 < δ) (hδY : ∀ x ∈ zeroSet (𝓡∂ (m + 1)) T ξ₁, δ < c.dist x) {Y : Set X}
    (hY : Y = e ⁻¹' (zeroSet (𝓡∂ (m + 1)) T ξ₁ ∩ stratum (𝓡∂ (m + 1)) T q)) (hYc : IsCompact Y)
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
    (hF : Subsingleton (AbsH ℝ (stratum (𝓡∂ (m + 1)) T q) d)) (hk : k + k = d) (hk₂ : Even k)
    (hq : Even q) {o : HomologicalOrientation X (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)}
    {h : d + (q + q) = m + 1} {φ : AbsH ℝ Y d →ₗ[ℝ] ℝ}
    (hφ : HasFamilySigns S η (pointFunctional o finrank_euclideanSpace_fin) h φ) :
    cupIndex hk φ = 0 := by
  have hYS : Y = zeroSet (𝓡 (m + 1)) S η ∩ stratum (𝓡 (m + 1)) S q := by
    rw [hY, preimage_inter, zeroSet_interior hX hr, stratum_interior hX hsm]
  let δ' := min δ (c.size / 2)
  have hδ' : 0 < δ' := lt_min hδ (half_pos c.size_pos)
  have hK := subsingleton_absH_outside (q := q) hc hT hsm hX.isOpenEmbedding hce hF hδ'
    ((add_le_add (min_le_right _ _) (min_le_right _ _)).trans (add_halves _).le)
  set K := {x : X | e x ∈ stratum (𝓡∂ (m + 1)) T q ∧ δ' ≤ c.dist (e x)}
  have hN₁ : IsOpen {x : X | δ' < c.dist (e x)} :=
    isOpen_lt continuous_const (c.continuous_dist.comp hX.isOpenEmbedding.continuous)
  exact hφ.cupIndex_eq_zero_of_subset (K := K) hX hr hsm hξ hη ht hT hYc
    (hYS.subset.trans inter_subset_left)
    (fun x hx ↦ (stratum_interior hX hsm).symm.subset hx.1) hN₁
    (fun x hx ↦ (min_le_left _ _).trans_lt (hδY _ (hY.subset hx).1))
    (fun x hx ↦ ⟨(stratum_interior hX hsm).subset hx.2, le_of_lt hx.1⟩)
    (hYS.subset.trans inter_subset_right)
    (fun y hy hy' ↦ hYS.symm.subset ⟨hy', (stratum_interior hX hsm).symm.subset hy.1⟩) hK hk hk₂ hq

end Vanishing

end TopComb.InvolutionInvariant
