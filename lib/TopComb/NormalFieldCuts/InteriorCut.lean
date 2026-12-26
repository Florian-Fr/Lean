module

public import TopComb.NormalFieldCuts.AdaptedExtensions
public import TopComb.NormalFieldCuts.ManifoldTube
public import TopComb.CircleBoundaryIndex.InteriorManifold
public import TopComb.TransformationGroups.InvolutionOrder.OddFilling

/-!
# Cut data on the interior of a manifold with an involution

Let `W` be a compact manifold with boundary `M` and a smooth involution `T`, and `ξ₁` a transverse
normal field on `W` without zeros on the boundary.

* `TopComb.NormalFieldCuts.IsInterior`: the interior `X` of `W` as a manifold without boundary with
  the involution given by `T`;
* `TopComb.NormalFieldCuts.exists_isInterior`: it exists;
* `TopComb.NormalFieldCuts.IsInterior.isCriticalPair`: the function of an adapted pair on `X`;
* `TopComb.NormalFieldCuts.IsSmoothCollar.isCollarOf`: the collar as a collar of the end of `X`;
* `TopComb.NormalFieldCuts.AdaptedTube`, `TopComb.NormalFieldCuts.nonempty_adaptedTube`: an adapted
  function with a given end and a tube of the zeros of `ξ₁` in `X`;
* `TopComb.NormalFieldCuts.AdaptedTube.exists_detects`: its cut data.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Manifold Module TauCeti TopComb.OddFunctionTubes

open scoped ContDiff InnerProductSpace

namespace TopComb.NormalFieldCuts

section Nondegenerate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {T : M → M}
  {ξ : ∀ x : M, TangentSpace I x} {h k : M → V}

/-- The zeros of a normal field on the fixed set are the zeros of `h` on the fixed set. -/
theorem IsOddPair.mem_zeroSet_iff (P : IsOddPair I T ξ h k) (hξ : IsNormalField I T ξ) {x : M} :
    x ∈ zeroSet I T ξ ↔ T x = x ∧ h x = 0 := by
  refine and_congr_right fun hx => ?_
  rw [P.fst_eq x hx]
  exact ⟨fun h0 => by rw [h0, map_zero], P.injective x hx _ (hξ.normal x hx)⟩

/-- **The zero set of a normal field on the fixed set is closed.** -/
theorem IsOddPair.isClosed_zeroSet [T2Space M] (P : IsOddPair I T ξ h k)
    (hξ : IsNormalField I T ξ) (hT : Continuous T) : IsClosed (zeroSet I T ξ) := by
  have h1 : zeroSet I T ξ = {x | T x = x} ∩ {x | h x = 0} := Set.ext fun x => P.mem_zeroSet_iff hξ
  rw [h1]
  exact (isClosed_eq hT continuous_id).inter
    (isClosed_eq P.contMDiff_fst.continuous continuous_const)

/-- **Transversality for the pair**: at a zero of a transverse field the form `⟨dh(v), dk(w)⟩`, `v`
tangent and `w` normal to the fixed set, is not degenerate in `w`. -/
theorem IsOddPair.nondegenerate (P : IsOddPair I T ξ h k) (ht : IsTransverseField I T ξ) {y : M}
    (hy : y ∈ zeroSet I T ξ) {w : TangentSpace I y} (hw : (mfderiv I I T y w : E) = -(w : E))
    (h0 : ∀ v : TangentSpace I y, (mfderiv I I T y v : E) = v →
      ⟪mvfderiv I h y v, mvfderiv I k y w⟫_ℝ = 0) : w = 0 := by
  obtain ⟨v, hv, hvw⟩ := ht y hy w hw
  have h1 := h0 v hv
  rw [P.mvfderiv_fst y hy v hv, hvw] at h1
  exact P.injective y hy.1 w hw (inner_self_eq_zero.1 h1)

end Nondegenerate

section Interior

variable {m : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X]

variable (m) in
/-- **The interior of a manifold with an involution** `T`: the map `e` is a local diffeomorphism and
a homeomorphism of the manifold `X` without boundary onto the interior of `W`, and it carries the
smooth involution `S` to `T`. -/
structure IsInterior (T : W → W) (S : X → X) (e : X → W) : Prop where
  isOpenEmbedding : IsOpenEmbedding e
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ e
  range_eq : range e = (𝓡∂ (m + 1)).interior W
  contMDiff_invol : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ S
  invol : Function.Involutive S
  apply_invol : ∀ x, e (S x) = T (e x)

/-- **The interior** of a compact manifold with nonempty boundary and with an involution. -/
theorem exists_isInterior [IsManifold (𝓡∂ (m + 1)) ∞ W] [T2Space W] [CompactSpace W] {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [CompactSpace M] [Nonempty M] {T : W → W} {τ : M → M} {i : M → W}
    (hT : Function.Involutive T) (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T)
    (hτ : Function.Involutive τ) (hτs : ContMDiff (𝓡 m) (𝓡 m) ∞ τ)
    (hi : IsSmoothEmbedding (𝓡 m) (𝓡∂ (m + 1)) ∞ i)
    (hib : range i = (𝓡∂ (m + 1)).boundary W) (hiT : ∀ y, i (τ y) = T (i y)) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X)
      (S : X → X) (e : X → W), Nonempty X ∧ T2Space X ∧ SecondCountableTopology X ∧
        IsManifold (𝓡 (m + 1)) ∞ X ∧ IsInterior m T S e := by
  let := chartedSpaceUnits
  have := lieGroup_units
  let := involutionAction T hT
  let := involutionAction τ hτ
  have := contMDiffSMul_involutionAction hT hsm
  have := contMDiffSMul_involutionAction hτ hτs
  have hG : ∀ (g : ℤˣ) y, i (g • y) = g • i y := fun g y => by
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [one_smul, one_smul]
    · rw [involutionAction_neg_one hT, involutionAction_neg_one hτ, hiT]
  obtain ⟨X, _, _, _, hX, e, c, he, hr, hXm, hs, hel, heG, -, hcb, -⟩ :=
    exists_interiorManifold 𝓘(ℝ, Fin 0 → ℝ) (.of_isSmoothEmbedding hi) hib hG
  have : SecondCountableTopology (EuclideanHalfSpace (m + 1)) :=
    (𝓡∂ (m + 1)).secondCountableTopology
  have : SecondCountableTopology W := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanHalfSpace (m + 1)) W
  refine ⟨X, inferInstance, inferInstance, fun x => (-1 : ℤˣ) • x, e, hX, he.isEmbedding.t2Space,
    he.isEmbedding.secondCountableTopology, hXm, he, hel, ?_, ?_, fun x => ?_, fun x => ?_⟩
  · rw [hr, ← ModelWithCorners.compl_boundary, ← hcb]
    exact Set.ext fun x => (c.dist_nonneg x).lt_iff_ne'
  · exact (contMDiff_smul (I := 𝓘(ℝ, Fin 0 → ℝ)) (I' := 𝓡 (m + 1)) (n := ∞)).comp
      (contMDiff_const.prodMk contMDiff_id)
  · exact (smul_smul (-1 : ℤˣ) (-1 : ℤˣ) x).trans (one_smul _ x)
  · exact (heG (-1) x).trans (involutionAction_neg_one hT _)

namespace IsInterior

variable {T : W → W} {S : X → X} {e : X → W} (hX : IsInterior m T S e)

include hX

theorem contMDiff : ContMDiff (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ e := hX.isLocalDiffeomorph.contMDiff

theorem mdifferentiableAt (x : X) : MDifferentiableAt (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x :=
  (hX.contMDiff x).mdifferentiableAt (n := ∞) (by simp)

theorem bijective_mfderiv (x : X) :
    Function.Bijective (mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x) :=
  ((hX.isLocalDiffeomorph x).isInvertible_mfderiv (by simp)).bijective

/-- The derivatives of the two involutions. -/
theorem mfderiv_invol (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T) {x : X} (hx : S x = x)
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    (mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) S x v :
      EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1))) =
    mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) T (e x) (mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x v) := by
  have h1 := mfderiv_comp_apply_of_eq x (hX.mdifferentiableAt x)
    ((hX.contMDiff_invol x).mdifferentiableAt (n := ∞) (by simp)) hx v
  have h2 := mfderiv_comp_apply x ((hsm (e x)).mdifferentiableAt (n := ∞) (by simp))
    (hX.mdifferentiableAt x) v
  have h3 : e ∘ S = T ∘ e := funext hX.apply_invol
  rw [h3] at h1
  exact h1.symm.trans h2

theorem mvfderiv_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : W → V}
    (hg : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, V) ∞ g) (x : X) (v : TangentSpace (𝓡 (m + 1)) x) :
    mvfderiv (𝓡 (m + 1)) (g ∘ e) x v =
      mvfderiv (𝓡∂ (m + 1)) g (e x) (mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x v) :=
  mvfderiv_comp_apply x ((hg _).mdifferentiableAt (n := ∞) (by simp)) (hX.mdifferentiableAt x) v

theorem mvfderiv_eq_zero_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : W → V}
    (hg : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, V) ∞ g) (x : X) :
    mvfderiv (𝓡 (m + 1)) (g ∘ e) x = 0 ↔ mvfderiv (𝓡∂ (m + 1)) g (e x) = 0 := by
  refine ⟨fun h => ContinuousLinearMap.ext fun w => ?_,
    fun h => ContinuousLinearMap.ext fun v => ?_⟩
  · obtain ⟨v, rfl⟩ := (hX.bijective_mfderiv x).2 w
    rw [← hX.mvfderiv_comp hg, h]
    rfl
  · rw [hX.mvfderiv_comp hg, h]
    rfl

theorem invol_eq_iff {x : X} : S x = x ↔ T (e x) = e x := by
  rw [← hX.apply_invol, hX.isOpenEmbedding.injective.eq_iff]

variable [IsManifold (𝓡∂ (m + 1)) ∞ W] [CompactSpace W] [T2Space W]
  {ξ₁ : ∀ x : W, TangentSpace (𝓡∂ (m + 1)) x} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {f : W → ℝ} {h k : W → V}

/-- **The critical points of an adapted function on the interior.** -/
theorem isCriticalPair (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T)
    (hξ : IsNormalField (𝓡∂ (m + 1)) T ξ₁) (ht : IsTransverseField (𝓡∂ (m + 1)) T ξ₁)
    (hf : IsAdapted (𝓡∂ (m + 1)) T ξ₁ f)
    (hfY : ∀ x, (f x = 0 ∧ mvfderiv (𝓡∂ (m + 1)) f x = 0) ↔ x ∈ zeroSet (𝓡∂ (m + 1)) T ξ₁)
    (hY : zeroSet (𝓡∂ (m + 1)) T ξ₁ ⊆ range e) (P : IsOddPair (𝓡∂ (m + 1)) T ξ₁ h k)
    (hP : ∀ y ∈ zeroSet (𝓡∂ (m + 1)) T ξ₁, ∀ᶠ x in 𝓝 y, f x = ⟪h x, k x⟫_ℝ) :
    IsCriticalPair (𝓡 (m + 1)) S (f ∘ e) (h ∘ e) (k ∘ e)
      (e ⁻¹' zeroSet (𝓡∂ (m + 1)) T ξ₁) where
  isCompact := hX.isOpenEmbedding.isInducing.isCompact_preimage'
    (P.isClosed_zeroSet hξ hsm.continuous).isCompact hY
  contMDiff := hf.contMDiff.comp hX.contMDiff
  odd x := (congrArg f (hX.apply_invol x)).trans (hf.odd _)
  mem_iff x := by
    rw [hX.invol_eq_iff, hX.mvfderiv_eq_zero_iff hf.contMDiff]
    constructor
    · exact fun hx => ⟨hx.1, ((hfY _).2 hx).2⟩
    · rintro ⟨h1, h2⟩
      have h3 := hf.odd (e x)
      rw [h1] at h3
      exact (hfY _).1 ⟨by linarith, h2⟩
  contMDiff_fst := P.contMDiff_fst.comp hX.contMDiff
  contMDiff_snd := P.contMDiff_snd.comp hX.contMDiff
  fst_eq_zero y hy := ((P.mem_zeroSet_iff hξ).1 hy).2
  snd_invol x := (congrArg k (hX.apply_invol x)).trans (P.snd_invol _)
  eventually_eq y hy := hX.contMDiff.continuous.continuousAt.eventually (hP _ hy)
  nondegenerate y hy w hw h0 := by
    have hy' : S y = y := hX.invol_eq_iff.2 hy.1
    refine (hX.bijective_mfderiv y).1 (Eq.trans ?_ (map_zero _).symm)
    refine P.nondegenerate ht hy ?_ fun v hv => ?_
    · refine (hX.mfderiv_invol hsm hy' w).symm.trans ?_
      rw [hw]
      exact map_neg (mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e y) w
    · obtain ⟨v, rfl⟩ := (hX.bijective_mfderiv y).2 v
      rw [← hX.mvfderiv_comp P.contMDiff_fst, ← hX.mvfderiv_comp P.contMDiff_snd]
      refine h0 v ((hX.bijective_mfderiv y).1 ?_)
      exact (hX.mfderiv_invol hsm hy' v).trans hv

end IsInterior

/-! ### The collar -/

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] {T : W → W}
  {S : X → X} {e : X → W} {τ : M → M} {i : M → W} {c : ClosedCollar W M}

/-- The interior is the part `{dist > 0}`. -/
theorem IsInterior.range_eq_dist (hX : IsInterior m T S e)
    (hc : IsSmoothCollar (𝓡∂ (m + 1)) (𝓡 m) T τ i c)
    (hib : range i = (𝓡∂ (m + 1)).boundary W) : range e = {x | 0 < c.dist x} := by
  rw [hX.range_eq, ← ModelWithCorners.compl_boundary, ← hib]
  ext x
  refine Iff.trans (not_congr ⟨?_, fun h => ⟨c.proj x, hc.apply_proj h⟩⟩)
    (c.dist_nonneg x).lt_iff_ne'.symm
  rintro ⟨y, rfl⟩
  exact hc.dist_apply y

/-- **The collar of the end of the interior.** If `f = g ∘ proj` for `dist ≤ δ`, the function
`1 / dist` is a level function on the interior, and the collar gives a collar of its end in the
sense of `TopComb.OddFunctionTubes.IsCollarOf`. -/
theorem IsInterior.isCollarOf [CompactSpace W] [Nonempty X] (hX : IsInterior m T S e)
    (hc : IsSmoothCollar (𝓡∂ (m + 1)) (𝓡 m) T τ i c) (hr : range e = {x | 0 < c.dist x})
    {f : W → ℝ} (hf : Continuous f) (hfT : ∀ x, f (T x) = -f x) {g : M → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hδc : δ < c.size) (hfg : ∀ x, c.dist x ≤ δ → f x = g (c.proj x)) :
    IsCollarOf S (f ∘ e) (fun x => (c.dist (e x))⁻¹) δ⁻¹
      (fun x q => (c.interior hX.isOpenEmbedding hr).param (q⁻¹, c.proj (e x))) := by
  let d := c.interior hX.isOpenEmbedding hr
  have he := hX.isOpenEmbedding.continuous
  have hpos : ∀ x, 0 < c.dist (e x) := d.dist_pos
  have hle : ∀ x, δ⁻¹ ≤ (c.dist (e x))⁻¹ → c.dist (e x) ≤ δ := fun x hx =>
    (inv_le_inv₀ hδ (hpos x)).1 hx
  have hq : ∀ q : ℝ, δ⁻¹ ≤ q → 0 < q⁻¹ ∧ q⁻¹ ≤ δ := fun q hq =>
    ⟨inv_pos.2 ((inv_pos.2 hδ).trans_le hq), inv_le_of_inv_le₀ hδ hq⟩
  have hdp : ∀ x q, δ⁻¹ ≤ q → c.dist (e (d.param (q⁻¹, c.proj (e x)))) = q⁻¹ := fun x q h =>
    d.dist_param _ _ (hq q h).1 ((hq q h).2.trans_lt hδc)
  refine ⟨hX.contMDiff_invol.continuous, hX.invol, hf.comp he, fun x => ?_,
    (c.continuous_dist.comp he).inv₀ fun x => (hpos x).ne', fun x => ?_, fun q => ?_, ?_,
    fun x hx => ?_, fun x q _ h => ?_, fun x q hx h => ?_⟩
  · exact (congrArg f (hX.apply_invol x)).trans (hfT _)
  · rw [hX.apply_invol, hc.dist_invol]
  · rcases le_or_gt q 0 with h | h
    · convert isCompact_empty using 1
      refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
      have h1 : (c.dist (e x))⁻¹ ≤ q := hx
      exact not_le.2 (inv_pos.2 (hpos x)) (h1.trans h)
    · convert d.isCompact q⁻¹ (inv_pos.2 h) using 1
      exact Set.ext fun x => inv_le_comm₀ (hpos x) h
  · refine d.continuousOn_param.comp (ContinuousOn.prodMk ?_ ?_) fun p hp => ?_
    · exact continuousOn_snd.inv₀ fun p hp => ((inv_pos.2 hδ).trans_le hp.2).ne'
    · exact d.continuousOn_proj.comp continuousOn_fst fun p hp => (hle _ hp.1).trans_lt hδc
    · exact ⟨(hq _ hp.2).1, (hq _ hp.2).2.trans_lt hδc⟩
  · rw [inv_inv]
    exact d.param_dist x ((hle x hx).trans_lt hδc)
  · rw [hdp x q h, inv_inv]
  · change f (e (d.param (q⁻¹, c.proj (e x)))) = f (e x)
    rw [hfg _ ((hdp x q h).trans_le (hq q h).2), hfg _ (hle x hx)]
    exact congrArg g (d.proj_param _ _ (hq q h).1 ((hq q h).2.trans_lt hδc))

/-! ### The embedding -/

/-- The Euclidean space `ℝⁿ × ℝⁿ`. -/
abbrev DoubleSpace (n : ℕ) : Type := WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))

/-- The exchange of the two factors of `ℝⁿ × ℝⁿ`. -/
abbrev exchange (n : ℕ) : DoubleSpace n →L[ℝ] DoubleSpace n := swapL (EuclideanSpace ℝ (Fin n))

theorem inner_exchange {n : ℕ} (a b : DoubleSpace n) :
    ⟪exchange n a, exchange n b⟫_ℝ = ⟪a, b⟫_ℝ := add_comm _ _

theorem norm_exchange {n : ℕ} (a : DoubleSpace n) : ‖exchange n a‖ = ‖a‖ := by
  rw [norm_eq_sqrt_real_inner, inner_exchange, ← norm_eq_sqrt_real_inner]

/-- **Equivariant embeddings of the interior** in a Euclidean space `ℝⁿ × ℝⁿ` with the exchange of
the factors. -/
theorem IsInterior.exists_embedding [IsManifold (𝓡∂ (m + 1)) ∞ W] [CompactSpace W] [T2Space W]
    [IsManifold (𝓡 (m + 1)) ∞ X] (hX : IsInterior m T S e)
    (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T) (hT : Function.Involutive T) :
    ∃ (n : ℕ) (θ : X → DoubleSpace n),
      IsSmoothEmbedding (𝓡 (m + 1)) 𝓘(ℝ, DoubleSpace n) ∞ θ ∧ ∀ x, θ (S x) = exchange n (θ x) := by
  obtain ⟨n, j, hj, hjc, hji⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ (m + 1)) (M := W)
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n))).symm
  let θ : X → DoubleSpace n := fun x => L (j (e x), j (T (e x)))
  have h1 : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (j ∘ e) := hj.comp hX.contMDiff
  have h2 : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (j ∘ T ∘ e) :=
    hj.comp (hsm.comp hX.contMDiff)
  have h3 : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, DoubleSpace n) ∞ θ :=
    L.contDiff.contMDiff.comp (h1.prodMk_space h2)
  let p : DoubleSpace n →L[ℝ] EuclideanSpace ℝ (Fin n) := WithLp.fstL 2 ℝ _ _
  refine ⟨n, θ, ⟨h3.isImmersion_of_injective_mfderiv (by simp) fun x => ?_, ?_⟩, fun x => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h4 := p.mvfderiv_comp_apply ((h3 x).mdifferentiableAt (n := ∞) (by simp)) v
    have h5 : mvfderiv (𝓡 (m + 1)) θ x v = 0 :=
      (mvfderiv_apply_eq_mfderiv_apply _ _ _).trans hv
    rw [h5, map_zero] at h4
    have h6 : mvfderiv (𝓡 (m + 1)) (j ∘ e) x v = 0 := h4
    rw [hX.mvfderiv_comp hj] at h6
    refine (hX.bijective_mfderiv x).1 ((hji _ ?_).trans (map_zero _).symm)
    rw [map_zero, ← mvfderiv_apply_eq_mfderiv_apply]
    exact h6
  · exact .of_comp h3.continuous p.continuous (hjc.isEmbedding.comp hX.isOpenEmbedding.isEmbedding)
  · change L (j (e (S x)), j (T (e (S x)))) = L (j (T (e x)), j (e x))
    rw [hX.apply_invol, hT]

/-! ### The tube -/

/-- **Adapted functions with a tube.** Let `Y` be the set of the zeros of the normal field `ξ₁` on
the fixed set of `T`. The data are a function `f` on `W`, adapted to `ξ₁`, equal to `g ∘ proj` on
the collar `{dist ≤ δ}`, whose critical zeros are the points of `Y`; an equivariant embedding `θ` of
the interior `X` in a Euclidean space with a retraction; and a tube of `Y` in `X`, over the normal
vectors of the fixed set. -/
structure AdaptedTube (T : W → W) (S : X → X) (e : X → W) (c : ClosedCollar W M)
    [IsManifold (𝓡∂ (m + 1)) ∞ W] (ξ₁ : ∀ x : W, TangentSpace (𝓡∂ (m + 1)) x) (g : M → ℝ) where
  /-- the function -/
  f : W → ℝ
  /-- the length of the collar on which the function is given -/
  δ : ℝ
  /-- the dimension of the Euclidean space -/
  n : ℕ
  /-- the embedding -/
  θ : X → DoubleSpace n
  /-- the domain of the retraction -/
  O : Set (DoubleSpace n)
  /-- the retraction -/
  r : DoubleSpace n → X
  /-- the radius of the tube -/
  ρ : ℝ
  /-- the tube -/
  tube : totalSpace (θ '' (e ⁻¹' zeroSet (𝓡∂ (m + 1)) T ξ₁)) (normalProj (exchange n) (θ ∘ r)) → X
  /-- the coordinates `(y, u, w)` in the tube -/
  coord : X → DoubleSpace n × DoubleSpace n × DoubleSpace n
  pos : 0 < δ
  lt_size : δ < c.size
  isAdapted : IsAdapted (𝓡∂ (m + 1)) T ξ₁ f
  apply_eq : ∀ x, c.dist x ≤ δ → f x = g (c.proj x)
  critical_iff : ∀ x, (f x = 0 ∧ mvfderiv (𝓡∂ (m + 1)) f x = 0) ↔ x ∈ zeroSet (𝓡∂ (m + 1)) T ξ₁
  lt_dist : ∀ x ∈ zeroSet (𝓡∂ (m + 1)) T ξ₁, δ < c.dist x
  isSmoothEmbedding : IsSmoothEmbedding (𝓡 (m + 1)) 𝓘(ℝ, DoubleSpace n) ∞ θ
  embedding_invol : ∀ x, θ (S x) = exchange n (θ x)
  isRetraction : IsOrthogonalRetraction (𝓡 (m + 1)) S (exchange n) θ O r
  isCompact : IsCompact (e ⁻¹' zeroSet (𝓡∂ (m + 1)) T ξ₁)
  continuousOn : ContinuousOn (normalProj (exchange n) (θ ∘ r))
    (θ '' (e ⁻¹' zeroSet (𝓡∂ (m + 1)) T ξ₁))
  isNormalTube : IsNormalTube (𝓡 (m + 1)) S (f ∘ e) θ (e ⁻¹' zeroSet (𝓡∂ (m + 1)) T ξ₁)
    (normalProj (exchange n) (θ ∘ r)) ρ tube coord
  exists_model : ∃ l, TubeModel (exchange n) (θ ∘ r) l (θ '' (e ⁻¹' zeroSet (𝓡∂ (m + 1)) T ξ₁)) ∧
    ∀ y ∈ e ⁻¹' zeroSet (𝓡∂ (m + 1)) T ξ₁, ∀ᶠ v in 𝓝 (θ y), l v = f (e (r v))
  exists_pair : ∃ (N : ℕ) (h k : W → EuclideanSpace ℝ (Fin N)), IsOddPair (𝓡∂ (m + 1)) T ξ₁ h k ∧
    ∀ y ∈ zeroSet (𝓡∂ (m + 1)) T ξ₁, ∀ᶠ x in 𝓝 y, f x = ⟪h x, k x⟫_ℝ

/-- **Existence of adapted functions with a tube.** Let `ξ₁` be a transverse normal field on `W`
that extends the field `ξ` on the boundary `M` without zeros on the fixed set, and `g` a function
on `M` adapted to `ξ` with regular zeros. Then there is an adapted function with the end `g` and
with a tube of the zeros of `ξ₁`. -/
theorem nonempty_adaptedTube [IsManifold (𝓡∂ (m + 1)) ∞ W] [CompactSpace W] [T2Space W]
    [SecondCountableTopology X] [Nonempty X] [IsManifold (𝓡 (m + 1)) ∞ X]
    (hX : IsInterior m T S e) (hT : Function.Involutive T)
    (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T)
    (hc : IsSmoothCollar (𝓡∂ (m + 1)) (𝓡 m) T τ i c)
    (hr : range e = {x | 0 < c.dist x}) {ξ : ∀ y : M, TangentSpace (𝓡 m) y}
    {ξ₁ : ∀ x : W, TangentSpace (𝓡∂ (m + 1)) x} (hξ : IsNormalField (𝓡∂ (m + 1)) T ξ₁)
    (ht : IsTransverseField (𝓡∂ (m + 1)) T ξ₁)
    (hrel : ∀ y, τ y = y → mfderiv (𝓡 m) (𝓡∂ (m + 1)) i y (ξ y) = ξ₁ (i y))
    (h0 : ∀ y, τ y = y → ξ y ≠ 0) {g : M → ℝ} (hg : IsAdapted (𝓡 m) τ ξ g)
    (hgr : HasRegularZeros (𝓡 m) g) : Nonempty (AdaptedTube T S e c ξ₁ g) := by
  obtain ⟨f, n₁, h, k, δ, hδ, hδc, hf, hfg, hfY, hYδ, P, hP⟩ :=
    exists_isAdapted_extension hc hT hsm hξ hrel h0 hg hgr hX.contMDiff hr
  have hYr : zeroSet (𝓡∂ (m + 1)) T ξ₁ ⊆ range e := fun x hx => by
    rw [hr]
    exact hδ.trans (hYδ x hx)
  have hC := hX.isCriticalPair hsm hξ ht hf hfY hYr P hP
  obtain ⟨n, θ, hθ, hθT⟩ := hX.exists_embedding hsm hT
  obtain ⟨O, r, hO⟩ := exists_isOrthogonalRetraction hX.invol hX.contMDiff_invol
    (σ := exchange n) (fun _ => rfl) norm_exchange hθ hθT
  have hθi : ∀ x, Function.Injective (mvfderiv (𝓡 (m + 1)) θ x) := fun x v w hvw => by
    refine mfderiv_injective_of_isSmoothEmbedding hθ x ?_
    rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply] at hvw
    exact hvw
  obtain ⟨hQ, ρ, t, G, hN⟩ := exists_isNormalTube hC hX.contMDiff_invol (fun _ => rfl)
    inner_exchange hθ.contMDiff hθi hθT hO
  exact ⟨⟨f, δ, n, θ, O, r, ρ, t, G, hδ, hδc, hf, hfg, hfY, hYδ, hθ, hθT, hO, hC.isCompact, hQ, hN,
    exists_tubeModel hC hX.contMDiff_invol (fun _ => rfl) inner_exchange hθ.contMDiff hθi hθT hO,
    n₁, h, k, P, hP⟩⟩

/-! ### The cut data -/

variable [IsManifold (𝓡∂ (m + 1)) ∞ W] {ξ₁ : ∀ x : W, TangentSpace (𝓡∂ (m + 1)) x} {g : M → ℝ}

/-- **The cut data of an adapted function with a tube.** For a small number `s` and a large level
`a` the tube and the collar satisfy the hypotheses of `TopComb.OddFunctionTubes.IsTubeOf.cut`, and
the classes of `low ∪ part` are detected by `core` for all small parameters. -/
theorem AdaptedTube.exists_detects [CompactSpace W] [T2Space X] [Nonempty X]
    (D : AdaptedTube T S e c ξ₁ g) (hX : IsInterior m T S e)
    (hc : IsSmoothCollar (𝓡∂ (m + 1)) (𝓡 m) T τ i c) (hr : range e = {x | 0 < c.dist x}) :
    ∃ (s a δ₀ : ℝ) (htube : IsTubeOf S (D.f ∘ e) fstSq sndSq shrinkTotal swapTotal D.tube s)
      (hcol : IsCollarOf S (D.f ∘ e) (fun x => (c.dist (e x))⁻¹) a
        (fun x q => (c.interior hX.isOpenEmbedding hr).param (q⁻¹, c.proj (e x)))),
      D.δ⁻¹ < a ∧ 4 * s ≤ D.ρ ^ 2 ∧
      (∀ p, fstSq p + sndSq p < 4 * s → (c.dist (e (D.tube p)))⁻¹ < a) ∧ 0 < δ₀ ∧ 128 * δ₀ ≤ s ∧
      ∀ ε (hε : 0 < ε) (hεs : 8 * ε < s), ε ≤ δ₀ →
        ∀ (K : Type) [CommRing K] (l : ℕ), (htube.cut hcol hε hεs).Detects K l := by
  have hf := D.isAdapted
  have hδ := D.pos
  have hYc := D.isCompact.image D.isSmoothEmbedding.contMDiff.continuous
  have hρ : 0 < D.ρ ^ 2 := pow_pos D.isNormalTube.pos 2
  have ht₀ := D.isNormalTube.isTubeOf hYc D.continuousOn (S := D.ρ ^ 2 / 4) (by linarith)
    (by linarith)
  have htube := D.isNormalTube.isTubeOf hYc D.continuousOn (S := D.ρ ^ 2 / 8) (by linarith)
    (by linarith)
  have hcol₀ := hX.isCollarOf hc hr hf.contMDiff.continuous hf.odd hδ D.lt_size D.apply_eq
  -- the tube has a bounded level
  have hK := (ht₀.isCompact_le (D.ρ ^ 2 / 2)).image_of_continuousOn
    (ht₀.continuousOn.mono fun p (hp : _ ≤ _) => (by linarith :
      fstSq p + sndSq p < 4 * (D.ρ ^ 2 / 4)))
  obtain ⟨C, hCb⟩ := hK.exists_bound_of_continuousOn hcol₀.continuous_level.continuousOn
  let a : ℝ := max C D.δ⁻¹ + 1
  have ha : D.δ⁻¹ < a := (le_max_right C _).trans_lt (lt_add_one _)
  have hta : ∀ p, fstSq p + sndSq p < 4 * (D.ρ ^ 2 / 8) → (c.dist (e (D.tube p)))⁻¹ < a :=
    fun p hp => ((Real.le_norm_self _).trans (hCb _ ⟨p, (by linarith :
      fstSq p + sndSq p ≤ D.ρ ^ 2 / 2), rfl⟩)).trans_lt
        ((le_max_left C _).trans_lt (lt_add_one _))
  have ha' : 0 < a := (inv_pos.2 hδ).trans ha
  have hcol := hX.isCollarOf hc hr hf.contMDiff.continuous hf.odd (δ := a⁻¹) (inv_pos.2 ha')
    ((inv_le_of_inv_le₀ hδ ha.le).trans_lt D.lt_size)
    fun x hx => D.apply_eq x (hx.trans (inv_le_of_inv_le₀ hδ ha.le))
  rw [inv_inv] at hcol
  obtain ⟨δ₀, hδ₀, hδs, hdet⟩ := htube.exists_detects hcol hta fun x hx hl => by
    refine hasFlatChart_of_mfderiv_real (hf.contMDiff.comp hX.contMDiff) fun h1 => hl.ne' ?_
    have h2 : mvfderiv (𝓡 (m + 1)) (D.f ∘ e) x = 0 := ContinuousLinearMap.ext fun v =>
      (mvfderiv_apply_eq_mfderiv_apply _ _ _).trans (DFunLike.congr_fun h1 v)
    have h3 : e x ∈ zeroSet (𝓡∂ (m + 1)) T ξ₁ :=
      (D.critical_iff _).1 ⟨hx, (hX.mvfderiv_eq_zero_iff hf.contMDiff x).1 h2⟩
    let p₀ : totalSpace (D.θ '' (e ⁻¹' zeroSet (𝓡∂ (m + 1)) T ξ₁))
      (normalProj (exchange D.n) (D.θ ∘ D.r)) := zeroTotal ⟨D.θ x, x, h3, rfl⟩
    have h4 : D.tube p₀ = x := D.isSmoothEmbedding.isEmbedding.injective
      (D.isNormalTube.apply_zero _)
    have h5 : fstSq p₀ + sndSq p₀ = 0 := by
      change ‖(0 : DoubleSpace D.n)‖ ^ 2 + ‖(0 : DoubleSpace D.n)‖ ^ 2 = 0
      simp
    have h6 := htube.level_apply (p := p₀) (by rw [h5]; linarith)
    rwa [h4, h5, min_eq_left (by linarith)] at h6
  exact ⟨D.ρ ^ 2 / 8, a, δ₀, htube, hcol, ha, by linarith, hta, hδ₀, hδs, hdet⟩

end Interior

end TopComb.NormalFieldCuts
