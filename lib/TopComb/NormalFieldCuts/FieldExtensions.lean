module

public import TopComb.NormalFieldCuts.EmbeddedFields
public import TopComb.NormalFieldCuts.GenericFields

/-!
# Transverse extensions of normal fields

Let `W` be a compact manifold with the boundary `i : M → W` and a smooth involution `T` that extends
the involution `τ` of `M`, and let `ξ` be a normal field on the fixed set of `τ` without zeros.

* `TopComb.NormalFieldCuts.zeroSet_subset_interior`: the zeros of such an extension are interior
  points;
* `TopComb.NormalFieldCuts.exists_transverse_extension`: `ξ` has an extension to a transverse normal
  field on the fixed set of `T`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Manifold Bundle Module TauCeti TopComb.OddFunctionTubes MeasureTheory

open scoped ContDiff InnerProductSpace

namespace TopComb.NormalFieldCuts

variable {m : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
  [IsManifold (𝓡∂ (m + 1)) ∞ W] {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] {T : W → W} {S : X → X} {e : X → W}

/-- **Equivariant immersions** of a compact manifold with an involution in a Euclidean space
`ℝⁿ × ℝⁿ` with the exchange of the factors. -/
theorem exists_equivariant_immersion [CompactSpace W] [T2Space W]
    (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T) (hT : Function.Involutive T) :
    ∃ (n : ℕ) (θ : W → DoubleSpace n), ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, DoubleSpace n) ∞ θ ∧
      (∀ x, Function.Injective (mvfderiv (𝓡∂ (m + 1)) θ x)) ∧ ∀ x, θ (T x) = exchange n (θ x) := by
  obtain ⟨n, j, hj, -, hji⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ (m + 1)) (M := W)
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n))).symm
  let θ : W → DoubleSpace n := fun x => L (j x, j (T x))
  have h3 : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, DoubleSpace n) ∞ θ :=
    L.contDiff.contMDiff.comp (hj.prodMk_space (hj.comp hsm))
  let p : DoubleSpace n →L[ℝ] EuclideanSpace ℝ (Fin n) := WithLp.fstL 2 ℝ _ _
  refine ⟨n, θ, h3, fun x => (injective_iff_map_eq_zero _).2 fun v hv => ?_, fun x => ?_⟩
  · have h4 := p.mvfderiv_comp_apply ((h3 x).mdifferentiableAt (n := ∞) (by simp)) v
    rw [hv, map_zero] at h4
    have h6 : mvfderiv (𝓡∂ (m + 1)) j x v = 0 := h4
    refine hji x (Eq.trans ?_ (map_zero _).symm)
    rw [← mvfderiv_apply_eq_mfderiv_apply]
    exact h6
  · change L (j (T x), j (T (T x))) = L (j (T x), j x)
    rw [hT]

namespace IsInterior

variable (hX : IsInterior m T S e)

include hX

omit [IsManifold (𝓡∂ (m + 1)) ∞ W] in
/-- **Tangential parts on the interior.** -/
theorem mfderiv_tangentPart {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {θ h : W → V} (hθ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, V) ∞ θ)
    (hθi : ∀ x, Function.Injective (mvfderiv (𝓡∂ (m + 1)) θ x)) (x : X) :
    mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x (tangentPart (𝓡 (m + 1)) (θ ∘ e) (h ∘ e) x) =
      tangentPart (𝓡∂ (m + 1)) θ h (e x) := by
  have hi : ∀ x, Function.Injective (mvfderiv (𝓡 (m + 1)) (θ ∘ e) x) := fun x v w hvw => by
    rw [hX.mvfderiv_comp hθ, hX.mvfderiv_comp hθ] at hvw
    exact (hX.bijective_mfderiv x).1 (hθi _ hvw)
  refine (tangentPart_eq hθi fun v => ?_).symm
  obtain ⟨v, rfl⟩ := (hX.bijective_mfderiv x).2 v
  rw [← hX.mvfderiv_comp hθ, ← hX.mvfderiv_comp hθ]
  exact inner_tangentPart hi x v

/-- **Transversality on the interior.** Let the field `ξ₁` on `W` be the image of the field `η` on
the interior, and let its zeros on the fixed set lie in the interior. If `η` is transverse, so is
`ξ₁`. -/
theorem isTransverseField [IsManifold (𝓡 (m + 1)) ∞ X]
    (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T)
    {ξ₁ : ∀ x : W, TangentSpace (𝓡∂ (m + 1)) x} {η : ∀ x : X, TangentSpace (𝓡 (m + 1)) x}
    (hξ : IsNormalField (𝓡∂ (m + 1)) T ξ₁) (hη : IsNormalField (𝓡 (m + 1)) S η)
    (hr : ∀ x, mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x (η x) = ξ₁ (e x))
    (hY : zeroSet (𝓡∂ (m + 1)) T ξ₁ ⊆ range e) (ht : IsTransverseField (𝓡 (m + 1)) S η) :
    IsTransverseField (𝓡∂ (m + 1)) T ξ₁ := by
  rintro y hy w hw
  obtain ⟨x, rfl⟩ := hY hy
  have hSx : S x = x := hX.invol_eq_iff.2 hy.1
  have hηx : η x = 0 := (hX.bijective_mfderiv x).1 ((hr x).trans (hy.2.trans (map_zero _).symm))
  obtain ⟨w, rfl⟩ := (hX.bijective_mfderiv x).2 w
  obtain ⟨v, hv, hvw⟩ := ht x ⟨hSx, hηx⟩ w ((hX.bijective_mfderiv x).1
    ((hX.mfderiv_invol hsm hSx w).trans (hw.trans
      (map_neg (mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x) w).symm)))
  refine ⟨mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x v, ?_, ?_⟩
  · refine (hX.mfderiv_invol hsm hSx v).symm.trans ?_
    exact congrArg (mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x) hv
  · refine (fieldDeriv_related (hX.contMDiff x) (hη.contMDiff x) (hξ.contMDiff _)
      (.of_forall hr) hηx v).symm.trans ?_
    exact congrArg (mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x) hvw

/-- **The restriction of a normal field to the interior.** -/
theorem exists_isNormalField [CompactSpace W] [T2Space W] [IsManifold (𝓡 (m + 1)) ∞ X]
    (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T) (hT : Function.Involutive T)
    {ξ₁ : ∀ x : W, TangentSpace (𝓡∂ (m + 1)) x} (hξ : IsNormalField (𝓡∂ (m + 1)) T ξ₁) :
    ∃ η : ∀ x : X, TangentSpace (𝓡 (m + 1)) x, IsNormalField (𝓡 (m + 1)) S η ∧
      ∀ x, mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x (η x) = ξ₁ (e x) := by
  obtain ⟨n, θ, hθ, hθi, -⟩ := exists_equivariant_immersion hsm hT
  let h : W → DoubleSpace n := fun x => mvfderiv (𝓡∂ (m + 1)) θ x (ξ₁ x)
  have hh : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, DoubleSpace n) ∞ h := fun x =>
    (hθ x).mvfderiv (hξ.contMDiff x) (by simp)
  have hi : ∀ x, Function.Injective (mvfderiv (𝓡 (m + 1)) (θ ∘ e) x) := fun x v w hvw => by
    rw [hX.mvfderiv_comp hθ, hX.mvfderiv_comp hθ] at hvw
    exact (hX.bijective_mfderiv x).1 (hθi _ hvw)
  let η := tangentPart (𝓡 (m + 1)) (θ ∘ e) (h ∘ e)
  have hη : ∀ x, mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x (η x) = ξ₁ (e x) := fun x =>
    (hX.mfderiv_tangentPart hθ hθi x).trans (tangentPart_eq hθi fun _ => rfl)
  refine ⟨η, ⟨contMDiff_tangentPart (hθ.comp hX.contMDiff) hi (hh.comp hX.contMDiff),
    fun x hx => (hX.bijective_mfderiv x).1 ?_⟩, hη⟩
  refine (hX.mfderiv_invol hsm hx (η x)).trans ?_
  refine (congrArg (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) T (e x)) (hη x)).trans ?_
  refine (hξ.normal _ (hX.invol_eq_iff.1 hx)).trans ?_
  exact (congrArg Neg.neg (hη x)).symm.trans
    (map_neg (mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x) (η x)).symm

/-- **The derivative of a normal field along the fixed set**: at a zero in the interior the
derivative maps the tangent space of the fixed set to its normal space. -/
theorem mfderiv_fieldDeriv [CompactSpace W] [T2Space W] [IsManifold (𝓡 (m + 1)) ∞ X]
    (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T) (hT : Function.Involutive T)
    {ξ₁ : ∀ x : W, TangentSpace (𝓡∂ (m + 1)) x} (hξ : IsNormalField (𝓡∂ (m + 1)) T ξ₁) {y : W}
    (hy : y ∈ zeroSet (𝓡∂ (m + 1)) T ξ₁) (hye : y ∈ range e) {v : TangentSpace (𝓡∂ (m + 1)) y}
    (hv : (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) T y v : EuclideanSpace ℝ (Fin (m + 1))) = v) :
    (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) T y (fieldDeriv (𝓡∂ (m + 1)) ξ₁ y v) :
      EuclideanSpace ℝ (Fin (m + 1))) =
        -(fieldDeriv (𝓡∂ (m + 1)) ξ₁ y v : EuclideanSpace ℝ (Fin (m + 1))) := by
  obtain ⟨x, rfl⟩ := hye
  obtain ⟨η, hη, hr⟩ := hX.exists_isNormalField hsm hT hξ
  have hSx : S x = x := hX.invol_eq_iff.2 hy.1
  have hηx : η x = 0 := (hX.bijective_mfderiv x).1 ((hr x).trans (hy.2.trans (map_zero _).symm))
  obtain ⟨v, rfl⟩ := (hX.bijective_mfderiv x).2 v
  have h1 := TopComb.NormalFieldCuts.mfderiv_fieldDeriv hX.invol hX.contMDiff_invol hη ⟨hSx, hηx⟩
    (v := v) ((hX.bijective_mfderiv x).1 ((hX.mfderiv_invol hsm hSx v).trans hv))
  have h2 := fieldDeriv_related (hX.contMDiff x) (hη.contMDiff x) (hξ.contMDiff _)
    (.of_forall hr) hηx v
  refine (congrArg (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) T (e x)) h2).symm.trans ?_
  refine (hX.mfderiv_invol hsm hSx _).symm.trans ?_
  refine (congrArg (mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x) h1).trans ?_
  exact (map_neg (mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x) _).trans (congrArg Neg.neg h2)

end IsInterior

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] {τ : M → M} {i : M → W}

omit [IsManifold (𝓡∂ (m + 1)) ∞ W] [IsManifold (𝓡 m) ∞ M] in
/-- The inclusion of the boundary has injective derivatives. -/
theorem IsSmoothCollar.injective_mfderiv {c : ClosedCollar W M}
    (hc : IsSmoothCollar (𝓡∂ (m + 1)) (𝓡 m) T τ i c) (hi : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ i)
    (y : M) : Function.Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1)) i y) := by
  have h1 : c.proj ∘ i = id := funext hc.proj_apply
  have h2 := mfderiv_comp y ((hc.contMDiffAt_proj (x := i y) (by
    rw [hc.dist_apply]
    exact c.size_pos)).mdifferentiableAt (by simp))
    ((hi y).mdifferentiableAt (n := ∞) (by simp))
  rw [h1, mfderiv_id] at h2
  exact fun v w hvw => (DFunLike.congr_fun h2 v).trans ((congrArg
    (mfderiv (𝓡∂ (m + 1)) (𝓡 m) c.proj (i y)) hvw).trans (DFunLike.congr_fun h2 w).symm)

/-- **Transverse extensions of normal fields.** Let `W` be a compact manifold with the boundary
`i : M → W` and a smooth involution `T` that extends the involution `τ` of `M`. A normal field `ξ`
on `M` without zeros on the fixed set of `τ` has an extension to a normal field `ξ₁` on `W` that is
transverse on the fixed set of `T`. -/
theorem exists_transverse_extension [CompactSpace W] [T2Space W] [T2Space M] [CompactSpace M]
    [Nonempty M] (hT : Function.Involutive T) (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T)
    (hτ : Function.Involutive τ) (hτs : ContMDiff (𝓡 m) (𝓡 m) ∞ τ)
    (hi : IsSmoothEmbedding (𝓡 m) (𝓡∂ (m + 1)) ∞ i)
    (hib : range i = (𝓡∂ (m + 1)).boundary W) (hiT : ∀ y, i (τ y) = T (i y))
    {ξ : ∀ y : M, TangentSpace (𝓡 m) y} (hξ : IsNormalField (𝓡 m) τ ξ)
    (h0 : ∀ y, τ y = y → ξ y ≠ 0) :
    ∃ ξ₁ : ∀ x : W, TangentSpace (𝓡∂ (m + 1)) x, IsNormalField (𝓡∂ (m + 1)) T ξ₁ ∧
      IsTransverseField (𝓡∂ (m + 1)) T ξ₁ ∧
      ∀ y, τ y = y → mfderiv (𝓡 m) (𝓡∂ (m + 1)) i y (ξ y) = ξ₁ (i y) := by
  obtain ⟨c, hc⟩ := exists_isSmoothCollar hT hsm hτ hτs hi hib hiT
  obtain ⟨X, _, _, S, e, _, _, _, _, hX⟩ := exists_isInterior hT hsm hτ hτs hi hib hiT
  have hr := hX.range_eq_dist hc hib
  obtain ⟨n, θ, hθ, hθi, hθT⟩ := exists_equivariant_immersion hsm hT
  have hs := c.size_pos
  let σ := exchange n
  have hσ : ∀ v, σ (σ v) = v := fun _ => rfl
  have hiM : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ i := hi.contMDiff
  -- the field on the boundary as a map to the Euclidean space
  let h' : M → DoubleSpace n := fun y => mvfderiv (𝓡 m) (θ ∘ i) y (ξ y)
  have hh' : ContMDiff (𝓡 m) 𝓘(ℝ, DoubleSpace n) ∞ h' := fun y =>
    ((hθ.comp hiM) y).mvfderiv (hξ.contMDiff y) (by simp)
  have hθτ : ∀ y, (θ ∘ i) (τ y) = σ ((θ ∘ i) y) := fun y => (congrArg θ (hiT y)).trans (hθT _)
  have hh'σ : ∀ y, τ y = y → σ (h' y) = -h' y := fun y hy => by
    refine (mvfderiv_invol hτs (hθ.comp hiM) hθτ hy (ξ y)).symm.trans ?_
    exact (congrArg (mvfderiv (𝓡 m) (θ ∘ i) y) (hξ.normal y hy)).trans
      (map_neg (mvfderiv (𝓡 m) (θ ∘ i) y) (ξ y))
  let u : M → DoubleSpace n := fun y => (1 / 2 : ℝ) • (h' y - σ (h' y))
  have hu : ContMDiff (𝓡 m) 𝓘(ℝ, DoubleSpace n) ∞ u :=
    ((contDiff_const_smul (1 / 2 : ℝ)).comp
      (contDiff_id.sub σ.contDiff) : ContDiff ℝ ∞ fun v : DoubleSpace n =>
        (1 / 2 : ℝ) • (v - σ v)).contMDiff.comp hh'
  have huσ : ∀ y, σ (u y) = -u y := fun y => by
    change σ ((1 / 2 : ℝ) • (h' y - σ (h' y))) = -((1 / 2 : ℝ) • (h' y - σ (h' y)))
    rw [map_smul, map_sub, hσ, ← smul_neg, neg_sub]
  have huh : ∀ y, τ y = y → u y = h' y := fun y hy => by
    change (1 / 2 : ℝ) • (h' y - σ (h' y)) = h' y
    rw [hh'σ y hy, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num
  -- the extension to the collar
  let q : ℝ → ℝ := fun t => Real.smoothTransition (2 - 3 * t / c.size)
  have hq : ContDiff ℝ ∞ q := Real.smoothTransition.contDiff.comp (contDiff_const.sub
    ((contDiff_const.mul contDiff_id).div_const _))
  have hq0 : ∀ t, 2 * c.size / 3 ≤ t → q t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by
      have : 2 ≤ 3 * t / c.size := (le_div_iff₀ hs).2 (by linarith)
      linarith)
  let h₀ : W → DoubleSpace n := fun x => q (c.dist x) • u (c.proj x)
  have hh₀ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, DoubleSpace n) ∞ h₀ := fun x => by
    rcases lt_or_ge (c.dist x) c.size with hx | hx
    · exact ((hq.contMDiff.comp hc.contMDiff_dist) x).smul
        ((hu _).comp x (hc.contMDiffAt_proj hx))
    · refine (contMDiffAt_const (c := (0 : DoubleSpace n))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const c.continuous_dist).mem_nhds
        (show 2 * c.size / 3 < c.dist x by linarith)] with z hz
      change q (c.dist z) • _ = _
      rw [hq0 _ (le_of_lt hz), zero_smul]
  have hh₀σ : ∀ x, σ (h₀ x) = -h₀ x := fun x => by
    change σ (q (c.dist x) • u (c.proj x)) = -(q (c.dist x) • u (c.proj x))
    rw [map_smul, huσ, smul_neg]
  let ξ₀ := tangentPart (𝓡∂ (m + 1)) θ h₀
  have hξ₀ : IsNormalField (𝓡∂ (m + 1)) T ξ₀ :=
    isNormalField_tangentPart hsm hσ inner_exchange hθ hθi hθT hh₀ hh₀σ
  have hh₀i : ∀ y, τ y = y → h₀ (i y) =
      mvfderiv (𝓡∂ (m + 1)) θ (i y) (mfderiv (𝓡 m) (𝓡∂ (m + 1)) i y (ξ y)) := fun y hy => by
    change q (c.dist (i y)) • u (c.proj (i y)) = _
    have h1 : q (c.dist (i y)) = 1 := by
      rw [hc.dist_apply]
      exact Real.smoothTransition.one_of_one_le (by norm_num)
    rw [h1, one_smul, hc.proj_apply, huh y hy]
    exact mvfderiv_comp_apply y ((hθ _).mdifferentiableAt (n := ∞) (by simp))
      ((hiM y).mdifferentiableAt (n := ∞) (by simp)) (ξ y)
  have hrel : ∀ y, τ y = y → mfderiv (𝓡 m) (𝓡∂ (m + 1)) i y (ξ y) = ξ₀ (i y) := fun y hy =>
    (tangentPart_eq hθi fun v => by rw [hh₀i y hy]).symm
  -- there are no zeros near the boundary
  obtain ⟨δ, hδ, hδY⟩ : ∃ δ, 0 < δ ∧ ∀ x ∈ zeroSet (𝓡∂ (m + 1)) T ξ₀, δ < c.dist x := by
    obtain ⟨_, _, _, P⟩ := exists_isOddPair hT hsm hξ₀
    have hC := (P.isClosed_zeroSet hξ₀ hsm.continuous).isCompact
    have hpos : ∀ x ∈ zeroSet (𝓡∂ (m + 1)) T ξ₀, 0 < c.dist x := fun x hx => by
      refine (c.dist_nonneg x).lt_of_ne' fun h4 => ?_
      have h5 := hc.apply_proj h4
      have h6 : τ (c.proj x) = c.proj x := by
        rw [← hc.proj_invol x (h4.trans_lt hs)]
        exact congrArg c.proj hx.1
      have h7 : ∀ z, z = x → ξ₀ z = 0 := by
        rintro z rfl
        exact hx.2
      refine h0 _ h6 (hc.injective_mfderiv hiM (c.proj x) ?_)
      exact (hrel _ h6).trans ((h7 _ h5).trans (map_zero _).symm)
    rcases (zeroSet (𝓡∂ (m + 1)) T ξ₀).eq_empty_or_nonempty with h1 | h1
    · exact ⟨1, one_pos, fun x hx => (h1.subset hx).elim⟩
    · obtain ⟨x₀, hx₀, h2⟩ := hC.exists_isMinOn h1 c.continuous_dist.continuousOn
      exact ⟨c.dist x₀ / 2, half_pos (hpos x₀ hx₀), fun x hx =>
        (half_lt_self (hpos x₀ hx₀)).trans_le (h2 hx)⟩
  -- the family of perturbations
  let p : ℝ → ℝ := fun t => Real.smoothTransition (t - δ / 2)
  have hp : ContDiff ℝ ∞ p := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hp0 : ∀ t, p t = 0 ↔ t ≤ δ / 2 := fun t =>
    Real.smoothTransition.zero_iff_nonpos.trans sub_nonpos
  let χ : W → ℝ := p ∘ c.dist
  have hχ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ χ := hp.contMDiff.comp hc.contMDiff_dist
  let A : Submodule ℝ (DoubleSpace n) := (σ + .id ℝ (DoubleSpace n)).ker
  have hA : ∀ v : DoubleSpace n, v ∈ A ↔ σ v = -v := fun v =>
    add_eq_zero_iff_eq_neg (a := σ v) (b := v)
  let : MeasurableSpace A := borel A
  have : BorelSpace A := ⟨rfl⟩
  let ν : Measure A := MeasureTheory.Measure.addHaar
  have hhb : ∀ a : A, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, DoubleSpace n) ∞ fun x =>
      χ x • (a : DoubleSpace n) := fun a => hχ.smul contMDiff_const
  let k : A → W → DoubleSpace n := fun a x => h₀ x + χ x • (a : DoubleSpace n)
  have hk : ∀ a, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, DoubleSpace n) ∞ (k a) := fun a =>
    hh₀.add (hhb a)
  have hkσ : ∀ a x, σ (k a x) = -k a x := fun a x => by
    change σ (h₀ x + χ x • (a : DoubleSpace n)) = -(h₀ x + χ x • (a : DoubleSpace n))
    rw [map_add σ (h₀ x), map_smul σ (χ x), hh₀σ, (hA _).1 a.2, smul_neg, neg_add]
  have hξa : ∀ a, IsNormalField (𝓡∂ (m + 1)) T (tangentPart (𝓡∂ (m + 1)) θ (k a)) := fun a =>
    isNormalField_tangentPart hsm hσ inner_exchange hθ hθi hθT (hk a) (hkσ a)
  -- the same on the interior
  let θ' := θ ∘ e
  have hθ' : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, DoubleSpace n) ∞ θ' := hθ.comp hX.contMDiff
  have hθi' : ∀ x, Function.Injective (mvfderiv (𝓡 (m + 1)) θ' x) := fun x v w hvw => by
    have h1 := hX.mvfderiv_comp hθ x
    exact (hX.bijective_mfderiv x).1 (hθi _ ((h1 v).symm.trans (hvw.trans (h1 w))))
  have hθT' : ∀ x, θ' (S x) = σ (θ' x) := fun x =>
    (congrArg θ (hX.apply_invol x)).trans (hθT _)
  have hηa : ∀ a, IsNormalField (𝓡 (m + 1)) S (tangentPart (𝓡 (m + 1)) θ' (k a ∘ e)) := fun a =>
    isNormalField_tangentPart hX.contMDiff_invol hσ inner_exchange hθ' hθi' hθT'
      ((hk a).comp hX.contMDiff) fun x => hkσ a (e x)
  let O : Set X := {x | δ / 2 < c.dist (e x)}
  have hO : IsOpen O := isOpen_lt continuous_const (c.continuous_dist.comp hX.contMDiff.continuous)
  have hnull := exists_null_set_field ν hX.invol hX.contMDiff_invol hO
    (ξ := fun a => tangentPart (𝓡 (m + 1)) θ' (k a ∘ e))
    (ξ₀ := tangentPart (𝓡 (m + 1)) θ' (h₀ ∘ e))
    (B := fun x a => tangentPart (𝓡 (m + 1)) θ' (fun z => χ (e z) • (a : DoubleSpace n)) x)
    hηa (contMDiff_tangentPart hθ' hθi' (hh₀.comp hX.contMDiff))
    (fun a => contMDiff_tangentPart hθ' hθi' ((hhb a).comp hX.contMDiff))
    (fun x => ⟨fun a b => ?_, fun t a => ?_⟩)
    (fun a x => solve_add (E := EuclideanSpace ℝ (Fin (m + 1))) _ _ _) fun x hx hSx w hw => ?_
  · obtain ⟨a, ha⟩ : ∃ a : A, a ∉ {a | ∃ y ∈ O, y ∈ zeroSet (𝓡 (m + 1)) S
        (tangentPart (𝓡 (m + 1)) θ' (k a ∘ e)) ∧ ¬ ∀ w : TangentSpace (𝓡 (m + 1)) y,
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) S y w : EuclideanSpace ℝ (Fin (m + 1))) =
            -(w : EuclideanSpace ℝ (Fin (m + 1))) → ∃ v : TangentSpace (𝓡 (m + 1)) y,
            (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) S y v : EuclideanSpace ℝ (Fin (m + 1))) = v ∧
              fieldDeriv (𝓡 (m + 1)) (tangentPart (𝓡 (m + 1)) θ' (k a ∘ e)) y v = w} := by
      refine not_forall.1 fun h1 => ?_
      exact isOpen_univ.measure_ne_zero ν univ_nonempty
        (measure_mono_null (fun a _ => h1 a) hnull)
    have hnear : ∀ x, c.dist x ≤ δ / 2 → tangentPart (𝓡∂ (m + 1)) θ (k a) x = ξ₀ x := fun x hx => by
      have h1 : k a x = h₀ x := by
        change h₀ x + p (c.dist x) • _ = h₀ x
        rw [(hp0 _).2 hx, zero_smul, add_zero]
      exact congrArg (solve (E := EuclideanSpace ℝ (Fin (m + 1)))
        (mvfderiv (𝓡∂ (m + 1)) θ x)) h1
    have hY : ∀ x ∈ zeroSet (𝓡∂ (m + 1)) T (tangentPart (𝓡∂ (m + 1)) θ (k a)),
        δ / 2 < c.dist x := fun x hx => by
      by_contra! h1
      have h2 := hδY x ⟨hx.1, (hnear x h1).symm.trans hx.2⟩
      linarith
    have hrel' := fun x => hX.mfderiv_tangentPart (h := k a) hθ hθi x
    refine ⟨tangentPart (𝓡∂ (m + 1)) θ (k a), hξa a, hX.isTransverseField hsm (hξa a) (hηa a)
      hrel' (fun x hx => ?_) (fun x hx => ?_), fun y hy => ?_⟩
    · rw [hr]
      exact (half_pos hδ).trans (hY x hx)
    · by_contra h1
      refine ha ⟨x, hY _ ⟨hX.invol_eq_iff.1 hx.1, ?_⟩, hx, h1⟩
      rw [← hrel', hx.2, map_zero]
    · refine (hrel y hy).trans (hnear _ ?_).symm
      rw [hc.dist_apply]
      exact (half_pos hδ).le
  · refine Eq.trans ?_ (solve_add (E := EuclideanSpace ℝ (Fin (m + 1))) _ _ _)
    exact congrArg (solve (E := EuclideanSpace ℝ (Fin (m + 1))) _) (smul_add _ _ _)
  · refine Eq.trans ?_ (solve_smul (E := EuclideanSpace ℝ (Fin (m + 1))) _ _ _)
    exact congrArg (solve (E := EuclideanSpace ℝ (Fin (m + 1))) _) (smul_comm _ _ _)
  · have hχx : χ (e x) ≠ 0 := fun h1 => not_le.2 hx ((hp0 _).1 h1)
    let v : DoubleSpace n := mvfderiv (𝓡 (m + 1)) θ' x w
    have hv : σ v = -v := by
      refine (mvfderiv_invol hX.contMDiff_invol hθ' hθT' hSx w).symm.trans ?_
      exact (congrArg (mvfderiv (𝓡 (m + 1)) θ' x) hw).trans
        (map_neg (mvfderiv (𝓡 (m + 1)) θ' x) w)
    refine ⟨⟨(χ (e x))⁻¹ • v, (hA _).2 (by rw [map_smul, hv, smul_neg])⟩, ?_⟩
    refine tangentPart_eq hθi' fun v' => ?_
    rw [smul_inv_smul₀ hχx]

omit [IsManifold (𝓡∂ (m + 1)) ∞ W] [IsManifold (𝓡 m) ∞ M] in
/-- **The zeros lie in the interior.** If the normal field `ξ₁` of `W` is the image of a field `ξ`
of the boundary `M` at the fixed points of `M`, and `ξ` has no zeros there, then the zeros of `ξ₁`
on the fixed set are interior points of `W`. -/
theorem zeroSet_subset_interior {c : ClosedCollar W M}
    (hc : IsSmoothCollar (𝓡∂ (m + 1)) (𝓡 m) T τ i c) (hi : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ i)
    (hib : range i = (𝓡∂ (m + 1)).boundary W) (hiT : ∀ y, i (τ y) = T (i y))
    {ξ : ∀ y : M, TangentSpace (𝓡 m) y} {ξ₁ : ∀ x : W, TangentSpace (𝓡∂ (m + 1)) x}
    (hrel : ∀ y, τ y = y → mfderiv (𝓡 m) (𝓡∂ (m + 1)) i y (ξ y) = ξ₁ (i y))
    (h0 : ∀ y, τ y = y → ξ y ≠ 0) :
    zeroSet (𝓡∂ (m + 1)) T ξ₁ ⊆ (𝓡∂ (m + 1)).interior W := by
  intro x hx
  by_contra h1
  rw [← mem_compl_iff, ModelWithCorners.compl_interior, ← hib] at h1
  obtain ⟨y, rfl⟩ := h1
  have h2 : τ y = y := by
    rw [← hc.proj_apply (τ y), hiT, hx.1, hc.proj_apply]
  refine h0 y h2 (hc.injective_mfderiv hi y ?_)
  exact (hrel y h2).trans (hx.2.trans (map_zero _).symm)

end TopComb.NormalFieldCuts
