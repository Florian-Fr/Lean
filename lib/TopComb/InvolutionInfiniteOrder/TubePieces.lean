module

public import TopComb.InvolutionInfiniteOrder.DoubledBundles
public import TopComb.OddFunctionTubes.InvolutionCut

@[expose] public section

/-!
# The tube of an odd function as a piece of the cut data

Let `J` be a smooth involution of a Euclidean space `E`, `φ` an odd function with the tube `e` of
its critical points `Y` on the fixed set of `J`, and let `ν` be the bundle of the `(-1)`-eigenspaces
of `dJ` over `Y`.

* `TopComb.tubeEmbedding`: the open embedding `(y, u, w) ↦ e(y, u, w)` of the tube
  `{|u|² + |w|² < S}` of `ν ⊕ ν` in `E`; it carries the exchange of `u` and `w` to `J`.
* `TopComb.isLowerSet_preimage_low`: the preimage of the set `low` of the cut data is a lower set.
* `TopComb.isTransverseZeroSet_tube`: `Y` is the zero set of the transverse section `(u, w)` of the
  pull back of `ν ⊕ ν` over the image of the tube.

This is the local picture at the critical points in the proof of Bredon, *Introduction to Compact
Transformation Groups*, Theorem VI.8.6 (p. 346).
-/

noncomputable section

open Set Function Topology Module
open TopComb.BaseBordism TopComb.InvolutionSignature TopComb.OddFunctionTubes

open scoped ContDiff

namespace TopComb

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : E → E} {φ : E → ℝ} {ρ S : ℝ}
  {e : totalSpace (fixedCritical J φ) (normalPart J) → E} {H : E → E × E × E}

/-- The sum of two copies of an operator is a smooth function of the operator. -/
theorem contDiff_prodMap_self {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ContDiff ℝ ∞ fun f : V →L[ℝ] V => f.prodMap f :=
  (ContinuousLinearMap.prodMapL ℝ V V V V).contDiff.comp
    ((contDiff_id (E := V →L[ℝ] V)).prodMk (contDiff_id (E := V →L[ℝ] V)))

/-- The projections to the `(-1)`-eigenspaces of `dJ` over a subset. -/
def normalProj (hJ : ContDiff ℝ ∞ J) (Y : Set E) : C(Y, E →L[ℝ] E) :=
  ⟨fun y => normalPart J y, (contDiff_normalPart hJ).continuous.comp continuous_subtype_val⟩

/-- The point `(y, u, w)` of the total space. -/
def tubePoint (hJ : ContDiff ℝ ∞ J) {Y : Set E} {ρ : ℝ} (z : doubleTube (normalProj hJ Y) ρ) :
    totalSpace Y (normalPart J) :=
  ⟨(z.1.1, z.1.2.1, z.1.2.2), z.1.1.2, z.2.1, z.2.2.1⟩

theorem normSqTotal_tubePoint (hJ : ContDiff ℝ ∞ J) {Y : Set E} {ρ : ℝ}
    (z : doubleTube (normalProj hJ Y) ρ) : normSqTotal (tubePoint hJ z) < ρ ^ 2 := z.2.2.2

/-- The tube is an open subset of the total space. -/
theorem isOpenEmbedding_tubePoint (hJ : ContDiff ℝ ∞ J) {Y : Set E} {ρ : ℝ} :
    IsOpenEmbedding (tubePoint hJ : doubleTube (normalProj hJ Y) ρ → _) := by
  let h : doubleTube (normalProj hJ Y) ρ ≃ₜ {p : totalSpace Y (normalPart J) |
      normSqTotal p < ρ ^ 2} :=
    { toFun := fun z => ⟨tubePoint hJ z, normSqTotal_tubePoint hJ z⟩
      invFun := fun p => ⟨(⟨p.1.1.1, p.1.2.1⟩, p.1.1.2.1, p.1.1.2.2), p.1.2.2.1, p.1.2.2.2, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        unfold tubePoint
        fun_prop
      continuous_invFun := by fun_prop }
  exact (isOpen_ballBundle ρ).isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding

theorem range_tubePoint (hJ : ContDiff ℝ ∞ J) {Y : Set E} {ρ : ℝ} :
    range (tubePoint hJ : doubleTube (normalProj hJ Y) ρ → _) = {p | normSqTotal p < ρ ^ 2} := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    exact normSqTotal_tubePoint hJ z
  · intro hp
    exact ⟨⟨(⟨p.1.1, p.2.1⟩, p.1.2.1, p.1.2.2), p.2.2.1, p.2.2.2, hp⟩, rfl⟩

section Embedding

variable (hJ : ContDiff ℝ ∞ J)
  (ht : IsTubeOf J φ fstSq sndSq shrinkTotal swapTotal e S)
include ht

/-- The points of the tube of radius `√S`. -/
theorem fstSq_add_sndSq_tubePoint (z : doubleTube (normalProj hJ (fixedCritical J φ)) (√S)) :
    fstSq (tubePoint hJ z) + sndSq (tubePoint hJ z) < S :=
  (normSqTotal_tubePoint hJ z).trans_eq (Real.sq_sqrt ht.pos.le)

/-- **The tube as an open subset of** `E`: the map `(y, u, w) ↦ e(y, u, w)` for
`|u|² + |w|² < S`. -/
def tubeEmbedding : C(doubleTube (normalProj hJ (fixedCritical J φ)) (√S), E) :=
  ⟨fun z => e (tubePoint hJ z), continuousOn_univ.1 (ht.continuousOn.comp
    (isOpenEmbedding_tubePoint hJ).continuous.continuousOn fun z _ => by
      have := fstSq_add_sndSq_tubePoint hJ ht z
      have := ht.pos
      change _ < 4 * S
      linarith)⟩

theorem isOpenEmbedding_tubeEmbedding : IsOpenEmbedding (tubeEmbedding hJ ht) := by
  have h (z : doubleTube (normalProj hJ (fixedCritical J φ)) (√S)) :
      fstSq (tubePoint hJ z) + sndSq (tubePoint hJ z) < 4 * S := by
    have := fstSq_add_sndSq_tubePoint hJ ht z
    have := ht.pos
    linarith
  refine .of_continuous_injective_isOpenMap (tubeEmbedding hJ ht).continuous
    (fun z z' hz => (isOpenEmbedding_tubePoint hJ).injective (ht.injOn (h z) (h z') hz))
    fun O hO => ?_
  have h₁ := ht.isOpen_image (tubePoint hJ '' O) (by rintro _ ⟨z, -, rfl⟩; exact h z)
    ((isOpenEmbedding_tubePoint hJ).isOpenMap O hO)
  rwa [image_image] at h₁

theorem range_tubeEmbedding : range (tubeEmbedding hJ ht) = {x | ht.level x < S} := by
  rw [ht.setOf_level_lt]
  have h₁ := range_tubePoint (ρ := √S) hJ (Y := fixedCritical J φ)
  rw [Real.sq_sqrt ht.pos.le] at h₁
  exact (range_comp e _).trans (congrArg (e '' ·) h₁)

theorem tubeEmbedding_tubeSwap (z) :
    tubeEmbedding hJ ht (tubeSwap _ _ z) = J (tubeEmbedding hJ ht z) :=
  ht.apply_swap (tubePoint hJ z) (by
    have := fstSq_add_sndSq_tubePoint hJ ht z
    have := ht.pos
    linarith)

/-- **The set** `low` **in the tube** is a lower set. -/
theorem isLowerSet_preimage_low {r : E → ℝ} {a δ : ℝ}
    (hr : ∀ p, fstSq p + sndSq p < 4 * S → r (e p) < a) (hδ : 0 < δ) (hδS : 8 * δ < S) :
    IsLowerSet (tubeEmbedding hJ ht ⁻¹' ht.low r a δ) := by
  have hS := ht.pos
  have h (z : doubleTube (normalProj hJ (fixedCritical J φ)) (√S)) :
      fstSq (tubePoint hJ z) + sndSq (tubePoint hJ z) < 2 * S := by
    have := fstSq_add_sndSq_tubePoint hJ ht z
    linarith
  constructor
  · intro z hz h₀
    have h₁ : 0 < ‖z.1.2.1‖ ^ 2 := ht.fst_pos_of_mem_low hr hδ (h z) hz
    rw [h₀, norm_zero, zero_pow two_ne_zero] at h₁
    exact lt_irrefl _ h₁
  · intro z hz t ht₀ ht₁ hzt
    refine ht.mem_low_of_le hr (h z) (h _) le_rfl ?_ hz
    change ‖t • z.1.2.2‖ ^ 2 ≤ ‖z.1.2.2‖ ^ 2
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_smul, Real.norm_of_nonneg ht₀]
    exact mul_le_of_le_one_left (norm_nonneg _) ht₁
  · intro y u hu hz s hs hsu
    refine ht.mem_low_of_le hr (h ⟨_, hu⟩) (h _) ?_ le_rfl hz
    change ‖u‖ ^ 2 ≤ ‖s • u‖ ^ 2
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hs)]
    exact le_mul_of_one_le_left (norm_nonneg _) hs
  · refine ⟨√(S / 2), Real.sqrt_pos.2 (by linarith), Real.sqrt_lt_sqrt (by linarith) (by linarith),
      fun y u hu hη => ?_⟩
    have h₁ : S / 2 ≤ ‖u‖ ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hη 2
      rwa [Real.sq_sqrt (by linarith)] at this
    have h₂ : ‖u‖ ^ 2 + ‖(0 : E)‖ ^ 2 < 2 * S := h ⟨_, hu⟩
    rw [norm_zero, zero_pow two_ne_zero, add_zero] at h₂
    refine ht.mem_low_of_snd_eq_zero hr hδ (p := tubePoint hJ ⟨(y, u, 0), hu⟩) h₂ ?_ ?_
    · change ‖(0 : E)‖ ^ 2 = 0
      rw [norm_zero, zero_pow two_ne_zero]
    · change 8 * δ < 3 * ‖u‖ ^ 2
      linarith

omit ht in
theorem tubePoint_mem_ballBundle (h₀ : 0 < S) (hS : 4 * S ≤ ρ ^ 2)
    (z : doubleTube (normalProj hJ (fixedCritical J φ)) (√S)) :
    tubePoint hJ z ∈ ballBundle _ _ ρ := by
  have h₁ : normSqTotal (tubePoint hJ z) < S :=
    (normSqTotal_tubePoint hJ z).trans_eq (Real.sq_sqrt h₀.le)
  exact h₁.trans_le (by linarith)

variable (he : IsOddTube J φ ρ e H) (hS : 4 * S ≤ ρ ^ 2)
include he hS

/-- The inverse of the tube. -/
theorem inverse_tubeEmbedding (z) : H (tubeEmbedding hJ ht z) = (tubePoint hJ z).1 :=
  he.left_inv _ (tubePoint_mem_ballBundle hJ ht.pos hS z)

omit he hS in
theorem tubeEmbedding_zero (he : IsOddTube J φ ρ e H) (y : fixedCritical J φ)
    (h : (y, (0 : E), (0 : E)) ∈ doubleTube (normalProj hJ (fixedCritical J φ)) (√S)) :
    tubeEmbedding hJ ht ⟨_, h⟩ = y := he.apply_zero y

omit he in
theorem range_tubeEmbedding_subset : range (tubeEmbedding hJ ht) ⊆ e '' ballBundle _ _ ρ := by
  rintro _ ⟨z, rfl⟩
  exact ⟨_, tubePoint_mem_ballBundle hJ ht.pos hS z, rfl⟩

/-- The projection of the tube to the fixed set. -/
def tubeBase : C(range (tubeEmbedding hJ ht), {x | J x = x}) :=
  ⟨fun p => ⟨(H p).1, by
      obtain ⟨_, z, rfl⟩ := p
      rw [inverse_tubeEmbedding hJ ht he hS]
      exact z.1.1.2.1⟩, by
    refine Continuous.subtype_mk (continuous_fst.comp ?_) _
    exact continuousOn_iff_continuous_domRestrict.1 (he.smooth_inv.continuousOn.mono
      (range_tubeEmbedding_subset hJ ht hS))⟩

/-- **The critical points on the fixed set as a transverse zero set**: over the image of the tube
the section `(u, w)` of the pull back of `ν ⊕ ν` is transverse to zero, and its zeros are the points
of `Y`. -/
theorem isTransverseZeroSet_tube (hi : Function.Involutive J) (hY : IsCompact (fixedCritical J φ)) :
    IsTransverseZeroSet (dblProj (normalProj hJ {x | J x = x})) (range (tubeEmbedding hJ ht))
      (tubeBase hJ ht he hS) (fun x => (normalPart J (H x).1).prodMap (normalPart J (H x).1))
      (fun x => (H x).2) (fixedCritical J φ) := by
  have hH := he.smooth_inv.mono (range_tubeEmbedding_subset hJ ht hS)
  have hι := isOpenEmbedding_tubeEmbedding hJ ht
  have hS₀ : 0 < √S := Real.sqrt_pos.2 ht.pos
  have h₀ (y : fixedCritical J φ) :
      (y, (0 : E), (0 : E)) ∈ doubleTube (normalProj hJ (fixedCritical J φ)) (√S) :=
    ⟨map_zero _, map_zero _, by simpa using pow_pos hS₀ 2⟩
  have hinv := inverse_tubeEmbedding hJ ht he hS
  have hzero (p) (hp : p ∈ range (tubeEmbedding hJ ht)) (h : (H p).2 = 0) :
      ∃ y, p = tubeEmbedding hJ ht ⟨_, h₀ y⟩ := by
    obtain ⟨z, rfl⟩ := hp
    rw [hinv] at h
    exact ⟨z.1.1, congrArg _ (Subtype.ext (Prod.ext rfl h))⟩
  refine ⟨hι.isOpen_range, ?_, fun p => rfl, hH.snd, ?_, ?_, fun p => ⟨fun hp => ?_, fun hp => ?_⟩,
    hY⟩
  · have h₁ : ContDiffOn ℝ ∞ (fun x => normalPart J (H x).1) (range (tubeEmbedding hJ ht)) :=
      (contDiff_normalPart hJ).comp_contDiffOn hH.fst
    exact contDiff_prodMap_self.comp_contDiffOn h₁
  · rintro _ ⟨z, rfl⟩
    change (normalPart J (H _).1 (H _).2.1, normalPart J (H _).1 (H _).2.2) = (H _).2
    rw [hinv]
    exact Prod.ext z.2.1 z.2.2.1
  · intro p hp h v
    obtain ⟨y, rfl⟩ := hzero p hp h
    let u := normalPart J y v.1
    let w := normalPart J y v.2
    have hu : normalPart J y u = u := normalPart_idem hJ hi y.2.1 v.1
    have hw : normalPart J y w = w := normalPart_idem hJ hi y.2.1 v.2
    -- the points `(y, t u, t w)` for small `t`
    let c : ℝ → E × E × E := fun t => (y, t • u, t • w)
    let T : Set ℝ := {t | ‖t • u‖ ^ 2 + ‖t • w‖ ^ 2 < S}
    have hT : T ∈ 𝓝 (0 : ℝ) := by
      refine (isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_
      simpa using ht.pos
    have hz (t) (h : t ∈ T) : ((y, t • u, t • w) : fixedCritical J φ × E × E) ∈
        doubleTube (normalProj hJ (fixedCritical J φ)) (√S) :=
      ⟨map_smul_eq (Q := normalProj hJ (fixedCritical J φ)) hu t,
        map_smul_eq (Q := normalProj hJ (fixedCritical J φ)) hw t,
        lt_of_lt_of_eq h (Real.sq_sqrt ht.pos.le).symm⟩
    obtain ⟨F, hF, hFe⟩ := he.smooth
    have hcT : MapsTo c T (Subtype.val '' ballBundle (fixedCritical J φ) (normalPart J) ρ) :=
      fun t h => ⟨_, tubePoint_mem_ballBundle hJ ht.pos hS ⟨_, hz t h⟩, rfl⟩
    have hFc (t) (h : t ∈ T) : F (c t) = tubeEmbedding hJ ht ⟨_, hz t h⟩ :=
      (hFe _ (tubePoint_mem_ballBundle hJ ht.pos hS ⟨_, hz t h⟩)).symm
    have hc : Differentiable ℝ c := by
      unfold c
      fun_prop
    have h₀T : (0 : ℝ) ∈ T := mem_of_mem_nhds hT
    have hγ : DifferentiableAt ℝ (fun t => F (c t)) 0 :=
      ((hF.differentiableOn (by simp) _ (hcT h₀T)).comp 0 hc.differentiableAt.differentiableWithinAt
        hcT).differentiableAt hT
    have hp₀ : F (c 0) = tubeEmbedding hJ ht ⟨_, h₀ y⟩ := by
      rw [hFc 0 h₀T]
      exact congrArg _ (Subtype.ext (Prod.ext rfl (Prod.ext (zero_smul ℝ u) (zero_smul ℝ w))))
    have hd : HasFDerivAt (fun x => (H x).2) (fderiv ℝ (fun x => (H x).2)
        (tubeEmbedding hJ ht ⟨_, h₀ y⟩)) (F (c 0)) := by
      rw [hp₀]
      exact ((hH.snd.contDiffAt (hι.isOpen_range.mem_nhds hp)).differentiableAt
        (by simp)).hasFDerivAt
    have h₁ := hd.comp_hasDerivAt 0 hγ.hasDerivAt
    have h₂ : HasDerivAt (fun t : ℝ => t • (u, w)) ((1 : ℝ) • (u, w)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (u, w)
    have h₃ : (fun t => (H (F (c t))).2) =ᶠ[𝓝 0] fun t : ℝ => t • (u, w) := by
      filter_upwards [hT] with t h
      rw [hFc t h, hinv]
      rfl
    refine ⟨deriv (fun t => F (c t)) 0, ?_⟩
    have h₄ := h₁.unique (h₂.congr_of_eventuallyEq h₃)
    rw [h₄, one_smul]
    change (normalPart J (H _).1 u, normalPart J (H _).1 w) =
      (normalPart J (H _).1 v.1, normalPart J (H _).1 v.2)
    rw [hinv]
    exact Prod.ext hu hw
  · exact ⟨⟨_, tubeEmbedding_zero hJ ht he ⟨p, hp⟩ (h₀ ⟨p, hp⟩)⟩, by
      have h₁ := hinv ⟨_, h₀ ⟨p, hp⟩⟩
      rw [tubeEmbedding_zero hJ ht he ⟨p, hp⟩] at h₁
      rw [h₁]
      rfl⟩
  · obtain ⟨y, rfl⟩ := hzero p hp.1 hp.2
    rw [tubeEmbedding_zero hJ ht he]
    exact y.2

end Embedding

end TopComb
