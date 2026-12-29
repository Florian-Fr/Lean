module

public import SymRestr.Lib.GaugeBody
public import SymRestr.Lib.JacksonKernel
public import SymRestr.Lib.JohnRatio

/-!
# Forms that encode a convex body

Let `K` be a convex body in `ℝᵏ` with `0` in its interior and let `S(y) = ½(‖y‖_K + ‖-y‖_K)`. If `L`
is a linear map onto the ellipsoid of largest volume in the unit ball of `S` and `T = √k L`, then
`|y| ≤ S(Ty) ≤ √k |y|` (6.1), and `f = ‖·‖_K ∘ T` is the support function of a convex body in the
ball of radius `2√k`. The forms of Lemma 6.2 for the squared distance to this body, composed with
`T⁻¹`, and the form `|T⁻¹y|²` do not depend on the choice of `L`.

* `SymRestr.CenteredBody k`: the convex bodies in `ℝᵏ` with `0` in their interior;
* `SymRestr.IsJohnMap K T`: the map `T` is `√k L` with `L` as above, with `SymRestr.eq_john` for
  (6.1);
* `SymRestr.bodyForm`, `SymRestr.bodyForm_comp`, `SymRestr.continuous_bodyForm`: the forms, their
  equivariance under linear isometries, and their continuity in the Hausdorff metric;
* `SymRestr.bodySquare`, `SymRestr.bodySquare_comp`, `SymRestr.continuous_bodySquare`: the same for
  the form `|T⁻¹y|²`.
-/

@[expose] public section

noncomputable section

open Set Metric RealInnerProductSpace Topology Filter TopComb.FinslerVolume

namespace SymRestr

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

variable {k : ℕ}

/-- The convex bodies in `ℝᵏ` with `0` in their interior, with the Hausdorff metric. -/
abbrev CenteredBody (k : ℕ) : Type := {K : ConvexBody (𝔼 k) // 0 ∈ interior (K : Set (𝔼 k))}

/-- The Minkowski functional `‖y‖_K`. -/
def CenteredBody.gauge (K : CenteredBody k) (y : 𝔼 k) : ℝ := _root_.gauge (K.1 : Set (𝔼 k)) y

/-- The norm `S(y) = ½(‖y‖_K + ‖-y‖_K)`. -/
def CenteredBody.symm (K : CenteredBody k) : Seminorm ℝ (𝔼 k) := symmSeminorm K.1 K.2

theorem CenteredBody.symm_apply (K : CenteredBody k) (y : 𝔼 k) :
    K.symm y = (K.gauge y + K.gauge (-y)) / 2 := rfl

theorem CenteredBody.isDefinite_symm (K : CenteredBody k) : IsDefinite K.symm :=
  isDefinite_symmSeminorm K.2

theorem CenteredBody.isSublinear (K : CenteredBody k) (T : 𝔼 k →L[ℝ] 𝔼 k) :
    IsSublinear fun y => K.gauge (T y) := (isSublinear_gauge K.2).comp T

/-- The convex body with the support function `‖Ty‖_K`. It is the image of the polar body of `K`
under the adjoint of `T`. -/
def polarImage (K : CenteredBody k) (T : 𝔼 k →L[ℝ] 𝔼 k) : ConvexBody (𝔼 k) :=
  dualBody _ (K.isSublinear T)

/-- The map `T` is `√k L`, where `L` maps the unit ball onto the ellipsoid of largest volume in the
unit ball of `S`. -/
def IsJohnMap (K : CenteredBody k) (T : 𝔼 k →L[ℝ] 𝔼 k) : Prop :=
  ∃ L, IsInscribed K.symm L ∧ T = √k • L

/-- A map `T` as in (6.1). -/
def johnMap (K : CenteredBody k) : 𝔼 k →L[ℝ] 𝔼 k :=
  √k • (exists_isInscribed K.isDefinite_symm).choose

theorem isJohnMap_johnMap (K : CenteredBody k) : IsJohnMap K (johnMap K) :=
  ⟨_, (exists_isInscribed K.isDefinite_symm).choose_spec, rfl⟩

namespace IsJohnMap

variable {K K' : CenteredBody k} {T T' : 𝔼 k →L[ℝ] 𝔼 k}

/-- **(6.1)**: `|y| ≤ S(Ty) ≤ √k |y|`. -/
theorem _root_.SymRestr.eq_john (hT : IsJohnMap K T) (y : 𝔼 k) :
    ‖y‖ ≤ K.symm (T y) ∧ K.symm (T y) ≤ √k * ‖y‖ := by
  obtain ⟨L, hL, rfl⟩ := hT
  have h : K.symm ((√k • L) y) = √k * K.symm (L y) := by
    rw [smul_apply, map_smul_eq_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [h]
  exact ⟨norm_le_sqrt_mul_of_isInscribed K.isDefinite_symm hL y,
    mul_le_mul_of_nonneg_left (hL.1 y) (Real.sqrt_nonneg _)⟩

theorem gauge_le (hT : IsJohnMap K T) (y : 𝔼 k) : K.gauge (T y) ≤ 2 * √k * ‖y‖ := by
  have h1 := gauge_le_two_mul K.2 (T y)
  have h2 := (eq_john hT y).2
  change K.gauge (T y) ≤ 2 * K.symm (T y) at h1
  linarith

theorem norm_le_of_mem (hT : IsJohnMap K T) {z : 𝔼 k} (hz : z ∈ polarImage K T) : ‖z‖ ≤ 2 * √k :=
  norm_le_of_inner_le (by positivity) hT.gauge_le hz

theorem det_ne_zero (hT : IsJohnMap K T) : T.det ≠ 0 := by
  obtain ⟨L, hL, rfl⟩ := hT
  have h1 : (√k • L).det = √k ^ k * L.det := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
      LinearMap.det_smul, finrank_euclideanSpace_fin]
  rw [h1]
  refine mul_ne_zero ?_ (hL.det_ne_zero K.isDefinite_symm)
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  · positivity

theorem inverse_apply (hT : IsJohnMap K T) (y : 𝔼 k) : Ring.inverse T (T y) = y :=
  (inverse_apply_eq hT.det_ne_zero).2.1 y

theorem apply_inverse (hT : IsJohnMap K T) (y : 𝔼 k) : T (Ring.inverse T y) = y :=
  (inverse_apply_eq hT.det_ne_zero).2.2 y

/-- If `‖y‖_{K'} = ‖gy‖_K` for a linear isometry `g`, then `T⁻¹ g T'` is an isometry. -/
theorem norm_inverse_comp (hT : IsJohnMap K T) (hT' : IsJohnMap K' T') (g : 𝔼 k ≃ₗᵢ[ℝ] 𝔼 k)
    (hg : ∀ y, K'.gauge y = K.gauge (g y)) (y : 𝔼 k) : ‖Ring.inverse T (g (T' y))‖ = ‖y‖ := by
  rcases k.eq_zero_or_pos with rfl | hk
  · rw [Subsingleton.elim (Ring.inverse T (g (T' y))) y]
  have h1 := hT.apply_inverse (g (T' y))
  obtain ⟨L, hL, rfl⟩ := hT
  obtain ⟨L', hL', rfl⟩ := hT'
  have hE := IsDefinite.normSeminorm (𝔼 k)
  have hgd : LinearMap.det (g : 𝔼 k →ₗ[ℝ] 𝔼 k) ≠ 0 :=
    (LinearEquiv.isUnit_det' g.toLinearEquiv).ne_zero
  have hS : K'.symm = K.symm.comp (g : 𝔼 k →ₗ[ℝ] 𝔼 k) := Seminorm.ext fun y => by
    rw [Seminorm.comp_apply, K'.symm_apply, K.symm_apply, hg, hg, map_neg]
    rfl
  -- `g ∘ L'` parametrizes the ellipsoid of `K`
  have hgL : IsInscribed K.symm ((g : 𝔼 k →L[ℝ] 𝔼 k).comp L') := by
    refine ⟨fun y => ?_, ?_⟩
    · have h2 := hL'.1 y
      rwa [hS] at h2
    · have h2 : ((g : 𝔼 k →L[ℝ] 𝔼 k).comp L').det =
          LinearMap.det (g : 𝔼 k →ₗ[ℝ] 𝔼 k) * L'.det := by
        rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp]
        rfl
      rw [h2, abs_mul, hL'.2, hS, maxDet_comp_left K.isDefinite_symm hE hgd,
        mul_inv_cancel_left₀ (abs_pos.2 hgd).ne']
  refine norm_eq_of_isInscribed K.isDefinite_symm hL hgL ?_
  have hk' : (√k : ℝ) ≠ 0 := by positivity
  have h2 : √k • L (Ring.inverse (√k • L) (g ((√k • L') y))) = √k • g (L' y) := by
    refine Eq.trans h1 ?_
    rw [smul_apply, map_smul]
  exact smul_right_injective _ hk' h2

/-- The isometry `T⁻¹ g T'`. -/
theorem exists_isometry (hT : IsJohnMap K T) (hT' : IsJohnMap K' T') (g : 𝔼 k ≃ₗᵢ[ℝ] 𝔼 k)
    (hg : ∀ y, K'.gauge y = K.gauge (g y)) :
    ∃ U : 𝔼 k ≃ₗᵢ[ℝ] 𝔼 k, ∀ y, T (U y) = g (T' y) := by
  let U : 𝔼 k →ₗᵢ[ℝ] 𝔼 k :=
    ⟨(((Ring.inverse T).comp (g : 𝔼 k →L[ℝ] 𝔼 k)).comp T').toLinearMap,
      hT.norm_inverse_comp hT' g hg⟩
  exact ⟨U.toLinearIsometryEquiv rfl, fun y => hT.apply_inverse (g (T' y))⟩

end IsJohnMap

/-! ### The forms of a body -/

/-- If `‖Ty‖` is changed by an isometry, then so is the encoding. -/
theorem encoding_polarImage {K K' : CenteredBody k} {T T' : 𝔼 k →L[ℝ] 𝔼 k} (R : ℝ)
    (U : 𝔼 k ≃ₗᵢ[ℝ] 𝔼 k) (h : ∀ y, K'.gauge (T' y) = K.gauge (T (U y))) :
    encoding R (polarImage K' T') = (encoding R (polarImage K T)).comp (sphereMap U) := by
  rw [polarImage, dualBody_comp (K.isSublinear T) (K'.isSublinear T') U h, lemma_6_1_i]
  rfl

/-- The form `Pψ ∘ T⁻¹`, where `ψ` is the squared distance function of the convex body with the
support function `‖·‖_K ∘ T`. -/
def bodyForm {d : ℕ} (P : C(USphere k, ℝ) → Form (𝔼 k) d) (R : ℝ) (K : CenteredBody k) :
    Form (𝔼 k) d :=
  (P (encoding R (polarImage K (johnMap K)))).comp (Ring.inverse (johnMap K))

/-- The form `|T⁻¹y|²`. -/
def bodySquare (K : CenteredBody k) : Form (𝔼 k) 2 :=
  (roundForm (𝔼 k) 1).comp (Ring.inverse (johnMap K))

theorem bodySquare_apply (K : CenteredBody k) (y : 𝔼 k) :
    bodySquare K y = ‖Ring.inverse (johnMap K) y‖ ^ 2 := roundForm_apply 1 _

section

variable {d : ℕ} {P : C(USphere k, ℝ) → Form (𝔼 k) d}
  (hP : ∀ (g : 𝔼 k ≃ₗᵢ[ℝ] 𝔼 k) ψ y, P (ψ.comp (sphereMap g)) y = P ψ (g y))

include hP in
theorem bodyForm_eq {K K' : CenteredBody k} {T T' : 𝔼 k →L[ℝ] 𝔼 k} (R : ℝ) (hT : IsJohnMap K T)
    (hT' : IsJohnMap K' T') (g : 𝔼 k ≃ₗᵢ[ℝ] 𝔼 k) (hg : ∀ y, K'.gauge y = K.gauge (g y)) (y : 𝔼 k) :
    P (encoding R (polarImage K' T')) (Ring.inverse T' y) =
      P (encoding R (polarImage K T)) (Ring.inverse T (g y)) := by
  obtain ⟨U, hU⟩ := hT.exists_isometry hT' g hg
  rw [encoding_polarImage R U fun y => by rw [hU, hg], hP]
  congr 1
  rw [← hT.inverse_apply (U _), hU, hT'.apply_inverse]

include hP in
/-- **Equivariance.** If `K'` is the body with `‖y‖_{K'} = ‖gy‖_K`, for a linear isometry `g`, then
its forms are the forms of `K` composed with `g`. -/
theorem bodyForm_comp (R : ℝ) {K K' : CenteredBody k} (g : 𝔼 k ≃ₗᵢ[ℝ] 𝔼 k)
    (hg : ∀ y, K'.gauge y = K.gauge (g y)) (y : 𝔼 k) :
    bodyForm P R K' y = bodyForm P R K (g y) :=
  bodyForm_eq hP R (isJohnMap_johnMap K) (isJohnMap_johnMap K') g hg y

theorem norm_inverse_eq {K K' : CenteredBody k} {T T' : 𝔼 k →L[ℝ] 𝔼 k} (hT : IsJohnMap K T)
    (hT' : IsJohnMap K' T') (g : 𝔼 k ≃ₗᵢ[ℝ] 𝔼 k) (hg : ∀ y, K'.gauge y = K.gauge (g y)) (y : 𝔼 k) :
    ‖Ring.inverse T' y‖ = ‖Ring.inverse T (g y)‖ := by
  have h := hT.norm_inverse_comp hT' g hg (Ring.inverse T' y)
  rw [hT'.apply_inverse] at h
  exact h.symm

theorem bodySquare_comp {K K' : CenteredBody k} (g : 𝔼 k ≃ₗᵢ[ℝ] 𝔼 k)
    (hg : ∀ y, K'.gauge y = K.gauge (g y)) (y : 𝔼 k) :
    bodySquare K' y = bodySquare K (g y) := by
  rw [bodySquare_apply, bodySquare_apply,
    norm_inverse_eq (isJohnMap_johnMap K) (isJohnMap_johnMap K') g hg]

/-! ### Continuity -/

theorem eventually_symm_le (K₀ : CenteredBody k) {C : ℝ} (hC : 1 < C) :
    ∀ᶠ K : CenteredBody k in 𝓝 K₀, ∀ y, (K.gauge y ≤ C * K₀.gauge y ∧ K₀.gauge y ≤ C * K.gauge y) ∧
      K.symm y ≤ C * K₀.symm y ∧ K₀.symm y ≤ C * K.symm y := by
  filter_upwards [(continuous_subtype_val.tendsto K₀).eventually (eventually_gauge_le K₀.2 hC)]
    with K hK y
  obtain ⟨h1, h2⟩ := hK K.2 y
  obtain ⟨h3, h4⟩ := hK K.2 (-y)
  refine ⟨⟨h1, h2⟩, ?_, ?_⟩
  all_goals
    rw [K.symm_apply, K₀.symm_apply]
    simp only [CenteredBody.gauge]
    linarith

/-- The bodies with the support functions `‖·‖_K ∘ T` depend continuously on `K` and `T`. -/
theorem tendsto_polarImage {Z : Type*} {l : Filter Z} {K : Z → CenteredBody k} {K₀ : CenteredBody k}
    (hK : Tendsto K l (𝓝 K₀)) {T : Z → 𝔼 k →L[ℝ] 𝔼 k} {T₀ : 𝔼 k →L[ℝ] 𝔼 k}
    (hT : Tendsto T l (𝓝 T₀)) :
    Tendsto (fun z => polarImage (K z) (T z)) l (𝓝 (polarImage K₀ T₀)) := by
  obtain ⟨M', hM'⟩ := (isSublinear_gauge K₀.2).bound
  set M := max M' 1
  have hM0 : 0 < M := lt_max_of_lt_right one_pos
  have hM (y) : K₀.gauge y ≤ M * ‖y‖ :=
    (hM' y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg y))
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set B := ‖T₀‖ + 1
  have hB : 0 < B := by positivity
  set s := min 1 (δ / (8 * M * B)) with hs
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hs2 : s * (8 * M * B) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  filter_upwards [hK.eventually (eventually_symm_le K₀ (C := 1 + s) (by linarith)),
    Metric.tendsto_nhds.1 hT 1 one_pos, Metric.tendsto_nhds.1 hT (δ / (4 * M)) (by positivity)]
    with z h1 h2 h3
  refine lt_of_le_of_lt (dist_dualBody_le _ _ (r := δ / 2) (by positivity) fun u hu => ?_)
    (half_lt_self hδ)
  have hTu : ‖T z u‖ ≤ B := by
    refine ((T z).le_opNorm u).trans ?_
    rw [hu, mul_one]
    calc ‖T z‖ = ‖T₀ + (T z - T₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖T₀‖ + ‖T z - T₀‖ := norm_add_le _ _
      _ ≤ B := by
        rw [dist_eq_norm] at h2
        linarith
  have hdu (v : 𝔼 k) (hv : v = (T z - T₀) u ∨ v = -((T z - T₀) u)) : K₀.gauge v ≤ δ / 4 := by
    have h4 : ‖v‖ ≤ δ / (4 * M) := by
      have h5 : ‖v‖ = ‖(T z - T₀) u‖ := by rcases hv with rfl | rfl <;> simp only [norm_neg]
      rw [h5]
      refine ((T z - T₀).le_opNorm u).trans ?_
      rw [hu, mul_one, ← dist_eq_norm]
      exact h3.le
    calc _ ≤ M * (δ / (4 * M)) := (hM v).trans (mul_le_mul_of_nonneg_left h4 hM0.le)
      _ = δ / 4 := by field_simp
  have hadd := (isSublinear_gauge K₀.2).map_add_le
  have h4 : K₀.gauge (T z u) ≤ K₀.gauge (T₀ u) + δ / 4 := by
    have h5 := hadd (T₀ u) ((T z - T₀) u)
    rw [sub_apply, add_sub_cancel] at h5
    exact h5.trans (add_le_add le_rfl (hdu _ (.inl (by rw [sub_apply]))))
  have h5 : K₀.gauge (T₀ u) ≤ K₀.gauge (T z u) + δ / 4 := by
    have h6 := hadd (T z u) (-((T z - T₀) u))
    rw [sub_apply, neg_sub, add_sub_cancel] at h6
    exact h6.trans (add_le_add le_rfl (hdu _ (.inr (by rw [sub_apply, neg_sub]))))
  obtain ⟨⟨h6, h7⟩, -⟩ := h1 (T z u)
  have h8 : K₀.gauge (T z u) ≤ M * B := (hM _).trans (mul_le_mul_of_nonneg_left hTu hM0.le)
  have h9 : 0 ≤ K₀.gauge (T z u) := gauge_nonneg _
  have h10 : 0 ≤ (K z).gauge (T z u) := gauge_nonneg _
  have h11 : s * K₀.gauge (T z u) ≤ s * (M * B) := mul_le_mul_of_nonneg_left h8 hs0.le
  have h12 : (K z).gauge (T z u) ≤ 2 * (M * B) := by nlinarith
  have h13 : s * (K z).gauge (T z u) ≤ s * (2 * (M * B)) := mul_le_mul_of_nonneg_left h12 hs0.le
  rw [abs_le]
  constructor <;> nlinarith

theorem tendsto_encoding {Z : Type*} {l : Filter Z} {L : Z → ConvexBody (𝔼 k)}
    {L₀ : ConvexBody (𝔼 k)} (hL : Tendsto L l (𝓝 L₀)) {R R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hR : R₀ < R)
    (h : ∀ z, ∀ x ∈ L z, ‖x‖ ≤ R₀) (h₀ : ∀ x ∈ L₀, ‖x‖ ≤ R₀) :
    Tendsto (fun z => encoding R (L z)) l (𝓝 (encoding R L₀)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hL ⊢
  refine squeeze_zero (fun _ => dist_nonneg) (fun z => ?_)
    (by simpa using hL.const_mul (2 * (R + R₀)))
  rw [dist_eq_norm]
  exact lemma_6_1_i_lipschitz hR₀ hR (h z) h₀

/-- Continuity of a function of the pairs `(K, T)` that does not depend on `T`. -/
theorem continuous_of_johnMap {Y : Type*} [TopologicalSpace Y] (Φ : CenteredBody k → Y)
    (h : ∀ (𝓤 : Ultrafilter (CenteredBody k)) (K₀ : CenteredBody k) (T₀ : 𝔼 k →L[ℝ] 𝔼 k),
      (𝓤 : Filter (CenteredBody k)) ≤ 𝓝 K₀ → IsJohnMap K₀ T₀ → Tendsto johnMap 𝓤 (𝓝 T₀) →
      Tendsto Φ 𝓤 (𝓝 (Φ K₀))) : Continuous Φ := by
  refine continuous_iff_ultrafilter.2 fun K₀ 𝓤 h𝓤 => ?_
  let L (K : CenteredBody k) := (exists_isInscribed K.isDefinite_symm).choose
  have hL (K : CenteredBody k) : IsInscribed K.symm (L K) :=
    (exists_isInscribed K.isDefinite_symm).choose_spec
  obtain ⟨c, hc, C₁, -, hcb⟩ := K₀.isDefinite_symm.exists_bounds
  have hbdd : ∀ᶠ K in (𝓤 : Filter (CenteredBody k)),
      L K ∈ closedBall (0 : 𝔼 k →L[ℝ] 𝔼 k) (c⁻¹ * 2) := by
    filter_upwards [h𝓤 (eventually_symm_le K₀ one_lt_two)] with K hK
    rw [mem_closedBall_zero_iff]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    rw [mul_assoc, le_inv_mul_iff₀ hc]
    refine (hcb _).1.trans ((hK _).2.2.trans ?_)
    have h1 := (hL K).1 y
    linarith
  have : ProperSpace (𝔼 k →L[ℝ] 𝔼 k) := FiniteDimensional.proper ℝ _
  obtain ⟨L₀, -, hL₀⟩ := (isCompact_closedBall (0 : 𝔼 k →L[ℝ] 𝔼 k) (c⁻¹ * 2)).ultrafilter_le_nhds
    (𝓤.map L) (le_principal_iff.2 hbdd)
  have hL₀' : Tendsto L 𝓤 (𝓝 L₀) := hL₀
  refine h 𝓤 K₀ (√k • L₀) h𝓤 ⟨L₀, ?_, rfl⟩ (hL₀'.const_smul _)
  refine isInscribed_of_tendsto (l := (𝓤 : Filter (CenteredBody k)))
    (fun K : CenteredBody k => K.isDefinite_symm) K₀.isDefinite_symm (fun C hC => ?_) hL hL₀'
  filter_upwards [h𝓤 (eventually_symm_le K₀ hC)] with K hK v using (hK v).2

theorem tendsto_inverse {Z : Type*} {l : Filter Z} {T : Z → 𝔼 k →L[ℝ] 𝔼 k} {T₀ : 𝔼 k →L[ℝ] 𝔼 k}
    (hT : Tendsto T l (𝓝 T₀)) (h : T₀.det ≠ 0) :
    Tendsto (fun z => Ring.inverse (T z)) l (𝓝 (Ring.inverse T₀)) := by
  obtain ⟨u, rfl⟩ := (inverse_apply_eq h).1
  exact (NormedRing.inverse_continuousAt u).tendsto.comp hT

include hP in
/-- **Continuity.** The forms of a convex body depend continuously on the body in the Hausdorff
metric. -/
theorem continuous_bodyForm (hc : Continuous P) {R : ℝ} (hR : 2 * √k < R) :
    Continuous (bodyForm P R) := by
  refine continuous_of_johnMap _ fun 𝓤 K₀ T₀ h𝓤 hT₀ hlim => ?_
  have h1 : bodyForm P R K₀ = (P (encoding R (polarImage K₀ T₀))).comp (Ring.inverse T₀) :=
    Form.ext fun y => bodyForm_eq hP R hT₀ (isJohnMap_johnMap K₀) (.refl ℝ _) (fun _ => rfl) y
  rw [h1]
  have h2 := tendsto_encoding (tendsto_polarImage (K := id) h𝓤 hlim) (by positivity) hR
    (fun K x hx => (isJohnMap_johnMap K).norm_le_of_mem hx) fun x hx => hT₀.norm_le_of_mem hx
  exact (Form.continuous_comp.tendsto _).comp
    (((hc.tendsto _).comp h2).prodMk_nhds (tendsto_inverse hlim hT₀.det_ne_zero))

theorem continuous_bodySquare : Continuous (bodySquare (k := k)) := by
  refine continuous_of_johnMap _ fun 𝓤 K₀ T₀ h𝓤 hT₀ hlim => ?_
  have h1 : bodySquare K₀ = (roundForm (𝔼 k) 1).comp (Ring.inverse T₀) := Form.ext fun y => by
    rw [bodySquare_apply, Form.comp_apply, roundForm_apply,
      norm_inverse_eq hT₀ (isJohnMap_johnMap K₀) (.refl ℝ _) (fun _ => rfl)]
    rfl
  rw [h1]
  exact (Form.continuous_comp.tendsto _).comp
    (tendsto_const_nhds.prodMk_nhds (tendsto_inverse hlim hT₀.det_ne_zero))

end

end SymRestr
