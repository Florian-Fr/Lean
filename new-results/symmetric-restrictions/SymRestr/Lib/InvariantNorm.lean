module

public import SymRestr.Lib.BodyForms
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Invariant norms from invariant forms

Let `K` be a convex body in `ℝᵏ` with `0` in its interior and `G` a group of linear isometries of
`ℝᵏ` that contains `-1`. If the forms that encode `K` are invariant under `G`, then the function
`f = ‖·‖_K ∘ T` satisfies `|f(T⁻¹gTy) - f(y)| ≤ (ε/4)|y|` for `g ∈ G`, and
`ν(y) = (1 - ε/4) sup_{g ∈ G} ‖gy‖_K` is a `G`-invariant norm with `ν ≤ ‖·‖_K ≤ (1 + ε)ν`.

* `SymRestr.IsNorm`: the axioms of a norm for a real function on a vector space;
* `SymRestr.exists_invariant_norm`: this statement;
* `SymRestr.exists_body_forms`: for `0 < ε ≤ 1` three forms of the degrees `2r`, `2r + 1` and `2`,
  `r = O(ε^{-1/2})`, that depend continuously on `K`, commute with linear isometries, and have this
  property.
-/

@[expose] public section

noncomputable section

open Set Metric RealInnerProductSpace

namespace SymRestr

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

/-- The function `ν` is a norm on the real vector space `V`. -/
structure IsNorm {V : Type*} [AddCommGroup V] [Module ℝ V] (ν : V → ℝ) : Prop where
  add_le : ∀ x y, ν (x + y) ≤ ν x + ν y
  smul : ∀ (c : ℝ) x, ν (c • x) = |c| * ν x
  pos : ∀ x, x ≠ 0 → 0 < ν x

theorem IsNorm.comp_isometry {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {ν : V → ℝ} (h : IsNorm ν) (e : W ≃ₗᵢ[ℝ] V) :
    IsNorm fun y => ν (e y) where
  add_le x y := by rw [map_add]; exact h.add_le _ _
  smul c x := by rw [map_smul, h.smul]
  pos x hx := h.pos _ ((map_ne_zero_iff e e.injective).2 hx)

variable {k : ℕ}

/-- **The norm.** If `|‖gy‖_K - ‖y‖_K| ≤ (ε/4) S(y)` for all `g ∈ G`, where
`S(y) = ½(‖y‖_K + ‖-y‖_K)` and `-1 ∈ G`, then `ν(y) = (1 - ε/4) sup_{g ∈ G} ‖gy‖_K` is a
`G`-invariant norm with `ν ≤ ‖·‖_K ≤ (1 + ε)ν`. -/
theorem exists_norm_of_almost_invariant (K : CenteredBody k) (G : Subgroup (𝔼 k ≃ₗᵢ[ℝ] 𝔼 k))
    (hG : LinearIsometryEquiv.neg ℝ ∈ G) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : ∀ g ∈ G, ∀ y, |K.gauge (g y) - K.gauge y| ≤ ε / 4 * K.symm y) :
    ∃ ν : 𝔼 k → ℝ, IsNorm ν ∧ (∀ g ∈ G, ∀ y, ν (g y) = ν y) ∧
      ∀ y, ν y ≤ K.gauge y ∧ K.gauge y ≤ (1 + ε) * ν y := by
  let M (y : 𝔼 k) : ℝ := ⨆ g : G, K.gauge (g.1 y)
  have hbdd (y : 𝔼 k) : BddAbove (range fun g : G => K.gauge (g.1 y)) := by
    refine ⟨K.gauge y + ε / 4 * K.symm y, ?_⟩
    rintro _ ⟨g, rfl⟩
    have := (abs_le.1 (h g.1 g.2 y)).2
    linarith
  have hle (y : 𝔼 k) (g : 𝔼 k ≃ₗᵢ[ℝ] 𝔼 k) (hg : g ∈ G) : K.gauge (g y) ≤ M y :=
    le_ciSup (hbdd y) ⟨g, hg⟩
  have h1 (y : 𝔼 k) : K.gauge y ≤ M y := hle y 1 G.one_mem
  have h2 (y : 𝔼 k) : K.gauge (-y) ≤ M y := hle y _ hG
  have hS (y : 𝔼 k) : K.symm y ≤ M y := by
    rw [K.symm_apply]
    linarith [h1 y, h2 y]
  have hM (y : 𝔼 k) : M y ≤ K.gauge y + ε / 4 * M y := by
    refine ciSup_le fun g => ?_
    have h3 := (abs_le.1 (h g.1 g.2 y)).2
    have h4 := mul_le_mul_of_nonneg_left (hS y) (by positivity : 0 ≤ ε / 4)
    linarith
  have hinv (g : 𝔼 k ≃ₗᵢ[ℝ] 𝔼 k) (hg : g ∈ G) (y : 𝔼 k) : M (g y) = M y :=
    (Equiv.mulRight (⟨g, hg⟩ : G)).iSup_congr fun _ => rfl
  have hsub := isSublinear_gauge K.2
  have hadd (x y : 𝔼 k) : M (x + y) ≤ M x + M y := ciSup_le fun g => by
    rw [map_add]
    exact (hsub.map_add_le _ _).trans (add_le_add (hle x _ g.2) (hle y _ g.2))
  have hpos (c : ℝ) (hc : 0 ≤ c) (y : 𝔼 k) : M (c • y) = c * M y := by
    simp only [M, Real.mul_iSup_of_nonneg hc]
    congr 1
    funext g
    rw [map_smul]
    exact hsub.map_smul c hc _
  have hneg (y : 𝔼 k) : M (-y) = M y := hinv _ hG y
  have hM0 (y : 𝔼 k) (hy : y ≠ 0) : 0 < M y := (gauge_body_pos K.2 hy).trans_le (h1 y)
  have hc : 0 < 1 - ε / 4 := by linarith
  refine ⟨fun y => (1 - ε / 4) * M y, ⟨fun x y => ?_, fun c x => ?_, fun x hx => ?_⟩,
    fun g hg y => ?_, fun y => ⟨by linarith [hM y], ?_⟩⟩
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hadd x y) hc.le
  · rw [mul_left_comm]
    congr 1
    rcases le_total 0 c with h0 | h0
    · rw [hpos c h0, abs_of_nonneg h0]
    · rw [← neg_neg (c • x), ← neg_smul, hneg, hpos _ (neg_nonneg.2 h0), abs_of_nonpos h0]
  · exact mul_pos hc (hM0 x hx)
  · exact congrArg ((1 - ε / 4) * ·) (hinv g hg y)
  · have h3 : 0 ≤ M y := (gauge_nonneg y).trans (h1 y)
    have h4 : 1 ≤ (1 + ε) * (1 - ε / 4) := by nlinarith
    calc K.gauge y ≤ 1 * M y := by rw [one_mul]; exact h1 y
      _ ≤ (1 + ε) * (1 - ε / 4) * M y := mul_le_mul_of_nonneg_right h4 h3
      _ = _ := by ring

/-- **Invariant norms from invariant forms.** Let `P₀`, `P₁` be maps from the continuous functions
on the unit sphere to forms that commute with linear isometries, such that `P₀ψ + P₁ψ` differs from
`ψ(u) = dist(Ru, L)²` by at most `(R - 2√k) ε/4` for every convex body `L` in the ball of radius
`2√k`. If the forms of `K` for `P₀` and `P₁` and the form `|T⁻¹y|²` are invariant under a group `G`
of linear isometries that contains `-1`, then there is a `G`-invariant norm `ν` with
`ν ≤ ‖·‖_K ≤ (1 + ε)ν`. -/
theorem exists_invariant_norm {d : Fin 2 → ℕ} (P : ∀ e, C(USphere k, ℝ) → Form (𝔼 k) (d e)) {R : ℝ}
    (hR : 2 * √k < R) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (happrox : ∀ L : ConvexBody (𝔼 k), (∀ z ∈ L, ‖z‖ ≤ 2 * √k) → ∀ u : USphere k,
      |P 0 (encoding R L) u + P 1 (encoding R L) u - encoding R L u| ≤ (R - 2 * √k) * ε / 4)
    (K : CenteredBody k) (G : Subgroup (𝔼 k ≃ₗᵢ[ℝ] 𝔼 k)) (hG : LinearIsometryEquiv.neg ℝ ∈ G)
    (hinv : ∀ e, IsInvariant G (bodyForm (P e) R K)) (hsq : IsInvariant G (bodySquare K)) :
    ∃ ν : 𝔼 k → ℝ, IsNorm ν ∧ (∀ g ∈ G, ∀ y, ν (g y) = ν y) ∧
      ∀ y, ν y ≤ K.gauge y ∧ K.gauge y ≤ (1 + ε) * ν y := by
  refine exists_norm_of_almost_invariant K G hG hε hε1 fun g hg y => ?_
  set T := johnMap K
  have hT : IsJohnMap K T := isJohnMap_johnMap K
  -- the isometry `U = T⁻¹ g T`
  have hU0 (z : 𝔼 k) : ‖Ring.inverse T (g (T z))‖ = ‖z‖ := by
    have h1 := hsq g hg (T z)
    rw [bodySquare_apply, bodySquare_apply, hT.inverse_apply] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  let U' : 𝔼 k →ₗᵢ[ℝ] 𝔼 k :=
    ⟨(((Ring.inverse T).comp (g : 𝔼 k →L[ℝ] 𝔼 k)).comp T).toLinearMap, hU0⟩
  let U : 𝔼 k ≃ₗᵢ[ℝ] 𝔼 k := U'.toLinearIsometryEquiv rfl
  have hU (z : 𝔼 k) : T (U z) = g (T z) := hT.apply_inverse (g (T z))
  have hf' : IsSublinear fun z => K.gauge (T (U z)) := (K.isSublinear T).comp (U : 𝔼 k →L[ℝ] 𝔼 k)
  set L := polarImage K T with hL
  set L' := dualBody _ hf' with hL'
  have hLR (z) (hz : z ∈ L) : ‖z‖ ≤ 2 * √k := hT.norm_le_of_mem hz
  have hL'R (z) (hz : z ∈ L') : ‖z‖ ≤ 2 * √k :=
    norm_le_of_inner_le (by positivity) (fun z => by
      have := hT.gauge_le (U z)
      rwa [U.norm_map] at this) hz
  have henc : encoding R L' = (encoding R L).comp (sphereMap U) := by
    rw [hL', dualBody_comp (K.isSublinear T) hf' U fun z => rfl, lemma_6_1_i]
    rfl
  have hPU (e) (u : 𝔼 k) : P e (encoding R L) (U u) = P e (encoding R L) u := by
    have h1 := hinv e g hg (T u)
    change P e (encoding R L) (Ring.inverse T (g (T u))) =
      P e (encoding R L) (Ring.inverse T (T u)) at h1
    rwa [← hU, hT.inverse_apply, hT.inverse_apply] at h1
  have hRk : 0 < R - 2 * √k := sub_pos.2 hR
  have h2 : ‖encoding R L - encoding R L'‖ ≤ (R - 2 * √k) * ε / 2 := by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun u => ?_
    rw [henc, ContinuousMap.sub_apply, ContinuousMap.comp_apply, Real.norm_eq_abs]
    have h3 := happrox L hLR u
    have h4 := happrox L hLR (sphereMap U u)
    rw [coe_sphereMap, hPU, hPU] at h4
    rw [abs_le] at h3 h4 ⊢
    constructor <;> linarith
  have h3 : dist L L' ≤ ε / 4 := by
    refine (lemma_6_1_iii hR hLR hL'R).trans ((div_le_iff₀ (by positivity)).2 ?_)
    linarith
  have h4 := (abs_sub_le_dist_dualBody (K.isSublinear T) hf' (Ring.inverse T y)).trans
    (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
  simp only [hU, hT.apply_inverse] at h4
  rw [abs_sub_comm]
  refine h4.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h5 := (eq_john hT (Ring.inverse T y)).1
  rwa [hT.apply_inverse] at h5

/-- The degrees `2r`, `2r + 1` and `2` of the forms of a convex body. -/
def bodyDegree (r : ℕ) : Option (Fin 2) → ℕ
  | none => 2
  | some e => 2 * r + e

/-- **The forms of a convex body.** For `k ≥ 2` there is a constant `A` such that for `0 < ε ≤ 1`
there are `r ≤ A ε^{-1/2}` and three forms of the degrees `2r`, `2r + 1` and `2` on `ℝᵏ` that depend
continuously on the convex body `K` in the Hausdorff metric, commute with linear isometries, and
have the following property. If the three forms of `K` are invariant under a group `G` of linear
isometries that contains `-1`, then there is a `G`-invariant norm `ν` with `ν ≤ ‖·‖_K ≤ (1 + ε)ν`.
-/
theorem exists_body_forms (hk : 2 ≤ k) : ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ r : ℕ, (r : ℝ) ≤ A * ε ^ (-(1 / 2) : ℝ) ∧
      ∃ Φ : ∀ t, CenteredBody k → Form (𝔼 k) (bodyDegree r t),
        (∀ t, Continuous (Φ t)) ∧
        (∀ t (K K' : CenteredBody k) (g : 𝔼 k ≃ₗᵢ[ℝ] 𝔼 k), (∀ y, K'.gauge y = K.gauge (g y)) →
          ∀ y, Φ t K' y = Φ t K (g y)) ∧
        ∀ (K : CenteredBody k) (G : Subgroup (𝔼 k ≃ₗᵢ[ℝ] 𝔼 k)), LinearIsometryEquiv.neg ℝ ∈ G →
          (∀ t, IsInvariant G (Φ t K)) → ∃ ν : 𝔼 k → ℝ, IsNorm ν ∧
            (∀ g ∈ G, ∀ y, ν (g y) = ν y) ∧ ∀ y, ν y ≤ K.gauge y ∧ K.gauge y ≤ (1 + ε) * ν y := by
  obtain ⟨J, hJ, hP⟩ := lemma_6_2_forms hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hsq : √k * √k = k := Real.mul_self_sqrt hk0.le
  have hsk : 0 < √k := Real.sqrt_pos.2 hk0
  -- `ℓ` is the least integer with `ℓ² ≥ B² / ε`
  set B := √(160 * k * J / √k) + 1 with hB
  have hB0 : 0 < √(160 * k * J / √k) := Real.sqrt_pos.2 (by positivity)
  have hB1 : 1 ≤ B := by linarith
  refine ⟨k * (B + 1), by positivity, fun ε hε hε1 => ?_⟩
  set a := ε ^ (-(1 / 2) : ℝ) with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1 (by norm_num)
  have ha2 : a ^ 2 * ε = 1 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    norm_num
    rw [Real.rpow_neg_one, inv_mul_cancel₀ hε.ne']
  set ℓ := ⌈B * a⌉₊ with hℓ
  have hℓ1 : B * a ≤ ℓ := Nat.le_ceil _
  have hℓ2 : (ℓ : ℝ) ≤ (B + 1) * a := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ B * a)).le
    linarith
  have hℓ0 : 1 ≤ ℓ := by
    have h1 : (1 : ℝ) ≤ ℓ := by nlinarith
    exact_mod_cast h1
  obtain ⟨P, hPg, hPc, hPa⟩ := hP ℓ (k * ℓ) hℓ0 (by omega)
  refine ⟨k * ℓ, ?_, ?_⟩
  · push_cast
    rw [mul_assoc]
    gcongr
  have hR : 2 * √(k : ℝ) < 4 * √k := by linarith
  refine ⟨fun t => match t with
    | none => bodySquare
    | some e => bodyForm (P e) (4 * √k), fun t => ?_, fun t K K' g hg y => ?_,
    fun K G hG hinv => ?_⟩
  · match t with
    | none => exact continuous_bodySquare
    | some e => exact continuous_bodyForm (hPg e) (hPc e) hR
  · match t with
    | none => exact bodySquare_comp g hg y
    | some e => exact bodyForm_comp (hPg e) _ g hg y
  · refine exists_invariant_norm P hR hε hε1 (fun L hL u => ?_) K G hG (fun e => hinv (some e))
      (hinv none)
    refine (hPa _ _ (lemma_6_1_ii (by positivity) hR hL) u).trans ?_
    have h1 : 4 * (4 * √k) ^ 2 + 2 * (4 * √k) * (2 * √k) = 80 * (k : ℝ) := by
      linear_combination 80 * hsq
    have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ0
    rw [h1, div_le_iff₀ (by positivity)]
    have h2 : 160 * k * J / √k ≤ B ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 160 * k * J / √k)]
      exact pow_le_pow_left₀ hB0.le (by linarith) 2
    have h3 : 160 * k * J ≤ B ^ 2 * √k := (div_le_iff₀ hsk).1 h2
    have h4 : B ^ 2 ≤ ε * (ℓ : ℝ) ^ 2 := by
      calc B ^ 2 = ε * (B * a) ^ 2 := by linear_combination -B ^ 2 * ha2
        _ ≤ _ := by gcongr
    have h5 := mul_le_mul_of_nonneg_right h4 hsk.le
    nlinarith

end SymRestr
