module

public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import PaperLib.AlgebraicTopology.Sphere.Degree
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Linear maps of a convex body which are isotopic to the identity

Let `K` be a compact convex neighbourhood of `0` in a finite dimensional real vector space and let
`R` be a linear map with `R(K) = K`.

* `TopComb.exists_isotopy_of_pow_eq_one`: if `Rⁿ = 1` for an odd number `n`, then the homeomorphism
  `R` of `K` is isotopic to the identity.
* `TopComb.det_pos_of_isotopy`: conversely, if `R` is a linear isometry and the homeomorphism `R` of
  `K` is isotopic to the identity, then `det R > 0`.

The first statement uses the maps `x ↦ (1 - t) x + t R(x)`, which are injective, and the gauge
function of `K`. For the second one, an isotopy maps the boundary of `K` to itself, so that `R` is
homotopic to the identity on the unit sphere, and has the degree `1` there.

The statements are used for Exercise 11 (i) of I.(2.19) of T. tom Dieck, *Transformation Groups*.
-/

@[expose] public section

open Set Topology Metric Filter unitInterval

namespace TopComb

/-! ### An isotopy for maps of odd order -/

section Odd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `Rⁿ = 1` with `n` odd, then `x ↦ (1 - t) x + t R(x)` is injective for `0 ≤ t ≤ 1`. -/
theorem segment_ne_zero_of_pow_eq_one {R : E →L[ℝ] E} {n : ℕ} (hn : Odd n) (hR : R ^ n = 1) (t : I)
    {v : E} (hv : v ≠ 0) : (1 - t.1) • v + t.1 • R v ≠ 0 := by
  intro h
  obtain ht | ht := eq_or_ne t.1 0
  · simp [ht, hv] at h
  have h1 : R v = (-((1 - t.1) / t.1)) • v := by
    refine smul_right_injective E ht ?_
    change t.1 • R v = t.1 • (-((1 - t.1) / t.1)) • v
    rw [smul_smul, mul_neg, mul_div_cancel₀ _ ht, neg_smul]
    exact eq_neg_of_add_eq_zero_right h
  have h2 : ∀ k : ℕ, (R ^ k) v = (-((1 - t.1) / t.1)) ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h1, smul_smul, pow_succ]
  have h3 := h2 n
  rw [hR, hn.neg_pow, one_apply_eq_self, neg_smul] at h3
  have h4 : (1 + ((1 - t.1) / t.1) ^ n) • v = 0 := by
    rw [add_smul, one_smul]
    exact eq_neg_iff_add_eq_zero.1 h3
  have h5 : 0 ≤ ((1 - t.1) / t.1) ^ n := pow_nonneg (div_nonneg (sub_nonneg.2 t.2.2) t.2.1) n
  exact (smul_ne_zero (by linarith) hv) h4

variable [FiniteDimensional ℝ E]

/-- **An isotopy from the identity to a linear map of odd order.** Let `K` be a compact convex
neighbourhood of `0`, and let `R` be a linear map with `R(K) = K` and `Rⁿ = 1` for an odd number
`n`. Then there is a continuous family of bijections `H_t : K → K` with `H₀ = id` and `H₁ = R`. -/
theorem exists_isotopy_of_pow_eq_one {K : Set E} (hc : Convex ℝ K) (hK : IsCompact K)
    (h0 : K ∈ 𝓝 0) (R : E →L[ℝ] E) {n : ℕ} (hn : Odd n) (hRn : R ^ n = 1)
    (hR : ∀ v, R v ∈ K ↔ v ∈ K) :
    ∃ H : I × K → K, Continuous H ∧ (∀ t, Function.Bijective fun v => H (t, v)) ∧
      (∀ v, H (0, v) = v) ∧ ∀ v, (H (1, v)).1 = R v := by
  have ha : Absorbent ℝ K := absorbent_nhds_zero h0
  have hb : Bornology.IsVonNBounded ℝ K := NormedSpace.isVonNBounded_of_isBounded _ hK.isBounded
  have hpos : ∀ {x : E}, x ≠ 0 → 0 < gauge K x := fun hx => (gauge_pos ha hb).2 hx
  have hgc : Continuous (gauge K) := continuous_gauge hc h0
  have hmem : ∀ x, gauge K x ≤ 1 ↔ x ∈ K := fun x => by
    rw [gauge_le_one_iff_mem_closure hc h0, hK.isClosed.closure_eq]
  have hgR : ∀ v, gauge K (R v) = gauge K v := fun v => by
    have : ∀ r : ℝ, r⁻¹ • R v ∈ K ↔ r⁻¹ • v ∈ K := fun r => by rw [← map_smul, hR]
    simp only [gauge_def', this]
  let A : I → E → E := fun t v => (1 - t.1) • v + t.1 • R v
  have hA0 : ∀ t {v}, v ≠ 0 → A t v ≠ 0 := fun t v hv => segment_ne_zero_of_pow_eq_one hn hRn t hv
  have hA00 : ∀ t, A t 0 = 0 := fun t => by simp [A]
  have hAs : ∀ t (c : ℝ) v, A t (c • v) = c • A t v := fun t c v => by
    simp only [A, map_smul, smul_add, smul_comm c]
  have hAc : Continuous fun p : I × E => A p.1 p.2 := by fun_prop
  have hAinj : ∀ t, Function.Injective (A t) := fun t v w h => by
    by_contra hne
    refine hA0 t (sub_ne_zero.2 hne) ?_
    have : A t (v - w) = A t v - A t w := by simp only [A, map_sub]; module
    rw [this, h, sub_self]
  have hAsurj : ∀ t, Function.Surjective (A t) := fun t => by
    let L : E →ₗ[ℝ] E := (1 - t.1) • LinearMap.id + t.1 • R.toLinearMap
    exact (LinearMap.injective_iff_surjective (f := L)).1 (hAinj t)
  let B : I → E → E := fun t v => (gauge K v / gauge K (A t v)) • A t v
  have hB0 : ∀ t, B t 0 = 0 := fun t => by simp [B]
  have hgB : ∀ t v, gauge K (B t v) = gauge K v := fun t v => by
    obtain rfl | hv := eq_or_ne v 0
    · rw [hB0]
    · change gauge K ((gauge K v / gauge K (A t v)) • A t v) = _
      rw [gauge_smul_of_nonneg (div_nonneg (gauge_nonneg _) (gauge_nonneg _)), smul_eq_mul,
        div_mul_cancel₀ _ (hpos (hA0 t hv)).ne']
  have hBc : Continuous fun p : I × E => B p.1 p.2 := by
    refine continuous_iff_continuousAt.2 fun ⟨t, v⟩ => ?_
    obtain rfl | hv := eq_or_ne v 0
    · change Tendsto _ _ (𝓝 (B t 0))
      rw [hB0, ← comap_gauge_nhds_zero hb h0, tendsto_comap_iff]
      have h1 : Tendsto (fun p : I × E => gauge K p.2) (𝓝 (t, 0)) (𝓝 (gauge K 0)) :=
        (hgc.comp continuous_snd).tendsto (t, 0)
      rw [gauge_zero] at h1
      exact h1.congr fun p => (hgB p.1 p.2).symm
    · have h1 : ContinuousAt (fun p : I × E => gauge K (A p.1 p.2)) (t, v) :=
        (hgc.comp hAc).continuousAt
      exact ((hgc.comp continuous_snd).continuousAt.div h1 (hpos (hA0 t hv)).ne').smul
        hAc.continuousAt
  have hBK : ∀ t v, v ∈ K → B t v ∈ K := fun t v hv => by rwa [← hmem, hgB, hmem]
  refine ⟨fun p => ⟨B p.1 p.2, hBK _ _ p.2.2⟩,
    (hBc.comp (continuous_id.prodMap continuous_subtype_val)).subtype_mk _,
    fun t => ⟨fun v w h => Subtype.ext ?_, fun w => ?_⟩, fun v => Subtype.ext ?_, fun v => ?_⟩
  · have h1 : B t v = B t w := congrArg Subtype.val h
    have h2 : gauge K v.1 = gauge K w.1 := by rw [← hgB t, h1, hgB]
    obtain hv | hv := eq_or_ne v.1 0
    · rw [hv, gauge_zero, eq_comm, gauge_eq_zero ha hb] at h2
      rw [hv, h2]
    have hw : w.1 ≠ 0 := fun h => by
      rw [h, gauge_zero, gauge_eq_zero ha hb] at h2
      exact hv h2
    have h3 : A t ((gauge K v.1 / gauge K (A t v)) • v.1) =
        A t ((gauge K w.1 / gauge K (A t w)) • w.1) := by rw [hAs, hAs]; exact h1
    have h4 := hAinj t h3
    have h5 := congrArg (gauge K) h4
    rw [gauge_smul_of_nonneg (div_nonneg (gauge_nonneg _) (gauge_nonneg _)),
      gauge_smul_of_nonneg (div_nonneg (gauge_nonneg _) (gauge_nonneg _)), smul_eq_mul,
      smul_eq_mul, h2] at h5
    have h6 := mul_right_cancel₀ (hpos hw).ne' h5
    rw [h2, h6] at h4
    exact smul_right_injective E (div_pos (hpos hw) (hpos (hA0 t hw))).ne' h4
  · obtain ⟨u, hu⟩ := hAsurj t w.1
    obtain hw | hw := eq_or_ne w.1 0
    · exact ⟨⟨0, mem_of_mem_nhds h0⟩, Subtype.ext ((hB0 t).trans hw.symm)⟩
    have hu0 : u ≠ 0 := fun h => hw (by rw [← hu, h, hA00])
    have hc0 : 0 < gauge K w.1 / gauge K u := div_pos (hpos hw) (hpos hu0)
    have h1 : B t ((gauge K w.1 / gauge K u) • u) = w.1 := by
      change (gauge K _ / gauge K (A t _)) • A t _ = _
      rw [hAs, hu, gauge_smul_of_nonneg hc0.le, gauge_smul_of_nonneg hc0.le, smul_smul,
        smul_eq_mul, smul_eq_mul]
      have h2 := (hpos hw).ne'
      have h3 := (hpos hu0).ne'
      rw [show gauge K w.1 / gauge K u * gauge K u / (gauge K w.1 / gauge K u * gauge K w.1) *
        (gauge K w.1 / gauge K u) = 1 by field_simp, one_smul]
    refine ⟨⟨(gauge K w.1 / gauge K u) • u, ?_⟩, Subtype.ext h1⟩
    rw [← hmem, ← hgB t, h1, hmem]
    exact w.2
  · obtain hv | hv := eq_or_ne v.1 0
    · change B 0 v.1 = v.1
      rw [hv, hB0]
    · simp [B, A, (hpos hv).ne']
  · change B 1 v.1 = R v.1
    obtain hv | hv := eq_or_ne v.1 0
    · rw [hv, hB0, map_zero]
    · simp [B, A, hgR, (hpos hv).ne']

end Odd

/-! ### Isotopies preserve the orientation -/

section Degree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

/-- **A linear isometry of a convex body which is isotopic to the identity has a positive
determinant.** Let `K` be a compact convex neighbourhood of `0`, and let `R` be a linear isometry
with `R(K) ⊆ K`. If there is a continuous family of homeomorphisms `H_t : K → K` with `H₀ = id` and
`H₁ = R`, then `det R > 0`. -/
theorem det_pos_of_isotopy {K : Set E} (hc : Convex ℝ K) (hK : IsCompact K) (h0 : K ∈ 𝓝 0)
    (R : E →ₗᵢ[ℝ] E) (H : I × K → K) (hH : Continuous H)
    (hb : ∀ t, IsHomeomorph fun v => H (t, v)) (hH0 : ∀ v, H (0, v) = v)
    (hH1 : ∀ v, (H (1, v)).1 = R v) : 0 < LinearMap.det R.toLinearMap := by
  have ha : Absorbent ℝ K := absorbent_nhds_zero h0
  have hvb : Bornology.IsVonNBounded ℝ K := NormedSpace.isVonNBounded_of_isBounded _ hK.isBounded
  have hpos : ∀ u : sphere (0 : E) 1, 0 < gauge K u.1 := fun u =>
    (gauge_pos ha hvb).2 (ne_zero_of_mem_unit_sphere u)
  have hgc : Continuous (gauge K) := continuous_gauge hc h0
  have hj : ∀ u : sphere (0 : E) 1, (gauge K u.1)⁻¹ • u.1 ∈ frontier K := fun u => by
    rw [← gauge_eq_one_iff_mem_frontier hc h0, gauge_smul_of_nonneg (inv_pos.2 (hpos u)).le,
      smul_eq_mul, inv_mul_cancel₀ (hpos u).ne']
  let j : sphere (0 : E) 1 → K := fun u => ⟨_, hK.isClosed.frontier_subset (hj u)⟩
  have hjc : Continuous j := by
    refine Continuous.subtype_mk ?_ _
    exact ((hgc.comp continuous_subtype_val).inv₀ fun u => (hpos u).ne').smul continuous_subtype_val
  have hne : ∀ (t : I) (u : sphere (0 : E) 1), (H (t, j u)).1 ≠ 0 := fun t u h => by
    have h1 : (H (t, j u)).1 ∈ frontier K :=
      ((hb t).homeomorph.coe_apply_mem_frontier_iff (E := E) (F := E) rfl (j u)).2 (hj u)
    rw [h] at h1
    exact h1.2 (mem_interior_iff_mem_nhds.2 h0)
  have key : ∀ (u w : sphere (0 : E) 1) (c : ℝ), 0 < c → ‖c • w.1‖⁻¹ • (c • w.1) = w.1 := by
    intro _ w c hc
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hc.le, smul_smul,
      inv_mul_cancel₀ hc.ne', one_smul]
  have hom : (ContinuousMap.id (sphere (0 : E) 1)).Homotopic
      ⟨R.unitSphereMap, R.continuous_unitSphereMap⟩ := ⟨
    { toFun := fun p => ⟨‖(H (p.1, j p.2)).1‖⁻¹ • (H (p.1, j p.2)).1, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne _ _))]⟩
      continuous_toFun := by
        have h1 : Continuous fun p : I × sphere (0 : E) 1 => (H (p.1, j p.2)).1 :=
          continuous_subtype_val.comp (hH.comp (continuous_id.prodMap hjc))
        exact ((h1.norm.inv₀ fun p => norm_ne_zero_iff.2 (hne _ _)).smul h1).subtype_mk _
      map_zero_left := fun u => Subtype.ext (by
        change ‖(H (0, j u)).1‖⁻¹ • (H (0, j u)).1 = u.1
        rw [hH0]
        exact key u u _ (inv_pos.2 (hpos u)))
      map_one_left := fun u => Subtype.ext (by
        change ‖(H (1, j u)).1‖⁻¹ • (H (1, j u)).1 = (R.unitSphereMap u).1
        rw [hH1]
        change ‖R ((gauge K u.1)⁻¹ • u.1)‖⁻¹ • R ((gauge K u.1)⁻¹ • u.1) = _
        rw [map_smul]
        rw [← R.coe_unitSphereMap_apply u]
        exact key u (R.unitSphereMap u) _ (inv_pos.2 (hpos u))) }⟩
  have h1 := hom.sphereDegree_eq
  rw [ContinuousMap.sphereDegree_id, ContinuousMap.sphereDegree_unitSphereMap] at h1
  rw [← sign_eq_one_iff]
  revert h1
  cases SignType.sign (LinearMap.det R.toLinearMap) <;> simp

end Degree

end TopComb
