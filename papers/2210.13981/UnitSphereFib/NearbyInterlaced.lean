module

public import UnitSphereFib.CylinderBU
public import UnitSphereFib.Transversal
public import UnitSphereFib.Unlinked

@[expose] public section

/-!
# A nearby fiber is interlaced with a given fiber

`exists_isInterlaced`: in a unit `n`-sphere fibration of an open set `E ⊆ ℝ^{2n+1}`, every fiber
`C = F p` is interlaced with some other fiber.

Let `c` be the center of `C`, `W` its subspace, `u₀ = p − c` and `N₀ = Wᗮ ⊔ ℝ u₀` the normal
space of `C` at `p`. Suppose no fiber through a point of `c + W` outside `C` is interlaced with
`C`.

* *Transversal.* For `x` in a thickening of `C`, the fiber `F x` meets `p + N₀` near `p` in a
  point `λ x`, continuous in `x` (`UnitSphere.exists_transversal`); `λ x = p` only for `x ∈ C`.
* *Inner ray.* For `x ∈ c + W` outside `C`, `λ x` is not on the ray `p − t u₀`, `t ≥ 0`: for
  `t > 0` the point `λ x` of `F x` lies in the plane of `C` inside `C`, and `x` lies outside, so
  `F x` would be interlaced with `C` (`UnitSphere.isInterlaced_of_mem`).
* *Polar chart.* Off this ray, `w = y − p ∈ N₀` is determined by `Θ w = (‖w‖, π_{Wᗮ} w / (‖w‖ +
  ⟪u₀, w⟫)) ∈ ℝ × Wᗮ` (a stereographic projection of each sphere `‖w‖ = ρ` of `N₀`), and `Θ` is
  continuous there (`polarChart`, `polarChart_injective`).
* *Cylinder map.* With a parametrization `e` of `C`, radii `1 < 1 + η < 1 + ε`, and
  `s(θ) = 1 + η + (1 + θ)(ε − η)/2`, the map
  `M(u, θ) = Θ(λ(c + s(θ) e u) − p) − Θ(λ(c − s(−θ) e u) − p)` on `Sⁿ × [−1, 1]` is continuous
  and odd, and its first coordinate is positive at `θ = 1` when `η` is small. The cylinder
  Borsuk–Ulam theorem (`exists_zero_of_odd_cylinder`) gives a zero: two points of `c + W` at
  distance `s(θ) + s(−θ) > 2` on one fiber, which is impossible
  (`UnitSphere.dist_le_two`).
-/

noncomputable section

open Set Metric Filter TopComb.Examples
open scoped Topology RealInnerProductSpace

namespace UnitSphereFib

variable {d n : ℕ}

/-! ### The polar chart -/

section PolarChart

variable (W : Submodule ℝ (Euc d)) (u₀ : Euc d)

/-- The polar chart of `Wᗮ ⊔ ℝ u₀` off the ray `−ℝ_{≥0} u₀`:
`w ↦ (‖w‖, π_{Wᗮ} w / (‖w‖ + ⟪u₀, w⟫))`. -/
def polarChart (w : Euc d) : ℝ × Wᗮ :=
  (‖w‖, (‖w‖ + ⟪u₀, w⟫)⁻¹ • ⟨w - W.starProjection w, W.sub_starProjection_mem_orthogonal w⟩)

theorem continuousOn_polarChart :
    ContinuousOn (polarChart W u₀) {w | ‖w‖ + ⟪u₀, w⟫ ≠ 0} := by
  refine continuous_norm.continuousOn.prodMk ?_
  refine ContinuousOn.smul (f := fun w => (‖w‖ + ⟪u₀, w⟫)⁻¹)
    (g := fun w => (⟨w - W.starProjection w, W.sub_starProjection_mem_orthogonal w⟩ : Wᗮ)) ?_ ?_
  · exact (continuous_norm.add (continuous_const.inner continuous_id)).continuousOn.inv₀
      fun w hw => hw
  · exact (Continuous.subtype_mk (continuous_id.sub W.starProjection.continuous) _).continuousOn

variable {W u₀}

/-- The denominator of the polar chart vanishes only on the ray `−ℝ_{≥0} u₀`. -/
theorem eq_neg_norm_smul_of_norm_add_inner_eq_zero (hu₀ : ‖u₀‖ = 1) {w : Euc d}
    (h : ‖w‖ + ⟪u₀, w⟫ = 0) : w = -(‖w‖ • u₀) := by
  have h1 : ⟪-u₀, w⟫ = ‖-u₀‖ * ‖w‖ := by
    rw [inner_neg_left, norm_neg, hu₀, one_mul]; linarith
  have h2 := inner_eq_norm_mul_iff_real.1 h1
  rw [norm_neg, hu₀, one_smul] at h2
  calc w = ‖w‖ • -u₀ := h2.symm
    _ = -(‖w‖ • u₀) := smul_neg _ _

/-- On `Wᗮ ⊔ ℝ u₀` the polar chart is injective off the ray `−ℝ_{≥0} u₀`. -/
theorem polarChart_injective (hu₀ : u₀ ∈ W) (hu₀1 : ‖u₀‖ = 1) {w w' : Euc d}
    (hw : w ∈ Wᗮ ⊔ ℝ ∙ u₀) (hw' : w' ∈ Wᗮ ⊔ ℝ ∙ u₀) (hd : ‖w‖ + ⟪u₀, w⟫ ≠ 0)
    (hd' : ‖w'‖ + ⟪u₀, w'⟫ ≠ 0) (h : polarChart W u₀ w = polarChart W u₀ w') : w = w' := by
  -- the decomposition `w = b + a u₀`, `b ∈ Wᗮ`
  have hdec : ∀ v ∈ Wᗮ ⊔ ℝ ∙ u₀, v = (v - W.starProjection v) + ⟪u₀, v⟫ • u₀ ∧
      ‖v‖ ^ 2 = ‖v - W.starProjection v‖ ^ 2 + ⟪u₀, v⟫ ^ 2 := by
    intro v hv
    have hP : W.starProjection v = ⟪u₀, v⟫ • u₀ :=
      sub_eq_zero.1 ((starProjection_sub_inner_smul_eq_zero_iff hu₀ hu₀1).2 hv)
    have horth : ⟪v - W.starProjection v, ⟪u₀, v⟫ • u₀⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (W.smul_mem _ hu₀)
        (W.sub_starProjection_mem_orthogonal v)
    have hv' : v = (v - W.starProjection v) + ⟪u₀, v⟫ • u₀ := by rw [← hP]; abel
    refine ⟨hv', ?_⟩
    conv_lhs => rw [hv']
    rw [norm_add_sq_real, horth, norm_smul, hu₀1, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  obtain ⟨hw1, hw2⟩ := hdec w hw
  obtain ⟨hw1', hw2'⟩ := hdec w' hw'
  set a := ⟪u₀, w⟫
  set a' := ⟪u₀, w'⟫
  set b := w - W.starProjection w
  set b' := w' - W.starProjection w'
  set ρ := ‖w‖
  have hρ : ρ = ‖w'‖ := congrArg Prod.fst h
  have hz : (ρ + a)⁻¹ • b = (‖w'‖ + a')⁻¹ • b' := congrArg (fun z => ((z.2 : Wᗮ) : Euc d)) h
  rw [← hρ] at hz hd' hw2'
  set z := (ρ + a)⁻¹ • b
  -- `‖z‖² (ρ + a) = ρ − a`, and likewise for `w'`
  have key : ∀ (a : ℝ) (bv : Euc d), ρ + a ≠ 0 → ρ ^ 2 = ‖bv‖ ^ 2 + a ^ 2 →
      ‖(ρ + a)⁻¹ • bv‖ ^ 2 * (ρ + a) = ρ - a := by
    intro a bv hne hsq
    rw [norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs]
    field_simp
    nlinarith
  have k1 := key a b hd hw2
  have k2 := key a' b' hd' hw2'
  rw [← hz] at k2
  have haa : a = a' := by
    have : (a - a') * (‖z‖ ^ 2 + 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · nlinarith [sq_nonneg ‖z‖]
  have hbb : b = b' := by
    have e1 : b = (ρ + a) • z := by simp only [z, smul_smul, mul_inv_cancel₀ hd, one_smul]
    have e2 : b' = (ρ + a') • z := by
      rw [hz]; simp only [smul_smul, mul_inv_cancel₀ hd', one_smul]
    rw [e1, e2, haa]
  rw [hw1, hw1', hbb]
  change b' + a • u₀ = b' + a' • u₀
  rw [haa]

end PolarChart

/-! ### A nearby interlaced fiber -/

variable {E : Set (Euc (2 * n + 1))} {F : Euc (2 * n + 1) → UnitSphere (2 * n + 1) n}

/-- **A nearby fiber is interlaced.** In a unit `n`-sphere fibration of an open set
`E ⊆ ℝ^{2n+1}`, every fiber `F p` is interlaced with some other fiber `F q`. -/
theorem exists_isInterlaced (hE : IsOpen E) (hF : IsFibration E n F) {p : Euc (2 * n + 1)}
    (hp : p ∈ E) : ∃ q ∈ E, F q ≠ F p ∧ IsInterlaced (F p) (F q) := by
  by_contra hH
  push Not at hH
  set C := F p
  set c := C.center
  set W := C.plane
  set u₀ := p - c with hu₀def
  have hpC : p ∈ C.carrier := hF.mem p hp
  have hu₀W : u₀ ∈ W := hpC.1
  have hu₀1 : ‖u₀‖ = 1 := hpC.2
  -- fibers through points of `C`, and disjointness from `C`
  have hFC : ∀ x ∈ C.carrier, F x = C := fun x hx => hF.eq_of_mem p hp x hx
  have hmemC : ∀ x ∈ E, p ∈ (F x).carrier → x ∈ C.carrier := fun x hx hpx => by
    have : F x = C := (hF.eq_of_mem_of_mem hx hp hpx hpC)
    rw [← this]; exact hF.mem x hx
  -- the transversal
  obtain ⟨V, hVo, hCV, r, -, ψ, hψp, hψc, hψ⟩ := C.exists_transversal hpC
  set V' := V ∩ ψ ⁻¹' ball p 1
  have hV'o : IsOpen V' := hψc.isOpen_inter_preimage hVo isOpen_ball
  have hCV' : C.centerProj ∈ V' := ⟨hCV, by simp [hψp]⟩
  obtain ⟨δ, hδ, hsub⟩ := hF.exists_thickening_subset hE hp hV'o hCV'
  set T := thickening δ C.carrier
  have hTo : IsOpen T := isOpen_thickening
  set lam : Euc (2 * n + 1) → Euc (2 * n + 1) := fun x => ψ (F x).centerProj
  have hTE : ∀ x ∈ T, x ∈ E := fun x hx => (hsub hx).1
  have hTV : ∀ x ∈ T, (F x).centerProj ∈ V' := fun x hx => (hsub hx).2
  have hlamc : ContinuousOn lam T :=
    hψc.comp (hF.continuousOn_centerProj.mono fun x hx => hTE x hx)
      fun x hx => (hTV x hx).1
  have hlamF : ∀ x ∈ T, lam x ∈ (F x).carrier := fun x hx => (hψ (F x) (hTV x hx).1).1.1
  have hlamN : ∀ x ∈ T, lam x - p ∈ Wᗮ ⊔ ℝ ∙ u₀ := fun x hx => (hψ (F x) (hTV x hx).1).1.2.1
  have hlamB : ∀ x ∈ T, ‖lam x - p‖ < 1 := fun x hx => by
    have := (hTV x hx).2
    rwa [mem_preimage, mem_ball, dist_eq_norm] at this
  have hlamp : ∀ x ∈ T, lam x = p → x ∈ C.carrier := fun x hx hl =>
    hmemC x (hTE x hx) (hl ▸ hlamF x hx)
  have hlamC : ∀ x ∈ C.carrier, lam x = p := fun x hx => by
    simp only [lam, hFC x hx, hψp]
  -- the inner ray
  have hray : ∀ x ∈ T, x - c ∈ W → 1 < ‖x - c‖ → ‖lam x - p‖ + ⟪u₀, lam x - p⟫ ≠ 0 := by
    intro x hx hxW hx1 h0
    have hxE := hTE x hx
    have hxC : x ∉ C.carrier := fun h => by rw [h.2] at hx1; exact lt_irrefl _ hx1
    have hdisj : Disjoint C.carrier (F x).carrier := by
      rw [Set.disjoint_left]
      intro z hzC hzx
      have : F x = C := hF.eq_of_mem_of_mem hxE hp hzx hzC
      exact hxC (this ▸ hF.mem x hxE)
    have hne : F x ≠ C := fun h => hxC (by rw [← h]; exact hF.mem x hxE)
    have hy := eq_neg_norm_smul_of_norm_add_inner_eq_zero hu₀1 h0
    set t := ‖lam x - p‖
    have ht0 : t ≠ 0 := fun ht => by
      have : lam x = p := by rw [← sub_eq_zero, hy, ht, zero_smul, neg_zero]
      exact hxC (hlamp x hx this)
    have ht1 : t < 1 := hlamB x hx
    have htpos : 0 < t := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ht0)
    have hyc : lam x - c = (1 - t) • u₀ := by
      have : lam x - c = (lam x - p) + u₀ := by rw [hu₀def]; abel
      rw [this, hy, sub_smul, one_smul]; abel
    refine hH x hxE hne (UnitSphere.isInterlaced_of_mem hdisj (hlamF x hx) ?_ ?_
      (hF.mem x hxE) hxW hx1)
    · change lam x - c ∈ W
      rw [hyc]; exact W.smul_mem _ hu₀W
    · rw [hyc, norm_smul, hu₀1, mul_one, Real.norm_of_nonneg (by linarith)]
      linarith
  -- the parametrization and the points `c + s e u`
  obtain ⟨e, he⟩ := C.exists_isParam
  have hez : ∀ u : Sphere n, ‖e u‖ = 1 := fun u => by
    rw [e.norm_map]; exact norm_eq_of_mem_sphere u
  set ε := δ / 2 with hεdef
  have hε0 : 0 < ε := by positivity
  set xs : ℝ → Sphere n → Euc (2 * n + 1) := fun s u => c + s • e u
  have hxsc : Continuous fun z : ℝ × Sphere n => xs z.1 z.2 := by
    simp only [xs]; fun_prop
  have hxsW : ∀ s u, xs s u - c ∈ W := fun s u => by
    simp only [xs, add_sub_cancel_left]; exact W.smul_mem _ (he.mem_plane _)
  have hxsn : ∀ s u, 0 ≤ s → ‖xs s u - c‖ = s := fun s u hs => by
    simp only [xs, add_sub_cancel_left, norm_smul, hez, mul_one, Real.norm_of_nonneg hs]
  have hxsT : ∀ s u, 1 ≤ s → s ≤ 1 + ε → xs s u ∈ T := fun s u hs1 hs2 => by
    rw [mem_thickening_iff]
    refine ⟨c + e u, ⟨by rw [add_sub_cancel_left]; exact he.mem_plane u,
      by rw [add_sub_cancel_left]; exact hez u⟩, ?_⟩
    rw [dist_eq_norm]
    have : xs s u - (c + e u) = (s - 1) • e u := by simp only [xs, sub_smul, one_smul]; abel
    rw [this, norm_smul, hez, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith
  have hxs1 : ∀ u, xs 1 u ∈ C.carrier := fun u => by
    refine ⟨hxsW 1 u, ?_⟩
    rw [hxsn 1 u zero_le_one]
  -- the radius `m`
  have hg₁ : Continuous fun u : Sphere n => ‖lam (xs (1 + ε) u) - p‖ := by
    refine (ContinuousOn.comp_continuous hlamc (hxsc.comp (continuous_const.prodMk
      continuous_id)) fun u => hxsT _ u (by linarith) le_rfl).sub continuous_const |>.norm
  have := TopComb.sphere_nonempty n
  obtain ⟨u₁, -, hu₁⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := Sphere n))
    hg₁.continuousOn
  set m := ‖lam (xs (1 + ε) u₁) - p‖
  have hm : ∀ u, m ≤ ‖lam (xs (1 + ε) u) - p‖ := fun u => hu₁ (mem_univ u)
  have hm0 : 0 < m := by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    have := (hlamp _ (hxsT _ u₁ (by linarith) le_rfl) h).2
    rw [hxsn _ _ (by linarith)] at this
    linarith
  -- the radius `η` (tube lemma at `s = 1`)
  have htube : ∀ᶠ s in 𝓝 (1 : ℝ), ∀ u ∈ (univ : Set (Sphere n)), ‖lam (xs s u) - p‖ < m := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun u _ => ?_
    have hca : ContinuousAt (fun z : ℝ × Sphere n => ‖lam (xs z.1 z.2) - p‖) (1, u) := by
      refine ((ContinuousAt.comp (g := lam) ?_ hxsc.continuousAt).sub
        continuousAt_const).norm
      exact hlamc.continuousAt (hTo.mem_nhds (hxsT 1 u le_rfl (by linarith)))
    refine hca.eventually_lt continuousAt_const ?_
    simp [hlamC _ (hxs1 u), hm0]
  obtain ⟨η₀, hη₀, hη₀'⟩ := Metric.eventually_nhds_iff.1 htube
  set η := min η₀ ε / 2 with hηdef
  have hη0 : 0 < η := by positivity
  have hηε : η < ε := by
    have := min_le_right η₀ ε; simp only [hηdef]; linarith
  have hηη : η < η₀ := by
    have := min_le_left η₀ ε; simp only [hηdef]; linarith
  have hsmall : ∀ u, ‖lam (xs (1 + η) u) - p‖ < m := fun u => by
    refine hη₀' ?_ u (mem_univ u)
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη0]; exact hηη
  -- the cylinder map
  set sθ : ℝ → ℝ := fun θ => 1 + η + (1 + θ) * (ε - η) / 2
  have hsθ : ∀ θ ∈ Icc (-1 : ℝ) 1, 1 + η ≤ sθ θ ∧ sθ θ ≤ 1 + ε := fun θ hθ => by
    simp only [sθ]
    constructor <;> nlinarith [hθ.1, hθ.2]
  set X : Sphere n × ℝ → Euc (2 * n + 1) := fun z => xs (sθ z.2) z.1
  have hXc : Continuous X := by
    simp only [X, xs, sθ]; fun_prop
  have hXT : ∀ z ∈ (univ : Set (Sphere n)) ×ˢ Icc (-1 : ℝ) 1, X z ∈ T := fun z hz =>
    hxsT _ _ (by linarith [(hsθ z.2 hz.2).1]) (hsθ z.2 hz.2).2
  have hXn : ∀ z ∈ (univ : Set (Sphere n)) ×ˢ Icc (-1 : ℝ) 1, 1 < ‖X z - c‖ := fun z hz => by
    simp only [X]; rw [hxsn _ _ (by linarith [(hsθ z.2 hz.2).1])]
    linarith [(hsθ z.2 hz.2).1]
  have hXd : ∀ z ∈ (univ : Set (Sphere n)) ×ˢ Icc (-1 : ℝ) 1,
      ‖lam (X z) - p‖ + ⟪u₀, lam (X z) - p⟫ ≠ 0 := fun z hz =>
    hray _ (hXT z hz) (hxsW _ _) (hXn z hz)
  set f : Sphere n × ℝ → ℝ × W.orthogonal := fun z => polarChart W u₀ (lam (X z) - p)
  have hfc : ContinuousOn f ((univ : Set (Sphere n)) ×ˢ Icc (-1 : ℝ) 1) := by
    refine (continuousOn_polarChart W u₀).comp ((hlamc.comp hXc.continuousOn hXT).sub
      continuousOn_const) fun z hz => hXd z hz
  set inv : Sphere n × ℝ → Sphere n × ℝ := fun z => (-z.1, -z.2)
  have hinv : ∀ z ∈ (univ : Set (Sphere n)) ×ˢ Icc (-1 : ℝ) 1,
      inv z ∈ (univ : Set (Sphere n)) ×ˢ Icc (-1 : ℝ) 1 := fun z hz =>
    ⟨mem_univ _, by linarith [hz.2.2], by linarith [hz.2.1]⟩
  set M : Sphere n × ℝ → ℝ × W.orthogonal := fun z => f z - f (inv z)
  have hMc : ContinuousOn M ((univ : Set (Sphere n)) ×ˢ Icc (-1 : ℝ) 1) :=
    hfc.sub (hfc.comp (by fun_prop) hinv)
  have hModd : ∀ u, ∀ θ ∈ Icc (-1 : ℝ) 1, M (-u, -θ) = -M (u, θ) := fun u θ _ => by
    simp only [M, inv, neg_neg, neg_sub]
  have hMpos : ∀ u, 0 < (M (u, 1)).1 := fun u => by
    have h1 : sθ 1 = 1 + ε := by simp only [sθ]; ring
    have h2 : sθ (-1) = 1 + η := by simp only [sθ]; ring
    simp only [M, f, inv, X, Prod.fst_sub, polarChart, h1, h2]
    linarith [hm u, hsmall (-u)]
  have hdim : Module.finrank ℝ W.orthogonal ≤ n := by
    have := W.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin, C.finrank_plane] at this
    omega
  obtain ⟨u, θ, hθ, hM0⟩ := exists_zero_of_odd_cylinder hdim hMc hModd hMpos
  -- the contradiction
  have hz : (u, θ) ∈ (univ : Set (Sphere n)) ×ˢ Icc (-1 : ℝ) 1 := ⟨mem_univ _, hθ⟩
  have hz' := hinv _ hz
  have heq : lam (X (u, θ)) - p = lam (X (inv (u, θ))) - p :=
    polarChart_injective hu₀W hu₀1 (hlamN _ (hXT _ hz)) (hlamN _ (hXT _ hz')) (hXd _ hz)
      (hXd _ hz') (sub_eq_zero.1 hM0)
  have heq' : lam (X (u, θ)) = lam (X (inv (u, θ))) := sub_left_injective heq
  have hFF : F (X (u, θ)) = F (X (inv (u, θ))) :=
    hF.eq_of_mem_of_mem (hTE _ (hXT _ hz)) (hTE _ (hXT _ hz')) (hlamF _ (hXT _ hz))
      (heq' ▸ hlamF _ (hXT _ hz'))
  have hd2 := (F (X (u, θ))).dist_le_two (hF.mem _ (hTE _ (hXT _ hz)))
    (hFF ▸ hF.mem _ (hTE _ (hXT _ hz')))
  have hdist : dist (X (u, θ)) (X (inv (u, θ))) = sθ θ + sθ (-θ) := by
    rw [dist_eq_norm]
    have : X (u, θ) - X (inv (u, θ)) = (sθ θ + sθ (-θ)) • e u := by
      simp only [X, inv, xs, coe_neg_sphere, map_neg, smul_neg, add_smul]; abel
    rw [this, norm_smul, hez, mul_one, Real.norm_of_nonneg (by
      linarith [(hsθ θ hθ).1, (hsθ (-θ) hz'.2).1])]
  have : sθ θ + sθ (-θ) = 2 + η + ε := by simp only [sθ]; ring
  linarith

end UnitSphereFib
