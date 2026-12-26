module

public import TopComb.IndexClasses.Cycles

@[expose] public section

/-!
# Cycles of dimension zero

Let `ξ` be a normalized bundle of rank `r` over `K` and let `c : X → Th(ξ)` be a cycle on a vector
space `X` of dimension `r`, with a unit class `u`. The zero set of `c` is finite.

* `TopComb.IndexClasses.exists_localDegree`: near each zero the class `c^*Θ` is the translate of
  `u` or of `-u`.
* `TopComb.IndexClasses.OrBundle.idx_eq_lam_one`: the index of `c` is the integral of `c^*Θ`.
-/

noncomputable section

open Set Function Topology Module Bornology Filter
open TopComb.FramedManifolds TopComb.BaseBordism
open scoped unitInterval

namespace TopComb.IndexClasses

/-- **The linear approximation of a transverse section** at an isolated zero `z`: near `z` the
projections of the vectors on the segments from `s(x)` to `A (x - z)` are not zero. -/
theorem exists_ball_ne_zero {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : X → E} {q : X → E →L[ℝ] E} {z : X}
    (hq : ContinuousAt q z) (hq' : ∀ v, q z (q z v) = q z v) {B : X →L[ℝ] E}
    (hB : HasFDerivAt s B z) (hs : s z = 0) {a : ℝ}
    (ha : 0 < a) (hA : ∀ v, a * ‖v‖ ≤ ‖q z (B v)‖) :
    ∃ δ > 0, ∀ x ∈ Metric.ball (0 : X) δ, x ≠ 0 → ∀ y ∈ Metric.ball (0 : X) δ, ∀ t ∈ Icc (0 : ℝ) 1,
      q (y + z) ((1 - t) • s (x + z) + t • q z (B x)) ≠ 0 := by
  let C := ‖q z‖
  let M := ‖B‖ + 1 + C * ‖B‖
  have hC : 0 ≤ C := norm_nonneg _
  have hM : 0 < M := by positivity
  let e := min 1 (a / 4 / (C + 1))
  have he : 0 < e := by positivity
  have h₁ : ∀ᶠ x in 𝓝 z, ‖s x - s z - B (x - z)‖ ≤ e * ‖x - z‖ := hB.isLittleO.def he
  have h₂ : ∀ᶠ y in 𝓝 z, dist (q y) (q z) < a / 4 / M := hq.eventually (Metric.ball_mem_nhds _
    (by positivity))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 (h₁.and h₂)
  have hmem (x) (hx : x ∈ Metric.ball (0 : X) δ) : x + z ∈ Metric.ball z δ := by
    rwa [mem_ball_iff_norm, add_sub_cancel_right, ← mem_ball_zero_iff]
  refine ⟨δ, hδ, fun x hx hx₀ y hy t ht h₀ ↦ ?_⟩
  have hx' := (h _ (hmem x hx)).1
  have hy' := (h _ (hmem y hy)).2.le
  rw [hs, sub_zero, add_sub_cancel_right] at hx'
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx₀
  let w := (1 - t) • s (x + z) + t • q z (B x)
  have ht₀ : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hBx : ‖B x‖ ≤ ‖B‖ * ‖x‖ := B.le_opNorm x
  have hsx : ‖s (x + z)‖ ≤ (‖B‖ + 1) * ‖x‖ := by
    have h₃ := norm_le_norm_add_norm_sub' (s (x + z)) (B x)
    have h₄ : e * ‖x‖ ≤ 1 * ‖x‖ := by gcongr; exact min_le_left _ _
    linarith
  have hqB : ‖q z (B x)‖ ≤ C * ‖B‖ * ‖x‖ := ((q z).le_opNorm _).trans (by
    rw [mul_assoc]
    gcongr)
  have hw : ‖w‖ ≤ M * ‖x‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht₀, Real.norm_of_nonneg ht.1]
    have h₃ := mul_le_of_le_one_left (norm_nonneg (s (x + z))) (by linarith [ht.1] : 1 - t ≤ 1)
    have h₄ := mul_le_of_le_one_left (norm_nonneg (q z (B x))) ht.2
    have h₅ : M * ‖x‖ = (‖B‖ + 1) * ‖x‖ + C * ‖B‖ * ‖x‖ := by ring
    linarith
  have h₅ : q z w - q z (B x) = (1 - t) • q z (s (x + z) - B x) := by
    change q z ((1 - t) • s (x + z) + t • q z (B x)) - q z (B x) = _
    rw [map_add, map_smul, map_smul, hq', map_sub]
    module
  have h₆ : ‖q z w - q z (B x)‖ ≤ a / 4 * ‖x‖ := by
    rw [h₅, norm_smul, Real.norm_of_nonneg ht₀]
    refine (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])).trans ?_
    refine ((q z).le_opNorm _).trans ((mul_le_mul_of_nonneg_left hx' hC).trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hxn.le
    calc C * e ≤ (C + 1) * (a / 4 / (C + 1)) :=
          mul_le_mul (by linarith) (min_le_right _ _) he.le (by positivity)
      _ = a / 4 := by field_simp
  have h₇ : ‖q (y + z) w - q z w‖ ≤ a / 4 * ‖x‖ := by
    have h₈ : ‖(q (y + z) - q z) w‖ ≤ a / 4 / M * (M * ‖x‖) :=
      (q (y + z) - q z).le_of_opNorm_le_of_le (dist_eq_norm (q (y + z)) (q z) ▸ hy') hw
    refine h₈.trans_eq ?_
    field_simp
  rw [show q (y + z) w = 0 from h₀, zero_sub, norm_neg] at h₇
  have h₈ := norm_le_norm_add_norm_sub (q z w) (q z (B x))
  have h₉ := hA x
  have : 0 < a * ‖x‖ := by positivity
  linarith

/-- **The local degree**: near a zero `z` of a transverse map on a space whose dimension is the rank
of the bundle, a class `c^*Φ` for a class `Φ` that restricts to unit classes of the fibres is the
translate of the unit class or of its negative. -/
theorem exists_localDegree {K E X : Type} [TopologicalSpace K] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : C(K, E →L[ℝ] E)} (hP : ∀ x, IsIdempotentElem (P x)) {n : ℕ}
    {Φ : PairH ℝ (Tot P) {z | z.vec ≠ 0} n} (hΦ : ∀ x, IsUnitClass (fibreClass hP Φ x))
    [NormedAddCommGroup X] [NormedSpace ℝ X] {u : PairH ℝ X {0}ᶜ n} (hu : IsUnitClass u)
    {c : C(X, ThomSpace P)} (hc : IsTransverse c) {z : X} (hz : z ∈ zeroSet c) :
    ∃ δ > 0, ∃ v : PairH ℝ X {0}ᶜ n, (u = v ∨ u = -v) ∧
      ∀ δ' ≤ δ, 0 < δ' → ∃ hm : MapsTo (onSet (Homeomorph.addRight z) (Metric.ball 0 δ'))
        {x | x.1 ∉ ({0} : Set X)} (zeroSet c)ᶜ,
        pairPull (onSet (Homeomorph.addRight z) (Metric.ball 0 δ')) hm n (thomPull c Φ) =
          res (Metric.ball 0 δ') n v := by
  let k : K := baseMap c ⟨z, hz.1⟩
  let q (x : X) : E →L[ℝ] E := (c x).proj
  let s (x : X) : E := (c x).vec
  have hqz : q z = P k := (apply_baseMap c ⟨z, hz.1⟩).symm
  have hB := ((hc.contDiffAt_vec z hz.1).differentiableAt (by simp)).hasFDerivAt
  let B : X →L[ℝ] E := fderiv ℝ s z
  -- the linear approximation
  have hB₁ (v : X) : P k (B v) ∈ (P k : E →ₗ[ℝ] E).range := ⟨B v, rfl⟩
  let A₀ : X →ₗ[ℝ] (P k : E →ₗ[ℝ] E).range :=
    ((P k : E →ₗ[ℝ] E) ∘ₗ (B : X →ₗ[ℝ] E)).codRestrict _ hB₁
  have hA₀ : Surjective A₀ := by
    rintro ⟨_, v, rfl⟩
    obtain ⟨ξ, hξ⟩ := hc.transverse z hz v
    refine ⟨ξ, Subtype.ext ?_⟩
    change P k (B ξ) = P k v
    rw [← hqz]
    exact hξ
  have := hu.finiteDimensional
  have := (hΦ k).finiteDimensional
  have hA₁ : Injective A₀ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hu.finrank_eq.trans (hΦ k).finrank_eq.symm)).2 hA₀
  let A : X ≃L[ℝ] (P k : E →ₗ[ℝ] E).range :=
    (LinearEquiv.ofBijective A₀ ⟨hA₁, hA₀⟩).toContinuousLinearEquiv
  have hA (v : X) : (A v : E) = P k (B v) := rfl
  obtain ⟨a, ha, haA⟩ : ∃ a > 0, ∀ v, a * ‖v‖ ≤ ‖q z (B v)‖ := by
    refine ⟨(‖(A.symm : (P k : E →ₗ[ℝ] E).range →L[ℝ] X)‖ + 1)⁻¹, by positivity, fun v ↦ ?_⟩
    rw [inv_mul_le_iff₀ (by positivity), hqz, ← hA]
    have h₁ := (A.symm : (P k : E →ₗ[ℝ] E).range →L[ℝ] X).le_opNorm (A v)
    rw [ContinuousLinearEquiv.coe_coe, A.symm_apply_apply] at h₁
    refine h₁.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_ball_ne_zero (hc.contDiffAt_proj z hz.1).continuousAt
    (fun v ↦ by
      rw [show (c z).proj = P k from hqz]
      exact congrArg (fun φ : E →L[ℝ] E ↦ φ v) (hP k))
    hB hz.2 ha haA
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.isOpen_iff.1 (isOpen_finiteSet c) z hz.1
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, linPull A n (fibreClass hP Φ k),
    ((hΦ k).linPull A).eq_or_eq_neg hu, fun δ hδ hδ₀ ↦ ?_⟩
  let D : Set X := Metric.ball 0 δ
  have hfin (x : D) : (x : X) + z ∈ finiteSet c := h₂ (by
    rw [mem_ball_iff_norm, add_sub_cancel_right, ← mem_ball_zero_iff]
    exact Metric.ball_subset_ball (hδ.trans (min_le_right _ _)) x.2)
  have hD (x : D) : (x : X) ∈ Metric.ball (0 : X) δ₁ :=
    Metric.ball_subset_ball (hδ.trans (min_le_left _ _)) x.2
  have hvec (x : D) (hx : (x : X) ≠ 0) : (c (x + z)).vec ≠ 0 := fun h₀ ↦ by
    refine h₁ x (hD x) hx x (hD x) 0 ⟨le_rfl, zero_le_one⟩ ?_
    rw [sub_zero, one_smul, zero_smul, add_zero, h₀, map_zero]
  have hm : MapsTo (onSet (Homeomorph.addRight z) D) {x | x.1 ∉ ({0} : Set X)} (zeroSet c)ᶜ :=
    fun x hx h₀ ↦ hvec x hx h₀.2
  refine ⟨hm, ?_⟩
  -- the homotopy
  let e : C(D, finiteSet c) := ⟨fun x ↦ ⟨x + z, hfin x⟩, by fun_prop⟩
  have he : MapsTo e {x : D | x.1 ∉ ({0} : Set X)} {x : finiteSet c | x.1 ∉ zeroSet c} := hm
  have hscale (p : I × D) : (1 - (p.1 : ℝ)) • (p.2 : X) ∈ D := by
    refine mem_ball_zero_iff.2 ?_
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 p.1.2.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [p.1.2.1])).trans_lt
      (mem_ball_zero_iff.1 p.2.2)
  let m : C(I × D, finiteSet c) :=
    ⟨fun p ↦ e ⟨(1 - (p.1 : ℝ)) • (p.2 : X), hscale p⟩, by fun_prop⟩
  let w : C(I × D, E) := ⟨fun p ↦ (1 - (p.1 : ℝ)) • (finiteMap c (e p.2)).vec +
    (p.1 : ℝ) • P k (B p.2), by
      have := Tot.continuous_vec.comp ((finiteMap c).continuous.comp e.continuous)
      have h₃ : Continuous fun p : I × D ↦ (finiteMap c (e p.2)).vec := this.comp continuous_snd
      fun_prop⟩
  let H : ((finiteMap c).comp e).Homotopy ((fibreIncl hP k).comp
      ((A : C(X, (P k : E →ₗ[ℝ] E).range)).comp (inclMap D))) :=
    { toFun := fun p ↦ .of (baseMap c (m p)) (P (baseMap c (m p)) (w p))
        (congrArg (fun φ : E →L[ℝ] E ↦ φ (w p)) (hP _))
      continuous_toFun := by
        refine Tot.continuous_iff.2 ⟨(baseMap c).continuous.comp m.continuous, ?_⟩
        exact (P.continuous.comp ((baseMap c).continuous.comp m.continuous)).clm_apply w.continuous
      map_zero_left := fun x ↦ by
        have h₃ : m (0, x) = e x := Subtype.ext (by
          change (1 - (0 : ℝ)) • (x : X) + z = x + z
          rw [sub_zero, one_smul])
        have h₄ : w (0, x) = (finiteMap c (e x)).vec := by
          change (1 - (0 : ℝ)) • (finiteMap c (e x)).vec + (0 : ℝ) • P k (B x) = _
          rw [sub_zero, one_smul, zero_smul, add_zero]
        refine Tot.ext (congrArg (baseMap c) h₃) ?_
        change P (baseMap c (m (0, x))) (w (0, x)) = _
        rw [h₃, h₄]
        exact (finiteMap c (e x)).apply_vec
      map_one_left := fun x ↦ by
        have h₃ : m (1, x) = ⟨z, hz.1⟩ := Subtype.ext (by
          change (1 - (1 : ℝ)) • (x : X) + z = z
          rw [sub_self, zero_smul, zero_add])
        have h₄ : w (1, x) = P k (B x) := by
          change (1 - (1 : ℝ)) • (finiteMap c (e x)).vec + (1 : ℝ) • P k (B x) = _
          rw [sub_self, one_smul, zero_smul, zero_add]
        refine Tot.ext (congrArg (baseMap c) h₃) ?_
        change P (baseMap c (m (1, x))) (w (1, x)) = _
        rw [h₃, h₄]
        exact congrArg (fun φ : E →L[ℝ] E ↦ φ (B x)) (hP k) }
  have hH (t : I) (x : D) (hx : x.1 ∉ ({0} : Set X)) : (H (t, x)).vec ≠ 0 := by
    have h₃ := h₁ x (hD x) hx _ (hD ⟨_, hscale (t, x)⟩) t t.2
    rw [show (c z).proj = P k from hqz] at h₃
    refine fun h₀ ↦ h₃ (Eq.trans ?_ h₀)
    change _ = P (baseMap c (m (t, x))) (w (t, x))
    rw [apply_baseMap c (m (t, x))]
    refine congrArg _ ?_
    change _ = (1 - (t : ℝ)) • (finiteMap c (e x)).vec + (t : ℝ) • P k (B x)
    rw [show (finiteMap c (e x)).vec = (c (x + z)).vec from ThomSpace.vec_toTot _ (hfin x)]
  have hA' : MapsTo (A : C(X, (P k : E →ₗ[ℝ] E).range)) {0}ᶜ {0}ᶜ := mapsTo_linear A
  have h₃ : pairPull (onSet (Homeomorph.addRight z) D) hm n (thomPull c Φ) =
      pairPull e he n (pairPull (finiteMap c) (mapsTo_finiteMap c) n Φ) := by
    rw [← res_thomPull]
    exact (pairPull_triangle he (mapsTo_res _ _) hm (fun _ ↦ rfl) n _).symm
  rw [h₃, pairPull_pairPull]
  have h₄ : MapsTo ((fibreIncl hP k).comp ((A : C(X, (P k : E →ₗ[ℝ] E).range)).comp (inclMap D)))
      {x : D | x.1 ∉ ({0} : Set X)} {z : Tot P | z.vec ≠ 0} :=
    (mapsTo_fibreIncl hP k).comp (hA'.comp (mapsTo_res _ _))
  refine (LinearMap.congr_fun (pairPull_eq_of_homotopy _ h₄ H hH n) Φ).trans ?_
  change _ = pairPull (inclMap D) _ n (pairPull (A : C(X, (P k : E →ₗ[ℝ] E).range)) hA' n
    (pairPull (fibreIncl hP k) _ n Φ))
  rw [pairPull_pairPull, pairPull_pairPull]

section Signs

variable {K E X : Type} [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : C(K, E →L[ℝ] E)} (hP : ∀ x, IsIdempotentElem (P x)) {n : ℕ}
  {Φ : PairH ℝ (Tot P) {z | z.vec ≠ 0} n} (hΦ : ∀ x, IsUnitClass (fibreClass hP Φ x))
  [NormedAddCommGroup X] [NormedSpace ℝ X] {u : PairH ℝ X {0}ᶜ n} (hu : IsUnitClass u)
  {c : C(X, ThomSpace P)} (hc : IsCycle c)

include hP hΦ hu hc

/-- **Zero sets of dimension zero** are finite, and near each zero `z` the class `c^*Φ` is the
translate of a class `v(z) = ± u`. -/
theorem exists_isAffineCopies_zeroSet : ∃ (_ : Fintype (zeroSet c)) (δ : ℝ)
    (v : zeroSet c → PairH ℝ X {0}ᶜ n), 0 < δ ∧ (∀ z, u = v z ∨ u = -v z) ∧
      ∃ H : IsAffineCopies (zeroSet c) (fun _ : zeroSet c ↦ ({0} : Set X))
        (fun _ ↦ Metric.ball 0 δ) (fun z ↦ Homeomorph.addRight (z : X))
        (fun _ ↦ .refl ℝ X) (fun z ↦ (z : X)),
        ∀ z : zeroSet c, pairPull (onSet (Homeomorph.addRight (z : X)) (Metric.ball 0 δ))
          (H.mapsTo_onSet z) n (thomPull c Φ) = res (Metric.ball 0 δ) n (v z) := by
  have := hu.finiteDimensional
  have : ProperSpace X := FiniteDimensional.proper ℝ X
  have hb : IsBounded (zeroSet c) := hc.isBounded.subset (zeroSet_subset c)
  have : CompactSpace (zeroSet c) := isCompact_iff_compactSpace.1
    (Metric.isCompact_of_isClosed_isBounded (isClosed_zeroSet c) hb)
  choose δ₀ hδ₀ v hv h using fun z : zeroSet c ↦
    exists_localDegree hP hΦ hu hc.isTransverse z.2
  have hiso (z z' : zeroSet c) (h' : dist z' z < δ₀ z) : z' = z := by
    obtain ⟨hm, -⟩ := h z (δ₀ z) le_rfl (hδ₀ z)
    by_contra hne
    have h₁ : (z' : X) - z ∈ Metric.ball (0 : X) (δ₀ z) := by
      rw [mem_ball_zero_iff, ← dist_eq_norm]
      exact h'
    refine hm (x := ⟨_, h₁⟩) (fun h₂ ↦ hne (Subtype.ext (sub_eq_zero.1 h₂))) ?_
    change (z' : X) - z + z ∈ zeroSet c
    rw [sub_add_cancel]
    exact z'.2
  have : DiscreteTopology (zeroSet c) := discreteTopology_iff_isOpen_singleton.2 fun z ↦ by
    convert Metric.isOpen_ball (x := z) (ε := δ₀ z)
    ext z'
    exact ⟨fun h ↦ by rw [show z' = z from h]; exact Metric.mem_ball_self (hδ₀ z), hiso z z'⟩
  have : Finite (zeroSet c) := finite_of_compact_of_discrete
  have h₁ : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ z, δ < δ₀ z :=
    eventually_all.2 fun z ↦ nhdsWithin_le_nhds (gt_mem_nhds (hδ₀ z))
  have h₂ : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ p : {p : zeroSet c × zeroSet c // p.1 ≠ p.2},
      δ < dist p.1.1 p.1.2 / 2 :=
    eventually_all.2 fun p ↦ nhdsWithin_le_nhds (gt_mem_nhds (half_pos (dist_pos.2 p.2)))
  obtain ⟨δ, ⟨h₁, h₂⟩, hδ⟩ := ((h₁.and h₂).and self_mem_nhdsWithin).exists
  have hδ' : 0 < δ := hδ
  have H : IsAffineCopies (zeroSet c) (fun _ : zeroSet c ↦ ({0} : Set X))
      (fun _ ↦ Metric.ball 0 δ) (fun z ↦ Homeomorph.addRight (z : X))
      (fun _ ↦ .refl ℝ X) (fun z ↦ (z : X)) :=
    { isClosed := isClosed_zeroSet c
      isBounded := hb
      isClosed_piece := fun _ ↦ isClosed_singleton
      isBounded_piece := fun _ ↦ isBounded_singleton
      isOpen := fun _ ↦ Metric.isOpen_ball
      subset := fun _ ↦ singleton_subset_iff.2 (Metric.mem_ball_self hδ')
      apply_eq := fun _ _ ↦ rfl
      disjoint := fun z z' x hx y hy hxy ↦ by
        by_contra hne
        have h₃ := h₂ ⟨(z, z'), hne⟩
        have h₄ : (z : X) - z' = y - x := by
          have h₅ : x + z = y + z' := hxy
          rw [sub_eq_sub_iff_add_eq_add, add_comm, h₅, add_comm]
        rw [Subtype.dist_eq, dist_eq_norm, h₄] at h₃
        have h₅ := norm_sub_le y x
        rw [mem_ball_zero_iff] at hx hy
        linarith
      mem_iff := fun z x hx ↦ by
        refine ⟨fun h₀ ↦ ?_, fun h₀ ↦ ?_⟩
        · obtain ⟨hm, -⟩ := h z δ (h₁ z).le hδ'
          by_contra hx'
          exact hm (x := ⟨x, hx⟩) hx' h₀
        · obtain rfl : x = 0 := h₀
          change 0 + (z : X) ∈ zeroSet c
          rw [zero_add]
          exact z.2
      exists_eq := fun x hx ↦ ⟨⟨x, hx⟩, 0, rfl, zero_add x⟩ }
  exact ⟨.ofFinite _, δ, v, hδ', hv, H, fun z ↦ (h z δ (h₁ z).le hδ').2⟩

/-- **The integral of the class of a cycle with one zero** is `1` or `-1`. -/
theorem integ_eq_one_or_neg_one {z : X} (hz : zeroSet c = {z}) :
    integ u (zeroSet c) (thomPull c Φ) = 1 ∨ integ u (zeroSet c) (thomPull c Φ) = -1 := by
  obtain ⟨_, δ, v, hδ, hv, H, h⟩ := exists_isAffineCopies_zeroSet hP hΦ hu hc
  have hz₀ : z ∈ zeroSet c := hz ▸ rfl
  let _ : Unique (zeroSet c) := ⟨⟨⟨z, hz₀⟩⟩, fun z' ↦ Subtype.ext
    (show (z' : X) ∈ ({z} : Set X) from
    hz ▸ z'.2)⟩
  rw [H.integ_eq_sum hu.gen _ v h, Fintype.sum_unique, linPull_refl]
  rcases hv default with h₁ | h₁
  · left
    rw [← h₁, integ_self hu.gen]
  · right
    rw [← neg_eq_iff_eq_neg.2 h₁, map_neg, integ_self hu.gen]

end Signs

section Index

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The product with the unit class. -/
theorem cupPull_one {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (g : C(X, Y))
    {q : ℕ} (u : PairH ℝ X A q) : cupPull A g (zero_add q) u cohomologyOne = u := by
  rw [cohomologyOne, TopCat.singularCohomologyZeroOne_def]
  exact TopPair.pullbackCup_one (K := ℝ) (TopPair.ofSubset (X := TopCat.of X) A) (TopCat.ofHom g)
    (zero_add q) u

theorem isGysin_one {X : Type} [TopologicalSpace X] {A : Set X} {q : ℕ} (u : PairH ℝ X Aᶜ q) :
    IsGysin (zero_add q) u cohomologyOne u :=
  ⟨univ, isOpen_univ, subset_univ _, cohomologyOne, cohomologyMap_one _, (cupPull_one _ _ _).symm⟩

/-- **The index of a form on a line**: if `Hᵐ(X; ℝ)` consists of the multiples of `y`, the index of
the form `(a, b) ↦ ν(a b)` is the sign of `ν(y²)`. -/
theorem cupIndex_eq_sign {X : Type} [TopologicalSpace X] {m d : ℕ} (h : m + m = d)
    {y : AbsH ℝ X m} (hX : ∀ x : AbsH ℝ X m, ∃! t : ℝ, x = t • y) (ν : AbsH ℝ X d →ₗ[ℝ] ℝ) :
    cupIndex h ν = SignType.sign (ν (cohomologyCup h y y)) := by
  let e : (Unit → ℝ) →ₗ[ℝ] AbsH ℝ X m := (LinearMap.toSpanSingleton ℝ _ y) ∘ₗ LinearMap.proj ()
  have he : Bijective e := by
    refine ⟨fun a b h ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨t, -, ht⟩ := hX (e a)
      exact funext fun _ ↦ (ht (a ()) rfl).trans (ht (b ()) h).symm
    · obtain ⟨t, ht, -⟩ := hX x
      exact ⟨fun _ ↦ t, ht.symm⟩
  have h₁ := quadIndex_weightedSumSquares fun _ : Unit ↦ ν (cohomologyCup h y y)
  rw [Fintype.sum_unique] at h₁
  rw [← h₁]
  refine (quadIndex_eq_of_linearEquiv (LinearEquiv.ofBijective e he) fun x ↦ ?_).symm
  change ν (cohomologyCup _ (x () • y) (x () • y)) = _
  simp only [map_smul, LinearMap.smul_apply]
  simp [QuadraticMap.weightedSumSquares_apply]
  ring

/-- **The index in degree zero**: if `H⁰(X; ℝ)` consists of the multiples of the unit, the index of
the form `(x, y) ↦ ν(x y)` is the sign of `ν(1)`. -/
theorem cupIndex_zero_eq_sign {X : Type} [TopologicalSpace X]
    (hX : ∀ x : AbsH ℝ X 0, ∃! t : ℝ, x = t • cohomologyOne) (ν : AbsH ℝ X 0 →ₗ[ℝ] ℝ) :
    cupIndex (zero_add 0) ν = SignType.sign (ν cohomologyOne) :=
  (cupIndex_eq_sign _ hX ν).trans (by rw [cohomologyCup_one_left])

theorem existsUnique_smul_one {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (x : AbsH ℝ X 0) : ∃! t : ℝ, x = t • cohomologyOne := by
  have h := bijective_cohomologyUnit ℝ (TopCat.of X)
  obtain ⟨t, rfl⟩ := h.2 x
  exact ⟨t, rfl, fun t' h' ↦ h.1 h'.symm⟩

omit [NormedSpace ℝ X] in
theorem cupIndex_point {ν : AbsH ℝ ({0} : Set X) 0 →ₗ[ℝ] ℝ}
    (h : ν cohomologyOne = 1 ∨ ν cohomologyOne = -1) :
    ((cupIndex (zero_add 0) ν : ℤ) : ℝ) = ν cohomologyOne := by
  have : PathConnectedSpace ({0} : Set X) := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_singleton 0)
  rw [cupIndex_zero_eq_sign existsUnique_smul_one]
  rcases h with h | h <;> rw [h] <;> simp

variable {A : Set X} {δ : ℝ} {n : ℕ} {u : PairH ℝ X {0}ᶜ n}

/-- The functional of the Gysin homomorphism of a point. -/
theorem exists_pointEval (v : PairH ℝ X {0}ᶜ n) (φ : PairH ℝ X {0}ᶜ n →ₗ[ℝ] ℝ) :
    ∃ ν : AbsH ℝ ({0} : Set X) 0 →ₗ[ℝ] ℝ, ∀ x y, IsGysin (zero_add n) v x y → ν x = φ y := by
  let ρ : C((univ : Set X), ({0} : Set X)) := .const _ ⟨0, rfl⟩
  have hρ (z) : ρ (inclusionMap (subset_univ _) z) = z := Subtype.ext (show (0 : X) = z from
    z.2.symm)
  exact ⟨φ ∘ₗ gysin isClosed_singleton isOpen_univ (subset_univ _) ρ (zero_add n) v,
    fun x y hy ↦ congrArg φ
      (hy.eq_gysin isClosed_singleton isOpen_univ (subset_univ _) ρ hρ).symm⟩

/-- **The index of a finite set** with signs is the sum of the signs. -/
theorem cupIndex_eq_integ [Fintype A] (hu : IsUnitClass u)
    (H : IsAffineCopies A (fun _ : A ↦ ({0} : Set X)) (fun _ ↦ Metric.ball 0 δ)
      (fun z ↦ Homeomorph.addRight (z : X)) (fun _ ↦ .refl ℝ X) (fun z ↦ (z : X)))
    {v : A → PairH ℝ X {0}ᶜ n} (hv : ∀ z, u = v z ∨ u = -v z) {U : PairH ℝ X Aᶜ n}
    (hU : ∀ z : A, pairPull (onSet (Homeomorph.addRight (z : X)) (Metric.ball 0 δ))
      (H.mapsTo_onSet z) n U = res (Metric.ball 0 δ) n (v z))
    {μ : AbsH ℝ A 0 →ₗ[ℝ] ℝ} (hμ : ∀ x y, IsGysin (zero_add n) U x y → μ x = integ u A y)
    (hex : ∀ x, ∃ y, IsGysin (zero_add n) U x y) :
    ((cupIndex (zero_add 0) μ : ℤ) : ℝ) = integ u A U := by
  choose ν hν using fun z ↦ exists_pointEval (v z) (integ u {0})
  have h₁ (x) : μ x = ∑ z, ν z (absPull (H.incl z) 0 x) := by
    obtain ⟨y, hy⟩ := hex x
    choose y' hy' hy'' using fun z ↦ H.exists_isGysin (zero_add n) z (v z) (hU z) hy
    rw [hμ x y hy, H.integ_eq_sum hu.gen y y' hy'']
    exact Finset.sum_congr rfl fun z _ ↦ by rw [hν z _ _ (hy' z), linPull_refl]
  have h₂ (z) : ν z cohomologyOne = integ u {0} (v z) := hν z _ _ (isGysin_one (v z))
  have h₃ (z) : ν z cohomologyOne = 1 ∨ ν z cohomologyOne = -1 := by
    rw [h₂]
    rcases hv z with h' | h'
    · rw [← h', integ_self hu.gen]
      exact .inl rfl
    · rw [← neg_eq_iff_eq_neg.2 h', map_neg, integ_self hu.gen]
      exact .inr rfl
  have (z : A) : FiniteDimensional ℝ (AbsH ℝ ({0} : Set X) 0) := by
    refine Module.Finite.of_surjective (LinearMap.toSpanSingleton ℝ _ cohomologyOne) fun x ↦ ?_
    obtain ⟨t, ht, -⟩ := existsUnique_smul_one x
    exact ⟨t, ht.symm⟩
  rw [cupIndex_eq_sum_of_eq H.incl H.isOpenEmbedding_incl H.bijective_incl (zero_add 0) h₁,
    H.integ_eq_sum hu.gen _ v hU, Int.cast_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [cupIndex_point (h₃ z), h₂, linPull_refl]

variable {K : Type} [TopologicalSpace K]

theorem OrBundle.thomMap_one (ξ : OrBundle K) : ξ.thomMap (zero_add _) cohomologyOne = ξ.Θ :=
  cupPull_one _ _ _

/-- **The index of a cycle of dimension zero** is the integral of `c^*Θ`. -/
theorem OrBundle.idx_eq_lam_one {ξ : OrBundle K} {c : C(X, ThomSpace ξ.P)} (hu : IsUnitClass u)
    (hc : IsCycle c) (h : 0 + ξ.rk = n) : ξ.idx h u c = ξ.lam h u c cohomologyOne := by
  obtain rfl : ξ.rk = n := by omega
  obtain ⟨_, δ, v, hδ, hv, H, hH⟩ := exists_isAffineCopies_zeroSet ξ.idem ξ.unit hu hc
  obtain ⟨μ, hμ⟩ := exists_isEval hu.gen hc h
  rw [idx_eq hu.gen hc h (zero_add 0) Even.zero hμ, lam_apply, thomMap_one]
  exact cupIndex_eq_integ hu H hv hH hμ (exists_isGysin' hu.gen hc h)

end Index

end TopComb.IndexClasses
