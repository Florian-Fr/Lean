module

public import TopComb.PLApprox.Unconditional
public import TopComb.PLApprox.StrongM
public import TopComb.ColoredTverberg.GeneralPosition
public import TopComb.HW.ReapproxTri
public import TauCeti.Topology.PL.Lipschitz

@[expose] public section

/-!
# Linear estimates for the re-approximation keeping nondegeneracy

On a complex `K' : Cx M` (the triangulation of `TopComb.HW.exists_flat`), the re-approximation is a
generic PL interpolation `interp m Y` close to the affine map `affMap q`:

* `exists_generic_near`: generic and transverse values `Y` near given values;
* `interp_affMap`, `norm_interp_le`, `exists_lipschitz_interp`: `interp m` reproduces affine maps on
  `Δ_M`, is bounded by its values, and is Lipschitz with a constant proportional to its values;
* `exists_lowerBound_sub`: a linear map injective on `face s ∪ face t` expands differences of
  points of `face s` and `face t` by a fixed factor (injectivity is open);
* `eq_zero_of_affMap_eq_zero`, `card_le_of_affMap`: a linear map `affMap v` injective on `face t`
  with vertices in `face σ` is injective on the span of `face t`, and `#t ≤ #σ`.
-/

noncomputable section

open Set Finset Metric

namespace TopComb.HW

variable {N M d : ℕ}

open PLApprox

/-! ### Interpolations near given values -/

/-- Generic and transverse values near given values. -/
theorem exists_generic_near {r : ℕ} (hr : 1 ≤ r) (m : ℕ) (Y₀ : (Fin M → ℤ) → Fin d → ℝ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ Y ∈ Gen M d r m, TransverseAt (Lat M m) Y ∧
      ∀ b ∈ Lat M m, ‖Y b - Y₀ b‖ < δ := by
  let U : Set ((Fin M → ℤ) → Fin d → ℝ) := ⋂ b ∈ Lat M m, {Y | ‖Y b - Y₀ b‖ < δ}
  have hU : IsOpen U := isOpen_biInter_finset fun b _ =>
    isOpen_lt (continuous_norm.comp ((continuous_apply b).sub continuous_const)) continuous_const
  have hU0 : Y₀ ∈ U := Set.mem_iInter₂.2 fun b _ => by simpa using hδ
  obtain ⟨G, hGo, hGd, hGgen⟩ := exists_isOpen_dense_subset_gen (N := M) (d := d) hr m
  obtain ⟨Y₁, hY₁U, hY₁G⟩ := hGd.inter_open_nonempty U hU ⟨_, hU0⟩
  obtain ⟨Y, ⟨hYG, hYU⟩, hYT⟩ :=
    (dense_transverseAt d (Fin M → ℤ) (Lat M m)).inter_open_nonempty (G ∩ U) (hGo.inter hU)
      ⟨Y₁, hY₁G, hY₁U⟩
  exact ⟨Y, hGgen hYG, hYT, fun b hb => Set.mem_iInter₂.1 hYU b hb⟩

/-- The interpolation of the values of a linear map `affMap q` is `affMap q` on `Δ_M`. -/
theorem interp_affMap {m : ℕ} (hm : 0 < m) (q : Fin (M + 1) → Fin d → ℝ)
    {x : Fin (M + 1) → ℝ} (hx : x ∈ Simplex M) :
    interp m (fun b => affMap q (pt m b)) x = affMap q x := by
  show ∑ b ∈ Lat M m, ψ m b x • affMapLinear q (pt m b) = affMapLinear q x
  simp only [← map_smul, ← map_sum]
  rw [sum_ψ_smul_pt hm hx]

/-- The interpolation is bounded by its values on `Δ_M`. -/
theorem norm_interp_le {m : ℕ} {Z : (Fin M → ℤ) → Fin d → ℝ} {δ : ℝ}
    (hZ : ∀ b ∈ Lat M m, ‖Z b‖ ≤ δ) {x : Fin (M + 1) → ℝ} (hx : x ∈ Simplex M) :
    ‖interp m Z x‖ ≤ δ := by
  calc ‖interp m Z x‖ ≤ ∑ b ∈ Lat M m, ‖ψ m b x • Z b‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ Lat M m, ψ m b x * δ := sum_le_sum fun b hb => by
        rw [norm_smul, Real.norm_of_nonneg (ψ_nonneg m b x)]
        exact mul_le_mul_of_nonneg_left (hZ b hb) (ψ_nonneg m b x)
    _ = δ := by rw [← sum_mul, sum_ψ hx, one_mul]

theorem space_full (M : ℕ) : (Cx.full M).space = Simplex M := by
  ext x
  exact ⟨fun hx => ⟨hx.1, hx.2.1⟩, fun hx => ⟨hx.1, hx.2, supp_nonempty_of_mem_Simplex hx⟩⟩

theorem convex_simplex (M : ℕ) : Convex ℝ (Simplex M) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun v => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 v)) (mul_nonneg hb (hy.1 v))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx.2, hy.2]
    linarith

/-- The hat functions are Lipschitz on `Δ_M`. -/
theorem exists_lipschitz_ψ {m : ℕ} (hm : 0 < m) {b : Fin M → ℤ} (hb : b ∈ Lat M m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Simplex M, ∀ y ∈ Simplex M, |ψ m b x - ψ m b y| ≤ C * ‖x - y‖ := by
  classical
  let Y : (Fin M → ℤ) → Fin 1 → ℝ := fun b' => if b' = b then fun _ => 1 else 0
  have hPA : TauCeti.IsPiecewiseAffineOn (interp m Y) (Simplex M) := by
    rw [← space_full M]
    exact (isPLOn_interp hm (Cx.full M) Y).isPiecewiseAffineOn
  obtain ⟨K, hK⟩ := hPA.exists_lipschitzOnWith (convex_simplex M)
  have hval : ∀ x, interp m Y x 0 = ψ m b x := by
    intro x
    simp only [interp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Y]
    rw [Finset.sum_eq_single b (fun b' _ hb' => by simp [hb']) (fun h => absurd hb h)]
    simp
  refine ⟨K, K.2, fun x hx y hy => ?_⟩
  have h1 := hK.dist_le_mul x hx y hy
  have h2 : |ψ m b x - ψ m b y| ≤ ‖interp m Y x - interp m Y y‖ := by
    rw [← hval, ← hval, ← Real.norm_eq_abs]
    exact norm_le_pi_norm (interp m Y x - interp m Y y) 0
  rw [dist_eq_norm, dist_eq_norm] at h1
  exact h2.trans h1

/-- The interpolation is Lipschitz on `Δ_M`, with a constant proportional to a bound of its
values. -/
theorem exists_lipschitz_interp {m : ℕ} (hm : 0 < m) (M d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z : (Fin M → ℤ) → Fin d → ℝ) (δ : ℝ), 0 ≤ δ →
      (∀ b ∈ Lat M m, ‖Z b‖ ≤ δ) → ∀ x ∈ Simplex M, ∀ y ∈ Simplex M,
        ‖interp m Z x - interp m Z y‖ ≤ C * δ * ‖x - y‖ := by
  classical
  have h := fun b : Lat M m => exists_lipschitz_ψ hm b.2
  choose C hC0 hC using h
  refine ⟨∑ b, C b, sum_nonneg fun b _ => hC0 b, fun Z δ hδ hZ x hx y hy => ?_⟩
  have e : interp m Z x - interp m Z y = ∑ b ∈ Lat M m, (ψ m b x - ψ m b y) • Z b := by
    simp only [interp, ← sum_sub_distrib, sub_smul]
  rw [e, ← Finset.sum_coe_sort (Lat M m)]
  calc ‖∑ b : Lat M m, (ψ m b x - ψ m b y) • Z b‖
      ≤ ∑ b : Lat M m, ‖(ψ m b x - ψ m b y) • Z b‖ := norm_sum_le _ _
    _ ≤ ∑ b : Lat M m, C b * ‖x - y‖ * δ := sum_le_sum fun b _ => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hC b x hx y hy) (hZ b b.2) (norm_nonneg _)
          (mul_nonneg (hC0 b) (norm_nonneg _))
    _ = (∑ b, C b) * δ * ‖x - y‖ := by rw [← sum_mul, ← sum_mul]; ring

/-! ### Linear maps injective on faces -/

theorem affMap_eq_linear (v : Fin (M + 1) → Fin (N + 1) → ℝ) (x : Fin (M + 1) → ℝ) :
    affMap v x = affMapLinear v x := rfl

theorem sum_affMap (v : Fin (M + 1) → Fin (N + 1) → ℝ) {t : Finset (Fin (M + 1))}
    (hvS : ∀ k ∈ t, ∑ j, v k j = 1) {w : Fin (M + 1) → ℝ} (hw : ∀ k ∉ t, w k = 0) :
    ∑ j, affMap v w j = ∑ k, w k := by
  simp only [affMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ t
  · rw [← mul_sum, hvS k hk, mul_one]
  · simp [hw k hk]

/-- Splitting a vector of coordinate sum `0` into two points of a face, up to scaling. -/
theorem face_smul_of_nonneg {t : Finset (Fin (M + 1))} {P : Fin (M + 1) → ℝ}
    (hP0 : ∀ k, 0 ≤ P k) (hPt : ∀ k ∉ t, P k = 0) (hS : 0 < ∑ k, P k) :
    (∑ k, P k)⁻¹ • P ∈ face t := by
  refine ⟨⟨fun k => mul_nonneg (inv_nonneg.2 hS.le) (hP0 k), ?_⟩, fun k hk => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hS.ne'
  · by_contra h
    have := (Finset.mem_filter.1 hk).2
    simp only [Pi.smul_apply, smul_eq_mul, hPt k h, mul_zero] at this
    exact this rfl

/-- A linear map `affMap v` injective on `face t` (vertices of coordinate sum `1`) is injective on
the vectors supported in `t`. -/
theorem eq_zero_of_affMap_eq_zero (v : Fin (M + 1) → Fin (N + 1) → ℝ) {t : Finset (Fin (M + 1))}
    (hvS : ∀ k ∈ t, ∑ j, v k j = 1) (hinj : InjOn (affMap v) (face t))
    {w : Fin (M + 1) → ℝ} (hw : ∀ k ∉ t, w k = 0) (h0 : affMap v w = 0) : w = 0 := by
  have hsum : ∑ k, w k = 0 := by rw [← sum_affMap v hvS hw, h0]; simp
  set P : Fin (M + 1) → ℝ := fun k => max (w k) 0 with hPdef
  set Q : Fin (M + 1) → ℝ := fun k => max (-w k) 0 with hQdef
  have hPQ : w = P - Q := funext fun k => by simp [P, Q, max_zero_sub_max_neg_zero_eq_self]
  have hP0 : ∀ k, 0 ≤ P k := fun k => le_max_right _ _
  have hQ0 : ∀ k, 0 ≤ Q k := fun k => le_max_right _ _
  have hPt : ∀ k ∉ t, P k = 0 := fun k hk => by simp [P, hw k hk]
  have hQt : ∀ k ∉ t, Q k = 0 := fun k hk => by simp [Q, hw k hk]
  have hsPQ : ∑ k, P k = ∑ k, Q k := by
    have := hsum
    rw [hPQ] at this
    simp only [Pi.sub_apply, sum_sub_distrib] at this
    linarith
  rcases (sum_nonneg fun k _ => hP0 k : 0 ≤ ∑ k, P k).eq_or_lt with hz | hS
  · have hP : P = 0 := funext fun k => (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hP0 k).1
      hz.symm k (mem_univ k)
    have hQ : Q = 0 := funext fun k => (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hQ0 k).1
      (hz.trans hsPQ).symm k (mem_univ k)
    rw [hPQ, hP, hQ, sub_zero]
  · have hx := face_smul_of_nonneg hP0 hPt hS
    have hy := face_smul_of_nonneg hQ0 hQt (hsPQ ▸ hS)
    rw [← hsPQ] at hy
    have he : affMap v ((∑ k, P k)⁻¹ • P) = affMap v ((∑ k, P k)⁻¹ • Q) := by
      simp only [affMap_eq_linear, map_smul]
      rw [← sub_eq_zero, ← smul_sub, ← map_sub, ← hPQ, ← affMap_eq_linear, h0, smul_zero]
    have := hinj hx hy he
    rw [hPQ, smul_right_injective _ (inv_ne_zero hS.ne') this, sub_self]

/-- **Faces and dimension**: a linear map `affMap v` injective on `face t` that maps the vertices of
`t` into `face σ` has `#t ≤ #σ`. -/
theorem card_le_of_affMap (v : Fin (M + 1) → Fin (N + 1) → ℝ) {t : Finset (Fin (M + 1))}
    {σ : Finset (Fin (N + 1))} (hinj : InjOn (affMap v) (face t))
    (hsub : ∀ k ∈ t, v k ∈ face σ) : t.card ≤ σ.card := by
  classical
  have hvS : ∀ k ∈ t, ∑ j, v k j = 1 := fun k hk => (hsub k hk).1.2
  have hzero : ∀ k ∈ t, ∀ j ∉ σ, v k j = 0 := fun k hk j hj => by
    by_contra h
    exact hj ((hsub k hk).2 (Finset.mem_filter.2 ⟨mem_univ j, h⟩))
  have hli : LinearIndependent ℝ (fun k : ↥t => fun j : ↥σ => v k j) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let w : Fin (M + 1) → ℝ := fun k => if h : k ∈ t then g ⟨k, h⟩ else 0
    have hw : ∀ k ∉ t, w k = 0 := fun k hk => by simp [w, hk]
    have hsumw : ∀ F : Fin (M + 1) → Fin (N + 1) → ℝ,
        ∑ k, w k • F k = ∑ k : ↥t, g k • F k := by
      intro F
      rw [← Finset.sum_subset (subset_univ t) fun k _ hk => by rw [hw k hk, zero_smul],
        ← Finset.sum_coe_sort t]
      exact sum_congr rfl fun k _ => by simp [w, k.2]
    have h0 : affMap v w = 0 := by
      show ∑ k, w k • v k = 0
      rw [hsumw]
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      by_cases hj : j ∈ σ
      · have := congrFun hg ⟨j, hj⟩
        simpa [Finset.sum_apply] using this
      · exact sum_eq_zero fun k _ => by rw [hzero k k.2 j hj, mul_zero]
    have := eq_zero_of_affMap_eq_zero v hvS hinj hw h0
    intro k
    have := congrFun this k
    simpa [w, k.2] using this
  have h1 := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at h1
  simpa using h1

/-- **Injectivity is open** for linear maps on two faces: a linear map injective on
`face s ∪ face t` expands the differences of points of `face s` and `face t` by a fixed factor. -/
theorem exists_lowerBound_sub (F : (Fin (M + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (s t : Finset (Fin (M + 1)))
    (hinj : ∀ u ∈ face s, ∀ u' ∈ face t, F u = F u' → u = u') :
    ∃ c > 0, ∀ u ∈ face s, ∀ u' ∈ face t, c * ‖u - u'‖ ≤ ‖F u - F u'‖ := by
  classical
  set C : Set (Fin (M + 1) → ℝ) := {w | (∀ i, i ∉ s → i ∉ t → w i = 0) ∧
    (∀ i ∈ s, i ∉ t → 0 ≤ w i) ∧ (∀ i ∈ t, i ∉ s → w i ≤ 0) ∧ ∑ i, w i = 0} with hCdef
  have hzs : ∀ {u : Fin (M + 1) → ℝ} {s : Finset (Fin (M + 1))}, u ∈ face s → ∀ i ∉ s, u i = 0 :=
    fun {u s} hu i hi => by
      by_contra h
      exact hi (hu.2 (Finset.mem_filter.2 ⟨mem_univ i, h⟩))
  have hmemC : ∀ u ∈ face s, ∀ u' ∈ face t, u - u' ∈ C := by
    intro u hu u' hu'
    refine ⟨fun i hs ht => by simp [hzs hu i hs, hzs hu' i ht], fun i _ ht => ?_,
      fun i _ hs => ?_, ?_⟩
    · simp only [Pi.sub_apply, hzs hu' i ht, sub_zero]; exact hu.1.1 i
    · simp only [Pi.sub_apply, hzs hu i hs, zero_sub, neg_nonpos]; exact hu'.1.1 i
    · simp only [Pi.sub_apply, sum_sub_distrib, hu.1.2, hu'.1.2, sub_self]
  have hsmul : ∀ w ∈ C, ∀ a : ℝ, 0 ≤ a → a • w ∈ C := by
    rintro w ⟨h1, h2, h3, h4⟩ a ha
    refine ⟨fun i hs ht => by simp [h1 i hs ht], fun i hs ht => ?_, fun i ht hs => ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg ha (h2 i hs ht)
    · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos ha (h3 i ht hs)
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, h4, mul_zero]
  -- the cone meets the kernel only in `0`
  have hzero : ∀ w ∈ C, F w = 0 → w = 0 := by
    rintro w ⟨h1, h2, h3, h4⟩ hFw
    by_contra hw0
    -- a common finish
    have hfin : ∀ (x₀ y₀ : Fin (M + 1) → ℝ) (ε : ℝ), 0 < ε → (∀ k, 0 ≤ x₀ k) →
        (∀ k ∉ s, x₀ k = 0) → (∀ k, 0 ≤ y₀ k) → (∀ k ∉ t, y₀ k = 0) →
        ∑ k, x₀ k = ∑ k, y₀ k → 0 < ∑ k, x₀ k → x₀ - y₀ = ε • w → False := by
      intro x₀ y₀ ε hε hx0 hxs hy0 hyt hsum hS hxy
      have hx := face_smul_of_nonneg hx0 hxs hS
      have hy := face_smul_of_nonneg hy0 hyt (hsum ▸ hS)
      rw [← hsum] at hy
      have he : F ((∑ k, x₀ k)⁻¹ • x₀) = F ((∑ k, x₀ k)⁻¹ • y₀) := by
        rw [← sub_eq_zero, ← map_sub, ← smul_sub, hxy, map_smul, map_smul, hFw, smul_zero,
          smul_zero]
      have h := hinj _ hx _ hy he
      have h' := smul_right_injective _ (inv_ne_zero hS.ne') h
      rw [← sub_eq_zero, hxy] at h'
      exact hw0 ((smul_eq_zero.1 h').resolve_left hε.ne')
    obtain ⟨P, hP⟩ : ∃ P : Fin (M + 1) → ℝ, ∀ i, P i = if i ∈ s then w i else 0 :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q : Fin (M + 1) → ℝ, ∀ i, Q i = if i ∈ s then 0 else w i :=
      ⟨_, fun _ => rfl⟩
    have hwPQ : ∀ i, w i = P i + Q i := fun i => by
      rw [hP, hQ]; split_ifs <;> simp
    have hQ0 : ∀ k, 0 ≤ -Q k := fun k => by
      rw [hQ]
      split_ifs with hk
      · simp
      · by_cases hkt : k ∈ t
        · simpa using h3 k hkt hk
        · simp [h1 k hk hkt]
    have hQt : ∀ k ∉ t, -Q k = 0 := fun k hk => by
      rw [hQ]
      split_ifs with hks
      · simp
      · simp [h1 k hks hk]
    have hPs : ∀ k ∉ s, P k = 0 := fun k hk => by rw [hP]; simp [hk]
    have hsPQ : ∑ k, P k + ∑ k, Q k = 0 := by
      rw [← sum_add_distrib, ← h4]; exact sum_congr rfl fun i _ => (hwPQ i).symm
    by_cases hc : (s ∩ t).Nonempty
    · -- a common face: push a barycenter of `s ∩ t`
      obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ((s ∩ t).card : ℝ) := ⟨_, rfl⟩
      have hnpos : 0 < n := by rw [hn]; exact_mod_cast Finset.card_pos.2 hc
      obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ i, |w i| + 1 := ⟨_, rfl⟩
      have hwB : ∀ i, |w i| + 1 ≤ B := fun i => by
        have := Finset.single_le_sum (fun j _ => abs_nonneg (w j)) (Finset.mem_univ i)
        rw [hB]; linarith
      have hBpos : 0 < B := lt_of_lt_of_le (by positivity) (hwB 0)
      obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (2 * n * B)⁻¹ := ⟨_, rfl⟩
      have hεpos : 0 < ε := by rw [hε]; positivity
      have hεw : ∀ i, 2 * n * (ε * |w i|) ≤ 1 := fun i => by
        have h5 : 2 * n * (ε * B) = 1 := by rw [hε]; field_simp
        have h6 : ε * |w i| ≤ ε * B := mul_le_mul_of_nonneg_left (by linarith [hwB i]) hεpos.le
        nlinarith
      obtain ⟨z, hz⟩ : ∃ z : Fin (M + 1) → ℝ, ∀ i, z i = if i ∈ s ∩ t then n⁻¹ else 0 :=
        ⟨_, fun _ => rfl⟩
      have hz0 : ∀ i, 0 ≤ z i := fun i => by rw [hz]; split_ifs <;> positivity
      have hzsum : ∑ i, z i = 1 := by
        simp only [hz]
        rw [Finset.sum_ite_mem, Finset.univ_inter, sum_const, nsmul_eq_mul, ← hn]
        exact mul_inv_cancel₀ hnpos.ne'
      -- the pushed point is positive on `s ∩ t`
      have hxc : ∀ k ∈ s ∩ t, (2 * n)⁻¹ ≤ z k + ε * P k := fun k hkc => by
        have hks := (Finset.mem_inter.1 hkc).1
        rw [hz, hP]; simp only [hkc, hks, ↓reduceIte]
        have h5 := neg_abs_le (w k)
        have h6 := hεw k
        have h7 : n * (2 * n)⁻¹ = 1 / 2 := by field_simp
        have h8 : n * n⁻¹ = 1 := mul_inv_cancel₀ hnpos.ne'
        have h9 : 0 ≤ ε * |w k| := mul_nonneg hεpos.le (abs_nonneg _)
        have h10 : ε * (-|w k|) ≤ ε * w k := mul_le_mul_of_nonneg_left h5 hεpos.le
        nlinarith
      have hx0 : ∀ k, 0 ≤ z k + ε * P k := fun k => by
        by_cases hkc : k ∈ s ∩ t
        · exact le_trans (by positivity) (hxc k hkc)
        · rw [hz, hP]; simp only [hkc, ↓reduceIte]
          split_ifs with hks
          · have hkt : k ∉ t := fun h => hkc (Finset.mem_inter.2 ⟨hks, h⟩)
            simpa using mul_nonneg hεpos.le (h2 k hks hkt)
          · simp
      refine hfin (fun k => z k + ε * P k) (fun k => z k - ε * Q k) ε hεpos hx0
        (fun k hk => ?_) (fun k => ?_) (fun k hk => ?_) ?_ ?_ ?_
      · have hkc : k ∉ s ∩ t := fun h => hk (Finset.mem_inter.1 h).1
        rw [hz, hPs k hk]; simp only [hkc, ↓reduceIte]; ring
      · have := hQ0 k
        have := hz0 k
        nlinarith
      · have hkc : k ∉ s ∩ t := fun h => hk (Finset.mem_inter.1 h).2
        have hq : Q k = 0 := by linarith [hQt k hk]
        rw [hz, hq]; simp only [hkc, ↓reduceIte]; ring
      · simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
        have : ∑ k, Q k = -∑ k, P k := by linarith
        rw [this]; ring
      · obtain ⟨i₀, hi₀⟩ := hc
        have hle := Finset.single_le_sum (f := fun k => z k + ε * P k) (fun k _ => hx0 k)
          (Finset.mem_univ i₀)
        have := hxc i₀ hi₀
        have : 0 < (2 * n)⁻¹ := by positivity
        linarith
      · funext k
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hwPQ k]
        ring
    · -- disjoint faces
      have hst : ∀ k ∈ s, k ∉ t := fun k hks hkt => hc ⟨k, Finset.mem_inter.2 ⟨hks, hkt⟩⟩
      have hP0 : ∀ k, 0 ≤ P k := fun k => by
        rw [hP]
        split_ifs with hk
        · exact h2 k hk (hst k hk)
        · exact le_rfl
      refine hfin P (fun k => -Q k) 1 one_pos hP0 hPs hQ0 hQt ?_ ?_ ?_
      · simp only [sum_neg_distrib]; linarith
      · rcases (sum_nonneg fun k _ => hP0 k : 0 ≤ ∑ k, P k).eq_or_lt with hz | hS
        · exfalso
          have hP' : ∀ k, P k = 0 := fun k =>
            (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hP0 k).1 hz.symm k (Finset.mem_univ k)
          have hQs : ∑ k, -Q k = 0 := by simp only [sum_neg_distrib]; linarith
          have hQ' : ∀ k, -Q k = 0 := fun k =>
            (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hQ0 k).1 hQs k (Finset.mem_univ k)
          apply hw0
          funext k
          rw [hwPQ k, hP' k, zero_add, Pi.zero_apply]
          linarith [hQ' k]
        · exact hS
      · funext k
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul, hwPQ k]
        ring
  have hCcl : IsClosed C := by
    have e : C = (⋂ i, {w : Fin (M + 1) → ℝ | i ∉ s → i ∉ t → w i = 0}) ∩
        (⋂ i, {w : Fin (M + 1) → ℝ | i ∈ s → i ∉ t → 0 ≤ w i}) ∩
        (⋂ i, {w : Fin (M + 1) → ℝ | i ∈ t → i ∉ s → w i ≤ 0}) ∩
        {w | ∑ i, w i = 0} := by
      ext w
      simp only [hCdef, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      tauto
    rw [e]
    refine (((isClosed_iInter fun i => ?_).inter (isClosed_iInter fun i => ?_)).inter
      (isClosed_iInter fun i => ?_)).inter (isClosed_eq (by fun_prop) continuous_const)
    · by_cases h1 : i ∉ s
      · by_cases h2 : i ∉ t
        · simpa [h1, h2] using isClosed_eq (continuous_apply i) continuous_const
        · simp [h2]
      · simp [h1]
    · by_cases h1 : i ∈ s
      · by_cases h2 : i ∉ t
        · simpa [h1, h2] using isClosed_le continuous_const (continuous_apply i)
        · simp [h2]
      · simp [h1]
    · by_cases h1 : i ∈ t
      · by_cases h2 : i ∉ s
        · simpa [h1, h2] using isClosed_le (continuous_apply i) continuous_const
        · simp [h2]
      · simp [h1]
  set Kc := C ∩ sphere (0 : Fin (M + 1) → ℝ) 1
  have hKc : IsCompact Kc := (isCompact_sphere 0 1).inter_left hCcl
  have hnorm : ∀ w : Fin (M + 1) → ℝ, w ≠ 0 → ‖w‖⁻¹ • w ∈ sphere (0 : Fin (M + 1) → ℝ) 1 :=
    fun w hw => by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  rcases Kc.eq_empty_or_nonempty with hE | hne
  · refine ⟨1, one_pos, fun u hu u' hu' => ?_⟩
    have h0 : u - u' = 0 := by
      by_contra h
      have hm : ‖u - u'‖⁻¹ • (u - u') ∈ Kc :=
        ⟨hsmul _ (hmemC u hu u' hu') _ (inv_nonneg.2 (norm_nonneg _)), hnorm _ h⟩
      rw [hE] at hm
      exact hm
    rw [h0, norm_zero, mul_zero]
    exact norm_nonneg _
  · obtain ⟨w₀, hw₀, hmin⟩ := hKc.exists_isMinOn hne
      (continuous_norm.comp (LinearMap.continuous_of_finiteDimensional F)).continuousOn
    have hpos : 0 < ‖F w₀‖ := by
      refine norm_pos_iff.2 fun h => ?_
      have h0 := hzero w₀ hw₀.1 h
      have h1 := hw₀.2
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at h1
      exact zero_ne_one h1
    refine ⟨‖F w₀‖, hpos, fun u hu u' hu' => ?_⟩
    rw [← map_sub]
    by_cases h : u - u' = 0
    · rw [h, norm_zero, mul_zero]
      exact norm_nonneg _
    · have hn : 0 < ‖u - u'‖ := norm_pos_iff.2 h
      have hm : ‖u - u'‖⁻¹ • (u - u') ∈ Kc :=
        ⟨hsmul _ (hmemC u hu u' hu') _ (inv_nonneg.2 hn.le), hnorm _ h⟩
      have := isMinOn_iff.1 hmin _ hm
      simp only [Function.comp_apply, map_smul, norm_smul, norm_inv, norm_norm] at this
      rw [mul_comm]
      have := mul_le_mul_of_nonneg_left this hn.le
      rwa [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at this

end TopComb.HW
