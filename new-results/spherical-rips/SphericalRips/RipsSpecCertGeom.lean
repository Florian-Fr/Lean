import SphericalRips.RipsSpecCertValid

/-!
# Normal form of the configurations of Appendix A

Manuscript, Appendix A, §"Parametrizing the remaining graphs": "place the apex at the north pole
... After a rotation about the axis and possibly a reflection, the first point of a path has
azimuth zero and all increments are `+θ`. ... In the last graph the second ring path starts at
an arbitrary azimuth `ψ` and has increment `εθ` ... We cover the circle of values of `ψ` by the two
charts". `exists_normConfig` moves every configuration with the tight graph of a valid program
into normal form (`NormConfig`) by a linear isometry; `no_config` combines this with the
certificates: no configuration with the graph exists for `a ∈ [0.4734, 0.4845]`.
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips.Ival

open Iv

theorem inner_ringV {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) (v w : ℝ × ℝ) :
    ⟪ringV a v, ringV a w⟫ = sR a ^ 2 * (v.1 * w.1 + v.2 * w.2) + a ^ 2 := by
  have := sR_sq ha0 ha1
  rw [inner_coords]; simp only [ringV_apply0, ringV_apply1, ringV_apply2]; ring

/-- A unit vector tight to the north pole is a ring point. -/
theorem exists_ringV {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) {w : Eu 3} (hw : ‖w‖ = 1)
    (hz : ⟪w, zN⟫ = -a) : ∃ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 = 1 ∧ w = ringV a v := by
  have hs0 := sR_pos ha0 ha1
  have hs2 := sR_sq ha0 ha1
  rw [inner_coords] at hz
  simp only [zN_apply0, zN_apply1, zN_apply2] at hz
  have h2 : w 2 = -a := by linarith
  have hn := norm_sq_eu3 w
  rw [hw, h2] at hn
  refine ⟨(w 0 / sR a, w 1 / sR a), ?_, eu3_ext ?_ ?_ ?_⟩
  · simp only; field_simp; linarith
  · rw [ringV_apply0]; field_simp
  · rw [ringV_apply1]; field_simp
  · rw [ringV_apply2, h2]

/-- Every unit vector of the plane is in one of the two charts. -/
theorem exists_chart {v : ℝ × ℝ} (hv : v.1 ^ 2 + v.2 ^ 2 = 1) :
    ∃ (chart : ℤ) (t : ℝ), (chart = 1 ∨ chart = -1) ∧ -1 ≤ t ∧ t ≤ 1 ∧ chartR t chart = v := by
  rcases le_total 0 v.1 with h | h
  · have hd : 0 < 1 + v.1 := by linarith
    refine ⟨1, v.2 / (1 + v.1), Or.inl rfl, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hd]; nlinarith [sq_nonneg (v.2 + 1 + v.1)]
    · rw [div_le_iff₀ hd]; nlinarith [sq_nonneg (v.2 - 1 - v.1)]
    · unfold chartR
      have h1 : 1 + (v.2 / (1 + v.1)) ^ 2 = 2 / (1 + v.1) := by
        field_simp; nlinarith
      ext <;> simp only <;> rw [h1] <;> field_simp <;> push_cast <;> nlinarith
  · have hd : 0 < 1 - v.1 := by nlinarith [sq_nonneg v.2]
    have hd' : 0 < 1 - v.1 := hd
    refine ⟨-1, -v.2 / (1 - v.1), Or.inr rfl, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hd]; nlinarith [sq_nonneg (v.2 - 1 + v.1)]
    · rw [div_le_iff₀ hd]; nlinarith [sq_nonneg (v.2 + 1 - v.1)]
    · unfold chartR
      have h1 : 1 + (-v.2 / (1 - v.1)) ^ 2 = 2 / (1 - v.1) := by
        field_simp; nlinarith
      ext <;> simp only <;> rw [h1] <;> field_simp <;> push_cast <;> nlinarith

/-- The hypotheses on a configuration with the tight graph of a program. -/
structure GraphConfig (g : Prog) (a : ℝ) (x : ℕ → Eu 3) : Prop where
  unit : ∀ n < g.q, ‖x n‖ = 1
  inj : ∀ n < g.q, ∀ m < g.q, n ≠ m → x n ≠ x m
  lo : ∀ n < g.q, ∀ m < g.q, n ≠ m → -a ≤ ⟪x n, x m⟫
  hi : ∀ n < g.q, ∀ m < g.q, n ≠ m → ⟪x n, x m⟫ ≤ betaR a
  edge : ∀ e ∈ g.edges, ⟪x e.1, x e.2⟫ = -a

theorem GraphConfig.adj_tight {g : Prog} {a : ℝ} {x : ℕ → Eu 3} (hG : GraphConfig g a x)
    {i j : ℕ} (h : adj g i j = true) : ⟪x i, x j⟫ = -a := by
  unfold adj at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact hG.edge (i, j) (by simpa using h)
  · rw [real_inner_comm]; exact hG.edge (j, i) (by simpa using h)

/-- **Normal form**: a configuration with the tight graph of a valid program is carried by a
linear isometry into normal form, for some chart, direction and parameter `t ∈ [-1, 1]`. -/
theorem exists_normConfig {g : Prog} (hv : g.Valid) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2)
    {x : ℕ → Eu 3} (hG : GraphConfig g a x) :
    ∃ (chart sg : ℤ) (t : ℝ) (y : ℕ → Eu 3), -1 ≤ t ∧ t ≤ 1 ∧
      (g.path1 = [] → chart = 1 ∧ sg = 1) ∧ NormConfig g a chart sg t y := by
  classical
  obtain ⟨hapq, hnd, hadj, hc0, hc1, hl0, hl1, -, -⟩ := hv
  obtain ⟨p, q, r, hpath⟩ : ∃ p q r, g.path0 = p :: q :: r := by
    match h : g.path0, hl0 with
    | p :: q :: r, _ => exact ⟨p, q, r, rfl⟩
  have hpq : p < g.q ∧ adj g p g.apex = true := hadj p (by simp [hpath])
  have hqq : q < g.q ∧ adj g q g.apex = true := hadj q (by simp [hpath])
  have hpqa : adj g p q = true := by
    rw [hpath] at hc0; simp only [chainOK, Bool.and_eq_true] at hc0; exact hc0.1
  have hv10 : ((1 : ℝ), (0 : ℝ)).1 ^ 2 + ((1 : ℝ), (0 : ℝ)).2 ^ 2 = 1 := by norm_num
  have hrv := rotR_unit a ha0 ha1 (Or.inl rfl) hv10
  -- the isometry
  obtain ⟨L, hL⟩ := exists_linearIsometryEquiv_of_inner_eq
    (![x g.apex, x p, x q]) (![zN, ringV a (1, 0), ringV a (rotR a 1 (1, 0))]) (by
      have e1 : ⟪x g.apex, x p⟫ = -a := by rw [real_inner_comm]; exact hG.adj_tight hpq.2
      have e2 : ⟪x g.apex, x q⟫ = -a := by rw [real_inner_comm]; exact hG.adj_tight hqq.2
      have e3 : ⟪x p, x q⟫ = -a := hG.adj_tight hpqa
      have n0 := hG.unit _ hapq; have n1 := hG.unit _ hpq.1; have n2 := hG.unit _ hqq.1
      have f1 : ⟪ringV a (1, 0), ringV a (rotR a 1 (1, 0))⟫ = -a := by
        rw [inner_ringV ha0 ha1]; simp only [rotR]; push_cast
        have := sR_sq_cR ha0 ha1; nlinarith
      have nz : ⟪zN, zN⟫ = 1 := inner_zN_zN
      have nr1 : ⟪ringV a (1, 0), ringV a (1, 0)⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_ringV ha0 ha1 hv10]; norm_num
      have nr2 : ⟪ringV a (rotR a 1 (1, 0)), ringV a (rotR a 1 (1, 0))⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_ringV ha0 ha1 hrv]; norm_num
      have g1 : ⟪zN, ringV a (1, 0)⟫ = -a := by rw [real_inner_comm, inner_zN_ringV]
      have g2 : ⟪zN, ringV a (rotR a 1 (1, 0))⟫ = -a := by rw [real_inner_comm, inner_zN_ringV]
      have m0 : ⟪x g.apex, x g.apex⟫ = 1 := by rw [real_inner_self_eq_norm_sq, n0]; norm_num
      have m1 : ⟪x p, x p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, n1]; norm_num
      have m2 : ⟪x q, x q⟫ = 1 := by rw [real_inner_self_eq_norm_sq, n2]; norm_num
      intro i j
      fin_cases i <;> fin_cases j
      · show ⟪x g.apex, x g.apex⟫ = ⟪zN, zN⟫; rw [m0, nz]
      · show ⟪x g.apex, x p⟫ = ⟪zN, ringV a (1, 0)⟫; rw [e1, g1]
      · show ⟪x g.apex, x q⟫ = ⟪zN, ringV a (rotR a 1 (1, 0))⟫; rw [e2, g2]
      · show ⟪x p, x g.apex⟫ = ⟪ringV a (1, 0), zN⟫; rw [real_inner_comm, e1, inner_zN_ringV]
      · show ⟪x p, x p⟫ = ⟪ringV a (1, 0), ringV a (1, 0)⟫; rw [m1, nr1]
      · show ⟪x p, x q⟫ = ⟪ringV a (1, 0), ringV a (rotR a 1 (1, 0))⟫; rw [e3, f1]
      · show ⟪x q, x g.apex⟫ = ⟪ringV a (rotR a 1 (1, 0)), zN⟫
        rw [real_inner_comm, e2, inner_zN_ringV]
      · show ⟪x q, x p⟫ = ⟪ringV a (rotR a 1 (1, 0)), ringV a (1, 0)⟫
        rw [real_inner_comm, e3, real_inner_comm, f1]
      · show ⟪x q, x q⟫ = ⟪ringV a (rotR a 1 (1, 0)), ringV a (rotR a 1 (1, 0))⟫; rw [m2, nr2])
  set y : ℕ → Eu 3 := fun n => L (x n) with hy
  have hya : y g.apex = zN := hL 0
  have hyp : y p = ringV a (1, 0) := hL 1
  have hyq : y q = ringV a (rotR a 1 (1, 0)) := hL 2
  have yunit : ∀ n < g.q, ‖y n‖ = 1 := fun n hn => by
    rw [hy]; simp only; rw [LinearIsometryEquiv.norm_map]; exact hG.unit n hn
  have yinner : ∀ n m, ⟪y n, y m⟫ = ⟪x n, x m⟫ := fun n m => L.inner_map_map _ _
  -- the second ring path
  obtain ⟨chart, sg, t, ht1, ht2, hch, hsg, h11, hp1⟩ : ∃ (chart sg : ℤ) (t : ℝ), -1 ≤ t ∧
      t ≤ 1 ∧ (chart = 1 ∨ chart = -1) ∧ (sg = 1 ∨ sg = -1) ∧
      (g.path1 = [] → chart = 1 ∧ sg = 1) ∧ ∀ p' q' r', g.path1 = p' :: q' :: r' →
        y p' = ringV a (chartR t chart) ∧ y q' = ringV a (rotR a sg (chartR t chart)) := by
    rcases hl1 with h1 | h1
    · refine ⟨1, 1, 0, by norm_num, by norm_num, Or.inl rfl, Or.inl rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
      intro p' q' r' h; rw [h1] at h; simp at h
    · obtain ⟨p', q', r', hpath1⟩ : ∃ p q r, g.path1 = p :: q :: r := by
        match h : g.path1, h1 with
        | p :: q :: r, _ => exact ⟨p, q, r, rfl⟩
      have hp' : p' < g.q ∧ adj g p' g.apex = true := hadj p' (by simp [hpath1])
      have hq' : q' < g.q ∧ adj g q' g.apex = true := hadj q' (by simp [hpath1])
      have hpq' : adj g p' q' = true := by
        rw [hpath1] at hc1; simp only [chainOK, Bool.and_eq_true] at hc1; exact hc1.1
      obtain ⟨v, hv1, hv2⟩ := exists_ringV ha0 ha1 (yunit p' hp'.1)
        (by rw [← hya, yinner]; exact hG.adj_tight hp'.2)
      obtain ⟨chart, t, hch, ht1, ht2, htv⟩ := exists_chart hv1
      have hz' : ⟪y q', zN⟫ = -a := by rw [← hya, yinner]; exact hG.adj_tight hq'.2
      have ht' : ⟪y q', ringV a v⟫ = -a := by
        rw [← hv2, yinner, real_inner_comm]; exact hG.adj_tight hpq'
      rcases ring_tight ha0 ha1 (yunit q' hq'.1) hz' hv1 ht' with h | h
      · refine ⟨chart, 1, t, ht1, ht2, hch, Or.inl rfl, fun h => absurd h (by
          rw [hpath1]; simp), fun p'' q'' r'' e => ?_⟩
        rw [hpath1] at e; simp only [List.cons.injEq] at e
        rw [← e.1, ← e.2.1, htv]; exact ⟨hv2, h⟩
      · refine ⟨chart, -1, t, ht1, ht2, hch, Or.inr rfl, fun h => absurd h (by
          rw [hpath1]; simp), fun p'' q'' r'' e => ?_⟩
        rw [hpath1] at e; simp only [List.cons.injEq] at e
        rw [← e.1, ← e.2.1, htv]; exact ⟨hv2, h⟩
  refine ⟨chart, sg, t, y, ht1, ht2, h11, ⟨hch, hsg, yunit, ?_, ?_, ?_, ?_, hya, ?_, hp1⟩⟩
  · intro n hn m hm hnm e
    exact hG.inj n hn m hm hnm (L.injective e)
  · intro n hn m hm hnm; rw [yinner]; exact hG.lo n hn m hm hnm
  · intro n hn m hm hnm; rw [yinner]; exact hG.hi n hn m hm hnm
  · intro e he; rw [yinner]; exact hG.edge e he
  · intro p' q' r' e
    rw [hpath] at e; simp only [List.cons.injEq] at e
    rw [← e.1, ← e.2.1]; exact ⟨hyp, hyq⟩

theorem mem_aBox {a : ℝ} (h1 : 4734 / 10000 ≤ a) (h2 : a ≤ 4845 / 10000) : mem a aBox := by
  unfold mem aBox
  have hS : (SC : ℝ) = 2 ^ 45 := by rw [SC_eq]; push_cast; ring
  rw [hS]; constructor <;> norm_num <;> nlinarith

theorem mem_tBox {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) : mem t tBox := by
  unfold mem tBox
  have hS : (SC : ℝ) = 2 ^ 45 := by rw [SC_eq]; push_cast; ring
  rw [hS]; constructor <;> norm_num <;> nlinarith

/-- **Exclusion** of a configuration with the tight graph of a valid program, given certificates
for all charts and directions. -/
theorem no_config {g : Prog} (hv : g.Valid)
    (hsafe : ∀ chart sg : ℤ, (chart = 1 ∨ chart = -1) → (sg = 1 ∨ sg = -1) →
      (g.path1 = [] → chart = 1 ∧ sg = 1) → Safe g chart sg aBox tBox)
    {a : ℝ} (ha1 : 4734 / 10000 ≤ a) (ha2 : a ≤ 4845 / 10000) {x : ℕ → Eu 3}
    (hG : GraphConfig g a x) : False := by
  obtain ⟨chart, sg, t, y, ht1, ht2, h11, hN⟩ :=
    exists_normConfig hv (by linarith) (by linarith) hG
  exact hsafe chart sg hN.hchart hN.hsg h11 a t y (mem_aBox ha1 ha2) (mem_tBox ht1 ht2)
    (by linarith) ha2 hN

end SphericalRips.Ival
