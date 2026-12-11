module

public import TopComb.MW.PLB.LinBuild
public import TopComb.MW.PLB.Concentrate
public import TopComb.MW.PLB.Basic
public import TopComb.MW.R2.RealizationAux
public import TopComb.MW.L4.FrOntoLin
public import TopComb.MW.PLB.Finger.Stmt

@[expose] public section

/-!
# Local realization for `r ≥ 3`

`TopComb.MW.L4.localRealization_of_parts : LocalRealizationOfParts`: local realization in the PL
pairing from the linear-model realization (`FrOntoLinStmt`) and the fingers (`FingerStmt`).

1. The model `L` (`LR.exists_linModel`, numerics `LR.lr_numerics`) and the fingers give `F¹`.
2. HEP transports `Ψ` along the straight line `F₀ ⇝ F¹` (the key reduction) to `Ψ¹`.
3. Concentration (`LR.exists_concentrate`) makes `Ψ¹ ≃ Ψ²` rel `∂`, `Ψ² = tup F¹` off `int C`,
   `C = ∏ cⱼ`.
4. `FrOntoLinStmt` on `C` (in model coordinates `LR.Fing.T`) gives `K₁` and a local homotopy.
5. Glue: the homotopy `LR.F3` moves only component `0`, on `c₀`, by `(1 - t) K₀ + t K₁`.
-/

noncomputable section

open Set Metric

namespace TopComb.MW.L4

namespace LR

variable {q d : ℕ} {n : Fin (q + 1) → ℕ}

/-! ### Model coordinates -/

/-- The domain of the model: the moving sheet times the fixed sheets. -/
abbrev MDom (n : Fin (q + 1) → ℕ) : Type := (Fin (n 0) → ℝ) × CubeSp (fun i : Fin q => n i.succ)

/-- `(u₀, u') ↦ (u₀, u'₁, …, u'_q)`. -/
def cns (u : MDom n) : CubeSp n := Fin.cons (α := fun i => Fin (n i) → ℝ) u.1 u.2

/-- The inverse of `cns`. -/
def unc (x : CubeSp n) : MDom n := (x 0, fun i => x i.succ)

theorem cns_unc (x : CubeSp n) : cns (unc x) = x := Fin.cons_self_tail x

theorem unc_cns (u : MDom n) : unc (cns u) = u := by
  simp [unc, cns]

theorem cns_smul (c : ℝ) (u : MDom n) : cns (c • u) = c • cns u := by
  funext i
  cases i using Fin.cases <;> simp [cns]

theorem norm_cns (u : MDom n) : ‖cns u‖ = ‖u‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_) ?_
  · cases i using Fin.cases with
    | zero => simpa [cns] using norm_fst_le u
    | succ j => simpa [cns] using (norm_le_pi_norm u.2 j).trans (norm_snd_le u)
  · rw [Prod.norm_def]
    refine max_le (by simpa [cns] using norm_le_pi_norm (cns u) 0)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_)
    simpa [cns] using norm_le_pi_norm (cns u) j.succ

theorem norm_unc (x : CubeSp n) : ‖unc x‖ = ‖x‖ := by
  rw [← norm_cns, cns_unc]

theorem continuous_cns : Continuous (cns (n := n)) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.cases with
  | zero => exact continuous_fst
  | succ j => exact (continuous_apply j).comp continuous_snd

theorem continuous_unc : Continuous (unc (n := n)) :=
  (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)

/-! ### The finger data -/

/-- The output of `FingerStmt` for a family, with the clauses used here. -/
structure Fing (L : LinModel q d (fun i => n i.succ)) where
  /-- The new family. -/
  F : CubeFamily (q + 1) d n
  /-- The centre of the small cube `D`. -/
  z₀ : Fin d → ℝ
  /-- The radius of `D`. -/
  ρ : ℝ
  /-- The centres of the sub-cubes `cⱼ`. -/
  zc : CubeSp n
  /-- Their radius. -/
  ρc : ℝ
  /-- The moving piece. -/
  K₀ : (Fin (n 0) → ℝ) → Fin d → ℝ
  ρ_pos : 0 < ρ
  D_sub : closedBall z₀ ρ ⊆ ball 0 1
  ρc_pos : 0 < ρc
  c_sub : ∀ i, closedBall (zc i) ρc ⊆ ball 0 1
  proper : IsProperFamily F
  free : RFoldFree F
  pre : ∀ i, ∀ x ∈ Cube (n i), F i x ∈ closedBall z₀ ρ ↔ x ∈ closedBall (zc i) ρc
  tip : ∀ i : Fin q, ∀ x ∈ closedBall (0 : Fin (n i.succ) → ℝ) 1,
    F i.succ (zc i.succ + ρc • x) = z₀ + ρ • L.ι i x
  mov : ∀ x ∈ closedBall (0 : Fin (n 0) → ℝ) 1, F 0 (zc 0 + ρc • x) = K₀ x
  K₀_bd : ∀ s ∈ Cube (n 0), K₀ s ∈ sphere z₀ ρ → s ∈ CubeBd (n 0)
  K₀_perp : ∀ s ∈ Cube (n 0), L.perp (K₀ s - z₀) ≠ 0

namespace Fing

variable {L : LinModel q d (fun i => n i.succ)} (P : Fing L)

/-- The model chart `u ↦ zc + ρc • u` of `C = closedBall zc ρc`. -/
def T (u : MDom n) : CubeSp n := P.zc + P.ρc • cns u

/-- Its inverse. -/
def Tinv (x : CubeSp n) : MDom n := unc (P.ρc⁻¹ • (x - P.zc))

theorem T_Tinv (x : CubeSp n) : P.T (P.Tinv x) = x := by
  simp only [T, Tinv, cns_unc, smul_smul, mul_inv_cancel₀ P.ρc_pos.ne', one_smul,
    add_sub_cancel]

theorem Tinv_T (u : MDom n) : P.Tinv (P.T u) = u := by
  simp only [T, Tinv, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ P.ρc_pos.ne', one_smul,
    unc_cns]

theorem continuous_T : Continuous P.T := by
  have := continuous_cns (n := n)
  unfold T; fun_prop

theorem continuous_Tinv : Continuous P.Tinv := by
  have := continuous_unc (n := n)
  unfold Tinv; fun_prop

theorem norm_Tinv (x : CubeSp n) : ‖P.Tinv x‖ = P.ρc⁻¹ * ‖x - P.zc‖ := by
  rw [Tinv, norm_unc, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 P.ρc_pos.le)]

theorem mem_C_iff {x : CubeSp n} : x ∈ closedBall P.zc P.ρc ↔ P.Tinv x ∈ closedBall 0 1 := by
  rw [mem_closedBall_zero_iff, norm_Tinv, mem_closedBall, dist_eq_norm,
    inv_mul_le_iff₀ P.ρc_pos, mul_one]

theorem mem_sphere_iff {x : CubeSp n} : x ∈ sphere P.zc P.ρc ↔ P.Tinv x ∈ sphere 0 1 := by
  rw [mem_sphere_zero_iff_norm, norm_Tinv, mem_sphere, dist_eq_norm,
    inv_mul_eq_one₀ P.ρc_pos.ne']
  exact eq_comm

theorem T_mem_C {u : MDom n} (hu : u ∈ closedBall (0 : MDom n) 1) :
    P.T u ∈ closedBall P.zc P.ρc := by
  rw [mem_C_iff, Tinv_T]; exact hu

theorem T_mem_sphere {u : MDom n} (hu : u ∈ sphere (0 : MDom n) 1) :
    P.T u ∈ sphere P.zc P.ρc := by
  rw [mem_sphere_iff, Tinv_T]; exact hu

theorem mem_C_iff_forall {x : CubeSp n} :
    x ∈ closedBall P.zc P.ρc ↔ ∀ i, x i ∈ closedBall (P.zc i) P.ρc := by
  simp only [mem_closedBall, dist_eq_norm]
  exact pi_norm_le_iff_of_nonneg P.ρc_pos.le

theorem mem_ball_iff_forall {x : CubeSp n} :
    x ∈ ball P.zc P.ρc ↔ ∀ i, x i ∈ ball (P.zc i) P.ρc := by
  simp only [mem_ball, dist_eq_norm]
  exact pi_norm_lt_iff P.ρc_pos

theorem C_sub : closedBall P.zc P.ρc ⊆ ball (0 : CubeSp n) 1 := fun x hx => by
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
  exact fun i => mem_ball_zero_iff.1 (P.c_sub i (P.mem_C_iff_forall.1 hx i))

theorem C_sub' : closedBall P.zc P.ρc ⊆ CubeProd n := P.C_sub.trans ball_subset_closedBall

/-- The coordinate `0` of the chart. -/
theorem smul_mem_c₀ {s : Fin (n 0) → ℝ} (hs : s ∈ closedBall (0 : Fin (n 0) → ℝ) 1) :
    P.zc 0 + P.ρc • s ∈ closedBall (P.zc 0) P.ρc := by
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg P.ρc_pos.le]
  have := mem_closedBall_zero_iff.1 hs
  nlinarith [P.ρc_pos]

theorem c_cube {i : Fin (q + 1)} {x : Fin (n i) → ℝ} (hx : x ∈ closedBall (P.zc i) P.ρc) :
    x ∈ Cube (n i) := ball_subset_closedBall (P.c_sub i hx)

theorem K₀_cont : ContinuousOn P.K₀ (Cube (n 0)) := by
  have h : ContinuousOn (fun s => P.F 0 (P.zc 0 + P.ρc • s)) (Cube (n 0)) :=
    (P.proper 0).1.comp (by fun_prop : Continuous fun s : Fin (n 0) → ℝ => P.zc 0 + P.ρc • s).continuousOn
      fun s hs => P.c_cube (P.smul_mem_c₀ hs)
  exact h.congr fun s hs => (P.mov s hs).symm

theorem K₀_mem {s : Fin (n 0) → ℝ} (hs : s ∈ Cube (n 0)) : P.K₀ s ∈ closedBall P.z₀ P.ρ := by
  rw [← P.mov s hs]
  exact (P.pre 0 _ (P.c_cube (P.smul_mem_c₀ hs))).2 (P.smul_mem_c₀ hs)

theorem tip_mem_sphere (i : Fin q) {x : Fin (n i.succ) → ℝ} (hx : x ∈ sphere 0 1) :
    P.F i.succ (P.zc i.succ + P.ρc • x) ∈ sphere P.z₀ P.ρ := by
  rw [P.tip i x (sphere_subset_closedBall hx), mem_sphere, dist_eq_norm, add_sub_cancel_left,
    norm_smul, Real.norm_of_nonneg P.ρ_pos.le, L.norm_ι, mem_sphere_zero_iff_norm.1 hx, mul_one]

/-- In the chart of `C`, `F` is the linear model. -/
theorem tup_T {u : MDom n} (hu : u ∈ closedBall (0 : MDom n) 1) :
    tup P.F (P.T u) = L.rpt P.z₀ P.ρ P.K₀ u := by
  have hu' := mem_closedBall_zero_iff.1 hu
  funext i
  cases i using Fin.cases with
  | zero =>
    show P.F 0 (P.zc 0 + P.ρc • u.1) = P.K₀ u.1
    exact P.mov _ (mem_closedBall_zero_iff.2 ((norm_fst_le u).trans hu'))
  | succ j =>
    show P.F j.succ (P.zc j.succ + P.ρc • u.2 j) = P.z₀ + P.ρ • L.ι j (u.2 j)
    exact P.tip j _ (mem_closedBall_zero_iff.2
      (((norm_le_pi_norm u.2 j).trans (norm_snd_le u)).trans hu'))

end Fing

/-! ### Scaling into a sub-cube -/

theorem scale_mem_closedBall {m : ℕ} {z x : Fin m → ℝ} {ρ : ℝ} (hρ : 0 < ρ) :
    ρ⁻¹ • (x - z) ∈ closedBall (0 : Fin m → ℝ) 1 ↔ x ∈ closedBall z ρ := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le),
    mem_closedBall, dist_eq_norm, inv_mul_le_iff₀ hρ, mul_one]

theorem scale_mem_ball {m : ℕ} {z x : Fin m → ℝ} {ρ : ℝ} (hρ : 0 < ρ) :
    ρ⁻¹ • (x - z) ∈ ball (0 : Fin m → ℝ) 1 ↔ x ∈ ball z ρ := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le),
    mem_ball, dist_eq_norm, inv_mul_lt_iff₀ hρ, mul_one]

theorem scale_mem_sphere {m : ℕ} {z x : Fin m → ℝ} {ρ : ℝ} (hρ : 0 < ρ) :
    ρ⁻¹ • (x - z) ∈ sphere (0 : Fin m → ℝ) 1 ↔ x ∈ sphere z ρ := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le),
    mem_sphere, dist_eq_norm, inv_mul_eq_one₀ hρ.ne']
  exact eq_comm

theorem unscale {m : ℕ} (z x : Fin m → ℝ) {ρ : ℝ} (hρ : 0 < ρ) : z + ρ • (ρ⁻¹ • (x - z)) = x := by
  rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, add_sub_cancel]

/-- Componentwise homotopies of families give a homotopy of the `r`-point maps. -/
theorem continuousOn_tup_htpy {r : ℕ} {m : Fin r → ℕ} {Φ : ℝ → CubeFamily r d m}
    (h : ∀ i, IsHtpy (fun t => Φ t i) (Cube (m i)) (Cube d)) :
    ContinuousOn (fun p : ℝ × CubeSp m => tup (Φ p.1) p.2) (Icc 0 1 ×ˢ CubeProd m) :=
  continuousOn_pi.2 fun i => (h i).cont.comp
    (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)).continuousOn
    fun (p : ℝ × CubeSp m) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ CubeProd m) =>
      ⟨hp.1, mem_cube_of_mem_cubeProd hp.2 i⟩

/-! ### The moving piece -/

variable {L : LinModel q d (fun i => n i.succ)}

/-- The output of `FrOntoLinStmt` used for the glue: the new moving piece `K₁`. -/
structure Mov (P : Fing L) where
  /-- The new moving piece. -/
  K₁ : (Fin (n 0) → ℝ) → Fin d → ℝ
  cont : ContinuousOn K₁ (Cube (n 0))
  mem : MapsTo K₁ (Cube (n 0)) (closedBall P.z₀ P.ρ)
  bd : ∀ s ∈ Cube (n 0), K₁ s ∈ sphere P.z₀ P.ρ → s ∈ CubeBd (n 0)
  eq : EqOn K₁ P.K₀ (CubeBd (n 0))
  perp : ∀ s ∈ Cube (n 0), L.perp (K₁ s - P.z₀) ≠ 0

namespace Mov

variable {P : Fing L} (M : Mov P)

/-- The straight line `(1 - t) K₀ + t K₁`. -/
def kseg (t : ℝ) (s : Fin (n 0) → ℝ) : Fin d → ℝ := (1 - t) • P.K₀ s + t • M.K₁ s

theorem kseg_zero : M.kseg 0 = P.K₀ := by funext s; simp [kseg]

theorem kseg_one : M.kseg 1 = M.K₁ := by funext s; simp [kseg]

theorem kseg_bd (t : ℝ) {s : Fin (n 0) → ℝ} (hs : s ∈ CubeBd (n 0)) : M.kseg t s = P.K₀ s := by
  simp only [kseg, M.eq hs, ← add_smul, sub_add_cancel, one_smul]

theorem kseg_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {s : Fin (n 0) → ℝ} (hs : s ∈ Cube (n 0)) :
    M.kseg t s ∈ closedBall P.z₀ P.ρ :=
  convex_closedBall _ _ (P.K₀_mem hs) (M.mem hs) (by linarith [ht.2]) ht.1 (by ring)

theorem kseg_ball {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {s : Fin (n 0) → ℝ}
    (hs : s ∈ ball (0 : Fin (n 0) → ℝ) 1) : M.kseg t s ∈ ball P.z₀ P.ρ := by
  have hs' : s ∈ Cube (n 0) := ball_subset_closedBall hs
  have hns : s ∉ CubeBd (n 0) := fun h => by
    rw [mem_ball_zero_iff] at hs; rw [CubeBd, mem_sphere_zero_iff_norm] at h; linarith
  have hb : ∀ y ∈ closedBall P.z₀ P.ρ, y ∉ sphere P.z₀ P.ρ → y ∈ ball P.z₀ P.ρ := fun y hy hy' =>
    lt_of_le_of_ne (mem_closedBall.1 hy) fun e => hy' (mem_sphere.2 e)
  exact convex_ball _ _ (hb _ (P.K₀_mem hs') fun h => hns (P.K₀_bd s hs' h))
    (hb _ (M.mem hs') fun h => hns (M.bd s hs' h)) (by linarith [ht.2]) ht.1 (by ring)

open Classical in
/-- The moving component of the glue homotopy: `kseg t` in the chart of `c₀`, `F 0` outside. -/
def f0 (t : ℝ) (x : Fin (n 0) → ℝ) : Fin d → ℝ :=
  if x ∈ closedBall (P.zc 0) P.ρc then M.kseg t (P.ρc⁻¹ • (x - P.zc 0)) else P.F 0 x

/-- The glue homotopy: only component `0` moves. -/
def F3 (t : ℝ) : CubeFamily (q + 1) d n :=
  Fin.cons (α := fun i => (Fin (n i) → ℝ) → Fin d → ℝ) (M.f0 t) (fun j => P.F j.succ)

theorem f0_of_mem {t : ℝ} {x : Fin (n 0) → ℝ} (hx : x ∈ closedBall (P.zc 0) P.ρc) :
    M.f0 t x = M.kseg t (P.ρc⁻¹ • (x - P.zc 0)) := by
  simp only [f0, hx, ite_true]

theorem _root_.TopComb.MW.L4.LR.Fing.K₀_scale (P : Fing L) {x : Fin (n 0) → ℝ} (hx : x ∈ closedBall (P.zc 0) P.ρc) :
    P.K₀ (P.ρc⁻¹ • (x - P.zc 0)) = P.F 0 x := by
  rw [← P.mov _ ((scale_mem_closedBall P.ρc_pos).2 hx), unscale _ _ P.ρc_pos]

theorem f0_of_not_mem_ball (t : ℝ) {x : Fin (n 0) → ℝ} (hx : x ∉ ball (P.zc 0) P.ρc) :
    M.f0 t x = P.F 0 x := by
  by_cases hc : x ∈ closedBall (P.zc 0) P.ρc
  · have hs : x ∈ sphere (P.zc 0) P.ρc := by rw [← closedBall_sdiff_ball]; exact ⟨hc, hx⟩
    rw [M.f0_of_mem hc, M.kseg_bd t ((scale_mem_sphere P.ρc_pos).2 hs), P.K₀_scale hc]
  · simp only [f0, hc, ite_false]

theorem f0_zero (x : Fin (n 0) → ℝ) : M.f0 0 x = P.F 0 x := by
  by_cases hc : x ∈ closedBall (P.zc 0) P.ρc
  · rw [M.f0_of_mem hc, M.kseg_zero, P.K₀_scale hc]
  · simp only [f0, hc, ite_false]

theorem isHtpy_f0 : IsHtpy M.f0 (Cube (n 0)) (Cube d) := by
  have hsc : Continuous fun x : Fin (n 0) → ℝ => P.ρc⁻¹ • (x - P.zc 0) := by fun_prop
  have hms : MapsTo (fun x : Fin (n 0) → ℝ => P.ρc⁻¹ • (x - P.zc 0))
      (closedBall (P.zc 0) P.ρc) (Cube (n 0)) := fun x hx => (scale_mem_closedBall P.ρc_pos).2 hx
  have hA : IsHtpy (fun t x => M.kseg t (P.ρc⁻¹ • (x - P.zc 0))) (closedBall (P.zc 0) P.ρc)
      (Cube d) := by
    refine ⟨?_, fun t ht x hx => ?_⟩
    · have h1 : ContinuousOn (fun p : ℝ × (Fin (n 0) → ℝ) => P.K₀ (P.ρc⁻¹ • (p.2 - P.zc 0)))
          (Icc 0 1 ×ˢ closedBall (P.zc 0) P.ρc) :=
        P.K₀_cont.comp (hsc.comp continuous_snd).continuousOn fun p hp => hms hp.2
      have h2 : ContinuousOn (fun p : ℝ × (Fin (n 0) → ℝ) => M.K₁ (P.ρc⁻¹ • (p.2 - P.zc 0)))
          (Icc 0 1 ×ˢ closedBall (P.zc 0) P.ρc) :=
        M.cont.comp (hsc.comp continuous_snd).continuousOn fun p hp => hms hp.2
      exact ((continuous_const.sub continuous_fst).continuousOn.smul h1).add
        (continuous_fst.continuousOn.smul h2)
    · exact ball_subset_closedBall (P.D_sub (M.kseg_mem ht (hms hx)))
  refine IsHtpy.paste isClosed_closedBall (fun x hx => P.c_cube hx) hA
    ((isHtpy_const (P.proper 0).1 (P.proper 0).2.1).mono sdiff_subset) fun t _ x _ hxs => ?_
  have hc := sphere_subset_closedBall hxs
  rw [M.kseg_bd t ((scale_mem_sphere P.ρc_pos).2 hxs), P.K₀_scale hc]

theorem isHtpy_F3 (i : Fin (q + 1)) : IsHtpy (fun t => M.F3 t i) (Cube (n i)) (Cube d) := by
  cases i using Fin.cases with
  | zero => exact M.isHtpy_f0
  | succ j => exact isHtpy_const (P.proper j.succ).1 (P.proper j.succ).2.1

theorem F3_zero (i : Fin (q + 1)) : M.F3 0 i = P.F i := by
  cases i using Fin.cases with
  | zero => funext x; exact M.f0_zero x
  | succ j => rfl

theorem F3_eqOn_sphere (t : ℝ) (i : Fin (q + 1)) : EqOn (M.F3 t i) (P.F i) (sphere 0 1) := by
  cases i using Fin.cases with
  | zero =>
    intro x hx
    refine M.f0_of_not_mem_ball t fun hb => ?_
    have := P.c_sub 0 (ball_subset_closedBall hb)
    rw [mem_ball_zero_iff] at this; rw [mem_sphere_zero_iff_norm] at hx; linarith
  | succ j => exact fun _ _ => rfl

theorem isProperFamily_F3 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : IsProperFamily (M.F3 t) := by
  intro i
  refine ⟨(M.isHtpy_F3 i).continuousOn_slice ht, (M.isHtpy_F3 i).mapsTo t ht, fun x hx => ?_⟩
  cases i using Fin.cases with
  | zero =>
    show M.f0 t x ∈ sphere 0 1 ↔ x ∈ sphere 0 1
    by_cases hb : x ∈ ball (P.zc 0) P.ρc
    · have hc := ball_subset_closedBall hb
      have hx1 : x ∉ sphere (0 : Fin (n 0) → ℝ) 1 := fun h => by
        have := P.c_sub 0 hc
        rw [mem_ball_zero_iff] at this; rw [mem_sphere_zero_iff_norm] at h; linarith
      have hy := P.D_sub (M.kseg_mem ht ((scale_mem_closedBall P.ρc_pos).2 hc))
      rw [M.f0_of_mem hc]
      refine iff_of_false (fun h => ?_) hx1
      rw [mem_ball_zero_iff] at hy; rw [mem_sphere_zero_iff_norm] at h; linarith
    · rw [M.f0_of_not_mem_ball t hb]; exact (P.proper 0).2.2 x hx
  | succ j => exact (P.proper j.succ).2.2 x hx

theorem tup_F3_T (t : ℝ) {u : MDom n} (hu : u ∈ closedBall (0 : MDom n) 1) :
    tup (M.F3 t) (P.T u) = L.rpt P.z₀ P.ρ (M.kseg t) u := by
  have hu' := mem_closedBall_zero_iff.1 hu
  funext i
  cases i using Fin.cases with
  | zero =>
    have h1 : u.1 ∈ closedBall (0 : Fin (n 0) → ℝ) 1 :=
      mem_closedBall_zero_iff.2 ((norm_fst_le u).trans hu')
    have hT : P.T u 0 = P.zc 0 + P.ρc • u.1 := rfl
    show M.f0 t (P.T u 0) = M.kseg t u.1
    rw [hT, M.f0_of_mem (P.smul_mem_c₀ h1), add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ P.ρc_pos.ne', one_smul]
  | succ j =>
    have h1 : u.2 j ∈ closedBall (0 : Fin (n j.succ) → ℝ) 1 :=
      mem_closedBall_zero_iff.2 (((norm_le_pi_norm u.2 j).trans (norm_snd_le u)).trans hu')
    show P.F j.succ (P.zc j.succ + P.ρc • u.2 j) = P.z₀ + P.ρ • L.ι j (u.2 j)
    exact P.tip j _ h1

theorem tup_F3_of_not_mem_ball (t : ℝ) {x : CubeSp n} (h0 : x 0 ∉ ball (P.zc 0) P.ρc) :
    tup (M.F3 t) x = tup P.F x := by
  funext i
  cases i using Fin.cases with
  | zero => exact M.f0_of_not_mem_ball t h0
  | succ j => rfl

theorem tup_F3_zero_of_mem {t : ℝ} {x : CubeSp n} (h0 : x 0 ∈ ball (P.zc 0) P.ρc) :
    tup (M.F3 t) x 0 = M.kseg t (P.ρc⁻¹ • (x 0 - P.zc 0)) :=
  M.f0_of_mem (ball_subset_closedBall h0)

end Mov

/-- If all the fixed sheets meet in `D`, the points lie in the sub-cubes. -/
theorem Fing.succ_mem_c {L : LinModel q d (fun i => n i.succ)} (P : Fing L) {x : CubeSp n}
    (hx : x ∈ CubeProd n) {y : Fin d → ℝ} (hy : y ∈ closedBall P.z₀ P.ρ)
    (hj : ∀ j : Fin q, P.F j.succ (x j.succ) = y) (j : Fin q) :
    x j.succ ∈ closedBall (P.zc j.succ) P.ρc :=
  (P.pre j.succ _ (mem_cube_of_mem_cubeProd hx _)).1 (hj j ▸ hy)

namespace Mov

variable {P : Fing L} (M : Mov P)

/-- **Off `int C` the glue homotopy stays off the diagonal** (step 5 above). -/
theorem offDiag_F3 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : CubeSp n} (hx : x ∈ CubeProd n)
    (hxb : x ∉ ball P.zc P.ρc) : tup (M.F3 t) x ∈ OffDiag (q + 1) d (Cube d) := by
  refine ⟨fun i => (M.isProperFamily_F3 ht i).2.1 (mem_cube_of_mem_cubeProd hx i), ?_⟩
  by_contra h
  push Not at h
  by_cases h0 : x 0 ∈ ball (P.zc 0) P.ρc
  · have hs := (scale_mem_ball P.ρc_pos).2 h0
    have hy := M.kseg_ball ht hs
    have hj : ∀ j : Fin q, P.F j.succ (x j.succ) = M.kseg t (P.ρc⁻¹ • (x 0 - P.zc 0)) :=
      fun j => (h j.succ 0).trans (M.tup_F3_zero_of_mem h0)
    have hcj := P.succ_mem_c hx (ball_subset_closedBall hy) hj
    have hn : ¬ ∀ i, x i ∈ ball (P.zc i) P.ρc := fun h' => hxb (P.mem_ball_iff_forall.2 h')
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    cases i using Fin.cases with
    | zero => exact hi h0
    | succ j =>
      have hsj : x j.succ ∈ sphere (P.zc j.succ) P.ρc := by
        rw [← closedBall_sdiff_ball]; exact ⟨hcj j, hi⟩
      have hm := P.tip_mem_sphere j ((scale_mem_sphere P.ρc_pos).2 hsj)
      rw [unscale _ _ P.ρc_pos, hj j] at hm
      rw [mem_sphere] at hm; rw [mem_ball] at hy; linarith
  · obtain ⟨i, j, hij⟩ := P.free x hx
    rw [M.tup_F3_of_not_mem_ball t h0] at h
    exact hij (h i j)

/-- **The end of the glue homotopy is `r`-fold free**: inside `D` because `K₁` misses `Y`. -/
theorem rFoldFree_F3_one : RFoldFree (M.F3 1) := by
  intro x hx
  by_contra h
  push Not at h
  by_cases h0 : x 0 ∈ ball (P.zc 0) P.ρc
  · have hs := (scale_mem_ball P.ρc_pos).2 h0
    have hy := M.kseg_ball ⟨zero_le_one, le_rfl⟩ hs
    rw [M.kseg_one] at hy
    have h0' : M.F3 1 0 (x 0) = M.K₁ (P.ρc⁻¹ • (x 0 - P.zc 0)) := by
      rw [← M.kseg_one]; exact M.tup_F3_zero_of_mem h0
    have hj : ∀ j : Fin q, P.F j.succ (x j.succ) = M.K₁ (P.ρc⁻¹ • (x 0 - P.zc 0)) :=
      fun j => (h j.succ 0).trans h0'
    have hcj := P.succ_mem_c hx (ball_subset_closedBall hy) hj
    have hval : ∀ j : Fin q, M.K₁ (P.ρc⁻¹ • (x 0 - P.zc 0)) =
        P.z₀ + P.ρ • L.ι j (P.ρc⁻¹ • (x j.succ - P.zc j.succ)) := fun j => by
      rw [← hj j, ← P.tip j _ ((scale_mem_closedBall P.ρc_pos).2 (hcj j)), unscale _ _ P.ρc_pos]
    exact M.perp _ (ball_subset_closedBall hs) (L.perp_sub_eq_zero _ hval)
  · obtain ⟨i, j, hij⟩ := P.free x hx
    have := congrFun (M.tup_F3_of_not_mem_ball 1 h0)
    have hi : P.F i (x i) = M.F3 1 i (x i) := (this i).symm
    have hj : P.F j (x j) = M.F3 1 j (x j) := (this j).symm
    exact hij (by rw [hi, hj]; exact h i j)

theorem isHtpy_tup_F3 :
    IsHtpy (fun t => tup (M.F3 t)) (CubeProd n \ ball P.zc P.ρc) (OffDiag (q + 1) d (Cube d)) :=
  ⟨(continuousOn_tup_htpy M.isHtpy_F3).mono (prod_mono subset_rfl sdiff_subset),
    fun _ ht _ hx => M.offDiag_F3 ht hx.1 hx.2⟩

end Mov

/-! ### The glue -/

section Glue

variable {r : ℕ} {m : Fin r → ℕ}

theorem pconcat_apply (a b : ℝ → CubeFamily r d m) (i : Fin r) :
    (fun t => R2.pconcat a b t i) = htpyConcat (fun t => a t i) (fun t => b t i) := by
  funext t x
  unfold R2.pconcat htpyConcat
  split_ifs <;> rfl

theorem tup_pconcat (a b : ℝ → CubeFamily r d m) (t : ℝ) :
    tup (R2.pconcat a b t) = htpyConcat (fun t => tup (a t)) (fun t => tup (b t)) t := by
  funext x
  unfold R2.pconcat htpyConcat
  split_ifs <;> rfl

theorem continuousOn_tup {F : CubeFamily r d m} (hF : IsProperFamily F) :
    ContinuousOn (tup F) (CubeProd m) :=
  continuousOn_pi.2 fun i => (hF i).1.comp (continuous_apply i).continuousOn
    fun _ hx => mem_cube_of_mem_cubeProd hx i

theorem tup_mem_offDiag {F : CubeFamily r d m} (hF : IsProperFamily F) (hfree : RFoldFree F)
    {x : CubeSp m} (hx : x ∈ CubeProd m) : tup F x ∈ OffDiag r d (Cube d) :=
  ⟨fun i => (hF i).2.1 (mem_cube_of_mem_cubeProd hx i), hfree x hx⟩

theorem isHtpy_segFam {F F' : CubeFamily r d m} (hF : IsProperFamily F)
    (hF' : IsProperFamily F') (heq : ∀ i, EqOn (F' i) (F i) (sphere 0 1)) (i : Fin r) :
    IsHtpy (fun t => segFam F F' t i) (Cube (m i)) (Cube d) := by
  refine ⟨?_, fun t ht => (isProperFamily_segFam hF hF' heq ht i).2.1⟩
  simp only [segFam]
  exact ((continuous_const.sub continuous_fst).continuousOn.smul
    ((hF i).1.comp continuous_snd.continuousOn mapsTo_prod_snd)).add
    (continuous_fst.continuousOn.smul ((hF' i).1.comp continuous_snd.continuousOn mapsTo_prod_snd))

end Glue

variable {L : LinModel q d (fun i => n i.succ)}

open Classical in
/-- **Local realization from the finger data** (steps 2–5 above). -/
theorem lr_of_fing (hL : FrOntoLinStmt) (P : Fing L)
    (hc3 : 3 ≤ (Finset.univ.filter fun j => L.blk j ≠ none).card)
    (hc2 : n 0 + 3 ≤ 2 * (Finset.univ.filter fun j => L.blk j ≠ none).card)
    {F₀ : CubeFamily (q + 1) d n} (hF₀ : IsProperFamily F₀)
    (hFeq : ∀ i, EqOn (P.F i) (F₀ i) (sphere 0 1))
    {Ψ : CubeSp n → Fin (q + 1) → Fin d → ℝ} (hΨc : ContinuousOn Ψ (CubeProd n))
    (hΨm : MapsTo Ψ (CubeProd n) (OffDiag (q + 1) d (Cube d))) (hΨb : EqOn Ψ (tup F₀) (CubeProdBd n)) :
    ∃ (F : ℝ → CubeFamily (q + 1) d n) (G : ℝ → CubeSp n → Fin (q + 1) → Fin d → ℝ),
      (∀ i, ContinuousOn (fun p : ℝ × (Fin (n i) → ℝ) => F p.1 i p.2)
        (Icc 0 1 ×ˢ Cube (n i))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, IsProperFamily (F t) ∧ ∀ i, EqOn (F t i) (F₀ i) (sphere 0 1)) ∧
      (∀ i, EqOn (F 0 i) (F₀ i) (Cube (n i))) ∧ RFoldFree (F 1) ∧
      ContinuousOn (fun p : ℝ × CubeSp n => G p.1 p.2) (Icc 0 1 ×ˢ CubeProd n) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, MapsTo (G t) (CubeProd n) (OffDiag (q + 1) d (Cube d)) ∧
        EqOn (G t) (tup (F t)) (CubeProdBd n)) ∧
      EqOn (G 0) Ψ (CubeProd n) ∧ EqOn (G 1) (tup (F 1)) (CubeProd n) := by
  set Z := OffDiag (q + 1) d (Cube d)
  -- Step 3: transport along the straight line `F₀ ⇝ F¹`.
  have hbd : MapsTo (tup F₀) (CubeProdBd n) Z := fun x hx => by
    rw [← hΨb hx]; exact hΨm (sphere_subset_closedBall hx)
  have hK : IsHtpy (fun t => tup (segFam F₀ P.F t)) (CubeProdBd n) Z :=
    ⟨(continuousOn_tup_segFam hF₀ P.proper).mono (prod_mono subset_rfl sphere_subset_closedBall),
      fun t ht => tup_mapsTo_offDiag_of_eqOn hF₀ (isProperFamily_segFam hF₀ P.proper hFeq ht)
        (fun i => segFam_eqOn hFeq t i) hbd⟩
  obtain ⟨G1, hG1, hG10, hG1b⟩ := exists_hep_closedBall (E := CubeSp n) one_pos hΨc hΨm hK
    (fun x hx => by rw [segFam_zero]; exact (hΨb hx).symm)
  -- Step 4: concentration in `C`.
  have hFc := continuousOn_tup P.proper
  have hFm : MapsTo (tup P.F) (CubeProd n) Z := fun x hx => tup_mem_offDiag P.proper P.free hx
  obtain ⟨G2, hG2, hG20, hG2b, hG21⟩ := exists_concentrate (E := CubeSp n) P.ρc_pos P.C_sub
    (hG1.continuousOn_slice ⟨zero_le_one, le_rfl⟩) (hG1.mapsTo 1 ⟨zero_le_one, le_rfl⟩) hFc hFm
    (fun x hx => by rw [hG1b 1 ⟨zero_le_one, le_rfl⟩ x hx, segFam_one])
  -- Step 5: the linear-model realization on `C`.
  have hΘc : ContinuousOn (fun u => G2 1 (P.T u)) (closedBall 0 1) :=
    (hG2.continuousOn_slice ⟨zero_le_one, le_rfl⟩).comp P.continuous_T.continuousOn
      fun u hu => P.C_sub' (P.T_mem_C hu)
  have hΘm : MapsTo (fun u => G2 1 (P.T u)) (closedBall 0 1) Z := fun u hu =>
    hG2.mapsTo 1 ⟨zero_le_one, le_rfl⟩ (P.C_sub' (P.T_mem_C hu))
  have hΘb : EqOn (fun u => G2 1 (P.T u)) (L.rpt P.z₀ P.ρ P.K₀) (sphere 0 1) := fun u hu => by
    have hs := P.T_mem_sphere hu
    have hnb : P.T u ∉ ball P.zc P.ρc := fun h => by
      rw [mem_ball] at h; rw [mem_sphere] at hs; linarith
    simp only
    rw [hG21 _ (P.C_sub' (sphere_subset_closedBall hs)) hnb, P.tup_T (sphere_subset_closedBall hu)]
  obtain ⟨K₁, hK₁c, hK₁m, hK₁bd, hK₁eq, hK₁perp, Gm, hGmc, hGmm, hGm0, hGm1, hGmb⟩ :=
    hL q d (n 0) (fun i => n i.succ) L P.z₀ P.ρ P.ρ_pos (P.D_sub.trans ball_subset_closedBall)
      hc3 hc2 P.K₀ P.K₀_cont (fun s hs => P.K₀_mem hs) P.K₀_bd P.K₀_perp _ hΘc hΘm hΘb
  let M : Mov P := ⟨K₁, hK₁c, hK₁m, hK₁bd, hK₁eq, hK₁perp⟩
  -- Step 6: the glue.
  set G3 : ℝ → CubeSp n → Fin (q + 1) → Fin d → ℝ :=
    fun t x => if x ∈ closedBall P.zc P.ρc then Gm t (P.Tinv x) else tup (M.F3 t) x
  have hG3 : IsHtpy G3 (CubeProd n) Z := by
    refine IsHtpy.paste isClosed_closedBall P.C_sub'
      ((⟨hGmc, hGmm⟩ : IsHtpy Gm (closedBall 0 1) Z).comp_right P.continuous_Tinv.continuousOn
        fun x hx => P.mem_C_iff.1 hx) M.isHtpy_tup_F3 fun t ht x _ hxs => ?_
    have hT := P.mem_sphere_iff.1 hxs
    rw [hGmb t ht hT]
    change L.rpt P.z₀ P.ρ (M.kseg t) (P.Tinv x) = _
    rw [← M.tup_F3_T t (sphere_subset_closedBall hT), P.T_Tinv]
  have hnC : ∀ x ∈ CubeProdBd n, x ∉ closedBall P.zc P.ρc := fun x hx h => by
    have := P.C_sub h
    rw [mem_ball_zero_iff] at this; rw [mem_sphere_zero_iff_norm] at hx; linarith
  set F : ℝ → CubeFamily (q + 1) d n :=
    R2.pconcat (R2.pconcat (segFam F₀ P.F) (fun _ => P.F)) M.F3
  set G : ℝ → CubeSp n → Fin (q + 1) → Fin d → ℝ := htpyConcat (htpyConcat G1 G2) G3
  have hG : IsHtpy G (CubeProd n) Z := by
    refine (hG1.concat hG2 (fun x hx => (hG20 x hx).symm) isClosed_closedBall).concat hG3
      (fun x hx => ?_) isClosed_closedBall
    simp only [htpyConcat_one, G3]
    by_cases hxc : x ∈ closedBall P.zc P.ρc
    · simp only [hxc, ite_true]
      rw [hGm0 (P.mem_C_iff.1 hxc)]
      simp only [P.T_Tinv]
    · simp only [hxc, ite_false]
      rw [hG21 x hx fun h => hxc (ball_subset_closedBall h)]
      congr 1
      funext i
      exact (M.F3_zero i).symm
  refine ⟨F, G, fun i => ?_, ?_, fun i => ?_, ?_, hG.cont, fun t ht => ⟨hG.mapsTo t ht, ?_⟩,
    fun x hx => ?_, fun x hx => ?_⟩
  · -- continuity of the family
    have h1 : IsHtpy (fun t => F t i) (Cube (n i)) (Cube d) := by
      simp only [F, pconcat_apply]
      exact ((isHtpy_segFam hF₀ P.proper hFeq i).concat
        (isHtpy_const (P.proper i).1 (P.proper i).2.1) (fun x _ => by rw [segFam_one])
        isClosed_closedBall).concat (M.isHtpy_F3 i) (fun x _ => by
          simp only [htpyConcat_one]; rw [M.F3_zero i]) isClosed_closedBall
    exact h1.cont
  · -- properness and the boundary
    refine R2.mapsTo_pconcat (P := {Φ | IsProperFamily Φ ∧ ∀ i, EqOn (Φ i) (F₀ i) (sphere 0 1)})
      (R2.mapsTo_pconcat (fun t ht => ⟨isProperFamily_segFam hF₀ P.proper hFeq ht,
        fun i => segFam_eqOn hFeq t i⟩) fun _ _ => ⟨P.proper, hFeq⟩) fun t ht =>
        ⟨M.isProperFamily_F3 ht, fun i x hx => by rw [M.F3_eqOn_sphere t i hx, hFeq i hx]⟩
  · intro x _
    simp only [F, R2.pconcat_zero, segFam_zero]
  · simp only [F, R2.pconcat_one]
    exact M.rFoldFree_F3_one
  · -- the boundary of the product cube
    intro x hx
    simp only [F, G, tup_pconcat]
    refine htpyConcat_eq (htpyConcat_eq ?_ ?_) ?_ t ht x hx
    · exact fun t ht x hx => hG1b t ht x hx
    · intro t _ x hx
      rw [hG2b t ‹_› x hx]
    · intro t _ x hx
      simp only [G3, hnC x hx, ite_false]
  · simp only [G, htpyConcat_zero]
    exact hG10 x hx
  · simp only [G, F, htpyConcat_one, R2.pconcat_one, G3]
    by_cases hxc : x ∈ closedBall P.zc P.ρc
    · simp only [hxc, ite_true]
      rw [hGm1 (P.mem_C_iff.1 hxc)]
      change L.rpt P.z₀ P.ρ M.K₁ (P.Tinv x) = _
      rw [← M.kseg_one, ← M.tup_F3_T 1 (P.mem_C_iff.1 hxc), P.T_Tinv]
    · simp only [hxc, ite_false]

end LR

/-- **Local realization for `r ≥ 3`** from the linear-model realization and the fingers. -/
theorem localRealization_of_parts : LocalRealizationOfParts := by
  intro hL hF r d hr n hr2 hmono hW hlow hcod F₀ hF₀ hpl hfree Ψ hΨc hΨm hΨb
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  have hq : 2 ≤ q := by omega
  have hlow' : q * d ≤ ∑ i, n i + 1 := by simpa using hlow
  obtain ⟨hsum, hc3, hc2⟩ := LR.lr_numerics hq hmono hW hlow' hcod
  obtain ⟨L, hLc⟩ := LR.exists_linModel (fun i : Fin q => n i.succ)
    (fun i => by have := hcod i.succ; omega) hsum
  obtain ⟨F', z₀, ρ, zc, ρc, K₀, hρ, hD, hρc, hc, hprop, -, hfree', heq, hpre, htip, hmov,
    hK₀bd, hK₀perp⟩ := hF q d n F₀ hF₀ hpl hfree (fun i => by have := hcod i; omega) L
  exact LR.lr_of_fing hL ⟨F', z₀, ρ, zc, ρc, K₀, hρ, hD, hρc, hc, hprop, hfree', hpre, htip, hmov,
    hK₀bd, hK₀perp⟩ (hLc ▸ hc3) (hLc ▸ hc2) hF₀ heq hΨc hΨm hΨb

/-- **Local realization for `r ≥ 3`, unconditionally** (from `frOntoLinStmt` and `fingerStmt`). -/
theorem localRealization : ∀ r d, 3 ≤ r → LocalRealizationStmt r d (FamilyClass.pl r d) :=
  localRealization_of_parts frOntoLinStmt fingerStmt

end TopComb.MW.L4
