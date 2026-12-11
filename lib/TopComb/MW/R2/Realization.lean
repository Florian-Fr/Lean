module

public import TopComb.MW.R2.RealizationDiff

@[expose] public section

/-!
# Local realization for `r = 2`

`TopComb.MW.R2.localRealization2` proves `TopComb.MW.R2.LocalRealization2Stmt` from unknotting (U1) and
Freudenthal surjectivity in product form.

## Proof

In the chart of the fixed ball `F₀` (`TopComb.MW.R2.Chart`), the moving ball is `k = (g, h)` with
`h ≠ 0`. The 2-point difference of `Ψ` is a map `Θ₀` into `ℝ^{p+c} − 0`, equal to `(g s − x, h s)`
on the boundary sphere. The difference stage (`TopComb.MW.R2.exists_agreeAlong_diff`) gives `h₂ ≠ 0`
and an agreement of `Θ₀` with `(g s − x, h₂ s)`. The homotopy of the moving ball is
`F t = back (g, (1 − t) h + t h₂)`.

To come back from differences to pairs we straighten pairs of distinct points: `str l (a, b)` runs
from `(a, b)` to `(−u/2, u/2)`, `u = (b − a)/‖b − a‖` (`TopComb.MW.R2.str`), and `ρ v = (back (−u/2),
back (u/2))` depends only on the difference. Three agreements:
1. `Ψ` with `ρ ∘ Θ₀`, by straightening the pair in the chart;
2. `ρ ∘ Θ₀` with `ρ ∘ (g − x, h₂)`, the difference stage pushed forward by `ρ`;
3. `ρ ∘ (g − x, h₂)` with `pair F₀ (F 1)`, by straightening backwards.

All three boundary homotopies are `Ω (l, t) = straighten_l ((x, 0), (g s, (1 − t) h s + t h₂ s))`
along paths in the square `[0,1]²`, so `TopComb.MW.R2.AgreeAlong.congr_path` replaces the concatenated
path by `t ↦ (0, t)`, whose boundary homotopy is `pair F₀ (F t)`.
-/

namespace TopComb.MW

namespace R2

open Set Metric

/-- Pairs of distinct points of the closed unit ball of a normed space. -/
def OffDiagBall (M : Type*) [NormedAddCommGroup M] : Set (M × M) :=
  {w | w.1 ∈ closedBall (0 : M) 1 ∧ w.2 ∈ closedBall (0 : M) 1 ∧ w.1 ≠ w.2}

namespace Chart

variable {p c : ℕ} {F₀ : (Fin p → ℝ) → Fin (p + c) → ℝ} (ch : Chart p c F₀)

/-- `back (x, 0) = F₀ x`. -/
theorem back_zero {x : Fin p → ℝ} (hx : x ∈ Cube p) : ch.back (x, 0) = F₀ x := by
  simp only [back]
  rw [← ch.apply_F₀ x hx]
  exact ch.leftInvOn (ch.mapsTo_F₀ hx)

/-- `back (split (H y)) = y` on the cube. -/
theorem back_split {y : Fin (p + c) → ℝ} (hy : y ∈ Cube (p + c)) :
    ch.back (split (ch.H y)) = y := by
  simp only [back, append_split]
  exact ch.leftInvOn hy

theorem injOn_back : InjOn ch.back (closedBall 0 1) := fun w hw w' hw' h => by
  have := congrArg (fun y => split (ch.H y)) h
  simpa only [H_back (ch := ch) hw, H_back (ch := ch) hw'] using this

theorem split_H_mem {y : Fin (p + c) → ℝ} (hy : y ∈ Cube (p + c)) :
    split (ch.H y) ∈ closedBall (0 : (Fin p → ℝ) × (Fin c → ℝ)) 1 := by
  rw [mem_closedBall_zero_iff, norm_split, ← mem_closedBall_zero_iff]
  exact ch.mapsTo_H hy

/-- The straightened pair, taken back to the cube. -/
noncomputable def sp (l : ℝ) (w : ((Fin p → ℝ) × (Fin c → ℝ)) × ((Fin p → ℝ) × (Fin c → ℝ))) :
    (Fin (p + c) → ℝ) × (Fin (p + c) → ℝ) :=
  (ch.back (str l w).1, ch.back (str l w).2)

/-- The end of the straightening, as a function of the difference: `ρ v = (back (−u/2),
back (u/2))`, `u = v/‖v‖`. -/
noncomputable def rho (v : (Fin p → ℝ) × (Fin c → ℝ)) : (Fin (p + c) → ℝ) × (Fin (p + c) → ℝ) :=
  (ch.back (-((1 / 2 : ℝ) • unitVec v)), ch.back ((1 / 2 : ℝ) • unitVec v))

theorem sp_zero (w : ((Fin p → ℝ) × (Fin c → ℝ)) × ((Fin p → ℝ) × (Fin c → ℝ))) :
    ch.sp 0 w = (ch.back w.1, ch.back w.2) := by
  simp [sp]

theorem sp_one (w : ((Fin p → ℝ) × (Fin c → ℝ)) × ((Fin p → ℝ) × (Fin c → ℝ))) :
    ch.sp 1 w = ch.rho (w.2 - w.1) := by
  simp [sp, rho, str]

theorem sp_mem {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1)
    {w : ((Fin p → ℝ) × (Fin c → ℝ)) × ((Fin p → ℝ) × (Fin c → ℝ))}
    (hw : w ∈ OffDiagBall _) : ch.sp l w ∈ OffDiag2 (Cube (p + c)) := by
  obtain ⟨h1, h2⟩ := str_mem hl hw.1 hw.2.1
  exact ⟨back_mem_cube h1, back_mem_cube h2, fun h => str_ne hl hw.2.2 (ch.injOn_back h1 h2 h)⟩

theorem continuousOn_sp :
    ContinuousOn (fun q : ℝ × (((Fin p → ℝ) × (Fin c → ℝ)) × ((Fin p → ℝ) × (Fin c → ℝ))) =>
      ch.sp q.1 q.2) (Icc 0 1 ×ˢ OffDiagBall _) := by
  have hs : ContinuousOn
      (fun q : ℝ × (((Fin p → ℝ) × (Fin c → ℝ)) × ((Fin p → ℝ) × (Fin c → ℝ))) => str q.1 q.2)
      (Icc 0 1 ×ˢ OffDiagBall _) :=
    continuousOn_str.mono fun q hq => ⟨mem_univ _, hq.2.2.2⟩
  have hm := fun q (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ OffDiagBall
      ((Fin p → ℝ) × (Fin c → ℝ))) => str_mem hq.1 hq.2.1 hq.2.2.1
  exact (ch.continuousOn_back.comp (continuous_fst.comp_continuousOn hs)
    fun q hq => (hm q hq).1).prodMk
    (ch.continuousOn_back.comp (continuous_snd.comp_continuousOn hs) fun q hq => (hm q hq).2)

theorem half_unitVec_mem (v : (Fin p → ℝ) × (Fin c → ℝ)) :
    (1 / 2 : ℝ) • unitVec v ∈ closedBall (0 : (Fin p → ℝ) × (Fin c → ℝ)) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul]
  have := norm_unitVec_le v
  rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

theorem continuousOn_rho : ContinuousOn ch.rho {0}ᶜ := by
  have hu : ContinuousOn (fun v : (Fin p → ℝ) × (Fin c → ℝ) => (1 / 2 : ℝ) • unitVec v) {0}ᶜ :=
    (continuousOn_unitVec.const_smul (1 / 2 : ℝ)).congr fun v _ => (Pi.smul_apply _ _ _).symm
  have hm : MapsTo (fun v : (Fin p → ℝ) × (Fin c → ℝ) => (1 / 2 : ℝ) • unitVec v) {0}ᶜ
      (closedBall 0 1) := fun v _ => half_unitVec_mem v
  have hm' : MapsTo (fun v : (Fin p → ℝ) × (Fin c → ℝ) => -((1 / 2 : ℝ) • unitVec v)) {0}ᶜ
      (closedBall 0 1) := fun v _ => by
    have := half_unitVec_mem v
    rw [mem_closedBall_zero_iff] at this ⊢
    rwa [norm_neg]
  exact (ch.continuousOn_back.comp hu.neg hm').prodMk (ch.continuousOn_back.comp hu hm)

theorem mapsTo_rho : MapsTo ch.rho {0}ᶜ (OffDiag2 (Cube (p + c))) := by
  intro v hv
  have h1 := half_unitVec_mem v
  have h1' : -((1 / 2 : ℝ) • unitVec v) ∈ closedBall (0 : (Fin p → ℝ) × (Fin c → ℝ)) 1 := by
    rw [mem_closedBall_zero_iff] at h1 ⊢
    rwa [norm_neg]
  refine ⟨back_mem_cube h1', back_mem_cube h1, fun h => ?_⟩
  have h2 := ch.injOn_back h1' h1 h
  have h3 : (2 : ℝ) • ((1 / 2 : ℝ) • unitVec v) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h2]
    exact neg_add_cancel _
  have hv' : v ≠ 0 := hv
  simp [unitVec, hv'] at h3

end Chart

/-! ### The theorem -/

/-- **Local realization for `r = 2`**, from unknotting (U1) and Freudenthal surjectivity in
product form. -/
theorem localRealization2 (hU : ZeemanU1Stmt) (hFr : FrOntoProdStmt) (d : ℕ) :
    LocalRealization2Stmt d := by
  intro p q hW hdn hpd hqd F₀ F₁ hF₀ hF₁ hPL hinj hdisj Ψ hΨc hΨZ hΨb
  obtain ⟨c, rfl⟩ : ∃ c, d = p + c := ⟨d - p, by omega⟩
  have hc : 3 ≤ c := by omega
  have hqc : q + 3 ≤ 2 * c := by unfold WhitneyRange2 at hW; omega
  obtain ⟨ch⟩ := exists_chart hU hc hF₀ hPL hinj
  -- the moving ball in the chart
  obtain ⟨k, hkdef⟩ : ∃ k : (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ), k = ch.model F₁ :=
    ⟨_, rfl⟩
  have hk : ContinuousOn k (Cube q) := hkdef ▸ Chart.continuousOn_model hF₁
  have hh0 : MapsTo (fun s => (k s).2) (Cube q) {0}ᶜ := fun s hs => by
    subst hkdef
    exact Chart.snd_model_ne_zero hF₁ hs fun x hx => hdisj x hx s hs
  have hg1 : ∀ s ∈ Cube q, s ∉ CubeBd q → ‖(k s).1‖ < 1 := fun s hs hsb => by
    subst hkdef
    exact Chart.norm_fst_model_lt_one hF₁ hs hsb
  have hkle : ∀ s ∈ Cube q, ‖k s‖ ≤ 1 := fun s hs => by
    subst hkdef
    exact Chart.norm_model_le hF₁ hs
  have hklt : ∀ s ∈ Cube q, s ∉ CubeBd q → ‖k s‖ < 1 := fun s hs hsb => by
    subst hkdef
    exact Chart.norm_model_lt_one hF₁ hs hsb
  have hkback : ∀ s ∈ Cube q, ch.back (k s) = F₁ s := fun s hs => by
    subst hkdef
    exact Chart.back_model hF₁ hs
  have hkone : ∀ s ∈ Cube q, s ∈ CubeBd q → ‖k s‖ = 1 := fun s hs hsb => by
    subst hkdef
    exact (Chart.norm_model_eq_one_iff hF₁ hs).2 hsb
  have hball : ∀ z ∈ closedBall (0 : (Fin p → ℝ) × (Fin q → ℝ)) 1,
      z.1 ∈ Cube p ∧ z.2 ∈ Cube q := by
    intro z hz
    have := mem_closedBall_zero_iff.1 hz
    rw [Prod.norm_def] at this
    exact ⟨mem_closedBall_zero_iff.2 ((le_max_left _ _).trans this),
      mem_closedBall_zero_iff.2 ((le_max_right _ _).trans this)⟩
  have hsph : ∀ z ∈ sphere (0 : (Fin p → ℝ) × (Fin q → ℝ)) 1, z.1 ∈ Cube p ∧ z.2 ∈ Cube q :=
    fun z hz => hball z (sphere_subset_closedBall hz)
  -- the 2-point difference and the difference stage
  have hΘc : ContinuousOn (fun z => ch.diff (Ψ z)) (closedBall 0 1) :=
    ch.continuousOn_diff.comp hΨc hΨZ
  have hΘZ : MapsTo (fun z => ch.diff (Ψ z)) (closedBall 0 1) {0}ᶜ :=
    fun z hz => ch.diff_ne_zero (hΨZ hz)
  have hΘb : ∀ z ∈ sphere (0 : (Fin p → ℝ) × (Fin q → ℝ)) 1,
      ch.diff (Ψ z) = ((k z.2).1 - z.1, (k z.2).2) := by
    intro z hz
    rw [hΨb hz, hkdef]
    exact ch.diff_pair (hsph z hz).1 z.2
  obtain ⟨h₂, hh₂c, hh₂0, hh₂b, hh₂le, hh₂lt, hagD⟩ := exists_agreeAlong_diff hFr hc hqc
    (g := fun s => (k s).1) (h := fun s => (k s).2)
    (continuous_fst.comp_continuousOn hk) (continuous_snd.comp_continuousOn hk) hh0 hg1
    (fun s hs => (norm_snd_le _).trans (hkle s (sphere_subset_closedBall hs))) hΘc hΘZ hΘb
  -- the homotopy of the moving ball, in the chart
  obtain ⟨kt, hkt⟩ : ∃ kt : ℝ → (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ),
      ∀ t s, kt t s = ((k s).1, (1 - t) • (k s).2 + t • h₂ s) := ⟨_, fun _ _ => rfl⟩
  have hktc : ContinuousOn (fun w : ℝ × (Fin q → ℝ) => kt w.1 w.2) (univ ×ˢ Cube q) := by
    have hk' : ContinuousOn (fun w : ℝ × (Fin q → ℝ) => k w.2) (univ ×ˢ Cube q) :=
      hk.comp continuous_snd.continuousOn fun w hw => hw.2
    have hh₂' : ContinuousOn (fun w : ℝ × (Fin q → ℝ) => h₂ w.2) (univ ×ˢ Cube q) :=
      hh₂c.comp continuous_snd.continuousOn fun w hw => hw.2
    have t1 : ContinuousOn (fun w : ℝ × (Fin q → ℝ) => (1 - w.1) • (k w.2).2)
        (univ ×ˢ Cube q) :=
      (continuous_const.sub continuous_fst).continuousOn.smul
        (continuous_snd.comp_continuousOn hk')
    have t2 : ContinuousOn (fun w : ℝ × (Fin q → ℝ) => w.1 • h₂ w.2) (univ ×ˢ Cube q) :=
      continuous_fst.continuousOn.smul hh₂'
    exact ((continuous_fst.comp_continuousOn hk').prodMk (t1.add t2)).congr
      fun w _ => hkt w.1 w.2
  have hkt0 : ∀ s, kt 0 s = k s := fun s => by simp [hkt]
  have hkt1 : ∀ s, kt 1 s = ((k s).1, h₂ s) := fun s => by simp [hkt]
  have hkt_bd : ∀ t, ∀ s ∈ CubeBd q, kt t s = k s := by
    intro t s hs
    have := hh₂b hs
    simp only at this
    rw [hkt, this, ← add_smul, sub_add_cancel, one_smul]
  have hconv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (u v : Fin c → ℝ) (m : ℝ), ‖u‖ ≤ m → ‖v‖ ≤ m →
      ‖(1 - t) • u + t • v‖ ≤ m := by
    intro t ht u v m hu hv
    have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    calc ‖(1 - t) • u + t • v‖ ≤ ‖(1 - t) • u‖ + ‖t • v‖ := norm_add_le _ _
      _ = (1 - t) * ‖u‖ + t * ‖v‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht1,
            abs_of_nonneg ht.1]
      _ ≤ (1 - t) * m + t * m := by gcongr; exact ht.1
      _ = m := by ring
  have hkt_mem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Cube q,
      kt t s ∈ closedBall (0 : (Fin p → ℝ) × (Fin c → ℝ)) 1 := by
    intro t ht s hs
    rw [mem_closedBall_zero_iff, hkt, Prod.norm_def]
    exact max_le ((norm_fst_le (k s)).trans (hkle s hs))
      (hconv t ht _ _ 1 ((norm_snd_le (k s)).trans (hkle s hs)) (hh₂le s hs))
  have hkt_lt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Cube q, s ∉ CubeBd q → ‖kt t s‖ < 1 := by
    intro t ht s hs hsb
    rw [hkt, Prod.norm_def]
    refine max_lt (hg1 s hs hsb) (lt_of_le_of_lt (hconv t ht _ _ _ (le_max_left _ _)
      (le_max_right _ _)) (max_lt ((norm_snd_le (k s)).trans_lt (hklt s hs hsb)) (hh₂lt s hs hsb)))
  obtain ⟨F, hF⟩ : ∃ F : ℝ → (Fin q → ℝ) → Fin (p + c) → ℝ, ∀ t s, F t s = ch.back (kt t s) :=
    ⟨_, fun _ _ => rfl⟩
  have hFprop : ∀ t ∈ Icc (0 : ℝ) 1, IsProperMap (F t) := by
    intro t ht
    refine ⟨?_, fun s hs => ?_, fun s hs => ?_⟩
    · refine (ch.continuousOn_back.comp (hktc.comp (f := fun s => (t, s))
        (Continuous.continuousOn (by fun_prop)) fun s hs => ⟨mem_univ _, hs⟩)
        fun s hs => hkt_mem t ht s hs).congr fun s _ => hF t s
    · rw [hF]
      exact Chart.back_mem_cube (hkt_mem t ht s hs)
    · rw [hF, Chart.back_mem_cubeBd_iff (hkt_mem t ht s hs)]
      constructor
      · intro h1
        by_contra hb
        exact (hkt_lt t ht s hs hb).ne h1
      · intro hb
        rw [hkt_bd t s hb]
        exact hkone s hs hb
  have hFbd : ∀ t, EqOn (F t) F₁ (CubeBd q) := fun t s hs => by
    rw [hF, hkt_bd t s hs]
    exact hkback s (sphere_subset_closedBall hs)
  have hF0 : EqOn (F 0) F₁ (Cube q) := fun s hs => by
    rw [hF, hkt0]
    exact hkback s hs
  have hF1 : Disjoint2 F₀ (F 1) := by
    intro x hx s hs
    rw [hF]
    refine Chart.F₀_ne_back hx (hkt_mem 1 ⟨zero_le_one, le_rfl⟩ s hs) ?_
    rw [hkt1]
    exact hh₂0 hs
  have hFc : ContinuousOn (fun z : ℝ × (Fin q → ℝ) => F z.1 z.2) (Icc 0 1 ×ˢ Cube q) :=
    (ch.continuousOn_back.comp (hktc.mono (prod_mono (subset_univ _) subset_rfl))
      fun z hz => hkt_mem z.1 hz.1 z.2 hz.2).congr fun z _ => hF z.1 z.2
  refine ⟨F, hFc, fun t ht => ⟨hFprop t ht, hFbd t⟩, hF0, hF1, ?_⟩
  -- the family of boundary homotopies: straightening `((x, 0), kt t s)` for time `l`
  have hx0 : ∀ x ∈ Cube p, ((x, 0) : (Fin p → ℝ) × (Fin c → ℝ)) ∈ closedBall 0 1 := by
    intro x hx
    rw [mem_closedBall_zero_iff, Prod.norm_def, norm_zero]
    exact max_le (mem_closedBall_zero_iff.1 hx) zero_le_one
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere (0 : (Fin p → ℝ) × (Fin q → ℝ)) 1,
      ((z.1, 0) : (Fin p → ℝ) × (Fin c → ℝ)) ≠ kt t z.2 := by
    intro t ht z hz heq
    have hv : z.2 ∈ CubeBd q → (kt t z.2).2 ≠ 0 := fun hs => by
      rw [hkt_bd t z.2 hs]
      exact hh0 (hsph z hz).2
    refine shear_ne_zero (c := c) (σ := 1) ⟨zero_le_one, le_rfl⟩ hg1 (x := z.1) (s := z.2) hz hv
      ?_
    have h1 : (kt t z.2).1 = z.1 := by rw [← heq]
    rw [hkt] at h1
    show ((1 : ℝ) • (k z.2).1 - z.1, (kt t z.2).2) = 0
    rw [one_smul, h1, sub_self, ← heq]
    simp
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : ℝ × ℝ → (Fin p → ℝ) × (Fin q → ℝ) →
      (Fin (p + c) → ℝ) × (Fin (p + c) → ℝ),
      ∀ v z, Ω v z = ch.sp v.1 ((z.1, 0), kt v.2 z.2) := ⟨_, fun _ _ => rfl⟩
  have hODB : ∀ v ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ z ∈ sphere (0 : (Fin p → ℝ) × (Fin q → ℝ)) 1,
      ((((z.1, 0) : (Fin p → ℝ) × (Fin c → ℝ)), kt v.2 z.2)) ∈ OffDiagBall _ :=
    fun v hv z hz => ⟨hx0 z.1 (hsph z hz).1, hkt_mem v.2 hv.2 z.2 (hsph z hz).2, hne v.2 hv.2 z hz⟩
  have hΩc : ContinuousOn (fun w : (ℝ × ℝ) × ((Fin p → ℝ) × (Fin q → ℝ)) => Ω w.1 w.2)
      ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ sphere 0 1) := by
    have hin : ContinuousOn (fun w : (ℝ × ℝ) × ((Fin p → ℝ) × (Fin q → ℝ)) =>
        (w.1.1, ((((w.2.1, 0) : (Fin p → ℝ) × (Fin c → ℝ))), kt w.1.2 w.2.2)))
        ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ sphere 0 1) := by
      refine (continuous_fst.comp continuous_fst).continuousOn.prodMk
        (ContinuousOn.prodMk (Continuous.continuousOn (by fun_prop)) ?_)
      exact hktc.comp (f := fun w : (ℝ × ℝ) × ((Fin p → ℝ) × (Fin q → ℝ)) => (w.1.2, w.2.2))
        (Continuous.continuousOn (by fun_prop)) fun w hw => ⟨mem_univ _, (hsph _ hw.2).2⟩
    exact (ch.continuousOn_sp.comp hin fun w hw => ⟨hw.1.1, hODB w.1 hw.1 w.2 hw.2⟩).congr
      fun w _ => hΩ w.1 w.2
  have hΩZ : ∀ v ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      MapsTo (Ω v) (sphere 0 1) (OffDiag2 (Cube (p + c))) := fun v hv z hz => by
    rw [hΩ]
    exact ch.sp_mem hv.1 (hODB v hv z hz)
  -- C1: straighten `Ψ` in the chart
  obtain ⟨mp, hmp⟩ : ∃ mp : (Fin p → ℝ) × (Fin q → ℝ) →
      ((Fin p → ℝ) × (Fin c → ℝ)) × ((Fin p → ℝ) × (Fin c → ℝ)),
      ∀ z, mp z = (split (ch.H (Ψ z).1), split (ch.H (Ψ z).2)) := ⟨_, fun _ => rfl⟩
  have hmpm : ∀ z ∈ closedBall (0 : (Fin p → ℝ) × (Fin q → ℝ)) 1, mp z ∈ OffDiagBall _ := by
    intro z hz
    rw [hmp]
    refine ⟨ch.split_H_mem (hΨZ hz).1, ch.split_H_mem (hΨZ hz).2.1, fun h => ?_⟩
    apply ch.diff_ne_zero (hΨZ hz)
    simp only at h
    simp only [Chart.diff, h, sub_self]
  have hmpc : ContinuousOn mp (closedBall 0 1) := by
    have a1 : ContinuousOn (fun z => split (ch.H (Ψ z).1)) (closedBall 0 1) :=
      continuous_split.comp_continuousOn (ch.continuousOn_H.comp
        (continuous_fst.comp_continuousOn hΨc) fun z hz => (hΨZ hz).1)
    have a2 : ContinuousOn (fun z => split (ch.H (Ψ z).2)) (closedBall 0 1) :=
      continuous_split.comp_continuousOn (ch.continuousOn_H.comp
        (continuous_snd.comp_continuousOn hΨc) fun z hz => (hΨZ hz).2.1)
    exact (a1.prodMk a2).congr fun z _ => hmp z
  have hYc : ContinuousOn (fun w : ℝ × ((Fin p → ℝ) × (Fin q → ℝ)) => ch.sp w.1 (mp w.2))
      (Icc 0 1 ×ˢ closedBall 0 1) :=
    ch.continuousOn_sp.comp (f := fun w : ℝ × ((Fin p → ℝ) × (Fin q → ℝ)) => (w.1, mp w.2))
      (continuous_fst.continuousOn.prodMk (hmpc.comp continuous_snd.continuousOn
        fun w hw => hw.2)) fun w hw => ⟨hw.1, hmpm w.2 hw.2⟩
  have C1 := AgreeAlong.of_homotopy (Z := OffDiag2 (Cube (p + c)))
    (G := fun (l : ℝ) (z : (Fin p → ℝ) × (Fin q → ℝ)) => ch.sp l (mp z)) hYc
    fun l hl z hz => ch.sp_mem hl (hmpm z hz)
  have T1 : AgreeAlong (OffDiag2 (Cube (p + c))) Ψ (fun z => ch.rho (ch.diff (Ψ z)))
      (fun t => Ω ((fun l : ℝ => (l, (0 : ℝ))) t)) := by
    refine C1.congr (fun z hz => ?_) (fun z hz => ?_) fun t ht z hz => ?_
    · show ch.sp 0 (mp z) = Ψ z
      rw [ch.sp_zero, hmp]
      simp only
      rw [ch.back_split (hΨZ hz).1, ch.back_split (hΨZ hz).2.1]
    · show ch.sp 1 (mp z) = ch.rho (ch.diff (Ψ z))
      rw [ch.sp_one, hmp]
      rfl
    · show ch.sp t (mp z) = Ω (t, 0) z
      rw [hΩ, hmp, hΨb hz, hkt0, hkdef]
      simp only [pair, ch.apply_F₀ z.1 (hsph z hz).1, split_append]
      rfl
  -- C2: the difference stage, pushed forward by `ρ`
  have C2 := hagD.map ch.continuousOn_rho ch.mapsTo_rho
  have T2 : AgreeAlong (OffDiag2 (Cube (p + c))) (fun z => ch.rho (ch.diff (Ψ z)))
      (fun z => ch.rho ((k z.2).1 - z.1, h₂ z.2))
      (fun t => Ω ((fun t : ℝ => ((1 : ℝ), t)) t)) := by
    refine C2.congr (fun z _ => rfl) (fun z _ => rfl) fun t ht z hz => ?_
    have e : kt t z.2 - (z.1, 0) = ((k z.2).1 - z.1, (1 - t) • (k z.2).2 + t • h₂ z.2) := by
      rw [hkt]
      ext <;> simp
    simp only [hΩ, ch.sp_one, Function.comp_apply, e]
  -- C3: straighten back to `pair F₀ (F 1)`
  have hODB1 : ∀ z ∈ closedBall (0 : (Fin p → ℝ) × (Fin q → ℝ)) 1,
      ((((z.1, 0) : (Fin p → ℝ) × (Fin c → ℝ)), kt 1 z.2)) ∈ OffDiagBall _ := by
    intro z hz
    refine ⟨hx0 z.1 (hball z hz).1, hkt_mem 1 ⟨zero_le_one, le_rfl⟩ z.2 (hball z hz).2,
      fun h => ?_⟩
    have := congrArg Prod.snd h
    rw [hkt1] at this
    exact hh₂0 (hball z hz).2 this.symm
  have hY'c : ContinuousOn (fun w : ℝ × ((Fin p → ℝ) × (Fin q → ℝ)) =>
      ch.sp (1 - w.1) ((w.2.1, 0), kt 1 w.2.2)) (Icc 0 1 ×ˢ closedBall 0 1) := by
    have hk1 : ContinuousOn (fun w : ℝ × ((Fin p → ℝ) × (Fin q → ℝ)) => kt 1 w.2.2)
        (Icc 0 1 ×ˢ closedBall 0 1) :=
      hktc.comp (f := fun w : ℝ × ((Fin p → ℝ) × (Fin q → ℝ)) => ((1 : ℝ), w.2.2))
        (Continuous.continuousOn (by fun_prop)) fun w hw => ⟨mem_univ _, (hball _ hw.2).2⟩
    exact ch.continuousOn_sp.comp (f := fun w : ℝ × ((Fin p → ℝ) × (Fin q → ℝ)) =>
      (1 - w.1, (((w.2.1, 0) : (Fin p → ℝ) × (Fin c → ℝ)), kt 1 w.2.2)))
      ((Continuous.continuousOn (by fun_prop)).prodMk
        ((Continuous.continuousOn (by fun_prop)).prodMk hk1))
      fun w hw => ⟨⟨by linarith [hw.1.2], by linarith [hw.1.1]⟩, hODB1 w.2 hw.2⟩
  have C3 := AgreeAlong.of_homotopy (Z := OffDiag2 (Cube (p + c)))
    (G := fun (l : ℝ) (z : (Fin p → ℝ) × (Fin q → ℝ)) => ch.sp (1 - l) ((z.1, 0), kt 1 z.2))
    hY'c
    fun l hl z hz => by
      have hl' : 1 - l ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hl.2], by linarith [hl.1]⟩
      exact ch.sp_mem hl' (hODB1 z hz)
  have T3 : AgreeAlong (OffDiag2 (Cube (p + c))) (fun z => ch.rho ((k z.2).1 - z.1, h₂ z.2))
      (pair F₀ (F 1)) (fun t => Ω ((fun l : ℝ => (1 - l, (1 : ℝ))) t)) := by
    refine C3.congr (fun z hz => ?_) (fun z hz => ?_) fun t ht z hz => ?_
    · have e : kt 1 z.2 - (z.1, 0) = ((k z.2).1 - z.1, h₂ z.2) := by
        rw [hkt1]
        ext <;> simp
      simp only [sub_zero, ch.sp_one, e]
    · show ch.sp (1 - 1) ((z.1, 0), kt 1 z.2) = pair F₀ (F 1) z
      rw [sub_self, ch.sp_zero]
      simp only [pair, hF, ch.back_zero (hball z hz).1]
    · show ch.sp (1 - t) ((z.1, 0), kt 1 z.2) = Ω (1 - t, 1) z
      rw [hΩ]
  -- concatenate, then move the boundary path to `t ↦ (0, t)`
  have T : AgreeAlong (OffDiag2 (Cube (p + c))) Ψ (pair F₀ (F 1))
      (fun t => Ω (pconcat (pconcat (fun l : ℝ => (l, (0 : ℝ))) fun t : ℝ => ((1 : ℝ), t))
        (fun l : ℝ => (1 - l, (1 : ℝ))) t)) := by
    rw [comp_pconcat Ω (pconcat (fun l : ℝ => (l, (0 : ℝ))) fun t : ℝ => ((1 : ℝ), t))
      (fun l : ℝ => (1 - l, (1 : ℝ))),
      comp_pconcat Ω (fun l : ℝ => (l, (0 : ℝ))) fun t : ℝ => ((1 : ℝ), t)]
    exact (T1.trans T2).trans T3
  have hP : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := (convex_Icc 0 1).prod (convex_Icc 0 1)
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hγc : ContinuousOn (pconcat (pconcat (fun l : ℝ => (l, (0 : ℝ))) fun t : ℝ => ((1 : ℝ), t))
      (fun l : ℝ => (1 - l, (1 : ℝ)))) (Icc 0 1) :=
    continuousOn_pconcat (continuousOn_pconcat (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) rfl) (Continuous.continuousOn (by fun_prop))
      (by rw [pconcat_one]; simp)
  have hγP : MapsTo (pconcat (pconcat (fun l : ℝ => (l, (0 : ℝ))) fun t : ℝ => ((1 : ℝ), t))
      (fun l : ℝ => (1 - l, (1 : ℝ)))) (Icc 0 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    mapsTo_pconcat (mapsTo_pconcat (fun l hl => ⟨hl, hI0⟩) fun t ht => ⟨hI1, ht⟩)
      fun l hl => ⟨⟨by linarith [hl.2], by linarith [hl.1]⟩, hI1⟩
  have T' := AgreeAlong.congr_path (Ω := Ω) (γ' := fun t : ℝ => ((0 : ℝ), t)) hP hΩc hΩZ hγc
    (Continuous.continuousOn (by fun_prop)) hγP (fun t ht => ⟨hI0, ht⟩)
    (by rw [pconcat_zero, pconcat_zero]) (by rw [pconcat_one]; simp) T
  refine T'.congr (fun z _ => rfl) (fun z _ => rfl) fun t ht z hz => ?_
  show Ω (0, t) z = pair F₀ (F t) z
  rw [hΩ]
  simp only [ch.sp_zero, pair, hF, ch.back_zero (hsph z hz).1]

end R2

end TopComb.MW
