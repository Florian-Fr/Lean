module

public import TopComb.MW.L4.LemmaY

@[expose] public section

/-!
# Product desuspension, injective form (`TopComb.MW.L4.PDrInjStmt`)

`TopComb.MW.L4.pdrInjStmt : PDrInjStmt`, unconditionally (Freudenthal injectivity in product form is
proved, `TopComb.MW.R2.frInjProdStmt`).

## Proof

Write `q = q₀ + 1`; the moving sheets are `(tᵢ, uᵢ) ↦ (gᵢ tᵢ, uᵢ)` and the fixed one `v ↦ (v, 0)`.
1. **Differences.** The linear map `T` sends a configuration `y` of `q + 1` points of `ℝ^{s+c}`
   (with `Aᵢ = split (yᵢ − y_last) = (aᵢ, bᵢ)`) to `((a_l, −b), (a_j − a_l)_{j<q₀})`, `l` the last
   moving index. `T y = 0` only on the diagonal. On the configuration `prodPt g`, `T` gives
   `((g_l t_l − v, −u), Φ t)` with `Φ = diffs ∘ tup g` the `q`-point difference map of `g`.
2. **Shear** (blockwise): `((σ g_l t_l − v, −u), Φ t)`, `σ ∈ [0,1]`, avoids `0` on the
   boundary sphere; homotopy extension moves the extension `T ∘ G` to one that is
   `(−(v, u), Φ t)` on the sphere: the product form.
3. **Desuspend** by Freudenthal injectivity (`TopComb.MW.L4.frInj_transport`, after flattening the
   coordinates): `Φ|∂` extends over `CubeProd m` into `ℝ^{q₀ s} − 0`.
4. **Lemma Y_r** (`TopComb.MW.L4.exists_offDiag_of_diffs`): back from differences to configurations.
-/

noncomputable section

open Set Metric

namespace TopComb.MW.L4

open TopComb.MW.R2 (append split)

variable {q₀ s c : ℕ} {m : Fin (q₀ + 1) → ℕ}

/-- The difference map of the `q₀ + 2` sheets, in the coordinates of the product form:
`((a_l, −b), (a_j − a_l)_j)` with `(aᵢ, bᵢ) = split (yᵢ − y_last)`. -/
def pdT (y : Fin (q₀ + 2) → Fin (s + c) → ℝ) :
    ((Fin s → ℝ) × (Fin (q₀ + 1) → Fin c → ℝ)) × (Fin q₀ → Fin s → ℝ) :=
  (((split (y (Fin.last q₀).castSucc - y (Fin.last (q₀ + 1)))).1,
      fun i => -(split (y i.castSucc - y (Fin.last (q₀ + 1)))).2),
    fun j => (split (y j.castSucc.castSucc - y (Fin.last (q₀ + 1)))).1 -
      (split (y (Fin.last q₀).castSucc - y (Fin.last (q₀ + 1)))).1)

theorem continuous_pdT : Continuous (pdT : (Fin (q₀ + 2) → Fin (s + c) → ℝ) → _) := by
  have hA : ∀ i : Fin (q₀ + 2),
      Continuous fun y : Fin (q₀ + 2) → Fin (s + c) → ℝ => split (y i - y (Fin.last (q₀ + 1))) :=
    fun i => R2.continuous_split.comp ((continuous_apply i).sub (continuous_apply _))
  refine Continuous.prodMk (Continuous.prodMk (continuous_fst.comp (hA _))
    (continuous_pi fun i => (continuous_snd.comp (hA _)).neg))
    (continuous_pi fun j => (continuous_fst.comp (hA _)).sub (continuous_fst.comp (hA _)))

theorem split_eq_zero {p c : ℕ} {z : Fin (p + c) → ℝ} (h : split z = 0) : z = 0 := by
  rw [← norm_eq_zero, ← R2.norm_split, h, norm_zero]

/-- `T y = 0` only on the diagonal. -/
theorem pdT_ne_zero {B : Set (Fin (s + c) → ℝ)} {y : Fin (q₀ + 2) → Fin (s + c) → ℝ}
    (hy : y ∈ OffDiag (q₀ + 2) (s + c) B) : pdT y ≠ 0 := by
  intro h0
  have h1 : (split (y (Fin.last q₀).castSucc - y (Fin.last (q₀ + 1)))).1 = 0 :=
    congrArg (fun w => w.1.1) h0
  have h2 : ∀ i : Fin (q₀ + 1), (split (y i.castSucc - y (Fin.last (q₀ + 1)))).2 = 0 := fun i =>
    neg_eq_zero.1 (congrFun (congrArg (fun w => w.1.2) h0) i)
  have h3 : ∀ j : Fin q₀, (split (y j.castSucc.castSucc - y (Fin.last (q₀ + 1)))).1 = 0 :=
    fun j => by
      have := congrFun (congrArg (fun w => w.2) h0) j
      simp only [pdT, Prod.snd_zero, Pi.zero_apply] at this
      rw [sub_eq_zero, h1] at this
      exact this
  have hall : ∀ i : Fin (q₀ + 1), y i.castSucc = y (Fin.last (q₀ + 1)) := by
    intro i
    refine sub_eq_zero.1 (split_eq_zero (Prod.ext ?_ (h2 i)))
    induction i using Fin.lastCases with
    | last => exact h1
    | cast j => exact h3 j
  have hall' : ∀ i : Fin (q₀ + 2), y i = y (Fin.last (q₀ + 1)) := by
    intro i
    induction i using Fin.lastCases with
    | last => rfl
    | cast i => exact hall i
  obtain ⟨-, i, j, hij⟩ := hy
  exact hij ((hall' i).trans (hall' j).symm)

/-- `T` on the product configuration. -/
theorem pdT_prodPt (g : CubeFamily (q₀ + 1) s m) (t : CubeSp m) (u : Fin (q₀ + 1) → Fin c → ℝ)
    (v : Fin s → ℝ) :
    pdT (prodPt g ((t, u), v)) =
      ((g (Fin.last q₀) (t (Fin.last q₀)) - v, -u), diffs (tup g t)) := by
  have hA : ∀ i : Fin (q₀ + 1),
      split (prodPt g ((t, u), v) i.castSucc - prodPt g ((t, u), v) (Fin.last (q₀ + 1))) =
        (g i (t i) - v, u i) := fun i => by
    simp only [prodPt, Fin.lastCases_castSucc, Fin.lastCases_last]
    rw [← R2.append_sub, R2.split_append, sub_zero]
  simp only [pdT, hA]
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · funext i
    rfl
  · funext j
    simp only [diffs, tup]
    abel

/-- **The shear** (Lemma D, blockwise): on the boundary sphere,
`((σ g_l t_l − v, −u), Φ t) ≠ 0` for `σ ∈ [0, 1]`. -/
theorem pd_shear_ne_zero {g : CubeFamily (q₀ + 1) s m} (hg : IsProperFamily g)
    (hgb : MapsTo (tup g) (CubeProdBd m) (OffDiag (q₀ + 1) s (Cube s))) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1)
    {z : ((Fin s → ℝ) × (Fin (q₀ + 1) → Fin c → ℝ)) × CubeSp m}
    (hz : z ∈ sphere (0 : ((Fin s → ℝ) × (Fin (q₀ + 1) → Fin c → ℝ)) × CubeSp m) 1) :
    (((σ • g (Fin.last q₀) (z.2 (Fin.last q₀)) - z.1.1, -z.1.2), diffs (tup g z.2)) :
      ((Fin s → ℝ) × (Fin (q₀ + 1) → Fin c → ℝ)) × (Fin q₀ → Fin s → ℝ)) ≠ 0 := by
  intro h0
  have e1 : σ • g (Fin.last q₀) (z.2 (Fin.last q₀)) - z.1.1 = 0 := congrArg (fun w => w.1.1) h0
  have e2 : -z.1.2 = 0 := congrArg (fun w => w.1.2) h0
  have e3 : diffs (tup g z.2) = 0 := congrArg (fun w => w.2) h0
  rw [neg_eq_zero] at e2
  have hn : max (max ‖z.1.1‖ ‖z.1.2‖) ‖z.2‖ = 1 := by
    rw [← Prod.norm_def, ← Prod.norm_def]
    exact mem_sphere_zero_iff_norm.1 hz
  have ht1 : ‖z.2‖ ≤ 1 := hn ▸ le_max_right _ _
  -- `t` is not on the boundary
  have htb : z.2 ∉ CubeProdBd m := fun hb =>
    (mem_offDiag_iff.1 (hgb hb)).2 e3
  have ht : ‖z.2‖ < 1 := lt_of_le_of_ne ht1 fun h => htb (mem_sphere_zero_iff_norm.2 h)
  -- so `‖v‖ = 1`
  have hv : ‖z.1.1‖ = 1 := by
    rw [e2, norm_zero, max_eq_left (norm_nonneg _)] at hn
    rcases le_total ‖z.1.1‖ ‖z.2‖ with h' | h'
    · rw [max_eq_right h'] at hn; linarith
    · rwa [max_eq_left h'] at hn
  -- `v = σ g_l t_l` forces `g_l t_l` on the boundary
  have htl : z.2 (Fin.last q₀) ∈ Cube (m (Fin.last q₀)) :=
    mem_closedBall_zero_iff.2 ((norm_le_pi_norm z.2 _).trans ht1)
  have hgl : ‖g (Fin.last q₀) (z.2 (Fin.last q₀))‖ ≤ 1 :=
    mem_closedBall_zero_iff.1 ((hg _).2.1 htl)
  have hvσ : z.1.1 = σ • g (Fin.last q₀) (z.2 (Fin.last q₀)) := (sub_eq_zero.1 e1).symm
  have hg1 : ‖g (Fin.last q₀) (z.2 (Fin.last q₀))‖ = 1 := by
    rw [hvσ, norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ.1] at hv
    nlinarith [hσ.2, norm_nonneg (g (Fin.last q₀) (z.2 (Fin.last q₀)))]
  have hts := ((hg _).2.2 _ htl).1 (mem_sphere_zero_iff_norm.2 hg1)
  have := (norm_le_pi_norm z.2 (Fin.last q₀)).trans_lt ht
  rw [mem_sphere_zero_iff_norm.1 hts] at this
  exact lt_irrefl _ this

/-- **PDr, injective form** (C5). -/
theorem pdrInjStmt : PDrInjStmt := by
  intro q s c m g hq hc hcs hW hg hgb hG
  obtain ⟨q₀, rfl⟩ : ∃ q₀, q = q₀ + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hcs hW
  obtain ⟨G, hGc, hGm, hGb⟩ := hG
  -- the spaces
  let R : ((Fin s → ℝ) × (Fin (q₀ + 1) → Fin c → ℝ)) × CubeSp m →
      (CubeSp m × (Fin (q₀ + 1) → Fin c → ℝ)) × (Fin s → ℝ) :=
    fun z => ((z.2, z.1.2), z.1.1)
  have hRn : ∀ z, ‖R z‖ = ‖z‖ := fun z => by
    simp only [R, Prod.norm_def]
    ac_rfl
  have hRc : Continuous R := by fun_prop
  have hRb : MapsTo R (closedBall 0 1) (closedBall 0 1) := fun z hz => by
    rw [mem_closedBall_zero_iff, hRn]; exact mem_closedBall_zero_iff.1 hz
  have hRs : MapsTo R (sphere 0 1) (sphere 0 1) := fun z hz => by
    rw [mem_sphere_zero_iff_norm, hRn]; exact mem_sphere_zero_iff_norm.1 hz
  -- step 1: differences
  set E1 := fun z => pdT (G (R z)) with hE1
  have hE1c : ContinuousOn E1 (closedBall 0 1) :=
    continuous_pdT.comp_continuousOn (hGc.comp hRc.continuousOn hRb)
  have hE1m : MapsTo E1 (closedBall 0 1) {0}ᶜ := fun z hz => pdT_ne_zero (hGm (hRb hz))
  -- step 2: the shear
  have htc : ContinuousOn (tup g) (CubeProd m) := continuousOn_pi.2 fun i =>
    (hg i).1.comp (continuous_apply i).continuousOn fun t ht =>
      mem_closedBall_zero_iff.2 ((norm_le_pi_norm t i).trans (mem_closedBall_zero_iff.1 ht))
  set B : ℝ → ((Fin s → ℝ) × (Fin (q₀ + 1) → Fin c → ℝ)) × CubeSp m →
      ((Fin s → ℝ) × (Fin (q₀ + 1) → Fin c → ℝ)) × (Fin q₀ → Fin s → ℝ) :=
    fun σ z => (((1 - σ) • g (Fin.last q₀) (z.2 (Fin.last q₀)) - z.1.1, -z.1.2),
      diffs (tup g z.2)) with hB
  have hsph2 : ∀ p : ℝ × (((Fin s → ℝ) × (Fin (q₀ + 1) → Fin c → ℝ)) × CubeSp m),
      p ∈ Icc (0 : ℝ) 1 ×ˢ sphere 0 1 → p.2.2 ∈ CubeProd m := fun p hp => by
    have := mem_sphere_zero_iff_norm.1 hp.2
    rw [Prod.norm_def] at this
    exact mem_closedBall_zero_iff.2 (this ▸ le_max_right _ _)
  have hBc : ContinuousOn (fun p : ℝ × (((Fin s → ℝ) × (Fin (q₀ + 1) → Fin c → ℝ)) × CubeSp m) =>
      B p.1 p.2) (Icc 0 1 ×ˢ sphere 0 1) := by
    have hT : ContinuousOn (fun p : ℝ × (((Fin s → ℝ) × (Fin (q₀ + 1) → Fin c → ℝ)) × CubeSp m) =>
        tup g p.2.2) (Icc 0 1 ×ˢ sphere 0 1) :=
      htc.comp (continuous_snd.comp continuous_snd).continuousOn hsph2
    have hl : ContinuousOn
        (fun p : ℝ × (((Fin s → ℝ) × (Fin (q₀ + 1) → Fin c → ℝ)) × CubeSp m) =>
          g (Fin.last q₀) (p.2.2 (Fin.last q₀))) (Icc 0 1 ×ˢ sphere 0 1) :=
      (continuous_apply (Fin.last q₀)).comp_continuousOn hT
    have t1 : ContinuousOn
        (fun p : ℝ × (((Fin s → ℝ) × (Fin (q₀ + 1) → Fin c → ℝ)) × CubeSp m) =>
          (1 - p.1) • g (Fin.last q₀) (p.2.2 (Fin.last q₀))) (Icc 0 1 ×ˢ sphere 0 1) :=
      (continuous_const.sub continuous_fst).continuousOn.smul hl
    refine ContinuousOn.prodMk (ContinuousOn.prodMk (t1.sub (Continuous.continuousOn
      (by fun_prop))) (Continuous.continuousOn (by fun_prop)))
      (continuous_diffs.comp_continuousOn hT)
  have hBm : ∀ σ ∈ Icc (0 : ℝ) 1, MapsTo (B σ) (sphere 0 1) {0}ᶜ := fun σ hσ z hz =>
    pd_shear_ne_zero hg hgb ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ hz
  have hB0 : EqOn (B 0) E1 (sphere 0 1) := fun z hz => by
    simp only [hB, hE1, hGb (hRs hz), R, sub_zero, one_smul]
    rw [pdT_prodPt]
  obtain ⟨E', hE'c, hE'm, -, hE'b⟩ := R2.exists_hep_ball hE1c hE1m hBc hBm hB0
  -- step 3: desuspend
  have hΦc : ContinuousOn (fun t => diffs (tup g t)) (closedBall (0 : CubeSp m) 1) :=
    continuous_diffs.comp_continuousOn htc
  have hΦ0 : ∀ t ∈ sphere (0 : CubeSp m) 1, diffs (tup g t) ≠ 0 := fun t ht =>
    (mem_offDiag_iff.1 (hgb ht)).2
  have hrank : Module.finrank ℝ (Fin q₀ → Fin s → ℝ) = Module.finrank ℝ (Fin (q₀ * s) → ℝ) := by
    rw [Module.finrank_pi_fintype]
    simp
  obtain ⟨Φ', hΦ'c, hΦ'm, hΦ'b⟩ := frInj_transport
    ((prodIso (LinearIsometryEquiv.refl ℝ (Fin s → ℝ)) (flatIso fun _ : Fin (q₀ + 1) => c)).trans
      (appendIso s _)) (flatIso m) (ContinuousLinearEquiv.ofFinrankEq hrank) (c := q₀ * s) hcs hW
    hΦc hΦ0
    (hE'c.comp (f := fun z => ((1 : ℝ), z)) (Continuous.continuousOn (by fun_prop))
      fun z hz => ⟨⟨zero_le_one, le_rfl⟩, hz⟩)
    (hE'm 1 ⟨zero_le_one, le_rfl⟩) (fun z hz => by
      show E' 1 z = _
      rw [hE'b 1 ⟨zero_le_one, le_rfl⟩ hz]
      simp only [hB, sub_self, zero_smul, zero_sub]
      rfl)
  -- step 4: Lemma Y_r
  exact exists_offDiag_of_diffs (htc.mono sphere_subset_closedBall) hgb hΦ'c hΦ'm
    fun t ht => hΦ'b ht

end TopComb.MW.L4
