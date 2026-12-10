module

public import AdmissiblePrescribable.PLTop.DisjLocal
public import AdmissiblePrescribable.PLTop.DisjNbhd
public import AdmissiblePrescribable.PLTop.DisjSurgery
public import AdmissiblePrescribable.PLTop.Whitney.Proof

@[expose] public section

/-!
# The Whitney move of the last step (Thm 6.1)

In the last step (`i + 2 = r`, new face `σ_{r-1}` of the largest dimension `p = d_{r-1}`, ball
dimension `q = q_{r-2} = d - p`), `exists_whit` chooses the regular neighbourhood
`U = {h ≤ 0}` (C3(b), no probes) inside the thin neighbourhoods of `S` for the radius `ρ₁`, and
applies the Whitney move C2♭ (`whitneyCone`) to `F = g ∘ Tp` on `b_F` and
`G = δ ∘ Tm` on `b_G`, with the Whitney circle the images of the axis segments of the tubes
(`StepPre.circle_cone`):
* `F(b_F) ∩ G(b_G) = {X, Y}`: by `thin_meet` an intersection point is `ρ₁`-near `X` or `Y`, where
  `F`, `G` are affine with transverse images of complementary dimensions (`Loc`,
  `BallInv.sup_X`);
* the 2-intersection signs at `X` and `Y` are opposite: invariant 7, `exists_sheetSign_two`,
  `sheetSign_comp` (`det R± > 0`).

`Whit S ρ₁` records `h`, the thinness at `U` (including `thin_last`), and the new map `F'` on
`b_F`, equal to `F` on the frontier, into `U`, missing `G(b_G)`.
-/

noncomputable section

open Set Filter Topology Module Finset

namespace AdmissiblePrescribable

namespace DisjData

namespace StepPre

variable {r d : ℕ} {D : DisjData r d} {i : ℕ} {hi : i + 1 < r}
  {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ} {δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ}
  {wX wY : Fin (D.qq i) → ℝ} {AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ}
  (S : D.StepPre i hi g δ wX wY AX AY)

/-- The output of the Whitney move of the last step (see the module docstring). -/
structure Whit (ρ₁ : ℝ) where
  /-- The regular neighbourhood `U = {h ≤ 0}`. -/
  h : (Fin d → ℝ) → ℝ
  h_pl : TauCeti.IsPiecewiseAffineOn h univ
  U_ball : IsPLBall d {z | h z ≤ 0}
  U_int : interior {z | h z ≤ 0} = {z | h z < 0}
  disk_sub : S.disk ⊆ {z | h z < 0}
  bF : IsSubBall h S.F
  bG : IsSubBall h S.G
  /-- Thinness at `U`. -/
  thin_space : ∀ p ∈ D.K.space, h (g p) ≤ 0 →
    (∃ j : Fin r, (j : ℕ) ≤ i + 1 ∧ p ∈ upCone (D.σ j)) ∨ (∃ l, p ∈ S.ball l) ∨
      dist (g p) D.X < ρ₁ ∨ dist (g p) D.Y < ρ₁
  thin_face : ∀ p ∈ face (D.σ ⟨i + 1, hi⟩), h (g p) ≤ 0 →
    p ∈ S.Tp '' interior (unitCube _) ∨ ∃ l, p ∈ S.ball l
  thin_coin : ∀ ν, IsCell D.K D.dd ((r - 1) * d) ν → ∀ x ∈ interPts g ν, ∀ k,
    h (g (x k)) ≤ 0 → g (x k) = D.X ∨ g (x k) = D.Y
  thin_last : ∀ z, h z ≤ 0 → (∀ j : Fin r, (j : ℕ) ≤ i → ∃ p ∈ openFace (D.σ j), g p = z) →
    ∃ v ∈ unitCube (D.qq i), S.G v = z
  /-- The new map on `b_F` (C2♭). -/
  F' : (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ) → Fin d → ℝ
  F'_pl : TauCeti.IsPiecewiseAffineOn F' {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0}
  F'_frontier : ∀ u ∈ unitCube _, h (S.F u) = 0 → F' u = S.F u
  F'_maps : ∀ u ∈ unitCube _, h (S.F u) ≤ 0 → h (F' u) ≤ 0
  F'_disj : ∀ u ∈ unitCube _, h (S.F u) ≤ 0 → ∀ v ∈ unitCube (D.qq i), h (S.G v) ≤ 0 →
    F' u ≠ S.G v

/-- Injective linear maps with transverse images of complementary dimensions: the images meet
in `0`. -/
private theorem inf_eq_bot_of_sup_eq_top {p q : ℕ} {A : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ}
    {B : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ} (hA : Function.Injective A) (hB : Function.Injective B)
    (hs : LinearMap.range A ⊔ LinearMap.range B = ⊤) (hpq : p + q = d) :
    LinearMap.range A ⊓ LinearMap.range B = ⊥ := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A) (LinearMap.range B)
  rw [hs, finrank_top, LinearMap.finrank_range_of_inj hA, LinearMap.finrank_range_of_inj hB,
    finrank_fin_fun, finrank_fin_fun, finrank_fin_fun] at h
  exact Submodule.finrank_eq_zero.1 (by omega)

/-- Two affine maps through `X` whose linear parts have images meeting in `0` agree only at
`X`. -/
private theorem eq_of_inf_eq_bot {p q : ℕ} {AF : (Fin p → ℝ) →ᵃ[ℝ] Fin d → ℝ}
    {AG : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ}
    (hbot : LinearMap.range AF.linear ⊓ LinearMap.range AG.linear = ⊥) {X : Fin d → ℝ}
    {uX u : Fin p → ℝ} {vX v : Fin q → ℝ} (hF : AF uX = X) (hG : AG vX = X) (h : AF u = AG v) :
    AF u = X := by
  have hm : AF u -ᵥ X ∈ LinearMap.range AF.linear ⊓ LinearMap.range AG.linear := by
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · rw [← hF, ← AffineMap.linear_apply_vsub]
      exact LinearMap.mem_range_self _ _
    · rw [h, ← hG, ← AffineMap.linear_apply_vsub]
      exact LinearMap.mem_range_self _ _
  rwa [hbot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hm

/-- **The Whitney move of the last step**: C3(b) and C2♭ (`whitneyCone`). -/
theorem exists_whit (hg : D.StepInv i g)
    (hδ : D.BallInv i g δ wX wY AX AY) (hi2 : i + 2 = r) (L : S.Loc) :
    Nonempty (S.Whit L.ρ₁) := by
  -- the dimensions `p = d_{r-1}` and `q = q_{r-2}`, with `p + q = d`
  have hσ := D.card_σ ⟨i + 1, hi⟩
  have hlast : D.last = ⟨i + 1, hi⟩ := Fin.ext (show r - 1 = i + 1 by omega)
  have hpq : #(D.σ ⟨i + 1, hi⟩) - 1 + D.qq i = d := by
    have h := D.qq_add_dd_last
    rw [show r - 2 = i by omega, hlast] at h
    omega
  have hp2 : #(D.σ ⟨i + 1, hi⟩) - 1 + 2 ≤ d := by have := D.le_sub_two ⟨i + 1, hi⟩; omega
  have hq2 : D.qq i + 2 ≤ d := D.qq_add_two_le i (by omega)
  have hq3 : D.qq i + 3 ≤ d := by
    have h := D.three_le_dd_last
    rw [hlast] at h
    omega
  -- C3(b): the regular neighbourhood `U = {h ≤ 0}`, inside the thin neighbourhoods for `ρ₁`
  obtain ⟨h, hPL, hball, hint, hdisk, ⟨⟨⟨hTs, hTf⟩, hTc, hTm⟩, hTl⟩, hbF, hbG, -⟩ :=
    exists_regNbhd S.disk_cone (S.F_pl hg) (S.G_pl hδ) ⟨1, le_rfl, S.arc_p⟩
      ⟨1, le_rfl, S.arc_m⟩ S.arc_p_sub S.arc_m_sub (ι := Empty) (m := Empty.elim)
      (pr := fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
      ((((S.thin_space L.ρ₁ L.ρ₁_pos).and S.thin_face).and
        (S.thin_coin.and (S.thin_meet L.ρ₁ L.ρ₁_pos))).and (S.thin_last hi2))
  have hhc : Continuous h := continuousOn_univ.1 hPL.continuousOn
  have hX0 : h D.X < 0 := hdisk S.X_mem
  have hY0 : h D.Y < 0 := hdisk S.Y_mem
  -- the sheets at `X` and `Y`: by invariant 7, their signs are opposite and nonzero
  have hnilX : (List.ofFn D.JX).drop (i + 1 + 1) = [] :=
    List.drop_eq_nil_of_le (by rw [List.length_ofFn]; omega)
  have hnilY : (List.ofFn D.JY).drop (i + 1 + 1) = [] :=
    List.drop_eq_nil_of_le (by rw [List.length_ofFn]; omega)
  have eX := L.sheetSign_X
  have eY := L.sheetSign_Y
  rw [hnilX] at eX
  rw [hnilY] at eY
  have hsX : sheetSign [(⟨D.qq i, L.AGX.linear⟩ : Block d), ⟨_, L.AFX.linear⟩] ≠ 0 := by
    rw [eX]
    exact hδ.sign_ne
  have hsY : sheetSign [(⟨D.qq i, L.AGY.linear⟩ : Block d), ⟨_, L.AFY.linear⟩] ≠ 0 := by
    rw [eY]
    have := hδ.sign_eq
    have := hδ.sign_ne
    omega
  have hAFX : Function.Injective L.AFX.linear :=
    sheetSign_ne_zero_injective (b := ⟨_, L.AFX.linear⟩) hsX
      (List.mem_cons_of_mem _ List.mem_cons_self)
  have hAFY : Function.Injective L.AFY.linear :=
    sheetSign_ne_zero_injective (b := ⟨_, L.AFY.linear⟩) hsY
      (List.mem_cons_of_mem _ List.mem_cons_self)
  have hAGX : Function.Injective L.AGX.linear :=
    sheetSign_ne_zero_injective (b := ⟨_, L.AGX.linear⟩) hsX List.mem_cons_self
  have hAGY : Function.Injective L.AGY.linear :=
    sheetSign_ne_zero_injective (b := ⟨_, L.AGY.linear⟩) hsY List.mem_cons_self
  have hsupX : LinearMap.range L.AFX.linear ⊔ LinearMap.range L.AGX.linear = ⊤ := by
    rw [sup_comm]
    exact sheetSign_ne_zero_sup hsX
  have hsupY : LinearMap.range L.AFY.linear ⊔ LinearMap.range L.AGY.linear = ⊤ := by
    rw [sup_comm]
    exact sheetSign_ne_zero_sup hsY
  -- the 2-intersection signs at `X` and `Y` are opposite
  obtain ⟨c, hc, h2⟩ := exists_sheetSign_two (d := d) (#(D.σ ⟨i + 1, hi⟩) - 1) (D.qq i)
  have hsign : sign₂ L.AFX.linear L.AGX.linear = -sign₂ L.AFY.linear L.AGY.linear := by
    have hs := hδ.sign_eq
    rw [← eX, ← eY, h2, h2] at hs
    rcases hc with rfl | rfl <;> omega
  -- `F(b_F) ∩ G(b_G) = {X, Y}`: an intersection point is near `X` or `Y` (`thin_meet`), where
  -- `F` and `G` are affine with transverse images of complementary dimensions
  have hbotX := inf_eq_bot_of_sup_eq_top hAFX hAGX hsupX hpq
  have hbotY := inf_eq_bot_of_sup_eq_top hAFY hAGY hsupY hpq
  have hFG : S.F '' {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0} ∩
      S.G '' {v | v ∈ unitCube (D.qq i) ∧ h (S.G v) ≤ 0} = {D.X, D.Y} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨u, hu, rfl⟩, v, hv, hvu⟩
      have huv : S.F u = S.G v := hvu.symm
      rw [mem_insert_iff, mem_singleton_iff]
      rcases hTm u hu.1 v hv.1 huv hu.2 with hd | hd
      · have hd2 : dist (S.F u) D.X < L.ρ₂ := hd.trans L.ρ₁_lt
        have hFu : S.F u = L.AFX u := (L.F_affX u hu.1 hd2).self_of_nhds
        have hGv : S.G v = L.AGX v := (L.G_affX v hv.1 (huv ▸ hd2)).self_of_nhds
        exact Or.inl (hFu.trans (eq_of_inf_eq_bot hbotX L.AFX_uXp L.AGX_uXm
          (hFu.symm.trans (huv.trans hGv))))
      · have hd2 : dist (S.F u) D.Y < L.ρ₂ := hd.trans L.ρ₁_lt
        have hFu : S.F u = L.AFY u := (L.F_affY u hu.1 hd2).self_of_nhds
        have hGv : S.G v = L.AGY v := (L.G_affY v hv.1 (huv ▸ hd2)).self_of_nhds
        exact Or.inr (hFu.trans (eq_of_inf_eq_bot hbotY L.AFY_uYp L.AGY_uYm
          (hFu.symm.trans (huv.trans hGv))))
    · rintro _ (rfl | rfl)
      · exact ⟨⟨S.uXp, ⟨interior_subset S.uXp_mem, by rw [S.F_uXp hg]; exact hX0.le⟩,
          S.F_uXp hg⟩, S.uXm, ⟨interior_subset S.uXm_mem, by rw [S.G_uXm hδ]; exact hX0.le⟩,
          S.G_uXm hδ⟩
      · exact ⟨⟨S.uYp, ⟨interior_subset S.uYp_mem, by rw [S.F_uYp hg]; exact hY0.le⟩,
          S.F_uYp hg⟩, S.uYm, ⟨interior_subset S.uYm_mem, by rw [S.G_uYm hδ]; exact hY0.le⟩,
          S.G_uYm hδ⟩
  -- C2♭ (`whitneyCone`): the Whitney circle spans the cone `S.circle_cone` inside the disk
  have hρ₂ : 0 < L.ρ₂ := L.ρ₁_pos.trans L.ρ₁_lt
  obtain ⟨c, hc⟩ := S.circle_cone
  obtain ⟨F', hF'pl, hF'fr, hF'maps, hF'disj⟩ :=
    whitneyCone d (#(D.σ ⟨i + 1, hi⟩) - 1) (D.qq i) hp2 hpq hq3 h hPL S.F S.G (S.F_pl hg)
      S.F_injOn (S.G_pl hδ) ((S.G_injOn hδ).mono fun _ hv => hv.1) D.X D.Y D.X_ne_Y
      S.uXp S.uYp S.uXm S.uYm S.uXp_mem S.uYp_mem S.uXm_mem S.uYm_mem (S.F_uXp hg) (S.F_uYp hg)
      (S.G_uXm hδ) (S.G_uYm hδ)
      (fun u hu hFu v hv hGv huv => by
        have hm : S.F u ∈ S.F '' {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0} ∩
            S.G '' {v | v ∈ unitCube (D.qq i) ∧ h (S.G v) ≤ 0} :=
          ⟨⟨u, ⟨hu, hFu⟩, rfl⟩, v, ⟨hv, hGv⟩, huv.symm⟩
        rw [hFG] at hm
        simpa using hm)
      L.AFX L.AFY L.AGX L.AGY
      (L.F_affX _ (interior_subset S.uXp_mem) (by rw [S.F_uXp hg, dist_self]; exact hρ₂))
      (L.F_affY _ (interior_subset S.uYp_mem) (by rw [S.F_uYp hg, dist_self]; exact hρ₂))
      (L.G_affX _ (interior_subset S.uXm_mem) (by rw [S.G_uXm hδ, dist_self]; exact hρ₂))
      (L.G_affY _ (interior_subset S.uYm_mem) (by rw [S.G_uYm hδ, dist_self]; exact hρ₂))
      hsupX hsupY hsign c (hc.trans hdisk)
  exact ⟨{
    h := h
    h_pl := hPL
    U_ball := hball
    U_int := hint
    disk_sub := hdisk
    bF := hbF
    bG := hbG
    thin_space := hTs
    thin_face := hTf
    thin_coin := hTc
    thin_last := hTl
    F' := F'
    F'_pl := hF'pl
    F'_frontier := hF'fr
    F'_maps := hF'maps
    F'_disj := hF'disj }⟩

end StepPre

end DisjData

end AdmissiblePrescribable
