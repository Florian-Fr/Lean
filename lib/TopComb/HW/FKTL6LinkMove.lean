module

public import TopComb.HW.FKTL6Desusp

@[expose] public section

/-!
# The link step of Weber's disjoining move (input of Weber's Lemma 6, L6c for `r ≥ 1`)

The proof of Lemma 6 here
reduces the disjoining move for `r ≥ 1` to a statement about the join `Bd = Δ * B`
(`Δ = f₁(∂σʳ)` a PL `(r − 1)`-sphere, `B` a ball of the link sphere): the move `H` of Prop. 4,
restricted to `Q = Δ * A`, is homotopic rel `∂Q` in `Bd ∖ A_q` to a PL embedding onto `Δ * A'` for
a new proper ball `A'` of `B` with `∂A' = ∂A` missing `A_q`.

The homotopy is built on the product cube `[-1,1]ʳ × [-1,1]ʲ` (`FKTL6Desusp.lean`) and descends
to `Q` through the collapse `κ = χ ∘ suspCube r h₀`, which is injective off `‖z₁‖ = 1` and maps
`‖z₁‖ = 1` to `Δ` (`continuousOn_of_comp_image`). The end map is the join of the identity of `Δ`
with `g' ∘ a⁻¹`, PL by `isPLOn_joinMap` through `joinIntEquiv`.

* `joinModel_suspCube_eq`: `χ ∘ suspCube r h` is the join point `‖z₁‖ σ(z₁/‖z₁‖) + (1 − ‖z₁‖) b`.
* `image_joinModel_suspCube`: `χ ∘ suspCube r h` maps the product cube onto `Δ * b([-1,1]ʲ)`.
* `exists_linkMove`: **the link step**.
-/

noncomputable section

open Set Metric Filter Topology Function

namespace TopComb.HW

open IsJoinModel (jw jinv)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {u r c j : ℕ} {cB : (Fin u → ℝ) × (Fin c → ℝ) → E} {cD : (Fin r → ℝ) → E}
  {Δ B Aq : Set E}

/-- `χ ∘ suspCube r h` in join form: for `z` in the product cube and `h` into the cube with
`cB ∘ h = b`, it is `‖z₁‖ δ + (1 − ‖z₁‖) b(z₂)` for a point `δ ∈ Δ` (`cD(z₁/‖z₁‖)` if `z₁ ≠ 0`). -/
theorem joinModel_suspCube_eq (hM : IsJoinModel cB cD Δ B Aq)
    {h : (Fin j → ℝ) → (Fin u → ℝ) × (Fin c → ℝ)} {b : (Fin j → ℝ) → E}
    (hh : ∀ s ∈ MW.R2.Cube j, ‖h s‖ ≤ 1) (hb : ∀ s ∈ MW.R2.Cube j, cB (h s) = b s)
    {z : (Fin r → ℝ) × (Fin j → ℝ)} (hz : z ∈ closedBall (0 : _) 1) :
    ∃ δ ∈ Δ, joinModel cB cD (suspCube r h z) = ‖z.1‖ • δ + (1 - ‖z.1‖) • b z.2 ∧
      (z.1 ≠ 0 → δ = cD (jdir (-z.1))) := by
  have hz2 : z.2 ∈ MW.R2.Cube j := mem_closedBall_zero_iff.2 (norm_snd_le_of_mem hz)
  have he := IsJoinModel.joinModel_of_norm_le (cB := cB) (cD := cD) (suspCube r h z)
    (by rw [suspCube_w, norm_neg]; exact norm_fst_le_of_mem hz)
  have hjp : jclamp (jp (suspCube r h z)) = h z.2 := by
    rw [show jp (suspCube r h z) = h z.2 from rfl, jclamp_of_norm_le (hh _ hz2)]
  rw [hjp, hb _ hz2, suspCube_w, norm_neg] at he
  by_cases h0 : z.1 = 0
  · obtain ⟨δ, hδ⟩ := hM.Δ_ne
    refine ⟨δ, hδ, ?_, fun h' => absurd h0 h'⟩
    rw [he, h0, norm_zero]; simp
  · exact ⟨_, hM.cD_maps (jdir_mem (neg_ne_zero.2 h0)), he, fun _ => rfl⟩

/-- **`χ ∘ suspCube r h` maps the product cube onto the join `Δ * b([-1,1]ʲ)`.** -/
theorem image_joinModel_suspCube (hM : IsJoinModel cB cD Δ B Aq)
    {h : (Fin j → ℝ) → (Fin u → ℝ) × (Fin c → ℝ)} {b : (Fin j → ℝ) → E}
    (hh : ∀ s ∈ MW.R2.Cube j, ‖h s‖ ≤ 1) (hb : ∀ s ∈ MW.R2.Cube j, cB (h s) = b s) :
    (fun z => joinModel cB cD (suspCube r h z)) '' closedBall (0 : (Fin r → ℝ) × (Fin j → ℝ)) 1 =
      joinSet Δ (b '' MW.R2.Cube j) := by
  have hne : (b '' MW.R2.Cube j).Nonempty := ⟨_, 0, mem_closedBall_self zero_le_one, rfl⟩
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨δ, hδ, he, -⟩ := joinModel_suspCube_eq hM hh hb hz
    have hz2 : z.2 ∈ MW.R2.Cube j := mem_closedBall_zero_iff.2 (norm_snd_le_of_mem hz)
    have h1 := norm_fst_le_of_mem hz
    simp only
    rw [he, mem_joinSet_iff hne]
    exact Or.inr ⟨δ, hδ, b z.2, ⟨z.2, hz2, rfl⟩, 1 - ‖z.1‖,
      ⟨by linarith, by linarith [norm_nonneg z.1]⟩, by rw [sub_sub_cancel]⟩
  · intro y hy
    rw [mem_joinSet_iff hne] at hy
    rcases hy with ⟨s, hs, rfl⟩ | ⟨δ, hδ, _, ⟨s, hs, rfl⟩, t, ht, rfl⟩
    · refine ⟨(0, s), ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, Prod.norm_def, norm_zero]
        exact max_le zero_le_one (mem_closedBall_zero_iff.1 hs)
      · obtain ⟨δ, -, he, -⟩ := joinModel_suspCube_eq hM hh hb (z := ((0 : Fin r → ℝ), s))
          (by rw [mem_closedBall_zero_iff, Prod.norm_def, norm_zero]
              exact max_le zero_le_one (mem_closedBall_zero_iff.1 hs))
        simp only at he ⊢
        rw [he, norm_zero]; simp
    · obtain ⟨v, hv, rfl⟩ := hM.cD_surj hδ
      have hv1 := mem_sphere_zero_iff_norm.1 hv
      have hn : ‖(1 - t) • v‖ = 1 - t := by
        rw [norm_smul, hv1, mul_one, Real.norm_of_nonneg (by linarith [ht.2])]
      have hz : (((1 - t) • v, s) : (Fin r → ℝ) × (Fin j → ℝ)) ∈ closedBall (0 : _) 1 := by
        rw [mem_closedBall_zero_iff, Prod.norm_def, hn]
        exact max_le (by linarith [ht.1]) (mem_closedBall_zero_iff.1 hs)
      refine ⟨((1 - t) • v, s), hz, ?_⟩
      obtain ⟨δ', -, he, hδ'⟩ := joinModel_suspCube_eq hM hh hb hz
      simp only at he hδ' ⊢
      rw [he, hn]
      rcases eq_or_lt_of_le ht.2 with h1 | h1
      · rw [h1]; simp
      · have hne0 : (1 - t) • v ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hn; linarith
        rw [hδ' hne0, show -((1 - t) • v) = -((1 - t) • v) from rfl,
          jdir_smul_neg hv1 (by linarith)]
        congr 1
        ring_nf

/-- **The link step of Weber's disjoining move** (`r = k + 1 ≥ 1`). Let `Δ` be a PL `k`-sphere,
`(B, A_q)` a proper `(u + c, u)` and `(B, A)` a proper `(u + c, j)` ball pair with `∂A ∩ A_q = ∅`
and unique join coordinates in `Δ * B`. Let `H` be continuous on `Q = Δ * A` with values in
`Δ * B ∖ A_q`, mapping only points of `Δ` into `Δ`, and fixing `Δ * ∂A`. In the range `c ≥ 3`,
`j + 3 ≤ 2c`, `j + 3 ≤ u + c`, `u + 2j + 3 ≤ 2(u + c)`, `3j + 3 ≤ 2(u + c)`, there are a proper
`(u + c, j)` ball `A'` of `B` with `∂A' = ∂A` missing `A_q`, and a homotopy `K` rel `Δ * ∂A` in
`Δ * B ∖ A_q` from `H` on `Q` to a PL embedding of `Q` onto `Δ * A'`. -/
theorem exists_linkMove [FiniteDimensional ℝ E] {k u c j : ℕ} (hc : 3 ≤ c) (hjc : j + 3 ≤ 2 * c)
    (hj : j + 3 ≤ u + c) (h2 : u + 2 * j + 3 ≤ 2 * (u + c)) (h3 : 3 * j + 3 ≤ 2 * (u + c))
    {Δ B A Aq : Set E} (hΔ : IsPLSphere k Δ) (hBAq : IsProperBallPair (u + c) u B Aq)
    (hBA : IsProperBallPair (u + c) j B A) (hinj : IsJoinInj Δ B)
    (hAq : Disjoint (plBoundary j A) Aq) {H : E → E} (hHc : ContinuousOn H (joinSet Δ A))
    (hHm : MapsTo H (joinSet Δ A) (joinSet Δ B \ Aq))
    (hHΔ : ∀ y ∈ joinSet Δ A, H y ∈ Δ → y ∈ Δ)
    (hHfix : ∀ y ∈ joinSet Δ (plBoundary j A), H y = y) :
    ∃ (A' : Set E) (K : ℝ → E → E), IsProperBallPair (u + c) j B A' ∧
      plBoundary j A' = plBoundary j A ∧ Disjoint A' Aq ∧
      ContinuousOn (fun q : ℝ × E => K q.1 q.2) (Icc 0 1 ×ˢ joinSet Δ A) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, MapsTo (K t) (joinSet Δ A) (joinSet Δ B \ Aq)) ∧
      EqOn (K 0) H (joinSet Δ A) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ joinSet Δ (plBoundary j A), K t y = y) ∧
      TauCeti.IsPLOn (K 1) (joinSet Δ A) ∧ InjOn (K 1) (joinSet Δ A) ∧
      K 1 '' joinSet Δ A = joinSet Δ A' := by
  classical
  have hΔne := TopComb.IsPLSphere.nonempty hΔ
  have hΔc := TopComb.IsPLSphere.isCompact hΔ
  have hAB : A ⊆ B := hBA.1.2.2
  have hA := hBA.1.2.1
  -- the charts
  have hstd := MW.unknotBallStmt_all' u (u + c) (by omega) E B Aq hBAq
  obtain ⟨cB, cBi, hcB, hcBi, hcBm, hcBim, hcBl, hcBr, hcBq, hcBb⟩ :=
    IsStdBallPair.exists_cubeChart hstd
  have hsph : IsPLSphere k (sphere (0 : Fin (k + 1) → ℝ) 1) := by
    have := (isPLBall_closedBall (k + 1)).isPLSphere_plBoundary
    rwa [plBoundary_closedBall] at this
  obtain ⟨e₁⟩ := id hΔ
  obtain ⟨e₂⟩ := hsph
  obtain ⟨cD, cDi, hcD, -, hcDm, hcDim, hcDl, hcDr, -, -⟩ :=
    UKCollar.exists_maps' (e₂.symm.trans e₁)
  have hM : IsJoinModel cB cD Δ B Aq :=
    { cB_cont := hcB.continuousOn
      cB_maps := hcBm
      cB_inj := fun p hp p' hp' h => by rw [← hcBl hp, ← hcBl hp', h]
      cB_surj := fun y hy => ⟨cBi y, hcBim hy, hcBr hy⟩
      cB_q := hcBq
      q_sub := hBAq.1.2.2
      cD_cont := hcD.continuousOn
      cD_maps := hcDm
      cD_inj := fun v hv v' hv' h => by rw [← hcDl v hv, ← hcDl v' hv', h]
      cD_surj := fun y hy => ⟨cDi y, hcDim hy, hcDr y hy⟩
      Δ_ne := hΔne
      inj := hinj }
  obtain ⟨eA⟩ := hA
  obtain ⟨eC⟩ := isPLBall_closedBall j
  obtain ⟨a, ai, ha, haipl, ham, haim, hal, har, hae, -⟩ :=
    UKCollar.exists_maps' (eC.symm.trans eA)
  have hab : ∀ s ∈ closedBall (0 : Fin j → ℝ) 1, a s ∈ plBoundary j A ↔ s ∈ sphere 0 1 := by
    intro s hs
    rw [hae s hs, PLEquiv.image_plBoundary (isPLBall_closedBall j) _ ⟨s, hs⟩,
      plBoundary_closedBall]
  -- `h₀ = cB⁻¹ ∘ a`
  set h₀ : (Fin j → ℝ) → (Fin u → ℝ) × (Fin c → ℝ) := fun s => cBi (a s) with hh₀def
  have hamB : MapsTo a (MW.R2.Cube j) B := fun s hs => hAB (ham hs)
  have hh₀a : ∀ s ∈ MW.R2.Cube j, cB (h₀ s) = a s := fun s hs => hcBr (hamB hs)
  have hh₀c : ContinuousOn h₀ (MW.R2.Cube j) := hcBi.continuousOn.comp ha.continuousOn hamB
  have hh₀m : ∀ s ∈ MW.R2.Cube j, h₀ s ∈ closedBall (0 : (Fin u → ℝ) × (Fin c → ℝ)) 1 :=
    fun s hs => hcBim (hamB hs)
  have hh₀ : ∀ s ∈ MW.R2.Cube j, ‖h₀ s‖ ≤ 1 := fun s hs => mem_closedBall_zero_iff.1 (hh₀m s hs)
  have hh₀bd : ∀ s ∈ MW.R2.Cube j, ‖h₀ s‖ = 1 ↔ s ∈ MW.R2.CubeBd j := by
    intro s hs
    rw [← hcBb _ (hh₀m s hs), hh₀a s hs, ← hab s hs, ← hBA.2]
    exact ⟨fun h => ⟨ham hs, h⟩, fun h => h.2⟩
  have hh₀n : ∀ s ∈ MW.R2.CubeBd j, (h₀ s).2 ≠ 0 := by
    intro s hs h0
    have hs' := sphere_subset_closedBall hs
    have hq := (hcBq _ (hh₀m s hs')).2 h0
    rw [hh₀a s hs'] at hq
    exact Set.disjoint_left.1 hAq ((hab s hs').2 hs) hq
  have hh₀pl : TauCeti.IsPLOn (fun s => cB (h₀ s)) (MW.R2.CubeBd j) :=
    (ha.mono sphere_subset_closedBall).congr fun s hs => hh₀a s (sphere_subset_closedBall hs)
  have hai : ∀ s ∈ MW.R2.Cube j, ai (a s) = s := fun s hs => hal s hs
  have hh₀i : InjOn (fun s => cB (h₀ s)) (MW.R2.CubeBd j) := fun s hs s' hs' h => by
    simp only [hh₀a s (sphere_subset_closedBall hs), hh₀a s' (sphere_subset_closedBall hs')] at h
    rw [← hai s (sphere_subset_closedBall hs), ← hai s' (sphere_subset_closedBall hs'), h]
  -- the collapse `κ` of the product cube onto `Q = Δ * A`
  set Z := closedBall (0 : (Fin (k + 1) → ℝ) × (Fin j → ℝ)) 1 with hZ
  set κ : (Fin (k + 1) → ℝ) × (Fin j → ℝ) → E := fun z => joinModel cB cD (suspCube (k + 1) h₀ z)
    with hκdef
  have hsnd : ∀ z ∈ Z, z.2 ∈ MW.R2.Cube j := fun z hz =>
    mem_closedBall_zero_iff.2 (norm_snd_le_of_mem hz)
  have haA : a '' MW.R2.Cube j = A :=
    Subset.antisymm ham.image_subset fun y hy => ⟨ai y, haim hy, har y hy⟩
  have hκim : κ '' Z = joinSet Δ A := by
    rw [← haA]; exact image_joinModel_suspCube hM hh₀ hh₀a
  have hκm : MapsTo κ Z (joinSet Δ A) := fun z hz => hκim ▸ mem_image_of_mem κ hz
  have hSc : ∀ {h : (Fin j → ℝ) → (Fin u → ℝ) × (Fin c → ℝ)}, ContinuousOn h (MW.R2.Cube j) →
      ContinuousOn (suspCube (k + 1) h) Z := fun {h} hhc => by
    have hh' : ContinuousOn (fun z : (Fin (k + 1) → ℝ) × (Fin j → ℝ) => h z.2) Z :=
      hhc.comp continuous_snd.continuousOn fun z hz => hsnd z hz
    unfold suspCube
    exact (continuous_fst.comp_continuousOn hh').prodMk
      ((continuous_fst.continuousOn.neg).prodMk (continuous_snd.comp_continuousOn hh'))
  have hκc : ContinuousOn κ Z := hM.continuous_joinModel.comp_continuousOn (hSc hh₀c)
  have hκΔ : ∀ z ∈ Z, κ z ∈ Δ ↔ ‖z.1‖ = 1 := fun z hz => by
    rw [hκdef, hM.joinModel_mem_left_iff, suspCube_w, norm_neg]
    exact ⟨fun h => le_antisymm (norm_fst_le_of_mem hz) h, fun h => h.ge⟩
  have hbdA : plBoundary j A ⊆ B := fun y hy => hAB (plBoundary_subset _ _ hy)
  have hκbd : ∀ z ∈ sphere (0 : (Fin (k + 1) → ℝ) × (Fin j → ℝ)) 1,
      κ z ∈ joinSet Δ (plBoundary j A) := by
    intro z hz
    have hzZ := sphere_subset_closedBall hz
    rcases (mem_sphere_prod_iff hzZ).1 hz with h1 | h2
    · exact Or.inl (Or.inl ((hκΔ z hzZ).2 h1))
    · obtain ⟨δ, hδ, he, -⟩ := joinModel_suspCube_eq hM hh₀ hh₀a hzZ
      have haz : a z.2 ∈ plBoundary j A := (hab z.2 (hsnd z hzZ)).2 (mem_sphere_zero_iff_norm.2 h2)
      have h1 := norm_fst_le_of_mem hzZ
      simp only [hκdef]
      rw [he, mem_joinSet_iff ⟨_, haz⟩]
      exact Or.inr ⟨δ, hδ, a z.2, haz, 1 - ‖z.1‖, ⟨by linarith, by linarith [norm_nonneg z.1]⟩,
        by rw [sub_sub_cancel]⟩
  have hκbd' : ∀ z ∈ Z, κ z ∈ joinSet Δ (plBoundary j A) →
      z ∈ sphere (0 : (Fin (k + 1) → ℝ) × (Fin j → ℝ)) 1 := by
    intro z hz hm
    rw [mem_sphere_prod_iff hz]
    by_cases h1 : ‖z.1‖ = 1
    · exact Or.inl h1
    · right
      have h1' : ‖z.1‖ < 1 := lt_of_le_of_ne (norm_fst_le_of_mem hz) h1
      obtain ⟨δ, hδ, he, -⟩ := joinModel_suspCube_eq hM hh₀ hh₀a hz
      simp only [hκdef] at hm
      have hm' : (1 - (1 - ‖z.1‖)) • δ + (1 - ‖z.1‖) • a z.2 ∈ joinSet Δ (plBoundary j A) := by
        rw [sub_sub_cancel, ← he]; exact hm
      have := hinj.mem_of_mem_joinSet hbdA hδ (hamB (hsnd z hz))
        ⟨by linarith, by linarith [norm_nonneg z.1]⟩ (by linarith) hm'
      exact mem_sphere_zero_iff_norm.1 ((hab z.2 (hsnd z hz)).1 this)
  -- the fibres of `κ`, and of `χ ∘ suspCube (k + 1) h` for `h` injective
  have hfib : ∀ {h : (Fin j → ℝ) → (Fin u → ℝ) × (Fin c → ℝ)}, (∀ s ∈ MW.R2.Cube j, ‖h s‖ ≤ 1) →
      InjOn h (MW.R2.Cube j) → ∀ z ∈ Z, ∀ z' ∈ Z,
      joinModel cB cD (suspCube (k + 1) h z) = joinModel cB cD (suspCube (k + 1) h z') →
      z = z' ∨ (‖z.1‖ = 1 ∧ z.1 = z'.1) := by
    intro h hh hhi z hz z' hz' he
    have hmem : ∀ z ∈ Z, joinModel cB cD (suspCube (k + 1) h z) ∈ Δ ↔ ‖z.1‖ = 1 :=
      fun z hz => by
        rw [hM.joinModel_mem_left_iff, suspCube_w, norm_neg]
        exact ⟨fun h => le_antisymm (norm_fst_le_of_mem hz) h, fun h => h.ge⟩
    by_cases h1 : ‖z.1‖ = 1
    · right
      refine ⟨h1, ?_⟩
      have h1' : ‖z'.1‖ = 1 := (hmem z' hz').1 (he ▸ (hmem z hz).2 h1)
      have := hM.w_eq_of_joinModel_eq (suspCube_mem_closedBall hz (hh _ (hsnd z hz)))
        (suspCube_mem_closedBall hz' (hh _ (hsnd z' hz'))) he
      rw [suspCube_w, suspCube_w, neg_inj] at this
      exact this
    · left
      have h1' : ‖z.1‖ < 1 := lt_of_le_of_ne (norm_fst_le_of_mem hz) h1
      have h2 : ‖z'.1‖ < 1 := lt_of_le_of_ne (norm_fst_le_of_mem hz')
        fun h => h1 ((hmem z hz).1 (he.symm ▸ (hmem z' hz').2 h))
      have := hM.injOn_joinModel (suspCube_mem_M0 hz (hh _ (hsnd z hz)) h1')
        (suspCube_mem_M0 hz' (hh _ (hsnd z' hz')) h2) he
      simp only [suspCube, Prod.mk.injEq, neg_inj] at this
      obtain ⟨e1, e2, e3⟩ := this
      have : h z.2 = h z'.2 := Prod.ext e1 e3
      exact Prod.ext e2 (hhi (hsnd z hz) (hsnd z' hz') this)
  have hh₀inj : InjOn h₀ (MW.R2.Cube j) := fun s hs s' hs' h => by
    have : cB (h₀ s) = cB (h₀ s') := by rw [h]
    rw [hh₀a s hs, hh₀a s' hs'] at this
    rw [← hai s hs, ← hai s' hs', this]
  -- `F = H ∘ κ`
  set F := fun z => H (κ z) with hFdef
  have hFc : ContinuousOn F Z := hHc.comp hκc hκm
  have hFm : MapsTo F Z (joinSet Δ B \ Aq) := hHm.comp hκm
  have hFΔ : ∀ z ∈ Z, ‖z.1‖ < 1 → F z ∉ Δ := fun z hz h1 hF =>
    h1.ne ((hκΔ z hz).1 (hHΔ _ (hκm hz) hF))
  have hFbd : ∀ z ∈ sphere (0 : (Fin (k + 1) → ℝ) × (Fin j → ℝ)) 1, F z = κ z :=
    fun z hz => hHfix _ (hκbd z hz)
  obtain ⟨g', hA', hA'q, hA'b, hg'pl, hg'i, hg'e, hAg⟩ := exists_linkEmb hM hcBi.continuousOn
    hcBim (fun p hp => hcBl hp) (fun y hy => hcBr hy) hcBb hBAq hc hjc hj h2 h3 hh₀c hh₀ hh₀bd
    hh₀n hh₀pl hh₀i hFc hFm hFΔ hFbd
  set A' := g' '' MW.R2.Cube j with hA'def
  have hg'B : ∀ s ∈ MW.R2.Cube j, g' s ∈ B := fun s hs => hA'.1.2.2 ⟨s, hs, rfl⟩
  set h₁ : (Fin j → ℝ) → (Fin u → ℝ) × (Fin c → ℝ) := fun s => cBi (g' s) with hh₁def
  have hh₁a : ∀ s ∈ MW.R2.Cube j, cB (h₁ s) = g' s := fun s hs => hcBr (hg'B s hs)
  have hh₁ : ∀ s ∈ MW.R2.Cube j, ‖h₁ s‖ ≤ 1 := fun s hs =>
    mem_closedBall_zero_iff.1 (hcBim (hg'B s hs))
  have hh₁i : InjOn h₁ (MW.R2.Cube j) := fun s hs s' hs' h => by
    have : cB (h₁ s) = cB (h₁ s') := by rw [h]
    rw [hh₁a s hs, hh₁a s' hs'] at this
    exact hg'i hs hs' this
  set κ' : (Fin (k + 1) → ℝ) × (Fin j → ℝ) → E :=
    fun z => joinModel cB cD (suspCube (k + 1) h₁ z) with hκ'def
  -- the boundary of `A'`
  have hbdA' : plBoundary j A' = plBoundary j A := by
    rw [hA'b]
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      show cB (h₀ s) ∈ plBoundary j A
      rw [hh₀a s (sphere_subset_closedBall hs)]
      exact (hab s (sphere_subset_closedBall hs)).2 hs
    · intro hy
      have hyA := plBoundary_subset _ _ hy
      refine ⟨ai y, ?_, ?_⟩
      · rw [← hab _ (haim hyA), har y hyA]; exact hy
      · simp only; rw [hh₀a _ (haim hyA), har y hyA]
  -- descend the homotopy
  obtain ⟨G, hGc, hGm, hG0, hG1, hGb⟩ := hAg
  set K : ℝ → E → E := fun t y => G t (invFunOn κ Z y) with hKdef
  have hKκ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Z, K t (κ z) = G t z := by
    intro t ht z hz
    obtain ⟨hz', he⟩ := invFunOn_image_spec (f := κ) (K₀ := Z) ⟨z, hz, rfl⟩
    simp only [hKdef]
    rcases hfib hh₀ hh₀inj _ hz' _ hz he with h | ⟨h1, -⟩
    · rw [h]
    · have hs : invFunOn κ Z (κ z) ∈ sphere (0 : (Fin (k + 1) → ℝ) × (Fin j → ℝ)) 1 :=
        (mem_sphere_prod_iff hz').2 (Or.inl h1)
      have h1z : ‖z.1‖ = 1 := (hκΔ z hz).1 (he ▸ (hκΔ _ hz').2 h1)
      have hzs : z ∈ sphere (0 : (Fin (k + 1) → ℝ) × (Fin j → ℝ)) 1 :=
        (mem_sphere_prod_iff hz).2 (Or.inl h1z)
      rw [hGb t ht hs, hGb t ht hzs]
      simp only [hFdef, he]
  have hQ : ∀ y ∈ joinSet Δ A, ∃ z ∈ Z, κ z = y := fun y hy => by
    rw [← hκim] at hy; exact hy
  refine ⟨A', K, hA', hbdA', hA'q, ?_, ?_, ?_, ?_, ?_⟩
  · -- continuity
    have hD : IsCompact (Icc (0 : ℝ) 1 ×ˢ Z) := isCompact_Icc.prod (isCompact_closedBall _ _)
    have himg : (fun p : ℝ × ((Fin (k + 1) → ℝ) × (Fin j → ℝ)) => (p.1, κ p.2)) ''
        (Icc 0 1 ×ˢ Z) = Icc 0 1 ×ˢ joinSet Δ A := by
      rw [← hκim]
      ext ⟨t, y⟩
      constructor
      · rintro ⟨⟨t', z⟩, ⟨ht, hz⟩, he⟩
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨ht, z, hz, rfl⟩
      · rintro ⟨ht, z, hz, rfl⟩
        exact ⟨(t, z), ⟨ht, hz⟩, rfl⟩
    rw [← himg]
    refine continuousOn_of_comp_image hD
      (continuous_fst.continuousOn.prodMk (hκc.comp continuous_snd.continuousOn
        fun p hp => hp.2)) ?_
    exact hGc.congr fun p hp => hKκ p.1 hp.1 p.2 hp.2
  · intro t ht y hy
    obtain ⟨z, hz, rfl⟩ := hQ y hy
    rw [hKκ t ht z hz]
    exact hGm t ht hz
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hQ y hy
    rw [hKκ 0 ⟨le_rfl, zero_le_one⟩ z hz, hG0 hz]
  · intro t ht y hy
    have hyQ : y ∈ joinSet Δ A := joinSet_mono subset_rfl (plBoundary_subset _ _) hy
    obtain ⟨z, hz, rfl⟩ := hQ y hyQ
    have hzs := hκbd' z hz hy
    rw [hKκ t ht z hz, hGb t ht hzs]
    exact hFbd z hzs
  -- the end map
  have hK1 : ∀ z ∈ Z, K 1 (κ z) = κ' z := fun z hz => by
    rw [hKκ 1 ⟨zero_le_one, le_rfl⟩ z hz, hG1 hz]
  -- the end map is the join of `id_Δ` and `g' ∘ a⁻¹`
  have hAne : A.Nonempty := IsPLBallE.nonempty hBA.1.2.1
  have hinjA : IsJoinInj Δ A := hinj.mono subset_rfl hAB
  have hP : IsCompactPolyhedron (TopComb.joinSet Δ A) :=
    (hΔ.join_ball hBA.1.2.1).isCompactPolyhedron'
  obtain ⟨ιf, ιi, -, hιi, hιfm, hιim, hιl, -, hιe, -⟩ :=
    UKCollar.exists_maps' (joinIntEquiv hΔne hAne hP hinjA)
  set φ : E → E := fun x => g' (ai x) with hφdef
  set K1f : E → E := fun y => joinSum (TopComb.joinMap id φ (ιi y)) with hK1fdef
  have hK1f : ∀ z ∈ Z, K1f (κ z) = κ' z := by
    intro z hz
    obtain ⟨δ, hδ, he, hδe⟩ := joinModel_suspCube_eq hM hh₀ hh₀a hz
    obtain ⟨δ', -, he', hδe'⟩ := joinModel_suspCube_eq hM hh₁ hh₁a hz
    have h1 := norm_fst_le_of_mem hz
    have hδδ : ‖z.1‖ • δ' = ‖z.1‖ • δ := by
      by_cases h0 : z.1 = 0
      · rw [h0, norm_zero, zero_smul, zero_smul]
      · rw [hδe h0, hδe' h0]
    have hjp : TopComb.joinPt δ (a z.2) (1 - ‖z.1‖) ∈ TopComb.joinSet Δ A :=
      ⟨δ, hδ, a z.2, ham (hsnd z hz), 1 - ‖z.1‖, ⟨by linarith, by linarith [norm_nonneg z.1]⟩,
        rfl⟩
    have hκz : κ z = ιf (TopComb.joinPt δ (a z.2) (1 - ‖z.1‖)) := by
      rw [hιe _ hjp, joinIntEquiv_apply, joinSum_joinPt, sub_sub_cancel]
      exact he
    simp only [hK1fdef]
    rw [hκz, hιl _ hjp, TopComb.joinMap_joinPt, joinSum_joinPt, sub_sub_cancel]
    simp only [hφdef, id, hai _ (hsnd z hz)]
    simp only [hκ'def]
    rw [he', hδδ]
  have hφpl : TauCeti.IsPLOn φ A := hg'pl.comp haipl haim
  have hAc : IsCompact A := hBA.1.2.1.isCompactPolyhedron'.isCompact
  have hK1fpl : TauCeti.IsPLOn K1f (joinSet Δ A) :=
    (TauCeti.isPLOn_continuousAffineMap (joinSum : E × E × ℝ →L[ℝ] E).toContinuousAffineMap
      univ).comp ((isPLOn_joinMap (TauCeti.isPLOn_id Δ) hΔc hφpl hAc).comp hιi hιim)
      (fun _ _ => mem_univ _)
  refine ⟨hK1fpl.congr fun y hy => ?_, ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hQ y hy
    rw [hK1 z hz, hK1f z hz]
  · intro y hy y' hy' he
    obtain ⟨z, hz, rfl⟩ := hQ y hy
    obtain ⟨z', hz', rfl⟩ := hQ y' hy'
    rw [hK1 z hz, hK1 z' hz'] at he
    rcases hfib hh₁ hh₁i z hz z' hz' he with h | ⟨h1, h1'⟩
    · rw [h]
    · have h1z : 1 ≤ ‖(suspCube (k + 1) h₀ z).2.1‖ := by rw [suspCube_w, norm_neg, h1]
      have h1z' : 1 ≤ ‖(suspCube (k + 1) h₀ z').2.1‖ := by
        rw [suspCube_w, norm_neg, ← h1', h1]
      simp only [hκdef]
      rw [IsJoinModel.joinModel_of_one_le h1z, IsJoinModel.joinModel_of_one_le h1z', suspCube_w,
        suspCube_w, h1']
  · rw [← hκim, image_image, image_congr hK1]
    exact image_joinModel_suspCube hM hh₁ hh₁a

end TopComb.HW
