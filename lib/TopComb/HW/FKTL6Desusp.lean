module

public import TopComb.HW.FKTL6Link
public import TopComb.HW.FKTL6Span

@[expose] public section

/-!
# The link step of Weber's disjoining move: desuspension and the new link ball

Continuation of `FKTL6Link.lean` (the link step of the disjoining move for `r ≥ 1`). From
`F = H ∘ κ` on
the product cube `[-1,1]ʳ × [-1,1]ʲ` (values in `Δ * B ∖ A_q`, `κ = χ ∘ suspCube r h₀`):

1. Freudenthal injectivity (`MW.R2.frInjProdStmt`) applied to the normal part of the map `Θ₀` of
   `exists_linkTheta` for `h₀` extends `h₀|∂` to `h̃ : [-1,1]ʲ → ℝᵘ × (ℝᶜ − 0)`;
2. Prop. 5 rel `∂` (`weberProp5_rel`) for the map `Θ` of `h̃` gives `h₁` with
   `F ≃ χ ∘ suspCube r h₁`;
3. a radial correction `h₂ = h₁ / (max 1 ‖h₁‖ + 1 − ‖s‖)` makes `cB ∘ h₂` proper;
4. the PWZ step in `(B, A_q)` (`exists_properBall_of_relMap`) makes `cB ∘ h₂` homotopic rel `∂`
   in `B ∖ A_q` to a PL embedding `g'`; its image `A'` is the new link ball.

All homotopies are rel the boundary sphere and pushed forward by `χ`.

* `agreeAlong_trans_const`: concatenation of homotopies with a common boundary trace.
* `exists_linkEmb`: **the new link ball `A'` and the homotopy `F ≃ χ ∘ suspCube r (cB⁻¹ ∘ g')`**.
-/

noncomputable section

open Set Metric Filter Topology Function

namespace TopComb.HW

open IsJoinModel (jw jinv)

/-- Concatenation of two homotopies with the same constant boundary trace. -/
theorem agreeAlong_trans_const {V T : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace T] {Z : Set T} {F A B C : V → T}
    (h₁ : MW.R2.AgreeAlong Z A B (fun _ => F)) (h₂ : MW.R2.AgreeAlong Z B C (fun _ => F)) :
    MW.R2.AgreeAlong Z A C (fun _ => F) :=
  (h₁.trans h₂).congr (fun _ _ => rfl) (fun _ _ => rfl) fun t _ s _ => by
    unfold MW.R2.concat
    split_ifs <;> rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {u r c j : ℕ} {cB : (Fin u → ℝ) × (Fin c → ℝ) → E} {cD : (Fin r → ℝ) → E}
  {Δ B Aq : Set E}

/-- The radial correction making a map into `ℝᵘ × ℝᶜ` proper into the cube. -/
def properFix (h : (Fin j → ℝ) → (Fin u → ℝ) × (Fin c → ℝ)) (s : Fin j → ℝ) :
    (Fin u → ℝ) × (Fin c → ℝ) :=
  (max 1 ‖h s‖ + 1 - ‖s‖)⁻¹ • h s

theorem properFix_den_pos (h : (Fin j → ℝ) → (Fin u → ℝ) × (Fin c → ℝ)) {s : Fin j → ℝ}
    (hs : s ∈ MW.R2.Cube j) : 1 ≤ max 1 ‖h s‖ + 1 - ‖s‖ := by
  have := mem_closedBall_zero_iff.1 hs
  linarith [le_max_left 1 ‖h s‖]

/-- **The suspended homotopies, pushed forward by `χ`, are rel `∂`.** If `h = h₀` on
`∂[-1,1]ʲ`, then `χ ∘ suspCube r h = F` on the boundary sphere. -/
theorem joinModel_suspCube_eq_F {h₀ h : (Fin j → ℝ) → (Fin u → ℝ) × (Fin c → ℝ)}
    {F : (Fin r → ℝ) × (Fin j → ℝ) → E}
    (hFbd : ∀ z ∈ sphere (0 : (Fin r → ℝ) × (Fin j → ℝ)) 1,
      F z = joinModel cB cD (suspCube r h₀ z))
    (hh : EqOn h h₀ (MW.R2.CubeBd j)) {z : (Fin r → ℝ) × (Fin j → ℝ)}
    (hz : z ∈ sphere (0 : (Fin r → ℝ) × (Fin j → ℝ)) 1) :
    joinModel cB cD (suspCube r h z) = F z := by
  rw [joinModel_suspCube_sphere hh hz, hFbd z hz]

/-- A homotopy of maps into the complement of `ℝᵘ × 0`, pushed forward by `χ`, with boundary
trace `F`. -/
theorem agreeAlong_joinModel (hM : IsJoinModel cB cD Δ B Aq)
    {A' B' : (Fin r → ℝ) × (Fin j → ℝ) → JM u r c} {β : ℝ → (Fin r → ℝ) × (Fin j → ℝ) → JM u r c}
    {F : (Fin r → ℝ) × (Fin j → ℝ) → E}
    (h : MW.R2.AgreeAlong {y : JM u r c | y.2 ≠ 0} A' B' β)
    (hβ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere (0 : (Fin r → ℝ) × (Fin j → ℝ)) 1,
      joinModel cB cD (β t z) = F z) :
    MW.R2.AgreeAlong (joinSet Δ B \ Aq) (fun z => joinModel cB cD (A' z))
      (fun z => joinModel cB cD (B' z)) (fun _ => F) :=
  (h.map (Z' := joinSet Δ B \ Aq) hM.continuous_joinModel.continuousOn
    fun y (hy : y ∈ {y : JM u r c | y.2 ≠ 0}) =>
    ⟨hM.joinModel_mem y, fun hq => hy ((hM.joinModel_mem_q_iff y).1 hq)⟩).congr
    (fun _ _ => rfl) (fun _ _ => rfl) fun t ht z hz => hβ t ht z hz

/-- **The new link ball** (steps 1–4 above). Let `cB` be a cube chart of the proper ball pair
`(B, A_q)` (inverse `cBi`), `h₀ : [-1,1]ʲ → [-1,1]ᵘ⁺ᶜ` proper with `cB ∘ h₀` a PL embedding on
`∂[-1,1]ʲ` missing `A_q`, and `F` as in `exists_linkTheta`. In the range `c ≥ 3`, `j + 3 ≤ 2c`,
`j + 3 ≤ u + c`, `u + 2j + 3 ≤ 2(u + c)`, `3j + 3 ≤ 2(u + c)` there is a PL embedding `g'` of
`[-1,1]ʲ`, equal to `cB ∘ h₀` on `∂[-1,1]ʲ`, whose image is a proper ball of `B` missing `A_q`
with boundary `cB(h₀(∂[-1,1]ʲ))`, such that `F` is homotopic rel `∂` in `Δ * B ∖ A_q` to
`χ ∘ suspCube r (cBi ∘ g')`. -/
theorem exists_linkEmb [FiniteDimensional ℝ E] (hM : IsJoinModel cB cD Δ B Aq)
    {cBi : E → (Fin u → ℝ) × (Fin c → ℝ)} (hcBi : ContinuousOn cBi B)
    (hcBim : MapsTo cBi B (closedBall 0 1)) (hcBl : ∀ p ∈ closedBall (0 : _) 1, cBi (cB p) = p)
    (hcBr : ∀ y ∈ B, cB (cBi y) = y)
    (hcBbd : ∀ p ∈ closedBall (0 : (Fin u → ℝ) × (Fin c → ℝ)) 1,
      cB p ∈ plBoundary (u + c) B ↔ ‖p‖ = 1)
    (hBAq : IsProperBallPair (u + c) u B Aq) (hc : 3 ≤ c) (hjc : j + 3 ≤ 2 * c)
    (hj : j + 3 ≤ u + c) (h2 : u + 2 * j + 3 ≤ 2 * (u + c)) (h3 : 3 * j + 3 ≤ 2 * (u + c))
    {h₀ : (Fin j → ℝ) → (Fin u → ℝ) × (Fin c → ℝ)} (hh₀c : ContinuousOn h₀ (MW.R2.Cube j))
    (hh₀ : ∀ s ∈ MW.R2.Cube j, ‖h₀ s‖ ≤ 1)
    (hh₀bd : ∀ s ∈ MW.R2.Cube j, ‖h₀ s‖ = 1 ↔ s ∈ MW.R2.CubeBd j)
    (hh₀n : ∀ s ∈ MW.R2.CubeBd j, (h₀ s).2 ≠ 0)
    (hh₀pl : TauCeti.IsPLOn (fun s => cB (h₀ s)) (MW.R2.CubeBd j))
    (hh₀i : InjOn (fun s => cB (h₀ s)) (MW.R2.CubeBd j))
    {F : (Fin r → ℝ) × (Fin j → ℝ) → E} (hFc : ContinuousOn F (closedBall 0 1))
    (hFm : MapsTo F (closedBall 0 1) (joinSet Δ B \ Aq))
    (hFΔ : ∀ z ∈ closedBall (0 : (Fin r → ℝ) × (Fin j → ℝ)) 1, ‖z.1‖ < 1 → F z ∉ Δ)
    (hFbd : ∀ z ∈ sphere (0 : (Fin r → ℝ) × (Fin j → ℝ)) 1,
      F z = joinModel cB cD (suspCube r h₀ z)) :
    ∃ g' : (Fin j → ℝ) → E, IsProperBallPair (u + c) j B (g' '' MW.R2.Cube j) ∧
      Disjoint (g' '' MW.R2.Cube j) Aq ∧
      plBoundary j (g' '' MW.R2.Cube j) = (fun s => cB (h₀ s)) '' MW.R2.CubeBd j ∧
      TauCeti.IsPLOn g' (MW.R2.Cube j) ∧ InjOn g' (MW.R2.Cube j) ∧
      EqOn g' (fun s => cB (h₀ s)) (MW.R2.CubeBd j) ∧
      MW.R2.AgreeAlong (joinSet Δ B \ Aq) F
        (fun z => joinModel cB cD (suspCube r (fun s => cBi (g' s)) z)) (fun _ => F) := by
  have hbd1 : ∀ s ∈ MW.R2.CubeBd j, ‖h₀ s‖ = 1 := fun s hs =>
    (hh₀bd s (sphere_subset_closedBall hs)).2 hs
  -- 1. Freudenthal injectivity extends `h₀|∂` off `ℝᵘ × 0`
  obtain ⟨Θ₀, hΘ₀c, hΘ₀n, hΘ₀e, -⟩ := exists_linkTheta hM hh₀ hFc hFm hFΔ hFbd hh₀c
    (fun _ _ => rfl)
  obtain ⟨h', hh'c, hh'm, hh'e⟩ := MW.R2.frInjProdStmt r j c hc hjc (fun s => (h₀ s).2)
    (continuous_snd.comp_continuousOn hh₀c) hh₀n
    ⟨fun z => (Θ₀ z).2, continuous_snd.comp_continuousOn hΘ₀c, fun z hz => hΘ₀n z hz,
      fun z hz => by show (Θ₀ z).2 = _; rw [hΘ₀e hz]; rfl⟩
  set ht : (Fin j → ℝ) → (Fin u → ℝ) × (Fin c → ℝ) := fun s => ((h₀ s).1, h' s) with htdef
  have htc : ContinuousOn ht (MW.R2.Cube j) :=
    (continuous_fst.comp_continuousOn hh₀c).prodMk hh'c
  have hte : EqOn ht h₀ (MW.R2.CubeBd j) := fun s hs => Prod.ext rfl (hh'e hs)
  have htn : ∀ s ∈ MW.R2.Cube j, (ht s).2 ≠ 0 := fun s hs => hh'm hs
  -- 2. Prop. 5 rel `∂`
  obtain ⟨Θ, hΘc, hΘn, hΘe, hAg1⟩ := exists_linkTheta hM hh₀ hFc hFm hFΔ hFbd htc hte
  obtain ⟨h₁, hh₁c, hh₁n, hh₁e, hAg2⟩ := weberProp5_rel r j u c hc hjc ht htc htn Θ hΘc hΘn hΘe
  have hh₁e' : EqOn h₁ h₀ (MW.R2.CubeBd j) := fun s hs => (hh₁e hs).trans (hte hs)
  have hS2 : MW.R2.AgreeAlong (joinSet Δ B \ Aq) (fun z => joinModel cB cD (Θ z))
      (fun z => joinModel cB cD (suspCube r h₁ z)) (fun _ => F) :=
    agreeAlong_joinModel hM hAg2 fun t _ z hz =>
      joinModel_suspCube_eq_F hFbd (fun s hs => by
        simp only [hte hs, hh₁e' hs]; module) hz
  -- 3. the radial correction
  set h₂ := properFix h₁ with hh₂def
  have hh₂c : ContinuousOn h₂ (MW.R2.Cube j) := by
    show ContinuousOn (fun s => (max 1 ‖h₁ s‖ + 1 - ‖s‖)⁻¹ • h₁ s) _
    have hden : ContinuousOn (fun s : Fin j → ℝ => (max 1 ‖h₁ s‖ + 1 - ‖s‖)⁻¹)
        (MW.R2.Cube j) := by
      refine ContinuousOn.inv₀ ?_ fun s hs =>
        (by linarith [properFix_den_pos h₁ hs] : _ ≠ (0 : ℝ))
      exact ((((continuous_const (y := (1 : ℝ))).max continuous_norm).comp_continuousOn
        hh₁c).add continuousOn_const).sub continuous_norm.continuousOn
    exact hden.smul hh₁c
  have hh₂e : EqOn h₂ h₁ (MW.R2.CubeBd j) := fun s hs => by
    have hs1 := mem_sphere_zero_iff_norm.1 hs
    have hn : ‖h₁ s‖ = 1 := by rw [hh₁e' hs]; exact hbd1 s hs
    simp only [hh₂def, properFix, hn, hs1, max_self, add_sub_cancel_right, inv_one, one_smul]
  have hh₂e' : EqOn h₂ h₀ (MW.R2.CubeBd j) := fun s hs => (hh₂e hs).trans (hh₁e' hs)
  have hscal : ∀ s ∈ MW.R2.Cube j, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • h₁ s + t • h₂ s = ((1 - t) + t * (max 1 ‖h₁ s‖ + 1 - ‖s‖)⁻¹) • h₁ s := by
    intro s _ t _
    simp only [hh₂def, properFix, smul_smul, add_smul]
  have hscal_pos : ∀ s ∈ MW.R2.Cube j, ∀ t ∈ Icc (0 : ℝ) 1,
      0 < (1 - t) + t * (max 1 ‖h₁ s‖ + 1 - ‖s‖)⁻¹ := by
    intro s hs t ht
    have hd := properFix_den_pos h₁ hs
    have hinv : 0 < (max 1 ‖h₁ s‖ + 1 - ‖s‖)⁻¹ := inv_pos.2 (by linarith)
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1]; simpa using hinv
    · nlinarith [ht.1]
  have hsnd : ∀ z ∈ closedBall (0 : (Fin r → ℝ) × (Fin j → ℝ)) 1, z.2 ∈ MW.R2.Cube j :=
    fun z hz => mem_closedBall_zero_iff.2 (norm_snd_le_of_mem hz)
  have hS3 : MW.R2.AgreeAlong (joinSet Δ B \ Aq) (fun z => joinModel cB cD (suspCube r h₁ z))
      (fun z => joinModel cB cD (suspCube r h₂ z)) (fun _ => F) := by
    have hG : ContinuousOn (fun p : ℝ × ((Fin r → ℝ) × (Fin j → ℝ)) =>
        suspCube r (fun s => (1 - p.1) • h₁ s + p.1 • h₂ s) p.2)
        (Icc 0 1 ×ˢ closedBall 0 1) := by
      have hk : ContinuousOn (fun p : ℝ × ((Fin r → ℝ) × (Fin j → ℝ)) =>
          (1 - p.1) • h₁ p.2.2 + p.1 • h₂ p.2.2) (Icc 0 1 ×ˢ closedBall 0 1) := by
        refine ContinuousOn.add ?_ ?_
        · exact (continuous_const.sub continuous_fst).continuousOn.smul
            (hh₁c.comp (continuous_snd.comp continuous_snd).continuousOn
              fun p hp => hsnd _ hp.2)
        · exact continuous_fst.continuousOn.smul
            (hh₂c.comp (continuous_snd.comp continuous_snd).continuousOn
              fun p hp => hsnd _ hp.2)
      unfold suspCube
      exact (continuous_fst.comp_continuousOn hk).prodMk
        ((continuous_fst.comp continuous_snd).neg.continuousOn.prodMk
          (continuous_snd.comp_continuousOn hk))
    have h := MW.R2.AgreeAlong.of_homotopy (Z := {y : JM u r c | y.2 ≠ 0})
      (G := fun t z => suspCube r (fun s => (1 - t) • h₁ s + t • h₂ s) z) hG
      fun t ht z hz h0 => by
        have h0' : ((1 - t) • h₁ z.2 + t • h₂ z.2).2 = 0 := congrArg Prod.snd h0
        rw [hscal z.2 (hsnd z hz) t ht, Prod.smul_snd] at h0'
        exact hh₁n z.2 (hsnd z hz) ((smul_eq_zero.1 h0').resolve_left
          (hscal_pos z.2 (hsnd z hz) t ht).ne')
    refine agreeAlong_joinModel hM (h.congr (fun z _ => ?_) (fun z _ => ?_) fun _ _ _ _ => rfl)
      fun t _ z hz => joinModel_suspCube_eq_F hFbd (fun s hs => by
        simp only [hh₂e' hs, hh₁e' hs]; module) hz
    · simp only [sub_zero, one_smul, zero_smul, add_zero]
    · simp only [sub_self, zero_smul, one_smul, zero_add]
  -- 4. the PWZ step in `(B, A_q)`
  have hh₂n1 : ∀ s ∈ MW.R2.Cube j, ‖h₂ s‖ ≤ 1 ∧ (‖h₂ s‖ = 1 ↔ s ∈ MW.R2.CubeBd j) := by
    intro s hs
    have hd := properFix_den_pos h₁ hs
    have hnorm : ‖h₂ s‖ = ‖h₁ s‖ / (max 1 ‖h₁ s‖ + 1 - ‖s‖) := by
      simp only [hh₂def, properFix, norm_smul, norm_inv,
        Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ max 1 ‖h₁ s‖ + 1 - ‖s‖)]
      ring
    have hle : ‖h₂ s‖ ≤ 1 := by
      rw [hnorm, div_le_one (by linarith)]
      linarith [le_max_right 1 ‖h₁ s‖, mem_closedBall_zero_iff.1 hs]
    refine ⟨hle, ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
    · by_contra hns
      have hs1 : ‖s‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 hs)
        fun h => hns (mem_sphere_zero_iff_norm.2 h)
      rw [hnorm, div_eq_one_iff_eq (by linarith)] at h1
      linarith [le_max_right 1 ‖h₁ s‖]
    · rw [hh₂e' h1]; exact hbd1 s h1
  set g : (Fin j → ℝ) → E := fun s => cB (h₂ s) with hg
  have hgbd : EqOn g (fun s => cB (h₀ s)) (MW.R2.CubeBd j) := fun s hs => by
    simp only [hg, hh₂e' hs]
  have hgc : ContinuousOn g (MW.R2.Cube j) :=
    hM.cB_cont.comp hh₂c fun s hs => mem_closedBall_zero_iff.2 (hh₂n1 s hs).1
  have hgm : MapsTo g (MW.R2.Cube j) (B \ Aq) := fun s hs => by
    have hm := mem_closedBall_zero_iff.2 (hh₂n1 s hs).1
    refine ⟨hM.cB_maps hm, fun hq => ?_⟩
    have h0 := (hM.cB_q _ hm).1 hq
    rw [hh₂def, properFix, Prod.smul_snd] at h0
    exact hh₁n s hs ((smul_eq_zero.1 h0).resolve_left
      (inv_ne_zero (by linarith [properFix_den_pos h₁ hs])))
  have hgp : ∀ s ∈ MW.R2.Cube j, g s ∈ plBoundary (u + c) B ↔ s ∈ MW.R2.CubeBd j := fun s hs => by
    rw [hcBbd _ (mem_closedBall_zero_iff.2 (hh₂n1 s hs).1)]
    exact (hh₂n1 s hs).2
  obtain ⟨g', hA', hA'q, hA'b, hg'pl, hg'i, hg'e, hAg⟩ := exists_properBall_of_relMap hBAq hc hj
    h2 h3 hgc hgm hgp (hh₀pl.congr fun s hs => hgbd hs) (hh₀i.congr fun s hs => (hgbd hs).symm)
  refine ⟨g', hA', hA'q, hA'b.trans (image_congr hgbd), hg'pl, hg'i,
    fun s hs => (hg'e hs).trans (hgbd hs), ?_⟩
  -- the PWZ homotopy, suspended
  obtain ⟨G, hGc, hGm, hG0, hG1, hGb⟩ := hAg
  have hS4 : MW.R2.AgreeAlong (joinSet Δ B \ Aq) (fun z => joinModel cB cD (suspCube r h₂ z))
      (fun z => joinModel cB cD (suspCube r (fun s => cBi (g' s)) z)) (fun _ => F) := by
    have hk : ContinuousOn (fun p : ℝ × ((Fin r → ℝ) × (Fin j → ℝ)) => cBi (G p.1 p.2.2))
        (Icc 0 1 ×ˢ closedBall 0 1) := by
      refine hcBi.comp (hGc.comp ((continuous_fst.prodMk
        (continuous_snd.comp continuous_snd)).continuousOn) fun p hp => ⟨hp.1, hsnd _ hp.2⟩)
        fun p hp => (hGm p.1 hp.1 (hsnd _ hp.2)).1
    have hGc' : ContinuousOn (fun p : ℝ × ((Fin r → ℝ) × (Fin j → ℝ)) =>
        suspCube r (fun s => cBi (G p.1 s)) p.2) (Icc 0 1 ×ˢ closedBall 0 1) := by
      unfold suspCube
      exact (continuous_fst.comp_continuousOn hk).prodMk
        ((continuous_fst.comp continuous_snd).neg.continuousOn.prodMk
          (continuous_snd.comp_continuousOn hk))
    have h := MW.R2.AgreeAlong.of_homotopy (Z := {y : JM u r c | y.2 ≠ 0})
      (G := fun t z => suspCube r (fun s => cBi (G t s)) z) hGc' fun t ht z hz h0 => by
        have h0' : (cBi (G t z.2)).2 = 0 := congrArg Prod.snd h0
        have hB := (hGm t ht (hsnd z hz))
        have hq := (hM.cB_q _ (hcBim hB.1)).2 h0'
        rw [hcBr _ hB.1] at hq
        exact hB.2 hq
    refine agreeAlong_joinModel hM (h.congr (fun z hz => ?_) (fun z hz => ?_)
      fun _ _ _ _ => rfl) fun t ht z hz => joinModel_suspCube_eq_F hFbd (fun s hs => by
        show cBi (G t s) = h₀ s
        rw [hGb t ht hs, hg]
        simp only [hcBl _ (mem_closedBall_zero_iff.2 (hh₂n1 s (sphere_subset_closedBall hs)).1)]
        exact hh₂e' hs) hz
    · simp only
      have : ∀ s ∈ MW.R2.Cube j, cBi (G 0 s) = h₂ s := fun s hs => by
        rw [hG0 hs, hg]
        exact hcBl _ (mem_closedBall_zero_iff.2 (hh₂n1 s hs).1)
      simp only [suspCube, this z.2 (hsnd z hz)]
    · simp only
      have : ∀ s ∈ MW.R2.Cube j, cBi (G 1 s) = cBi (g' s) := fun s hs => by rw [hG1 hs]
      simp only [suspCube, this z.2 (hsnd z hz)]
  exact agreeAlong_trans_const hAg1 (agreeAlong_trans_const hS2
    (agreeAlong_trans_const hS3 hS4))

end TopComb.HW
