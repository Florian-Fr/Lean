module

public import TopComb.MW.Global.Completion
public import TopComb.MW.Global.Prep
public import TopComb.MW.Global.LowConnProd

@[expose] public section

/-!
# The local step on the disks of a cell

Given the Ball data of a cell and a map `Ψ⁰ : N^× → β^r − δ_r` (in the cell chart, on the ball of
radius `½`) with the boundary values of `f^r`, `BallData.exists_local` applies local disjunction
and local realization. It returns
* a homotopy `L` of the family `F = h ∘ f ∘ g` in cube coordinates, proper at all times, fixed on
  the boundary, with `L 1` free of `r`-fold points: first the straight line from `F` to the output
  of local disjunction (or `F` itself when `w < 0`), then the homotopy of local realization (or the
  constant one in low dimension, with `LowConnStmt`);
* a homotopy `Q` on `N^×` (in the cell chart) from `Ψ⁰` to `(h' ∘ L 1)^r`, equal to
  `(h' ∘ L t)^r` on `∂N^×`: the agreement of `Ψ⁰` and the new `f^r` along the boundary homotopy.
-/

namespace TopComb.MW

open Set Metric TopComb
open Finset (card)

variable {r N d : ℕ} {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {σ : Fin r → Finset (Fin (N + 1))}

/-- The straight line between two proper families that agree on the boundary is proper. -/
theorem isProperFamily_line {n : Fin r → ℕ} {F F' : CubeFamily r d n} (hF : IsProperFamily F)
    (hF' : IsProperFamily F') (hb : ∀ i, EqOn (F' i) (F i) (sphere 0 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : IsProperFamily fun i u => (1 - t) • F i u + t • F' i u := by
  intro i
  obtain ⟨hc, hm, hp⟩ := hF i
  obtain ⟨hc', hm', hp'⟩ := hF' i
  have h1t : 0 ≤ 1 - t := by linarith [ht.2]
  refine ⟨((continuousOn_const (c := 1 - t)).smul hc).add ((continuousOn_const (c := t)).smul hc'),
    fun u hu => ?_,
    fun u hu => ?_⟩
  · have := (convex_closedBall (0 : Fin d → ℝ) 1) (hm hu) (hm' hu) h1t ht.1 (by ring)
    exact this
  · by_cases hs : u ∈ sphere (0 : Fin (n i) → ℝ) 1
    · beta_reduce; rw [hb i hs, ← add_smul, sub_add_cancel, one_smul]
      exact ⟨fun _ => hs, fun _ => (hp u hu).2 hs⟩
    · have hlt : ∀ G : (Fin (n i) → ℝ) → Fin d → ℝ, MapsTo G (Cube (n i)) (Cube d) →
          (∀ u ∈ Cube (n i), (G u ∈ sphere 0 1 ↔ u ∈ sphere 0 1)) → G u ∈ ball 0 1 := by
        intro G hGm hGp
        rw [mem_ball_zero_iff]
        exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 (hGm hu)) fun h =>
          hs ((hGp u hu).1 (mem_sphere_zero_iff_norm.2 h))
      have hb' := (convex_ball (0 : Fin d → ℝ) 1) (hlt _ hm hp) (hlt _ hm' hp') h1t ht.1 (by ring)
      refine ⟨fun h => ?_, fun h => absurd h hs⟩
      rw [mem_ball_zero_iff] at hb'
      rw [mem_sphere_zero_iff_norm] at h
      linarith

namespace BallData

variable (D : BallData K f σ)

theorem h_injOn : InjOn D.h D.β := fun y hy y' hy' e => by
  rw [← D.h'_h y hy, ← D.h'_h y' hy', e]

theorem h'_injOn : InjOn D.h' (Cube d) := fun u hu u' hu' e => by
  rw [← D.h_h' u hu, ← D.h_h' u' hu', e]

theorem offDiag_h {y : Fin r → Fin d → ℝ} (hy : y ∈ OffDiag r d D.β) :
    (fun i => D.h (y i)) ∈ OffDiag r d (Cube d) := by
  obtain ⟨hβ, i, j, hij⟩ := hy
  exact ⟨fun i => D.h_mapsTo (hβ i), i, j, fun e => hij (D.h_injOn (hβ i) (hβ j) e)⟩

theorem offDiag_h' {y : Fin r → Fin d → ℝ} (hy : y ∈ OffDiag r d (Cube d)) :
    (fun i => D.h' (y i)) ∈ OffDiag r d D.β := by
  obtain ⟨hc, i, j, hij⟩ := hy
  exact ⟨fun i => D.h'_mapsTo (hc i), i, j, fun e => hij (D.h'_injOn (hc i) (hc j) e)⟩

theorem mem_cube_of_closedBall {v : CubeSp (dims σ)} (hv : v ∈ closedBall (0 : CubeSp (dims σ)) 1)
    (i : Fin r) : v i ∈ Cube (dims σ i) :=
  mem_closedBall_zero_iff.2 (mem_cube_of_mem_closedBall zero_le_one hv i)

/-- `h' ∘ F ∘ g'ᵢ ∘ Λ'ᵢ = f ∘ Λ'ᵢ` on `N^×`. -/
theorem h'_family_trans' {u : CubeSp (dims σ)} (hu : u ∈ closedBall (0 : CubeSp (dims σ)) (1 / 2))
    (i : Fin r) : D.h' (D.family i (D.trans' u i)) = f (D.chart' u i) := by
  have hN := D.Λ'_mem_Nset (mem_cube_of_mem_closedBall (by norm_num) hu i)
  simp only [family, trans', chart', D.g_g' i _ hN.1 hN.2, D.h'_h _ hN.2]

/-- `F = h ∘ f ∘ gᵢ` is injective (`f` embeds `Nᵢ`). -/
theorem family_injOn (i : Fin r) : InjOn (D.family i) (Cube (dims σ i)) := by
  intro u hu u' hu' e
  have hN := D.g_mapsTo i hu
  have hN' := D.g_mapsTo i hu'
  have h1 : f (D.g i u) = f (D.g i u') := D.h_injOn hN.2 hN'.2 e
  have h2 : D.g i u = D.g i u' := D.inj i hN hN' h1
  rw [← D.g'_g i u hu, ← D.g'_g i u' hu', h2]

/-- A proper family equal to `F` on the boundary has no `r`-fold point on `∂N^×`. -/
theorem tup_mem_offDiag {L : CubeFamily r d (dims σ)} (hL : IsProperFamily L)
    (hLb : ∀ i, EqOn (L i) (D.family i) (sphere 0 1)) {v : CubeSp (dims σ)}
    (hv : v ∈ sphere (0 : CubeSp (dims σ)) 1) : tup L v ∈ OffDiag r d (Cube d) := by
  have hvb := sphere_subset_closedBall hv
  refine ⟨fun i => (hL i).2.1 (mem_cube_of_closedBall hvb i), ?_⟩
  by_contra hall
  simp only [not_exists, not_not, tup] at hall
  obtain ⟨-, i₀, hi₀⟩ := (cubeSp_norm_eq_iff zero_lt_one).1 (mem_sphere_zero_iff_norm.1 hv)
  -- every coordinate is on the boundary
  have hsph : ∀ j, v j ∈ sphere (0 : Fin (dims σ j) → ℝ) 1 := by
    intro j
    have h0 : L i₀ (v i₀) ∈ sphere (0 : Fin d → ℝ) 1 :=
      ((hL i₀).2.2 _ (mem_cube_of_closedBall hvb i₀)).2 (mem_sphere_zero_iff_norm.2 hi₀)
    have : L j (v j) ∈ sphere (0 : Fin d → ℝ) 1 := by rw [← hall i₀ j]; exact h0
    exact ((hL j).2.2 _ (mem_cube_of_closedBall hvb j)).1 this
  -- then `f` has an `r`-fold point on `∂N^×`, impossible by `core`
  set x : Fin r → Fin (N + 1) → ℝ := fun j => D.g j (v j)
  have hx : x ∈ cellSet σ := fun j => D.g_mem_face (mem_cube_of_closedBall hvb j)
  have hxβ : ∀ j, f (x j) ∈ D.β := fun j => (D.g_mapsTo j (mem_cube_of_closedBall hvb j)).2
  have hfeq : ∀ j k, f (x j) = f (x k) := by
    intro j k
    have e := hall j k
    rw [hLb j (hsph j), hLb k (hsph k)] at e
    exact D.h_injOn (hxβ j) (hxβ k) e
  have hint := D.core x hx hfeq i₀
  have := (D.g_lt i₀ _ (mem_cube_of_closedBall hvb i₀)).2 hint
  rw [hi₀] at this
  exact lt_irrefl _ this

/-- **The local step.** -/
theorem exists_local {Reg : FamilyClass r d} (hReg : Reg.HasPL) (ld : LocalDisjunctionStmt r d Reg)
    (lr : LocalRealizationStmt r d Reg) (hr : 2 ≤ r)
    (hmono : Monotone (dims σ)) (hW : WhitneyRange r d (dims σ)) (hcod : ∀ i, dims σ i + 3 ≤ d)
    (hZ : ¬ (r - 1) * d ≤ ∑ i, dims σ i → RFoldFree D.family)
    (hf : ∀ i, ContinuousOn f (face (σ i)))
    {Ψ0 : CubeSp (dims σ) → Fin r → Fin d → ℝ} (hΨ0 : ContinuousOn Ψ0 (closedBall 0 (1 / 2)))
    (hΨ0m : MapsTo Ψ0 (closedBall 0 (1 / 2)) (OffDiag r d D.β))
    (hΨ0S : ∀ u ∈ sphere (0 : CubeSp (dims σ)) (1 / 2), Ψ0 u = fr f (D.chart' u)) :
    ∃ (L : ℝ → CubeFamily r d (dims σ)) (Q : ℝ → CubeSp (dims σ) → Fin r → Fin d → ℝ),
      (∀ i, ContinuousOn (fun p : ℝ × (Fin (dims σ i) → ℝ) => L p.1 i p.2)
        (Icc 0 1 ×ˢ Cube (dims σ i))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, IsProperFamily (L t)) ∧
      (∀ i, EqOn (L 0 i) (D.family i) (Cube (dims σ i))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i, EqOn (L t i) (D.family i) (sphere 0 1)) ∧
      RFoldFree (L 1) ∧
      IsHtpy Q (closedBall 0 (1 / 2)) (Ydel r d) ∧
      (∀ u ∈ closedBall (0 : CubeSp (dims σ)) (1 / 2), Q 0 u = Ψ0 u) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ sphere (0 : CubeSp (dims σ)) (1 / 2),
        Q t u = fun i => D.h' (L t i (D.trans' u i))) ∧
      (∀ u ∈ closedBall (0 : CubeSp (dims σ)) (1 / 2),
        Q 1 u = fun i => D.h' (L 1 i (D.trans' u i))) := by
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hFp : IsProperFamily D.family := D.family_isProper hf
  have hhalf : closedBall (0 : CubeSp (dims σ)) (1 / 2) ⊆ closedBall 0 1 :=
    closedBall_subset_closedBall (by norm_num)
  -- local disjunction
  obtain ⟨F₁, hF₁p, hF₁R, hF₁b, hF₁f⟩ : ∃ F₁ : CubeFamily r d (dims σ), IsProperFamily F₁ ∧
      Reg _ F₁ ∧ (∀ i, EqOn (F₁ i) (D.family i) (sphere 0 1)) ∧ RFoldFree F₁ := by
    by_cases hw : (r - 1) * d ≤ ∑ i, dims σ i
    · refine ld (dims σ) hr hmono hW hw D.family hFp D.pl D.family_injOn
        ⟨fun v i => D.h (Ψ0 (D.trans v) i), ?_, fun v hv => D.offDiag_h (hΨ0m (D.trans_mapsTo hv)),
          fun v hv => ?_⟩
      · refine continuousOn_pi.2 fun i => D.h_cont.comp ((continuous_apply i).comp_continuousOn
          (hΨ0.comp D.continuousOn_trans D.trans_mapsTo)) fun v hv => (hΨ0m (D.trans_mapsTo hv)).1 i
      · funext i
        have hvb : v ∈ closedBall (0 : CubeSp (dims σ)) 1 := sphere_subset_closedBall hv
        simp only [tup, family]
        rw [hΨ0S _ (D.trans_mem_sphere hv), fr, D.chart'_trans hvb]
    · exact ⟨D.family, hFp, hReg _ _ D.pl D.family_injOn, fun _ _ _ => rfl, hZ hw⟩
  -- the straight line from `F` to `F₁`
  set L₁ : ℝ → CubeFamily r d (dims σ) := fun t i u => (1 - t) • D.family i u + t • F₁ i u
  have hL₁c : ∀ i, ContinuousOn (fun p : ℝ × (Fin (dims σ i) → ℝ) => L₁ p.1 i p.2)
      (Icc 0 1 ×ˢ Cube (dims σ i)) := by
    intro i
    exact ((continuous_const.sub continuous_fst).continuousOn.smul ((hFp i).1.comp
      continuous_snd.continuousOn mapsTo_prod_snd)).add (continuous_fst.continuousOn.smul
      ((hF₁p i).1.comp continuous_snd.continuousOn mapsTo_prod_snd))
  have hL₁p : ∀ t ∈ Icc (0 : ℝ) 1, IsProperFamily (L₁ t) := fun t ht =>
    isProperFamily_line hFp hF₁p hF₁b ht
  have hL₁b : ∀ t, ∀ i, EqOn (L₁ t i) (D.family i) (sphere 0 1) := by
    intro t i u hu
    simp only [L₁, hF₁b i hu, ← add_smul, sub_add_cancel, one_smul]
  have hL₁0 : ∀ i u, L₁ 0 i u = D.family i u := fun i u => by simp [L₁]
  have hL₁1 : ∀ i u, L₁ 1 i u = F₁ i u := fun i u => by simp [L₁]
  -- homotopy extension on the disk along `h' ∘ L₁`
  set b : ℝ → CubeSp (dims σ) → Fin r → Fin d → ℝ := fun s u i => D.h' (L₁ s i (D.trans' u i))
  have htrans'S : ∀ u ∈ sphere (0 : CubeSp (dims σ)) (1 / 2), D.trans' u ∈ closedBall 0 1 :=
    fun u hu => sphere_subset_closedBall (D.trans'_mem_sphere hu)
  have hb : IsHtpy b (sphere 0 (1 / 2)) (OffDiag r d D.β) := by
    refine ⟨continuousOn_pi.2 fun i => ?_, fun s hs u hu =>
      D.offDiag_h' (D.tup_mem_offDiag (hL₁p s hs) (hL₁b s) (D.trans'_mem_sphere hu))⟩
    refine D.h'_cont.comp ((hL₁c i).comp (continuous_fst.continuousOn.prodMk
      ((continuous_apply i).comp_continuousOn (D.continuousOn_trans'.comp
        continuous_snd.continuousOn (mapsTo_prod_snd.mono_right sphere_subset_closedBall))))
      fun (p : ℝ × CubeSp (dims σ)) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ sphere 0 (1 / 2)) =>
        ⟨hp.1, mem_cube_of_closedBall (htrans'S _ hp.2) i⟩)
      fun (p : ℝ × CubeSp (dims σ)) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ sphere 0 (1 / 2)) =>
        (hL₁p p.1 hp.1 i).2.1 (mem_cube_of_closedBall (htrans'S _ hp.2) i)
  obtain ⟨Q4, hQ4, hQ40, hQ4S⟩ := exists_hep_closedBall (E := CubeSp (dims σ)) (R := 1 / 2)
    (by norm_num) hΨ0 hΨ0m hb fun u hu => by
      funext i
      simp only [b, hL₁0, D.h'_family_trans' (sphere_subset_closedBall hu), hΨ0S u hu, fr]
  -- the input of local realization
  set ΨL : CubeSp (dims σ) → Fin r → Fin d → ℝ := fun v i => D.h (Q4 1 (D.trans v) i)
  have hQ41 : ContinuousOn (Q4 1) (closedBall 0 (1 / 2)) := hQ4.continuousOn_slice hI1
  have hΨLc : ContinuousOn ΨL (CubeProd (dims σ)) :=
    continuousOn_pi.2 fun i => D.h_cont.comp ((continuous_apply i).comp_continuousOn
      (hQ41.comp D.continuousOn_trans D.trans_mapsTo)) fun v hv =>
        (hQ4.mapsTo 1 hI1 (D.trans_mapsTo hv)).1 i
  have hΨLm : MapsTo ΨL (CubeProd (dims σ)) (OffDiag r d (Cube d)) := fun v hv =>
    D.offDiag_h (hQ4.mapsTo 1 hI1 (D.trans_mapsTo hv))
  have hΨLS : EqOn ΨL (tup F₁) (CubeProdBd (dims σ)) := by
    intro v hv
    funext i
    have hvb : v ∈ closedBall (0 : CubeSp (dims σ)) 1 := sphere_subset_closedBall hv
    simp only [ΨL, tup]
    rw [hQ4S 1 hI1 _ (D.trans_mem_sphere hv)]
    simp only [b, hL₁1, D.trans'_trans hvb]
    exact D.h_h' _ ((hF₁p i).2.1 (mem_cube_of_closedBall hvb i))
  -- local realization, or low connectivity
  obtain ⟨Fl, G, hFlc, hFlp, hFl0, hFl1, hGc, hGm, hG0, hG1⟩ :
      ∃ (Fl : ℝ → CubeFamily r d (dims σ)) (G : ℝ → CubeSp (dims σ) → Fin r → Fin d → ℝ),
      (∀ i, ContinuousOn (fun p : ℝ × (Fin (dims σ i) → ℝ) => Fl p.1 i p.2)
        (Icc 0 1 ×ˢ Cube (dims σ i))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, IsProperFamily (Fl t) ∧ ∀ i, EqOn (Fl t i) (F₁ i) (sphere 0 1)) ∧
      (∀ i, EqOn (Fl 0 i) (F₁ i) (Cube (dims σ i))) ∧ RFoldFree (Fl 1) ∧
      ContinuousOn (fun p : ℝ × CubeSp (dims σ) => G p.1 p.2) (Icc 0 1 ×ˢ CubeProd (dims σ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, MapsTo (G t) (CubeProd (dims σ)) (OffDiag r d (Cube d)) ∧
        EqOn (G t) (tup (Fl t)) (CubeProdBd (dims σ))) ∧
      EqOn (G 0) ΨL (CubeProd (dims σ)) ∧ EqOn (G 1) (tup (Fl 1)) (CubeProd (dims σ)) := by
    by_cases hw1 : (r - 1) * d ≤ ∑ i, dims σ i + 1
    · exact lr (dims σ) hr hmono hW hw1 hcod F₁ hF₁p hF₁R hF₁f ΨL hΨLc hΨLm hΨLS
    · push Not at hw1
      have htc : ContinuousOn (tup F₁) (CubeProd (dims σ)) := continuousOn_pi.2 fun i =>
        (hF₁p i).1.comp (continuous_apply i).continuousOn fun v hv => mem_cube_of_closedBall hv i
      have htm : MapsTo (tup F₁) (CubeProd (dims σ)) (OffDiag r d (Cube d)) := fun v hv =>
        ⟨fun i => (hF₁p i).2.1 (mem_cube_of_closedBall hv i), hF₁f v hv⟩
      obtain ⟨G, hGc, hGm, hG0, hG1⟩ := lowConnProd hw1 hΨLc htc hΨLm htm hΨLS
      refine ⟨fun _ => F₁, G, fun i => (hF₁p i).1.comp continuous_snd.continuousOn
        fun p hp => hp.2, fun t _ => ⟨hF₁p, fun _ _ _ => rfl⟩, fun _ _ _ => rfl, hF₁f, hGc,
        fun t ht => ⟨(hGm t ht).1, fun v hv => ((hGm t ht).2 hv).trans (hΨLS hv)⟩, hG0, hG1⟩
  -- the local homotopy
  set L : ℝ → CubeFamily r d (dims σ) := fun t i u =>
    htpyConcat (fun s u => L₁ s i u) (fun s u => Fl s i u) t u
  have hLc : ∀ i, ContinuousOn (fun p : ℝ × (Fin (dims σ i) → ℝ) => L p.1 i p.2)
      (Icc 0 1 ×ˢ Cube (dims σ i)) := by
    intro i
    have h1 : IsHtpy (fun s u => L₁ s i u) (Cube (dims σ i)) (Cube d) :=
      ⟨hL₁c i, fun s hs => (hL₁p s hs i).2.1⟩
    have h2 : IsHtpy (fun s u => Fl s i u) (Cube (dims σ i)) (Cube d) :=
      ⟨hFlc i, fun s hs => ((hFlp s hs).1 i).2.1⟩
    exact (h1.concat h2 (fun u hu => by rw [hL₁1, hFl0 i hu]) isClosed_closedBall).cont
  have hLp : ∀ t ∈ Icc (0 : ℝ) 1, IsProperFamily (L t) := by
    intro t ht
    simp only [L, htpyConcat]
    split_ifs with h
    · exact hL₁p _ ⟨by linarith [ht.1], by linarith⟩
    · exact (hFlp _ ⟨by linarith, by linarith [ht.2]⟩).1
  have hLb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, EqOn (L t i) (D.family i) (sphere 0 1) := by
    intro t ht i u hu
    simp only [L, htpyConcat]
    split_ifs with h
    · exact hL₁b _ i hu
    · rw [(hFlp _ ⟨by linarith, by linarith [ht.2]⟩).2 i hu, hF₁b i hu]
  have hL1 : ∀ i u, L 1 i u = Fl 1 i u := fun i u => by simp [L]
  -- the disk homotopy after realization
  set Q5 : ℝ → CubeSp (dims σ) → Fin r → Fin d → ℝ := fun s u i => D.h' (G s (D.trans' u) i)
  have hQ5 : IsHtpy Q5 (closedBall 0 (1 / 2)) (OffDiag r d D.β) := by
    refine ⟨continuousOn_pi.2 fun i => ?_, fun s hs u hu =>
      D.offDiag_h' ((hGm s hs).1 (D.trans'_mapsTo hu))⟩
    refine D.h'_cont.comp ((continuous_apply i).comp_continuousOn (hGc.comp
      (continuous_fst.continuousOn.prodMk (D.continuousOn_trans'.comp continuous_snd.continuousOn
        mapsTo_prod_snd))
        fun (p : ℝ × CubeSp (dims σ)) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall 0 (1 / 2)) =>
          (⟨hp.1, D.trans'_mapsTo hp.2⟩ : p.1 ∈ Icc (0 : ℝ) 1 ∧ D.trans' p.2 ∈ CubeProd (dims σ))))
      fun (p : ℝ × CubeSp (dims σ)) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall 0 (1 / 2)) =>
        ((hGm p.1 hp.1).1 (D.trans'_mapsTo hp.2)).1 i
  have hQ : IsHtpy (htpyConcat Q4 Q5) (closedBall 0 (1 / 2)) (Ydel r d) := by
    refine (hQ4.mono_right fun _ hy => hy.2).concat (hQ5.mono_right fun _ hy => hy.2)
      (fun u hu => ?_) isClosed_closedBall
    funext i
    simp only [Q5]
    rw [hG0 (D.trans'_mapsTo hu)]
    simp only [ΨL, D.trans_trans' hu]
    exact (D.h'_h _ ((hQ4.mapsTo 1 hI1 hu).1 i)).symm
  refine ⟨L, htpyConcat Q4 Q5, hLc, hLp, fun i u hu => ?_, hLb, ?_, hQ, fun u hu => ?_,
    fun t ht u hu => ?_, fun u hu => ?_⟩
  · simp [L, hL₁0]
  · intro x hx; obtain ⟨i, j, h⟩ := hFl1 x hx; exact ⟨i, j, by rw [hL1, hL1]; exact h⟩
  · simp [hQ40 u hu]
  · funext i
    simp only [htpyConcat, L]
    split_ifs with h
    · rw [hQ4S _ ⟨by linarith [ht.1], by linarith⟩ u hu]
    · simp only [Q5]
      rw [((hGm _ ⟨by linarith, by linarith [ht.2]⟩).2 (D.trans'_mem_sphere hu))]
      rfl
  · funext i
    simp only [htpyConcat_one, Q5, hL1]
    rw [hG1 (D.trans'_mapsTo hu)]
    rfl

end BallData

end TopComb.MW
