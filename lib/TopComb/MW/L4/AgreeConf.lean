module

public import TopComb.MW.R2.RealizationAux

@[expose] public section

/-!
# From agreement of differences to agreement of configurations

Abstract form of the pairs stage of `TopComb.MW.R2.localRealization2` (from differences back to
pairs, as an explicit homotopy). Let `Z ⊆ C` be a set of configurations described by a continuous
linear "difference" map `Δ : C → V`: `y ∈ Z ↔ y ∈ K ∧ Δ y ≠ 0` with `K` convex, and let
`β : V − 0 → Z` be a continuous section up to positive scalars: `Δ (β w) = c • w`, `c > 0`.
Then the straight line from `y` to `β (Δ y)` stays in `Z`, and
`TopComb.MW.L4.agreeAlong_of_diff`: if `Δ ∘ A` and `Δ ∘ B` agree in `V − 0` along `Δ ∘ γ`, then `A`
and `B` agree in `Z` along `γ`.

Also `TopComb.MW.R2.AgreeAlong.comp_right`: precomposition with a map preserving the unit ball and
the unit sphere.
-/

noncomputable section

open Set Metric

namespace TopComb.MW

namespace R2.AgreeAlong

variable {E E' T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace T]

/-- Precomposition with a continuous map preserving the unit ball and the unit sphere. -/
theorem comp_right {Z : Set T} {A B : E → T} {β : ℝ → E → T} (h : AgreeAlong Z A B β)
    {τ : E' → E} (hτ : Continuous τ) (hτb : MapsTo τ (closedBall 0 1) (closedBall 0 1))
    (hτs : MapsTo τ (sphere 0 1) (sphere 0 1)) :
    AgreeAlong Z (A ∘ τ) (B ∘ τ) (fun t => β t ∘ τ) := by
  obtain ⟨G, hG, hGZ, h0, h1, hb⟩ := h
  refine ⟨fun t => G t ∘ τ, ?_, fun t ht => (hGZ t ht).comp hτb, fun x hx => h0 (hτb hx),
    fun x hx => h1 (hτb hx), fun t ht x hx => hb t ht (hτs hx)⟩
  exact hG.comp (f := fun p : ℝ × E' => (p.1, τ p.2)) (Continuous.continuousOn (by fun_prop))
    fun p hp => ⟨hp.1, hτb hp.2⟩

end R2.AgreeAlong

namespace L4

open R2

variable {E C V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup C]
  [NormedSpace ℝ C] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **From differences to configurations.** -/
theorem agreeAlong_of_diff {Z K : Set C} (hK : Convex ℝ K) (Δ : C →L[ℝ] V)
    (hZ : ∀ y, y ∈ Z ↔ y ∈ K ∧ Δ y ≠ 0) {β : V → C} (hβc : ContinuousOn β {0}ᶜ)
    (hβZ : MapsTo β {0}ᶜ Z) (hΔβ : ∀ w ≠ 0, ∃ c : ℝ, 0 < c ∧ Δ (β w) = c • w)
    {A B : E → C} {γ : ℝ → E → C}
    (hA : MapsTo A (closedBall 0 1) Z) (hB : MapsTo B (closedBall 0 1) Z)
    (hAc : ContinuousOn A (closedBall 0 1)) (hBc : ContinuousOn B (closedBall 0 1))
    (hγc : ContinuousOn (fun p : ℝ × E => γ p.1 p.2) (Icc 0 1 ×ˢ sphere 0 1))
    (hγZ : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (γ t) (sphere 0 1) Z)
    (hγ0 : EqOn (γ 0) A (sphere 0 1)) (hγ1 : EqOn (γ 1) B (sphere 0 1))
    (h : AgreeAlong {0}ᶜ (fun z => Δ (A z)) (fun z => Δ (B z)) (fun t z => Δ (γ t z))) :
    AgreeAlong Z A B γ := by
  -- the straightening `S l y = (1 − l) y + l β (Δ y)`
  set S : ℝ → C → C := fun l y => (1 - l) • y + l • β (Δ y) with hS
  have hSc : ContinuousOn (fun p : ℝ × C => S p.1 p.2) (univ ×ˢ Z) := by
    have hb : ContinuousOn (fun p : ℝ × C => β (Δ p.2)) (univ ×ˢ Z) :=
      hβc.comp (Δ.continuous.comp continuous_snd).continuousOn fun p hp => ((hZ _).1 hp.2).2
    have t1 : ContinuousOn (fun p : ℝ × C => (1 - p.1) • p.2) (univ ×ˢ Z) :=
      (Continuous.continuousOn (by fun_prop))
    have t2 : ContinuousOn (fun p : ℝ × C => p.1 • β (Δ p.2)) (univ ×ˢ Z) :=
      continuous_fst.continuousOn.smul hb
    exact t1.add t2
  have hSZ : ∀ l ∈ Icc (0 : ℝ) 1, ∀ y ∈ Z, S l y ∈ Z := by
    intro l hl y hy
    obtain ⟨hyK, hy0⟩ := (hZ y).1 hy
    have hw := (hZ _).1 (hβZ hy0)
    obtain ⟨c, hc, hcw⟩ := hΔβ _ hy0
    refine (hZ _).2 ⟨hK hyK hw.1 (by linarith [hl.2]) hl.1 (by ring), ?_⟩
    rw [hS]
    simp only [map_add, map_smul, hcw, smul_smul, ← add_smul]
    refine smul_ne_zero ?_ hy0
    rcases hl.1.lt_or_eq with h0 | h0
    · nlinarith [hl.2]
    · rw [← h0]; norm_num
  have hS0 : ∀ y, S 0 y = y := fun y => by simp [hS]
  have hS1 : ∀ y, S 1 y = β (Δ y) := fun y => by simp [hS]
  -- the family of boundary homotopies
  set Ω : ℝ × ℝ → E → C := fun v z => S v.1 (γ v.2 z) with hΩ
  have hΩc : ContinuousOn (fun w : (ℝ × ℝ) × E => Ω w.1 w.2) ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ sphere 0 1) :=
    hSc.comp (f := fun w : (ℝ × ℝ) × E => (w.1.1, γ w.1.2 w.2))
      (continuous_fst.comp continuous_fst |>.continuousOn.prodMk
        (hγc.comp (f := fun w : (ℝ × ℝ) × E => (w.1.2, w.2))
          (Continuous.continuousOn (by fun_prop)) fun w hw => ⟨hw.1.2, hw.2⟩))
      fun w hw => ⟨mem_univ _, hγZ _ hw.1.2 hw.2⟩
  have hΩZ : ∀ v ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, MapsTo (Ω v) (sphere 0 1) Z :=
    fun v hv z hz => hSZ _ hv.1 _ (hγZ _ hv.2 hz)
  -- C1: straighten `A`
  have hY1 : ContinuousOn (fun p : ℝ × E => S p.1 (A p.2)) (Icc 0 1 ×ˢ closedBall 0 1) :=
    hSc.comp (f := fun p : ℝ × E => (p.1, A p.2))
      (continuous_fst.continuousOn.prodMk (hAc.comp continuous_snd.continuousOn fun p hp => hp.2))
      fun p hp => ⟨mem_univ _, hA hp.2⟩
  have C1 := AgreeAlong.of_homotopy (Z := Z) (G := fun (l : ℝ) (z : E) => S l (A z)) hY1
    fun l hl z hz => hSZ l hl _ (hA hz)
  have T1 : AgreeAlong Z A (fun z => β (Δ (A z))) (fun t => Ω ((fun l : ℝ => (l, (0 : ℝ))) t)) :=
    C1.congr (fun z _ => hS0 _) (fun z _ => hS1 _) fun t _ z hz => by
      show S t (A z) = S t (γ 0 z)
      rw [hγ0 hz]
  -- C2: the difference agreement pushed forward by `β`
  have C2 := h.map hβc hβZ
  have T2 : AgreeAlong Z (fun z => β (Δ (A z))) (fun z => β (Δ (B z)))
      (fun t => Ω ((fun t : ℝ => ((1 : ℝ), t)) t)) :=
    C2.congr (fun _ _ => rfl) (fun _ _ => rfl) fun t _ z _ => (hS1 _).symm
  -- C3: straighten back to `B`
  have hY3 : ContinuousOn (fun p : ℝ × E => S (1 - p.1) (B p.2)) (Icc 0 1 ×ˢ closedBall 0 1) :=
    hSc.comp (f := fun p : ℝ × E => (1 - p.1, B p.2))
      ((Continuous.continuousOn (by fun_prop)).prodMk
        (hBc.comp continuous_snd.continuousOn fun p hp => hp.2))
      fun p hp => ⟨mem_univ _, hB hp.2⟩
  have C3 := AgreeAlong.of_homotopy (Z := Z) (G := fun (l : ℝ) (z : E) => S (1 - l) (B z)) hY3
    fun l hl z hz => hSZ _ ⟨by linarith [hl.2], by linarith [hl.1]⟩ _ (hB hz)
  have T3 : AgreeAlong Z (fun z => β (Δ (B z))) B
      (fun t => Ω ((fun l : ℝ => (1 - l, (1 : ℝ))) t)) :=
    C3.congr (fun z _ => by simp only [sub_zero]; exact hS1 _)
      (fun z _ => by simp only [sub_self]; exact hS0 _) fun t _ z hz => by
      show S (1 - t) (B z) = S (1 - t) (γ 1 z)
      rw [hγ1 hz]
  -- concatenate and move the boundary path to `t ↦ (0, t)`
  have T : AgreeAlong Z A B
      (fun t => Ω (pconcat (pconcat (fun l : ℝ => (l, (0 : ℝ))) fun t : ℝ => ((1 : ℝ), t))
        (fun l : ℝ => (1 - l, (1 : ℝ))) t)) := by
    rw [comp_pconcat Ω (pconcat (fun l : ℝ => (l, (0 : ℝ))) fun t : ℝ => ((1 : ℝ), t))
      (fun l : ℝ => (1 - l, (1 : ℝ))),
      comp_pconcat Ω (fun l : ℝ => (l, (0 : ℝ))) fun t : ℝ => ((1 : ℝ), t)]
    exact (T1.trans T2).trans T3
  have hP : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := (convex_Icc 0 1).prod (convex_Icc 0 1)
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hγc' : ContinuousOn (pconcat (pconcat (fun l : ℝ => (l, (0 : ℝ)))
      fun t : ℝ => ((1 : ℝ), t)) (fun l : ℝ => (1 - l, (1 : ℝ)))) (Icc 0 1) :=
    continuousOn_pconcat (continuousOn_pconcat (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) rfl) (Continuous.continuousOn (by fun_prop))
      (by rw [pconcat_one]; simp)
  have hγP : MapsTo (pconcat (pconcat (fun l : ℝ => (l, (0 : ℝ))) fun t : ℝ => ((1 : ℝ), t))
      (fun l : ℝ => (1 - l, (1 : ℝ)))) (Icc 0 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    mapsTo_pconcat (mapsTo_pconcat (fun l hl => ⟨hl, hI0⟩) fun t ht => ⟨hI1, ht⟩)
      fun l hl => ⟨⟨by linarith [hl.2], by linarith [hl.1]⟩, hI1⟩
  have T' := AgreeAlong.congr_path (Ω := Ω) (γ' := fun t : ℝ => ((0 : ℝ), t)) hP hΩc hΩZ hγc'
    (Continuous.continuousOn (by fun_prop)) hγP (fun t ht => ⟨hI0, ht⟩)
    (by rw [pconcat_zero, pconcat_zero]) (by rw [pconcat_one]; simp) T
  exact T'.congr (fun _ _ => rfl) (fun _ _ => rfl) fun t _ z _ => hS0 _

end L4

end TopComb.MW
