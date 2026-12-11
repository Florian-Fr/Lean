module

public import TopComb.MW.R2.RealizationAux

@[expose] public section

/-!
# Local realization, the difference stage

In the product model `ℝ^p × ℝ^c` of the chart, the moving map is `s ↦ (g s, h s)` with `h ≠ 0`
(the two balls are disjoint), and `Θ₀` is any map of the product cube into `ℝ^{p+c} − 0` equal to
the 2-point difference `(g s − x, h s)` on the boundary sphere.

`TopComb.MW.R2.exists_agreeAlong_diff` produces `h₂ : [-1,1]^q → ℝ^c − 0`, equal to `h` on the boundary,
of norm `< 1` inside, such that `Θ₀` agrees with `(g s − x, h₂ s)` along the boundary homotopy
`(g s − x, (1 − t) h s + t h₂ s)`.

## Proof

Four homotopies, then a change of boundary path:
1. homotopy extension along the boundary shear `((1 − t) g s − x, h s)`; the end is
   `prodMap h` on the boundary;
2. `FrOntoProdStmt` gives `h₁` and agreement with `prodMap h₁` along `prodMap ((1 − t) h + t h₁)`;
3. the global homotopy `prodMap ((1 − t) h₁ + t h₂)`, with `h₂ = μ h₁` a positive rescaling of
   norm `< 1` inside;
4. the global shear `(t g s − x, h₂ s)`.

All four boundary homotopies are `t ↦ Ω (γᵢ t)` for the family
`Ω (σ, a, b) = (σ g s − x, a h s + b h₁ s + (1 − a − b) h₂ s)` and paths `γᵢ` in the convex set
`[0,1] × ℝ²`, on which `Ω` avoids `0` on the boundary sphere (the shear, `TopComb.MW.R2.shear_ne_zero`).
So the concatenated boundary path can be replaced by `t ↦ Ω (1, 1 − t, 0)`
(`TopComb.MW.R2.AgreeAlong.congr_path`).
-/

namespace TopComb.MW

namespace R2

open Set Metric

/-- **The difference stage of local realization.** -/
theorem exists_agreeAlong_diff (hFr : FrOntoProdStmt) {p q c : ℕ} (hc : 3 ≤ c)
    (hqc : q + 3 ≤ 2 * c) {g : (Fin q → ℝ) → Fin p → ℝ} {h : (Fin q → ℝ) → Fin c → ℝ}
    (hgc : ContinuousOn g (Cube q)) (hhc : ContinuousOn h (Cube q))
    (hh0 : MapsTo h (Cube q) {0}ᶜ) (hg1 : ∀ s ∈ Cube q, s ∉ CubeBd q → ‖g s‖ < 1)
    (hh1 : ∀ s ∈ CubeBd q, ‖h s‖ ≤ 1)
    {Θ₀ : (Fin p → ℝ) × (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ)}
    (hΘc : ContinuousOn Θ₀ (closedBall 0 1)) (hΘZ : MapsTo Θ₀ (closedBall 0 1) {0}ᶜ)
    (hΘb : ∀ z ∈ sphere (0 : (Fin p → ℝ) × (Fin q → ℝ)) 1, Θ₀ z = (g z.2 - z.1, h z.2)) :
    ∃ h₂ : (Fin q → ℝ) → Fin c → ℝ,
      ContinuousOn h₂ (Cube q) ∧ MapsTo h₂ (Cube q) {0}ᶜ ∧ EqOn h₂ h (CubeBd q) ∧
      (∀ s ∈ Cube q, ‖h₂ s‖ ≤ 1) ∧ (∀ s ∈ Cube q, s ∉ CubeBd q → ‖h₂ s‖ < 1) ∧
      AgreeAlong {0}ᶜ Θ₀ (fun z => (g z.2 - z.1, h₂ z.2))
        (fun t z => (g z.2 - z.1, (1 - t) • h z.2 + t • h₂ z.2)) := by
  -- points of the boundary sphere have their second coordinate in the cube
  have hsph : ∀ z ∈ sphere (0 : (Fin p → ℝ) × (Fin q → ℝ)) 1, z.2 ∈ Cube q := by
    intro z hz
    have := mem_sphere_zero_iff_norm.1 hz
    rw [Prod.norm_def] at this
    exact mem_closedBall_zero_iff.2 (this ▸ le_max_right _ _)
  have hball : ∀ z ∈ closedBall (0 : (Fin p → ℝ) × (Fin q → ℝ)) 1, z.2 ∈ Cube q := by
    intro z hz
    have := mem_closedBall_zero_iff.1 hz
    rw [Prod.norm_def] at this
    exact mem_closedBall_zero_iff.2 ((le_max_right _ _).trans this)
  -- step 1: homotopy extension along the boundary shear
  set B : ℝ → (Fin p → ℝ) × (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ) :=
    fun σ z => ((1 - σ) • g z.2 - z.1, h z.2) with hBdef
  have hBc : ContinuousOn (fun w : ℝ × ((Fin p → ℝ) × (Fin q → ℝ)) => B w.1 w.2)
      (Icc 0 1 ×ˢ sphere 0 1) := by
    have hm : MapsTo (fun w : ℝ × ((Fin p → ℝ) × (Fin q → ℝ)) => w.2.2)
        (Icc 0 1 ×ˢ sphere 0 1) (Cube q) := fun w hw => hsph _ hw.2
    have hs : ContinuousOn (fun w : ℝ × ((Fin p → ℝ) × (Fin q → ℝ)) => w.2.2)
        (Icc 0 1 ×ˢ sphere 0 1) := (continuous_snd.comp continuous_snd).continuousOn
    refine ContinuousOn.prodMk ?_ (hhc.comp hs hm)
    exact ((continuous_const.sub continuous_fst).continuousOn.smul (hgc.comp hs hm)).sub
      (continuous_fst.comp continuous_snd).continuousOn
  have hBZ : ∀ σ ∈ Icc (0 : ℝ) 1, MapsTo (B σ) (sphere 0 1) {0}ᶜ := by
    intro σ hσ z hz
    exact shear_ne_zero (c := c) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ hg1 hz
      fun _ => hh0 (hsph z hz)
  have hB0 : EqOn (B 0) Θ₀ (sphere 0 1) := fun z hz => by
    rw [hΘb z hz]
    simp [B]
  obtain ⟨G, hGc, hGZ, hG0, hGb⟩ := exists_hep_ball hΘc hΘZ hBc hBZ hB0
  have AA1 : AgreeAlong {0}ᶜ Θ₀ (G 1) B := ⟨G, hGc, hGZ, hG0, fun _ _ => rfl, hGb⟩
  have hG1c : ContinuousOn (G 1) (closedBall 0 1) :=
    hGc.comp (f := fun z : (Fin p → ℝ) × (Fin q → ℝ) => ((1 : ℝ), z)) (s := closedBall 0 1)
      (Continuous.continuousOn (by fun_prop)) fun z hz => ⟨⟨zero_le_one, le_rfl⟩, hz⟩
  have hG1b : EqOn (G 1) (prodMap h) (sphere 0 1) := fun z hz => by
    rw [hGb 1 ⟨zero_le_one, le_rfl⟩ hz]
    simp [B, prodMap]
  -- step 2: Freudenthal surjectivity
  obtain ⟨h₁, hh₁c, hh₁0, hh₁b, AA2⟩ := hFr p q c hc hqc h hhc hh0 (G 1) hG1c
    (hGZ 1 ⟨zero_le_one, le_rfl⟩) hG1b
  -- step 3: the rescaling `h₂ = μ h₁`
  set μ : (Fin q → ℝ) → ℝ := fun s => ((1 + ‖s‖) / 2) / max 1 ‖h₁ s‖ with hμdef
  set h₂ : (Fin q → ℝ) → Fin c → ℝ := fun s => μ s • h₁ s with hh₂def
  have hmax : ∀ s, 0 < max 1 ‖h₁ s‖ := fun s => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hμpos : ∀ s, 0 < μ s := fun s => div_pos (by positivity) (hmax s)
  have hμc : ContinuousOn μ (Cube q) :=
    ((by fun_prop : Continuous fun s : Fin q → ℝ => (1 + ‖s‖) / 2).continuousOn).div
      ((continuous_const.max continuous_norm).comp_continuousOn hh₁c)
      fun s _ => (hmax s).ne'
  have hh₂c : ContinuousOn h₂ (Cube q) := hμc.smul hh₁c
  have hh₂0 : MapsTo h₂ (Cube q) {0}ᶜ := fun s hs =>
    smul_ne_zero (hμpos s).ne' (hh₁0 hs)
  have hnormh₂ : ∀ s, ‖h₂ s‖ ≤ (1 + ‖s‖) / 2 := by
    intro s
    rw [hh₂def, norm_smul, Real.norm_eq_abs, abs_of_pos (hμpos s), hμdef]
    simp only
    rw [div_mul_eq_mul_div, div_le_iff₀ (hmax s)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hh₂b : EqOn h₂ h (CubeBd q) := by
    intro s hs
    have hs1 : ‖s‖ = 1 := mem_sphere_zero_iff_norm.1 hs
    have h1 : h₁ s = h s := hh₁b hs
    simp only [h₂, μ, hs1, h1, max_eq_left (hh1 s hs)]
    norm_num
  have hh₂le : ∀ s ∈ Cube q, ‖h₂ s‖ ≤ 1 := fun s hs => by
    have := hnormh₂ s
    have := mem_closedBall_zero_iff.1 hs
    linarith
  have hh₂lt : ∀ s ∈ Cube q, s ∉ CubeBd q → ‖h₂ s‖ < 1 := fun s hs hsb => by
    have h1 := hnormh₂ s
    have h2 : ‖s‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 hs)
      fun h => hsb (mem_sphere_zero_iff_norm.2 h)
    linarith
  -- the family `Ω`
  set Ω : ℝ × ℝ × ℝ → (Fin p → ℝ) × (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ) :=
    fun v z => (v.1 • g z.2 - z.1, v.2.1 • h z.2 + v.2.2 • h₁ z.2 + (1 - v.2.1 - v.2.2) • h₂ z.2)
    with hΩdef
  set P : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ univ
  have hP : Convex ℝ P := (convex_Icc 0 1).prod convex_univ
  have hΩc : ContinuousOn (fun w : (ℝ × ℝ × ℝ) × ((Fin p → ℝ) × (Fin q → ℝ)) => Ω w.1 w.2)
      (P ×ˢ sphere 0 1) := by
    have hm : MapsTo (fun w : (ℝ × ℝ × ℝ) × ((Fin p → ℝ) × (Fin q → ℝ)) => w.2.2)
        (P ×ˢ sphere 0 1) (Cube q) := fun w hw => hsph _ hw.2
    have hs : ContinuousOn (fun w : (ℝ × ℝ × ℝ) × ((Fin p → ℝ) × (Fin q → ℝ)) => w.2.2)
        (P ×ˢ sphere 0 1) := (continuous_snd.comp continuous_snd).continuousOn
    refine ContinuousOn.prodMk ?_ ?_
    · exact ((continuous_fst.comp continuous_fst).continuousOn.smul (hgc.comp hs hm)).sub
        (continuous_fst.comp continuous_snd).continuousOn
    · have t1 : ContinuousOn (fun w : (ℝ × ℝ × ℝ) × ((Fin p → ℝ) × (Fin q → ℝ)) =>
          w.1.2.1 • h w.2.2) (P ×ˢ sphere 0 1) :=
        ContinuousOn.smul (by fun_prop : Continuous fun w : (ℝ × ℝ × ℝ) ×
          ((Fin p → ℝ) × (Fin q → ℝ)) => w.1.2.1).continuousOn (hhc.comp hs hm)
      have t2 : ContinuousOn (fun w : (ℝ × ℝ × ℝ) × ((Fin p → ℝ) × (Fin q → ℝ)) =>
          w.1.2.2 • h₁ w.2.2) (P ×ˢ sphere 0 1) :=
        ContinuousOn.smul (by fun_prop : Continuous fun w : (ℝ × ℝ × ℝ) ×
          ((Fin p → ℝ) × (Fin q → ℝ)) => w.1.2.2).continuousOn (hh₁c.comp hs hm)
      have t3 : ContinuousOn (fun w : (ℝ × ℝ × ℝ) × ((Fin p → ℝ) × (Fin q → ℝ)) =>
          (1 - w.1.2.1 - w.1.2.2) • h₂ w.2.2) (P ×ˢ sphere 0 1) :=
        ContinuousOn.smul (by fun_prop : Continuous fun w : (ℝ × ℝ × ℝ) ×
          ((Fin p → ℝ) × (Fin q → ℝ)) => 1 - w.1.2.1 - w.1.2.2).continuousOn (hh₂c.comp hs hm)
      exact (t1.add t2).add t3
  have hΩZ : ∀ v ∈ P, MapsTo (Ω v) (sphere 0 1) {0}ᶜ := by
    intro v hv z hz
    refine shear_ne_zero (c := c) hv.1 hg1 hz fun hzb => ?_
    have e : v.2.1 • h z.2 + v.2.2 • h₁ z.2 + (1 - v.2.1 - v.2.2) • h₂ z.2 = h z.2 := by
      rw [hh₁b hzb, hh₂b hzb]
      module
    rw [e]
    exact hh0 (sphere_subset_closedBall hzb)
  -- step 3 and 4 as homotopies
  set L : ℝ → (Fin p → ℝ) × (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ) :=
    fun t z => Ω (0, 0, 1 - t) z
  set S : ℝ → (Fin p → ℝ) × (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ) :=
    fun t z => Ω (t, 0, 0) z
  have hΩc' : ∀ γ : ℝ → ℝ × ℝ × ℝ, Continuous γ → MapsTo γ (Icc 0 1) P →
      ContinuousOn (fun w : ℝ × ((Fin p → ℝ) × (Fin q → ℝ)) => Ω (γ w.1) w.2)
        (Icc 0 1 ×ˢ closedBall 0 1) := by
    intro γ hγ hγP
    have hm : MapsTo (fun w : ℝ × ((Fin p → ℝ) × (Fin q → ℝ)) => w.2.2)
        (Icc 0 1 ×ˢ closedBall 0 1) (Cube q) := fun w hw => hball _ hw.2
    have hs : ContinuousOn (fun w : ℝ × ((Fin p → ℝ) × (Fin q → ℝ)) => w.2.2)
        (Icc 0 1 ×ˢ closedBall 0 1) := (continuous_snd.comp continuous_snd).continuousOn
    have hγ1 : Continuous fun w : ℝ × ((Fin p → ℝ) × (Fin q → ℝ)) => (γ w.1).1 :=
      continuous_fst.comp (hγ.comp continuous_fst)
    have hγ2 : Continuous fun w : ℝ × ((Fin p → ℝ) × (Fin q → ℝ)) => (γ w.1).2.1 :=
      (continuous_fst.comp continuous_snd).comp (hγ.comp continuous_fst)
    have hγ3 : Continuous fun w : ℝ × ((Fin p → ℝ) × (Fin q → ℝ)) => (γ w.1).2.2 :=
      (continuous_snd.comp continuous_snd).comp (hγ.comp continuous_fst)
    refine ContinuousOn.prodMk ?_ ?_
    · exact (hγ1.continuousOn.smul (hgc.comp hs hm)).sub
        (continuous_fst.comp continuous_snd).continuousOn
    · exact ((hγ2.continuousOn.smul (hhc.comp hs hm)).add
        (hγ3.continuousOn.smul (hh₁c.comp hs hm))).add
        (((continuous_const.sub hγ2).sub hγ3).continuousOn.smul (hh₂c.comp hs hm))
  have hLZ : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (L t) (closedBall 0 1) {0}ᶜ := by
    intro t ht z hz h0
    have h2 := congrArg Prod.snd h0
    simp only [L, Ω, Prod.snd_zero] at h2
    have e : (0 : ℝ) • h z.2 + (1 - t) • h₁ z.2 + (1 - 0 - (1 - t)) • h₂ z.2 =
        ((1 - t) + t * μ z.2) • h₁ z.2 := by
      simp only [h₂]
      module
    rw [e] at h2
    have hpos : 0 < (1 - t) + t * μ z.2 := by
      rcases ht.1.lt_or_eq with h | h
      · nlinarith [hμpos z.2, ht.2]
      · rw [← h]; simp
    exact smul_ne_zero hpos.ne' (hh₁0 (hball z hz)) h2
  have hSZ : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (S t) (closedBall 0 1) {0}ᶜ := by
    intro t ht z hz h0
    have h2 := congrArg Prod.snd h0
    simp only [S, Ω, Prod.snd_zero, zero_smul, zero_add, sub_zero, one_smul] at h2
    exact hh₂0 (hball z hz) h2
  have AA3 : AgreeAlong {0}ᶜ (L 0) (L 1) L := AgreeAlong.of_homotopy
    (hΩc' (fun t => (0, 0, 1 - t)) (by fun_prop) fun t ht => ⟨⟨le_rfl, zero_le_one⟩, trivial⟩)
    hLZ
  have AA4 : AgreeAlong {0}ᶜ (S 0) (S 1) S := AgreeAlong.of_homotopy
    (hΩc' (fun t => (t, 0, 0)) (by fun_prop) fun t ht => ⟨ht, trivial⟩) hSZ
  -- matching the end points
  have e12 : EqOn (prodMap h₁) (L 0) (closedBall 0 1) := fun z _ => by
    simp only [L, Ω, prodMap]
    ext : 1
    · simp
    · module
  have e23 : EqOn (L 1) (S 0) (closedBall 0 1) := fun z _ => by
    simp only [L, S, Ω]
    ext : 1
    · simp
    · module
  have AA3' : AgreeAlong {0}ᶜ (prodMap h₁) (L 1) L :=
    AA3.congr e12.symm (fun _ _ => rfl) fun _ _ _ _ => rfl
  have AA4' : AgreeAlong {0}ᶜ (L 1) (S 1) S :=
    AA4.congr e23.symm (fun _ _ => rfl) fun _ _ _ _ => rfl
  have AA := ((AA1.trans AA2).trans AA3').trans AA4'
  -- the boundary path is `Ω` along a concatenated path in `P`
  set γ₁ : ℝ → ℝ × ℝ × ℝ := fun t => (1 - t, 1, 0)
  set γ₂ : ℝ → ℝ × ℝ × ℝ := fun t => (0, 1 - t, t)
  set γ₃ : ℝ → ℝ × ℝ × ℝ := fun t => (0, 0, 1 - t)
  set γ₄ : ℝ → ℝ × ℝ × ℝ := fun t => (t, 0, 0)
  have hB1 : (fun t => Ω (γ₁ t)) = B := by
    funext t z
    simp only [Ω, γ₁, B]
    ext : 1
    · rfl
    · module
  have hB2 : (fun t => Ω (γ₂ t)) = fun t => prodMap fun s => (1 - t) • h s + t • h₁ s := by
    funext t z
    simp only [Ω, γ₂, prodMap]
    ext : 1
    · simp
    · module
  have hexp : (fun t => Ω (pconcat (pconcat (pconcat γ₁ γ₂) γ₃) γ₄ t)) =
      concat (concat (concat B fun t => prodMap fun s => (1 - t) • h s + t • h₁ s) L) S := by
    rw [comp_pconcat, comp_pconcat, comp_pconcat, hB1, hB2]
  rw [← hexp] at AA
  have hcont : ∀ a b c' : ℝ → ℝ, Continuous a → Continuous b → Continuous c' →
      ContinuousOn (fun t => (a t, b t, c' t)) (Icc (0 : ℝ) 1) := fun a b c' ha hb hc =>
    (ha.prodMk (hb.prodMk hc)).continuousOn
  have hγc : ContinuousOn (pconcat (pconcat (pconcat γ₁ γ₂) γ₃) γ₄) (Icc 0 1) := by
    refine continuousOn_pconcat (continuousOn_pconcat (continuousOn_pconcat
      (hcont _ _ _ (by fun_prop) (by fun_prop) (by fun_prop))
      (hcont _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)) (by simp [γ₁, γ₂]))
      (hcont _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)) ?_)
      (hcont _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)) ?_
    · rw [pconcat_one]; simp [γ₂, γ₃]
    · rw [pconcat_one]; simp [γ₃, γ₄]
  have hγP : MapsTo (pconcat (pconcat (pconcat γ₁ γ₂) γ₃) γ₄) (Icc 0 1) P := by
    refine mapsTo_pconcat (mapsTo_pconcat (mapsTo_pconcat ?_ ?_) ?_) ?_
    · exact fun t ht => ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, trivial⟩
    · exact fun t ht => ⟨⟨le_rfl, zero_le_one⟩, trivial⟩
    · exact fun t ht => ⟨⟨le_rfl, zero_le_one⟩, trivial⟩
    · exact fun t ht => ⟨ht, trivial⟩
  have hfin := AgreeAlong.congr_path hP hΩc hΩZ hγc
    (γ' := fun t => (1, 1 - t, 0)) (hcont _ _ _ (by fun_prop) (by fun_prop) (by fun_prop))
    hγP (fun t ht => ⟨⟨zero_le_one, le_rfl⟩, trivial⟩)
    (by simp only [pconcat_zero, γ₁]; norm_num) (by simp only [pconcat_one, γ₄]; norm_num) AA
  refine ⟨h₂, hh₂c, hh₂0, hh₂b, hh₂le, hh₂lt, hfin.congr (fun _ _ => rfl) ?_ ?_⟩
  · intro z _
    simp only [S, Ω]
    ext : 1
    · simp
    · module
  · intro t _ z _
    simp only [Ω]
    ext : 1
    · simp
    · module

end R2

end TopComb.MW
