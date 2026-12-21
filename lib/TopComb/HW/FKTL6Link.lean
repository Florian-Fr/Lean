module

public import TopComb.HW.FKTL6Model
public import TopComb.MW.R2.AgreeAlong

@[expose] public section

/-!
# The link step of Weber's disjoining move: the map of Prop. 5 (input of Weber's Lemma 6)

In the link step of the disjoining move for `r ≥ 1`, the move `H` of `Bd = Δ * B` given by
Prop. 4, restricted to `Q = Δ * A`, has to be compared with the `r`-fold suspension `suspCube r h`
of the model of Prop. 5. Through the collapse map `χ = joinModel cB cD` of `FKTL6Model.lean`,
`Q` is the image of the product cube `[-1,1]ʳ × [-1,1]ʲ` under `κ = χ ∘ suspCube r h₀`
(`h₀ = cB⁻¹ ∘ a`, `a` a chart of `A`). This file produces from `F = H ∘ κ` a map `Θ` of the
product cube into the complement of `ℝᵘ × 0`, equal to `suspCube r h` on the boundary sphere, with
`F` homotopic rel `∂` to `χ ∘ Θ` in `Bd ∖ A_q`.

* `exists_level`: a level `θ < 1` above which a function vanishing on `‖z₁‖ = 1` is `< ½`.
* `ramp`: the ramp `0` on `‖z₁‖ ≤ θ`, `1` on `‖z₁‖ ≥ (1 + θ)/2`.
* `exists_linkTheta`: **the map `Θ`**: `Θ = (1 − ψ) χ⁻¹ F + ψ suspCube r h` (`ψ` the ramp);
  near `‖z₁‖ = 1` the segment stays off `ℝᵘ × 0` because `F` is close to `κ` there in the
  `ℝʳ`-coordinate, and the straight-line homotopy `χ((1 − sψ) χ⁻¹ F + sψ suspCube r h)` is
  continuous at `‖z₁‖ = 1` because `χ` depends only on `w` there (`tendsto_joinModel`).
-/

noncomputable section

open Set Metric Filter Topology Function

namespace TopComb.HW

open IsJoinModel (jw jinv)

/-! ### The ramp -/

section Ramp

variable {r j : ℕ}

/-- In the product cube, the two factors have norm `≤ 1`. -/
theorem norm_fst_le_of_mem {z : (Fin r → ℝ) × (Fin j → ℝ)} (hz : z ∈ closedBall (0 : _) 1) :
    ‖z.1‖ ≤ 1 := (norm_fst_le z).trans (mem_closedBall_zero_iff.1 hz)

theorem norm_snd_le_of_mem {z : (Fin r → ℝ) × (Fin j → ℝ)} (hz : z ∈ closedBall (0 : _) 1) :
    ‖z.2‖ ≤ 1 := (norm_snd_le z).trans (mem_closedBall_zero_iff.1 hz)

/-- A point of the product cube is on the boundary sphere iff one factor has norm `1`. -/
theorem mem_sphere_prod_iff {z : (Fin r → ℝ) × (Fin j → ℝ)} (hz : z ∈ closedBall (0 : _) 1) :
    z ∈ sphere (0 : _) 1 ↔ ‖z.1‖ = 1 ∨ ‖z.2‖ = 1 := by
  rw [mem_sphere_zero_iff_norm, Prod.norm_def]
  have h1 := norm_fst_le_of_mem hz
  have h2 := norm_snd_le_of_mem hz
  constructor
  · intro h
    rcases le_total ‖z.1‖ ‖z.2‖ with hle | hle
    · exact Or.inr (by rwa [max_eq_right hle] at h)
    · exact Or.inl (by rwa [max_eq_left hle] at h)
  · rintro (h | h)
    · exact le_antisymm (max_le h1 h2) (h ▸ le_max_left _ _)
    · exact le_antisymm (max_le h1 h2) (h ▸ le_max_right _ _)

/-- **A level `θ < 1`**: if `f` is continuous on the product cube and vanishes where `‖z₁‖ = 1`,
there is `½ ≤ θ < 1` with `f < ½` wherever `‖z₁‖ ≥ θ`. -/
theorem exists_level {f : (Fin r → ℝ) × (Fin j → ℝ) → ℝ} (hf : ContinuousOn f (closedBall 0 1))
    (h0 : ∀ z ∈ closedBall (0 : (Fin r → ℝ) × (Fin j → ℝ)) 1, ‖z.1‖ = 1 → f z = 0) :
    ∃ θ : ℝ, 1 / 2 ≤ θ ∧ θ < 1 ∧
      ∀ z ∈ closedBall (0 : (Fin r → ℝ) × (Fin j → ℝ)) 1, θ ≤ ‖z.1‖ → f z < 1 / 2 := by
  set C := closedBall (0 : (Fin r → ℝ) × (Fin j → ℝ)) 1 ∩ f ⁻¹' Ici (1 / 2) with hCdef
  have hC : IsCompact C := (isCompact_closedBall _ _).of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici) inter_subset_left
  rcases C.eq_empty_or_nonempty with he | hne
  · refine ⟨1 / 2, le_rfl, by norm_num, fun z hz _ => ?_⟩
    by_contra h
    have : z ∈ C := ⟨hz, not_lt.1 h⟩
    rw [he] at this
    exact this
  · obtain ⟨z₀, hz₀, hmax⟩ := hC.exists_isMaxOn hne
      ((continuous_norm.comp continuous_fst).continuousOn)
    have hz₀1 : ‖z₀.1‖ < 1 := by
      refine lt_of_le_of_ne (norm_fst_le_of_mem hz₀.1) fun h => ?_
      have := hz₀.2
      simp only [mem_preimage, mem_Ici, h0 z₀ hz₀.1 h] at this
      norm_num at this
    refine ⟨max (1 / 2) ((‖z₀.1‖ + 1) / 2), le_max_left _ _, max_lt (by norm_num) (by linarith),
      fun z hz hθ => ?_⟩
    by_contra h
    have hzC : z ∈ C := ⟨hz, not_lt.1 h⟩
    have h1 : ‖z.1‖ ≤ ‖z₀.1‖ := hmax hzC
    have h2 : (‖z₀.1‖ + 1) / 2 ≤ ‖z.1‖ := (le_max_right _ _).trans hθ
    linarith

/-- The ramp: `0` for `‖z₁‖ ≤ θ`, `1` for `‖z₁‖ ≥ (1 + θ)/2`. -/
def ramp (θ : ℝ) (z : (Fin r → ℝ) × (Fin j → ℝ)) : ℝ :=
  min 1 (max 0 ((‖z.1‖ - θ) * (2 / (1 - θ))))

theorem continuous_ramp (θ : ℝ) : Continuous (ramp (r := r) (j := j) θ) := by
  unfold ramp; fun_prop

theorem ramp_nonneg (θ : ℝ) (z : (Fin r → ℝ) × (Fin j → ℝ)) : 0 ≤ ramp θ z :=
  le_min zero_le_one (le_max_left _ _)

theorem ramp_le_one (θ : ℝ) (z : (Fin r → ℝ) × (Fin j → ℝ)) : ramp θ z ≤ 1 := min_le_left _ _

theorem lt_of_ramp_pos {θ : ℝ} (hθ : θ < 1) {z : (Fin r → ℝ) × (Fin j → ℝ)}
    (h : 0 < ramp θ z) : θ < ‖z.1‖ := by
  by_contra h'
  have h1 : (‖z.1‖ - θ) * (2 / (1 - θ)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg zero_le_two (by linarith))
  have : ramp θ z = 0 := by
    unfold ramp; rw [max_eq_left h1, min_eq_right zero_le_one]
  linarith

theorem ramp_eq_one {θ : ℝ} (hθ : θ < 1) {z : (Fin r → ℝ) × (Fin j → ℝ)}
    (h : (1 + θ) / 2 ≤ ‖z.1‖) : ramp θ z = 1 := by
  have hpos : 0 < 1 - θ := by linarith
  have h1 : 1 ≤ (‖z.1‖ - θ) * (2 / (1 - θ)) := by
    rw [mul_div_assoc', le_div_iff₀ hpos]; linarith
  unfold ramp
  rw [max_eq_right (by linarith), min_eq_left h1]

end Ramp

/-! ### The map `Θ` -/

section Theta

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {u r c j : ℕ} {cB : (Fin u → ℝ) × (Fin c → ℝ) → E} {cD : (Fin r → ℝ) → E}
  {Δ B Aq : Set E}

/-- The suspension of a map into the cube lies in the cube. -/
theorem suspCube_mem_closedBall {h : (Fin j → ℝ) → (Fin u → ℝ) × (Fin c → ℝ)}
    {z : (Fin r → ℝ) × (Fin j → ℝ)} (hz : z ∈ closedBall (0 : _) 1) (hh : ‖h z.2‖ ≤ 1) :
    suspCube r h z ∈ closedBall (0 : JM u r c) 1 := by
  rw [mem_closedBall_zero_iff]
  simp only [suspCube, Prod.norm_def, norm_neg] at hh ⊢
  exact max_le (le_trans (le_max_left _ _) hh)
    (max_le (norm_fst_le_of_mem hz) (le_trans (le_max_right _ _) hh))

theorem suspCube_mem_M0 {h : (Fin j → ℝ) → (Fin u → ℝ) × (Fin c → ℝ)}
    {z : (Fin r → ℝ) × (Fin j → ℝ)} (hz : z ∈ closedBall (0 : _) 1) (hh : ‖h z.2‖ ≤ 1)
    (hz1 : ‖z.1‖ < 1) : suspCube r h z ∈ IsJoinModel.M0 u r c :=
  ⟨mem_closedBall_zero_iff.1 (suspCube_mem_closedBall hz hh), by
    simp only [suspCube, norm_neg]; exact hz1⟩

theorem suspCube_w (h : (Fin j → ℝ) → (Fin u → ℝ) × (Fin c → ℝ))
    (z : (Fin r → ℝ) × (Fin j → ℝ)) : (suspCube r h z).2.1 = -z.1 := rfl

/-- On the boundary sphere, `χ ∘ suspCube r h` depends only on `h|∂`. -/
theorem joinModel_suspCube_sphere {h h₀ : (Fin j → ℝ) → (Fin u → ℝ) × (Fin c → ℝ)}
    (hh : EqOn h h₀ (MW.R2.CubeBd j)) {z : (Fin r → ℝ) × (Fin j → ℝ)}
    (hz : z ∈ sphere (0 : _) 1) :
    joinModel cB cD (suspCube r h z) = joinModel cB cD (suspCube r h₀ z) := by
  rcases (mem_sphere_prod_iff (sphere_subset_closedBall hz)).1 hz with h1 | h2
  · have hw : 1 ≤ ‖(suspCube r h z).2.1‖ := by rw [suspCube_w, norm_neg, h1]
    have hw₀ : 1 ≤ ‖(suspCube r h₀ z).2.1‖ := by rw [suspCube_w, norm_neg, h1]
    rw [IsJoinModel.joinModel_of_one_le hw, IsJoinModel.joinModel_of_one_le hw₀, suspCube_w,
      suspCube_w]
  · have : h z.2 = h₀ z.2 := hh (mem_sphere_zero_iff_norm.2 h2)
    simp only [suspCube, this]

/-- **The map `Θ` of the link step.** Let `F` be continuous on the product cube with values in
`Δ * B ∖ A_q`, off `Δ` where `‖z₁‖ < 1`, and equal to `κ = χ ∘ suspCube r h₀` on the boundary
sphere (`‖h₀‖ ≤ 1`). For every `h` continuous on `[-1,1]ʲ` with `h = h₀` on `∂[-1,1]ʲ` there is
`Θ`, continuous on the product cube, missing `ℝᵘ × 0`, equal to `suspCube r h` on the sphere, such
that `F` and `χ ∘ Θ` are homotopic rel `∂` in `Δ * B ∖ A_q`. -/
theorem exists_linkTheta (hM : IsJoinModel cB cD Δ B Aq)
    {h₀ : (Fin j → ℝ) → (Fin u → ℝ) × (Fin c → ℝ)} (hh₀ : ∀ s ∈ MW.R2.Cube j, ‖h₀ s‖ ≤ 1)
    {F : (Fin r → ℝ) × (Fin j → ℝ) → E} (hFc : ContinuousOn F (closedBall 0 1))
    (hFm : MapsTo F (closedBall 0 1) (joinSet Δ B \ Aq))
    (hFΔ : ∀ z ∈ closedBall (0 : (Fin r → ℝ) × (Fin j → ℝ)) 1, ‖z.1‖ < 1 → F z ∉ Δ)
    (hFbd : ∀ z ∈ sphere (0 : (Fin r → ℝ) × (Fin j → ℝ)) 1,
      F z = joinModel cB cD (suspCube r h₀ z))
    {h : (Fin j → ℝ) → (Fin u → ℝ) × (Fin c → ℝ)} (hhc : ContinuousOn h (MW.R2.Cube j))
    (hh : EqOn h h₀ (MW.R2.CubeBd j)) :
    ∃ Θ : (Fin r → ℝ) × (Fin j → ℝ) → JM u r c, ContinuousOn Θ (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : (Fin r → ℝ) × (Fin j → ℝ)) 1, (Θ z).2 ≠ 0) ∧
      EqOn Θ (suspCube r h) (sphere 0 1) ∧
      MW.R2.AgreeAlong (joinSet Δ B \ Aq) F (fun z => joinModel cB cD (Θ z)) (fun _ => F) := by
  set Z := closedBall (0 : (Fin r → ℝ) × (Fin j → ℝ)) 1 with hZ
  have hsnd : ∀ z ∈ Z, z.2 ∈ MW.R2.Cube j := fun z hz =>
    mem_closedBall_zero_iff.2 (norm_snd_le_of_mem hz)
  have hS₀ : ∀ z ∈ Z, suspCube r h₀ z ∈ closedBall (0 : JM u r c) 1 := fun z hz =>
    suspCube_mem_closedBall hz (hh₀ _ (hsnd z hz))
  -- the `ℝʳ`-coordinate of `F` is close to `-z₁` near `‖z₁‖ = 1`
  set f : (Fin r → ℝ) × (Fin j → ℝ) → ℝ := fun z => ‖jw cB cD (F z) + z.1‖ with hfdef
  have hFB : ∀ z ∈ Z, F z ∈ joinSet Δ B := fun z hz => (hFm hz).1
  have hjwF : ContinuousOn (fun z => jw (u := u) (c := c) cB cD (F z)) Z :=
    hM.continuousOn_jw.comp hFc hFB
  have hfc : ContinuousOn f Z :=
    continuous_norm.comp_continuousOn (hjwF.add continuous_fst.continuousOn)
  have hFbd' : ∀ z ∈ Z, ‖z.1‖ = 1 → jw cB cD (F z) = -z.1 := fun z hz h1 => by
    have hzs : z ∈ sphere (0 : (Fin r → ℝ) × (Fin j → ℝ)) 1 :=
      (mem_sphere_prod_iff hz).2 (Or.inl h1)
    rw [hFbd z hzs, hM.jw_joinModel (hS₀ z hz), suspCube_w]
  obtain ⟨θ, hθ1, hθ, hθf⟩ := exists_level hfc fun z hz h1 => by
    simp only [hfdef, hFbd' z hz h1, neg_add_cancel, norm_zero]
  set ψ := ramp (r := r) (j := j) θ with hψ
  -- the map `Y s z`
  set Y : ℝ → (Fin r → ℝ) × (Fin j → ℝ) → JM u r c := fun s z =>
    if ‖z.1‖ < 1 then (1 - s * ψ z) • jinv cB cD (F z) + (s * ψ z) • suspCube r h z
    else suspCube r h z with hYdef
  have hY_lt : ∀ s z, ‖z.1‖ < 1 →
      Y s z = (1 - s * ψ z) • jinv cB cD (F z) + (s * ψ z) • suspCube r h z := fun s z hz => by
    simp only [hYdef, hz, ↓reduceIte]
  have hY_ge : ∀ s z, ¬ ‖z.1‖ < 1 → Y s z = suspCube r h z := fun s z hz => by
    simp only [hYdef, hz, ↓reduceIte]
  have hFnΔ : ∀ z ∈ Z, ‖z.1‖ < 1 → F z ∈ joinSet Δ B \ Δ := fun z hz h1 =>
    ⟨hFB z hz, hFΔ z hz h1⟩
  -- the `ℝʳ`-coordinate of `Y`
  set Wp : ℝ → (Fin r → ℝ) × (Fin j → ℝ) → Fin r → ℝ := fun s z =>
    (1 - s * ψ z) • jw cB cD (F z) + (s * ψ z) • (-z.1) with hWp
  have hYw : ∀ s, ∀ z ∈ Z, (Y s z).2.1 = Wp s z := fun s z hz => by
    by_cases h1 : ‖z.1‖ < 1
    · rw [hY_lt s z h1]
      simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, suspCube_w, hWp]
      rw [hM.jw_jinv (hFnΔ z hz h1)]
    · rw [hY_ge s z h1, suspCube_w]
      have h1' : ‖z.1‖ = 1 := le_antisymm (norm_fst_le_of_mem hz) (not_lt.1 h1)
      simp only [hWp, hFbd' z hz h1']
      rw [← add_smul]; simp
  -- on the sphere, `χ ∘ Y = κ = F`
  have hYbd : ∀ s, ∀ z ∈ sphere (0 : (Fin r → ℝ) × (Fin j → ℝ)) 1,
      joinModel cB cD (Y s z) = F z := by
    intro s z hz
    have hzZ := sphere_subset_closedBall hz
    by_cases h1 : ‖z.1‖ < 1
    · have h2 : ‖z.2‖ = 1 := ((mem_sphere_prod_iff hzZ).1 hz).resolve_left h1.ne
      have hhz : h z.2 = h₀ z.2 := hh (mem_sphere_zero_iff_norm.2 h2)
      have hS : suspCube r h z = suspCube r h₀ z := by simp only [suspCube, hhz]
      have hinv : jinv cB cD (F z) = suspCube r h₀ z := by
        rw [hFbd z hz]
        exact hM.jinv_joinModel (suspCube_mem_M0 hzZ (hh₀ _ (hsnd z hzZ)) h1)
      rw [hY_lt s z h1, hinv, hS, ← add_smul, sub_add_cancel, one_smul, hFbd z hz]
    · rw [hY_ge s z h1, joinModel_suspCube_sphere hh hz, hFbd z hz]
  -- `Y` misses `ℝᵘ × 0`
  have hYn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Z, (Y s z).2 ≠ 0 := by
    intro s hs z hz h0
    have hw0 : (Y s z).2.1 = 0 := congrArg Prod.fst h0
    by_cases h1 : ‖z.1‖ < 1
    · by_cases hψ0 : ψ z = 0
      · have hY : Y s z = jinv cB cD (F z) := by rw [hY_lt s z h1, hψ0]; simp
        have hq := (hM.joinModel_mem_q_iff (jinv cB cD (F z))).2 (by rw [← hY]; exact h0)
        rw [(hM.jinv_spec (hFnΔ z hz h1)).2] at hq
        exact (hFm hz).2 hq
      · have hψpos : 0 < ψ z := lt_of_le_of_ne (ramp_nonneg θ z) (Ne.symm hψ0)
        have hθz := lt_of_ramp_pos hθ hψpos
        have hfz := hθf z hz hθz.le
        rw [hYw s z hz] at hw0
        have hsψ : 0 ≤ 1 - s * ψ z := by
          nlinarith [ramp_le_one θ z, hs.1, hs.2, ramp_nonneg θ z]
        have hsψ' : 1 - s * ψ z ≤ 1 := by nlinarith [hs.1, ramp_nonneg θ z]
        have hdist : ‖Wp s z - (-z.1)‖ < ‖z.1‖ := by
          have : Wp s z - (-z.1) = (1 - s * ψ z) • (jw cB cD (F z) + z.1) := by
            simp only [hWp]; module
          rw [this, norm_smul, Real.norm_of_nonneg hsψ]
          calc (1 - s * ψ z) * ‖jw cB cD (F z) + z.1‖ ≤ 1 * f z :=
                mul_le_mul hsψ' le_rfl (norm_nonneg _) zero_le_one
            _ < ‖z.1‖ := by rw [one_mul]; linarith
        rw [hw0, zero_sub, neg_neg] at hdist
        exact lt_irrefl _ hdist
    · rw [hY_ge s z h1, suspCube_w] at hw0
      have h1' : ‖z.1‖ = 1 := le_antisymm (norm_fst_le_of_mem hz) (not_lt.1 h1)
      rw [neg_eq_zero] at hw0
      rw [hw0, norm_zero] at h1'
      exact zero_ne_one h1'
  -- continuity of the pieces
  set U := {z : (Fin r → ℝ) × (Fin j → ℝ) | ‖z.1‖ < 1} with hU
  have hUo : IsOpen U := isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have hjinvF : ContinuousOn (fun z => jinv (u := u) (c := c) cB cD (F z)) (Z ∩ U) :=
    hM.continuousOn_jinv.comp (hFc.mono inter_subset_left) fun z hz => hFnΔ z hz.1 hz.2
  have hSh : ContinuousOn (suspCube r h) Z := by
    have hh' : ContinuousOn (fun z : (Fin r → ℝ) × (Fin j → ℝ) => h z.2) Z :=
      hhc.comp continuous_snd.continuousOn fun z hz => hsnd z hz
    unfold suspCube
    exact (continuous_fst.comp_continuousOn hh').prodMk
      ((continuous_fst.continuousOn.neg).prodMk (continuous_snd.comp_continuousOn hh'))
  have hψc : Continuous ψ := continuous_ramp θ
  set D := Icc (0 : ℝ) 1 ×ˢ Z with hD
  have hG : ContinuousOn (fun p : ℝ × ((Fin r → ℝ) × (Fin j → ℝ)) =>
      joinModel cB cD (Y p.1 p.2)) D := by
    intro p hp
    by_cases h1 : ‖p.2.1‖ < 1
    · have hnh : {q : ℝ × ((Fin r → ℝ) × (Fin j → ℝ)) | ‖q.2.1‖ < 1} ∈ 𝓝 p :=
        (isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd))
          continuous_const).mem_nhds h1
      have hform : ContinuousOn (fun q : ℝ × ((Fin r → ℝ) × (Fin j → ℝ)) =>
          joinModel cB cD ((1 - q.1 * ψ q.2) • jinv cB cD (F q.2) +
            (q.1 * ψ q.2) • suspCube r h q.2))
          (D ∩ {q | ‖q.2.1‖ < 1}) := by
        refine hM.continuous_joinModel.comp_continuousOn ?_
        refine ContinuousOn.add ?_ ?_
        · refine ((continuous_const.sub (continuous_fst.mul
            (hψc.comp continuous_snd))).continuousOn).smul ?_
          exact hjinvF.comp continuous_snd.continuousOn fun q hq => ⟨hq.1.2, hq.2⟩
        · refine ((continuous_fst.mul (hψc.comp continuous_snd)).continuousOn).smul ?_
          exact hSh.comp continuous_snd.continuousOn fun q hq => hq.1.2
      refine (continuousWithinAt_inter hnh).1 ?_
      refine (hform.continuousWithinAt ⟨hp, h1⟩).congr_of_mem (fun q hq => ?_) ⟨hp, h1⟩
      simp only [hY_lt q.1 q.2 hq.2]
    · have h1' : ‖p.2.1‖ = 1 := le_antisymm (norm_fst_le_of_mem hp.2) (not_lt.1 h1)
      have hWc : ContinuousOn (fun q : ℝ × ((Fin r → ℝ) × (Fin j → ℝ)) => Wp q.1 q.2) D := by
        refine ContinuousOn.add ?_ ?_
        · exact ((continuous_const.sub (continuous_fst.mul
            (hψc.comp continuous_snd))).continuousOn).smul
            (hjwF.comp continuous_snd.continuousOn fun q hq => hq.2)
        · exact ((continuous_fst.mul (hψc.comp continuous_snd)).continuousOn).smul
            (continuous_fst.comp continuous_snd).neg.continuousOn
      have hWp0 : Wp p.1 p.2 = -p.2.1 := by
        rw [← hYw p.1 p.2 hp.2, hY_ge p.1 p.2 h1, suspCube_w]
      have ht : Tendsto (fun q : ℝ × ((Fin r → ℝ) × (Fin j → ℝ)) => (Y q.1 q.2).2.1)
          (𝓝[D] p) (𝓝 (-p.2.1)) := by
        rw [← hWp0]
        refine (hWc.continuousWithinAt hp).tendsto.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with q hq
        exact (hYw q.1 q.2 hq.2).symm
      have hlim := hM.tendsto_joinModel (by rw [norm_neg, h1']) ht
      have hval : joinModel cB cD (Y p.1 p.2) = cD (jdir (-p.2.1)) := by
        rw [hY_ge p.1 p.2 h1, IsJoinModel.joinModel_of_one_le (by rw [suspCube_w, norm_neg, h1']),
          suspCube_w]
      rw [ContinuousWithinAt, hval]
      exact hlim
  -- `Θ = Y 1`
  refine ⟨Y 1, ?_, fun z hz => hYn 1 ⟨zero_le_one, le_rfl⟩ z hz, ?_, ?_⟩
  · intro z hz
    by_cases h1 : ‖z.1‖ < 1
    · refine (continuousWithinAt_inter (hUo.mem_nhds h1)).1 ?_
      have hform : ContinuousOn (fun z => (1 - 1 * ψ z) • jinv (u := u) (c := c) cB cD (F z) +
          (1 * ψ z) • suspCube r h z) (Z ∩ U) :=
        ((continuous_const.sub (continuous_const.mul hψc)).continuousOn.smul hjinvF).add
          ((continuous_const.mul hψc).continuousOn.smul (hSh.mono inter_subset_left))
      exact (hform.continuousWithinAt ⟨hz, h1⟩).congr_of_mem
        (fun q hq => hY_lt 1 q hq.2) ⟨hz, h1⟩
    · have hz' : (1 + θ) / 2 < ‖z.1‖ := by linarith [not_lt.1 h1]
      have hnh : {q : (Fin r → ℝ) × (Fin j → ℝ) | (1 + θ) / 2 < ‖q.1‖} ∈ 𝓝 z :=
        (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).mem_nhds hz'
      refine (continuousWithinAt_inter hnh).1 ?_
      refine ((hSh.mono inter_subset_left).continuousWithinAt ⟨hz, hz'⟩).congr_of_mem
        (fun q hq => ?_) ⟨hz, hz'⟩
      by_cases hq1 : ‖q.1‖ < 1
      · have hψq : ψ q = 1 := ramp_eq_one hθ hq.2.le
        rw [hY_lt 1 q hq1, hψq]; simp
      · exact hY_ge 1 q hq1
  · intro z hz
    have hzZ := sphere_subset_closedBall hz
    by_cases h1 : ‖z.1‖ < 1
    · have h2 : ‖z.2‖ = 1 := ((mem_sphere_prod_iff hzZ).1 hz).resolve_left h1.ne
      have hhz : h z.2 = h₀ z.2 := hh (mem_sphere_zero_iff_norm.2 h2)
      have hS : suspCube r h z = suspCube r h₀ z := by simp only [suspCube, hhz]
      have hinv : jinv cB cD (F z) = suspCube r h₀ z := by
        rw [hFbd z hz]
        exact hM.jinv_joinModel (suspCube_mem_M0 hzZ (hh₀ _ (hsnd z hzZ)) h1)
      rw [hY_lt 1 z h1, hinv, hS, ← add_smul, sub_add_cancel, one_smul]
    · exact hY_ge 1 z h1
  · have h := MW.R2.AgreeAlong.of_homotopy (Z := joinSet Δ B \ Aq)
      (G := fun s z => joinModel cB cD (Y s z)) hG fun s hs z hz =>
        ⟨hM.joinModel_mem _, fun hq => hYn s hs z hz ((hM.joinModel_mem_q_iff _).1 hq)⟩
    refine h.congr (fun z hz => ?_) (fun z _ => rfl) fun s _ z hz => hYbd s z hz
    by_cases h1 : ‖z.1‖ < 1
    · simp only
      rw [hY_lt 0 z h1, zero_mul, sub_zero, one_smul, zero_smul, add_zero]
      exact (hM.jinv_spec (hFnΔ z hz h1)).2
    · have hzs : z ∈ sphere (0 : (Fin r → ℝ) × (Fin j → ℝ)) 1 :=
        (mem_sphere_prod_iff hz).2 (Or.inl (le_antisymm (norm_fst_le_of_mem hz) (not_lt.1 h1)))
      exact hYbd 0 z hzs

end Theta

end TopComb.HW
