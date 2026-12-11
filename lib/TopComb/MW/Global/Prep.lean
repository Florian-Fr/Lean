module

public import TopComb.MW.Global.Contraction

@[expose] public section

/-!
# Preparing a cell for local disjunction (the model)

In the model of a cell (the closed unit ball `B` of a normed space `U`, with the disk `N^×` the
ball of radius `½` and the collar `A = {½ ≤ ‖u‖ ≤ 1}`), let `g̃` be the given equivariant map,
`f̃₀ = f^r`, and `H̃` a homotopy on `∂B` from `g̃` to `f̃₀` in `Y = (ℝ^d)^r − δ_r`.
`exists_prep` produces a homotopy `K` on `B` from `g̃`, equal to `H̃ ∗ const ∗ const` on `∂B`, whose
end map equals `f̃₀` on the collar and maps the disk into `β^r − δ_r`
(steps K1, K2, K3).

* K1: homotopy extension of `H̃` from `g̃` (`exists_hep_closedBall`).
* K2: deform the end map rel `∂B` until it equals `f̃₀` on the collar: extend
  `(K1 1) ∘ radialPush ∗ f̃₀ ∘ radialPush⁻` from the collar (`exists_hep_collar`).
* K3: contract the disk part into `β^r − δ_r` (`contr`), damped to the identity near `∂B`, then
  restore the values of `f̃₀` on `∂N^×` by homotopy extension on the disk.
-/

namespace TopComb.MW

open Set Metric

variable {r d : ℕ} {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The damping factor `κ(u) = min 1 (2 - 2‖u‖)`: `1` on the ball of radius `½`, `0` on the unit
sphere. -/
noncomputable def damp (u : U) : ℝ := min 1 (2 - 2 * ‖u‖)

theorem mul_mem_Icc {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    a * b ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩

omit [NormedSpace ℝ U] in
theorem damp_mem {u : U} (hu : u ∈ closedBall (0 : U) 1) : damp u ∈ Icc (0 : ℝ) 1 := by
  have := mem_closedBall_zero_iff.1 hu
  exact ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩

omit [NormedSpace ℝ U] in
theorem damp_of_le_half {u : U} (hu : ‖u‖ ≤ 1 / 2) : damp u = 1 :=
  min_eq_left (by linarith)

omit [NormedSpace ℝ U] in
theorem damp_of_sphere {u : U} (hu : u ∈ sphere (0 : U) 1) : damp u = 0 := by
  rw [mem_sphere_zero_iff_norm] at hu; simp [damp, hu]

omit [NormedSpace ℝ U] in
theorem continuous_damp : Continuous (damp (U := U)) := by unfold damp; fun_prop

omit [NormedSpace ℝ U] in
theorem norm_ne_zero_of_mem_collar {u : U} (hu : u ∈ collar U) : u ≠ 0 := by
  intro h; have := hu.1; rw [h, norm_zero] at this; norm_num at this

omit [NormedSpace ℝ U] in
theorem sphere_half_subset_closedBall_one : sphere (0 : U) (1 / 2) ⊆ closedBall 0 1 :=
  sphere_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))

omit [NormedSpace ℝ U] in
theorem closedBall_half_subset : closedBall (0 : U) (1 / 2) ⊆ closedBall 0 1 :=
  closedBall_subset_closedBall (by norm_num)

/-- **Preparation of a cell** (steps K1–K3 above). -/
theorem exists_prep {β : Set (Fin d → ℝ)} {q : Fin d → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : closedBall q ρ ⊆ β)
    (hstar : ∀ y ∈ β, ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap q y s ∈ β)
    {g f₀ : U → Fin r → Fin d → ℝ} {H : ℝ → U → Fin r → Fin d → ℝ}
    (hg : ContinuousOn g (closedBall 0 1)) (hgY : MapsTo g (closedBall 0 1) (Ydel r d))
    (hf : ContinuousOn f₀ (closedBall 0 1)) (hfA : MapsTo f₀ (collar U) (Ydel r d))
    (hfβ : ∀ u ∈ sphere (0 : U) (1 / 2), ∀ i, f₀ u i ∈ β)
    (hH : IsHtpy H (sphere 0 1) (Ydel r d)) (hH0 : ∀ u ∈ sphere (0 : U) 1, H 0 u = g u)
    (hH1 : ∀ u ∈ sphere (0 : U) 1, H 1 u = f₀ u) :
    ∃ K : ℝ → U → Fin r → Fin d → ℝ, IsHtpy K (closedBall 0 1) (Ydel r d) ∧
      (∀ u ∈ closedBall (0 : U) 1, K 0 u = g u) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ sphere (0 : U) 1,
        K t u = htpyConcat (htpyConcat H fun _ => f₀) (fun _ => f₀) t u) ∧
      (∀ u ∈ collar U, K 1 u = f₀ u) ∧
      MapsTo (K 1) (closedBall 0 (1 / 2)) (OffDiag r d β) := by
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- K1
  obtain ⟨K1, hK1, hK10, hK1S⟩ := exists_hep_closedBall (E := U) one_pos hg hgY hH
    fun u hu => hH0 u hu
  have hΦ₁ : ContinuousOn (K1 1) (closedBall 0 1) := hK1.continuousOn_slice hI1
  have hΦ₁Y : MapsTo (K1 1) (closedBall 0 1) (Ydel r d) := hK1.mapsTo 1 hI1
  have hΦ₁S : ∀ u ∈ sphere (0 : U) 1, (K1 1) u = f₀ u := fun u hu => by
    rw [hK1S 1 hI1 u hu, hH1 u hu]
  -- K2
  have hpush : ∀ τ ∈ Icc (0 : ℝ) 1, MapsTo (radialPush τ) (collar U) (collar U) :=
    fun τ hτ u hu => radialPush_mem_collar hτ hu
  have hP2 : IsHtpy (fun s u => (K1 1) (radialPush s u)) (collar U) (Ydel r d) := by
    refine ⟨?_, fun s hs u hu => hΦ₁Y (collar_subset_closedBall (hpush s hs hu))⟩
    exact hΦ₁.comp (continuousOn_radialPush.mono (prod_mono (subset_univ _) subset_rfl))
      fun p hp => collar_subset_closedBall (hpush p.1 hp.1 hp.2)
  have hQ2 : IsHtpy (fun s u => f₀ (radialPush (1 - s) u)) (collar U) (Ydel r d) := by
    have h1s : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨by linarith [hs.2],
      by linarith [hs.1]⟩
    refine ⟨?_, fun s hs u hu => hfA (hpush _ (h1s s hs) hu)⟩
    refine hf.comp (continuousOn_radialPush.comp ((continuous_const.sub continuous_fst).prodMk
      continuous_snd).continuousOn fun p hp => ⟨mem_univ _, hp.2⟩) fun p hp =>
        collar_subset_closedBall (hpush _ (h1s p.1 hp.1) hp.2)
  have hD2 := hP2.concat hQ2 (fun u hu => by
    show K1 1 (radialPush 1 u) = f₀ (radialPush (1 - 0) u)
    rw [sub_zero]
    exact hΦ₁S _ (radialPush_one_mem_sphere (norm_ne_zero_of_mem_collar hu))) isClosed_collar
  obtain ⟨K2, hK2, hK20, hK2A⟩ := exists_hep_collar (E := U) hΦ₁ hΦ₁Y hD2 fun u _ => by
    simp [htpyConcat, radialPush_zero]
  have hΦ₂ : ContinuousOn (K2 1) (closedBall 0 1) := hK2.continuousOn_slice hI1
  have hΦ₂Y : MapsTo (K2 1) (closedBall 0 1) (Ydel r d) := hK2.mapsTo 1 hI1
  have hΦ₂A : ∀ u ∈ collar U, (K2 1) u = f₀ u := fun u hu => by
    rw [hK2A 1 hI1 u hu]; norm_num [htpyConcat, radialPush_zero]
  have hK2S : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ sphere (0 : U) 1, K2 t u = f₀ u := by
    intro t ht u hu
    rw [hK2A t ht u (sphere_subset_collar hu)]
    unfold htpyConcat
    split_ifs
    · beta_reduce; rw [radialPush_of_mem_sphere _ hu, hΦ₁S u hu]
    · beta_reduce; rw [radialPush_of_mem_sphere _ hu]
  -- K3a
  have hc := continuousOn_contr (r := r) q ρ
  have hK3a : IsHtpy (fun t u => contr q ρ (t * damp u) ((K2 1) u)) (closedBall 0 1) (Ydel r d) := by
    refine ⟨?_, fun t ht u hu => contr_mem_Ydel hρ (mul_mem_Icc ht (damp_mem hu)) (hΦ₂Y hu)⟩
    refine hc.comp ((continuous_fst.mul (continuous_damp.comp continuous_snd)).continuousOn.prodMk
      (hΦ₂.comp continuous_snd.continuousOn
        fun (p : ℝ × U) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall 0 1) => hp.2))
      fun (p : ℝ × U) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall 0 1) => ⟨mem_univ _, hΦ₂Y hp.2⟩
  -- K3b, the disk part
  have hYβ : ∀ u ∈ sphere (0 : U) (1 / 2), f₀ u ∈ OffDiag r d β := fun u hu =>
    ⟨hfβ u hu, hfA (sphere_half_subset_collar hu)⟩
  have hb3 : IsHtpy (fun s u => contr q ρ (1 - s) (f₀ u)) (sphere 0 (1 / 2)) (OffDiag r d β) := by
    refine ⟨?_, fun s hs u hu => contr_mem_offDiag hstar hρ ⟨by linarith [hs.2],
      by linarith [hs.1]⟩ (hYβ u hu)⟩
    refine hc.comp (((continuous_const.sub continuous_fst)).continuousOn.prodMk
      (hf.comp continuous_snd.continuousOn
        fun (p : ℝ × U) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ sphere 0 (1 / 2)) =>
          sphere_half_subset_closedBall_one hp.2))
      fun (p : ℝ × U) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ sphere 0 (1 / 2)) => ⟨mem_univ _, (hYβ _ hp.2).2⟩
  have hφ3 : ContinuousOn (fun u => contr q ρ 1 ((K2 1) u)) (closedBall 0 (1 / 2)) :=
    hc.comp (continuousOn_const.prodMk (hΦ₂.mono closedBall_half_subset)) fun u hu =>
      ⟨mem_univ _, hΦ₂Y (closedBall_half_subset hu)⟩
  have hφ3m : MapsTo (fun u => contr q ρ 1 ((K2 1) u)) (closedBall 0 (1 / 2)) (OffDiag r d β) :=
    fun u hu => ⟨fun i => hball (contr_one_mem hρ (hΦ₂Y (closedBall_half_subset hu)) i),
      contr_mem_Ydel hρ hI1 (hΦ₂Y (closedBall_half_subset hu))⟩
  obtain ⟨Q3, hQ3, hQ30, hQ3S⟩ := exists_hep_closedBall (E := U) (R := 1 / 2) (by norm_num)
    hφ3 hφ3m hb3 fun u hu => by
      simp only [sub_zero, hΦ₂A u (sphere_half_subset_collar hu)]
  classical
  let K3b : ℝ → U → Fin r → Fin d → ℝ := fun t u =>
    if ‖u‖ ≤ 1 / 2 then Q3 t u else contr q ρ ((1 - t) * damp u) (f₀ u)
  have hK3bin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ closedBall (0 : U) (1 / 2), K3b t u = Q3 t u :=
    fun t _ u hu => by simp only [K3b, mem_closedBall_zero_iff.1 hu, ↓reduceIte]
  have hK3bout : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ collar U,
      K3b t u = contr q ρ ((1 - t) * damp u) (f₀ u) := by
    intro t ht u hu
    simp only [K3b]
    split_ifs with h
    · have hS : u ∈ sphere (0 : U) (1 / 2) := mem_sphere_zero_iff_norm.2 (le_antisymm h hu.1)
      rw [hQ3S t ht u hS, damp_of_le_half h, mul_one]
    · rfl
  have hout : IsHtpy (fun t u => contr q ρ ((1 - t) * damp u) (f₀ u)) (collar U) (Ydel r d) := by
    refine ⟨?_, fun t ht u hu => contr_mem_Ydel hρ (mul_mem_Icc ⟨by linarith [ht.2], by linarith [ht.1]⟩
      (damp_mem (collar_subset_closedBall hu))) (hfA hu)⟩
    refine hc.comp (((continuous_const.sub continuous_fst).mul
      (continuous_damp.comp continuous_snd)).continuousOn.prodMk
      (hf.comp continuous_snd.continuousOn
        fun (p : ℝ × U) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ collar U) => collar_subset_closedBall hp.2))
      fun (p : ℝ × U) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ collar U) => ⟨mem_univ _, hfA hp.2⟩
  have hK3b : IsHtpy K3b (closedBall 0 1) (Ydel r d) := by
    rw [closedBall_eq_union_collar]
    exact ((hQ3.mono_right fun _ hy => hy.2).congr hK3bin).union (hout.congr hK3bout)
      isClosed_closedBall isClosed_collar
  have hK3 := hK3a.concat hK3b (fun u hu => by
    rw [closedBall_eq_union_collar] at hu
    rcases hu with hu | hu
    · rw [hK3bin 0 hI0 u hu, hQ30 u hu, one_mul, damp_of_le_half (mem_closedBall_zero_iff.1 hu)]
    · rw [hK3bout 0 hI0 u hu]; simp only [sub_zero, one_mul]; rw [hΦ₂A u hu]) isClosed_closedBall
  -- assemble
  refine ⟨htpyConcat (htpyConcat K1 K2) (htpyConcat (fun t u => contr q ρ (t * damp u) ((K2 1) u)) K3b),
    (hK1.concat hK2 (fun u hu => (hK20 u hu).symm) isClosed_closedBall).concat hK3
      (fun u hu => by
        simp only [htpyConcat_one, htpyConcat_zero, zero_mul, contr_zero]) isClosed_closedBall,
    fun u hu => by simp only [htpyConcat_zero, hK10 u hu], ?_, ?_, ?_⟩
  · refine htpyConcat_eq (htpyConcat_eq (fun t ht u hu => hK1S t ht u hu)
      (fun t ht u hu => hK2S t ht u hu)) (fun t ht u hu => ?_)
    have hu' : ¬ ‖u‖ ≤ 1 / 2 := by rw [mem_sphere_zero_iff_norm.1 hu]; norm_num
    unfold htpyConcat
    split_ifs
    · beta_reduce; rw [damp_of_sphere hu, mul_zero, contr_zero, hΦ₂A u (sphere_subset_collar hu)]
    · simp only [K3b, hu', ↓reduceIte, damp_of_sphere hu, mul_zero, contr_zero]
  · intro u hu
    simp only [htpyConcat_one]
    rw [hK3bout 1 hI1 u hu, sub_self, zero_mul, contr_zero]
  · intro u hu
    simp only [htpyConcat_one]
    rw [hK3bin 1 hI1 u hu]
    exact hQ3.mapsTo 1 hI1 hu
