module

public import TopComb.PLTop.Whitney.InjPoint

@[expose] public section

/-!
# The generic core and its injective thin tube

For the data `InjSetup` and the scale `InjParams` (`PLTop/Whitney/InjSetup.lean`),
`InjParams.exists_tube` chooses the segment rail `π = (c', e')` of the core in a given ball
around `(c, 0)` (`c` the apex of the cone over the Whitney circle) and the generic columns `v` of
the frame, such that the thin tube over the core with the frame `InjParams.frame v` is injective
for small radii, and the core meets the points of `F` and of `G` only on its rigid part. The
choices: one partition through all corners (`exists_core_pieces`); the parameters outside the
sets of dimension `< 2d` where the core is not injective (`exists_bad_core_inj_slab`), meets the
points of `F` or `G` off the rigid part (`exists_bad_core_avoid`), or where a junction condition
fails (`exists_bad_junction`, `exists_bad_junction_shift`); the condition in the open middle
(`exists_generic_mid`); then `InjParams.pointwise` and `injOn_railTube`.

* `InjParams.arc_slab`: the arc of `F` meets the thin slab only at its planar ends
  (`slab_eq_arc`); `InjParams.slab_fset`: the thin slab meets `F(A)` only at its ends
  (`slab_mem_fset`).
-/

noncomputable section

open Set Metric Matrix Module

namespace TopComb

namespace InjMove

namespace InjParams

variable {d p' q : ℕ} {S : InjSetup d p' q} (P : InjParams S)

theorem norm_N_le (x : ℝ) : ‖S.Nf x *ᵥ e₀ p'‖ ≤ S.L := by
  have := S.hNb x (e₀ p'); rwa [norm_e₀, mul_one] at this

/-- The arc of `F` meets the thin slab only at its planar ends. -/
theorem arc_slab : ∀ t ∈ Icc (-S.T₀) (1 + S.T₀), ∀ k ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-P.M) P.M,
    S.α t = S.β k.1 + k.2 • (S.Nf k.1 *ᵥ e₀ p') → k = endR t := by
  have hη1 := P.hx₁η
  have hη2 := P.hMη
  have hn := norm_nonneg (S.AG₁ *ᵥ S.u₁)
  have hn' := norm_nonneg (S.AG₀ *ᵥ S.u₀)
  have hm := norm_nonneg (S.P₁ *ᵥ e₀ p')
  have hm' := norm_nonneg (S.P₀ *ᵥ e₀ p')
  have hM := P.hM
  have hx := P.hx₁
  exact slab_eq_arc S.hpq (β := S.β) (N := fun x => S.Nf x *ᵥ e₀ p') (Fset := S.F '' S.A)
    (S.hdet₀) (S.hdet₁) S.hu₀ S.hu₁ (fun x hx => P.βX hx) (fun x hx => P.βY hx)
    (fun t ht => S.α_X ht) (fun t ht => S.α_Y ht)
    (S.α_inj.mono (Icc_subset_Icc (neg_le_neg S.hT₀T) (by linarith [S.hT₀T])))
    (fun t ht => S.α_mem ⟨by linarith [ht.1, S.hT₀T], by linarith [ht.2, S.hT₀T]⟩)
    S.hFX S.hFY P.hδβ (fun x _ => norm_N_le (S := S) x) (by nlinarith) (by nlinarith) P.hMδ P.hMT
    (by linarith [P.M_le_quarter])

/-- The thin slab meets `F(A)` only at its ends. -/
theorem slab_fset {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ P.M)
    (hmem : S.β x + y • (S.Nf x *ᵥ e₀ p') ∈ S.F '' S.A) : x = 0 ∨ x = 1 := by
  have hη1 := P.hx₁η
  have hη2 := P.hMη
  have hn := norm_nonneg (S.AG₁ *ᵥ S.u₁)
  have hn' := norm_nonneg (S.AG₀ *ᵥ S.u₀)
  have hm := norm_nonneg (S.P₁ *ᵥ e₀ p')
  have hm' := norm_nonneg (S.P₀ *ᵥ e₀ p')
  have hM := P.hM
  have hx₁ := P.hx₁
  exact slab_mem_fset S.hpq (β := S.β) (N := fun x => S.Nf x *ᵥ e₀ p') S.hdet₀ S.hdet₁ S.hu₀
    S.hu₁ (fun x hx => P.βX hx) (fun x hx => P.βY hx) S.hFX S.hFY P.hδβ
    (fun x _ => norm_N_le (S := S) x) (by nlinarith) (by nlinarith) P.hMδ hx hy hmem

theorem indep_gn (S : InjSetup d p' q) (x y : ℝ)
    (h : x • (S.AG₀ *ᵥ S.u₀) + y • (S.P₀ *ᵥ e₀ p') = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨h1, h2, -⟩ := S.indep_X x y 0 (by rw [map_zero, add_zero]; exact h)
  exact ⟨h1, h2⟩

theorem indep_gnY (S : InjSetup d p' q) (x y : ℝ)
    (h : x • (S.AG₁ *ᵥ S.u₁) + y • (S.P₁ *ᵥ e₀ p') = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨h1, h2, -⟩ := S.indep_Y x y 0 (by rw [map_zero, add_zero]; exact h)
  exact ⟨h1, h2⟩

theorem depth_mem {t : ℝ} (ht : t ∈ Icc P.a₀ P.b₀) : |depth P.κ P.μ t| ≤ 3 * P.M / 16 := by
  calc |depth P.κ P.μ t| ≤ max (-P.a₀) (P.b₀ - 1) + P.κ + P.μ :=
        abs_depth_le P.κ_pos.le P.μ_pos.le P.a₀_neg.le ht
    _ = 3 * P.M / 16 := by rw [P.max_ab]; unfold κ μ; ring

set_option maxHeartbeats 4000000 in
/-- **The generic core and its injective thin tube.** See the module docstring. -/
theorem exists_tube {ρπ : ℝ} (hρπ : 0 < ρπ) :
    ∃ (π : (Fin d → ℝ) × (Fin d → ℝ)) (v : Fin p' → Fin d → ℝ),
      π ∈ ball (S.c, (0 : Fin d → ℝ)) ρπ ∧
      (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀,
        InjOn (fun x : (ℝ × ℝ) × (Fin p' → ℝ) => railW 3 (P.rails π) x.1 + ε • P.frame v x.1 x.2)
          ((Icc P.a₀ P.b₀ ×ˢ Icc (0 : ℝ) 3) ×ˢ closedBall 0 1)) ∧
      (∀ b ∈ Icc P.a₀ P.b₀ ×ˢ Icc (0 : ℝ) 3, ∀ u ∈ S.A, railW 3 (P.rails π) b = S.F u →
        tent (b.2 - 1) * lam₁ P.t₂ P.t₃ b.1 = 0) ∧
      (∀ b ∈ Icc P.a₀ P.b₀ ×ˢ Icc (0 : ℝ) 3, ∀ u ∈ S.K, railW 3 (P.rails π) b = S.G u →
        tent (b.2 - 1) * lam₁ P.t₂ P.t₃ b.1 = 0) ∧
      ContinuousOn (railW 3 (P.rails π)) (Icc P.a₀ P.b₀ ×ˢ Icc (0 : ℝ) 3) := by
  classical
  have h23 := P.t₂_lt
  have h3 := P.t₃_lt
  have h3p := P.t₃_pos
  have h3' : P.t₃ ≤ 1 / 16 := by unfold t₃; linarith [P.M_le_quarter]
  have hκμ := P.κμ_le
  have hκ := P.κ_pos
  have hμ := P.μ_pos
  have hL := S.hL
  have hab : P.a₀ < P.b₀ := P.a₀_neg.trans (by linarith [P.b₀_gt])
  -- the data are affine off finitely many points
  obtain ⟨Bα, hBα⟩ := S.hαPL
  obtain ⟨Bβ, hBβ⟩ := S.hβPL
  obtain ⟨Bn, hBn⟩ := S.hNPL
  have hω : (1 - P.x₁) ≠ 0 := by linarith [P.hx₁4]
  have hsI : ∀ t ∈ Icc P.a₀ P.b₀, P.x₁ / 2 + (1 - P.x₁) * t ∈ Icc (0 : ℝ) 1 :=
    fun t ht => ⟨(P.s_pos ht.1).le, (P.s_lt ht.2).le⟩
  set B : Finset ℝ := Bα ∪ Bβ.image (fun x => (x - P.x₁ / 2) / (1 - P.x₁)) ∪
    Bn.image (fun x => (x - P.x₁ / 2) / (1 - P.x₁)) with hB
  have hαB : AffOff S.α B P.a₀ P.b₀ :=
    (hBα.mono_Icc P.a₀_geT P.b₀_leT).mono (fun x hx => by simp [hB, hx])
  have hβB : AffOff P.βs B P.a₀ P.b₀ := (hBβ.comp_affine hω hsI).mono (fun x hx => by
    simp only [hB, Finset.mem_union]; exact .inl (.inr hx))
  have hnB : AffOff P.nf B P.a₀ P.b₀ := ((hBn (e₀ p') 0 1).comp_affine hω hsI).mono (fun x hx => by
    simp only [hB, Finset.mem_union]; exact .inr hx)
  have hnX : ∀ t ∈ Icc P.a₀ P.t₂, P.nf t = S.P₀ *ᵥ e₀ p' :=
    fun t ht => P.nfX ⟨ht.1, by linarith [ht.2]⟩
  have hnY : ∀ t ∈ Icc (1 - P.t₂) P.b₀, P.nf t = S.P₁ *ᵥ e₀ p' :=
    fun t ht => P.nfY ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨N, τ, gap, sl₀, hN, hgap0, hgap, hτ0, hτN, hτI, hpts, hcons, hsl₀⟩ :=
    exists_core_pieces hab hαB hβB hnB hnX hnY hκμ h23 P.t₃_le (0 : Fin d → ℝ) 0
      {2 * P.t₃, 1 - 2 * P.t₃}
  have hτ : ∀ k < N, τ k < τ (k + 1) := fun k hk => by linarith [hgap k hk]
  have hconsB : ∀ k < N, ∀ x ∈ P.breaks B, x ≤ τ k ∨ τ (k + 1) ≤ x := hcons
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, -⟩ := P.mem_breaks B
  -- slopes for every `π`
  have hslπ : ∀ π : (Fin d → ℝ) × (Fin d → ℝ), ∃ sl : ℕ → ℕ → Fin d → ℝ,
      (∀ k < N, ∀ i ≤ 3, ∀ x ∈ Icc (τ k) (τ (k + 1)),
        P.rails π i x = P.rails π i (τ k) + (x - τ k) • sl k i) ∧
      ∀ k < N, ∀ i, i ≠ 1 → sl k i = sl₀ k i := by
    intro π
    obtain ⟨s1, hs1⟩ :=
      (affOff_coreRail hαB hβB hnB hnX hnY hκμ h23 P.t₃_le π.1 π.2 1).exists_slopes hτ hτI
        (fun k hk x hx => hcons k hk x (Finset.mem_union_left _ hx))
    refine ⟨fun k i => if i = 1 then s1 k else sl₀ k i, fun k hk i hi x hx => ?_,
      fun k hk i hi1 => by simp [hi1]⟩
    by_cases hi1 : i = 1
    · subst hi1; simp only [↓reduceIte]; exact hs1 k hk x hx
    · simp only [hi1, ↓reduceIte]
      interval_cases i
      · exact hsl₀ k hk 0 (by norm_num) x hx
      · exact absurd rfl hi1
      · exact hsl₀ k hk 2 (by norm_num) x hx
      · exact hsl₀ k hk 3 (by norm_num) x hx
  -- Lipschitz bounds for the rails of `π = 0`
  obtain ⟨L₀, C₀, hL₀, hC₀, hrL, hrB, hWL, hWB⟩ := exists_lip_rails (n := 3) hN hgap0 hgap hsl₀
  rw [hτ0, hτN] at hrL hrB hWL hWB
  push_cast at hWL hWB
  -- the arc and the slab
  have hαΨ : ∀ t ∈ Icc P.a₀ P.b₀, ∀ k ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-P.M) P.M,
      S.α t = S.β k.1 + k.2 • (S.Nf k.1 *ᵥ e₀ p') → k = endR t :=
    fun t ht => P.arc_slab t ⟨P.a₀_ge.trans ht.1, ht.2.trans P.b₀_le⟩
  -- the bad sets
  set π₀ : (Fin d → ℝ) × (Fin d → ℝ) := (S.c, 0) with hπ₀
  have hWlip : LipschitzOnWith L₀.toNNReal (railW 3 (P.rails 0)) (Icc P.a₀ P.b₀ ×ˢ Icc 0 3) :=
    LipschitzOnWith.of_dist_le_mul fun b hb b' hb' => by
      rw [dist_eq_norm, Real.coe_toNNReal _ hL₀]; exact hWL b hb b' hb'
  obtain ⟨B₁, hB₁, hπ₁⟩ := exists_bad_core_inj_slab (α := S.α) (βs := P.βs) (nf := P.nf)
    (β := S.β) (N := fun x => S.Nf x *ᵥ e₀ p') (s := P.s) (x₁ := P.x₁) (M := P.M) (X := S.X)
    (Y := S.Y) (g := S.AG₀ *ᵥ S.u₀) (n₀ := S.P₀ *ᵥ e₀ p') (gY := S.AG₁ *ᵥ S.u₁)
    (n₁ := S.P₁ *ᵥ e₀ p') hκ hμ hκμ h23 h3 P.a₀_neg.le P.b₀_gt.le P.s_mono
    (fun t ht => P.s_mem ht) (fun t ht => P.s_le_x₁ (by linarith [ht.2]))
    (fun t ht => P.s_ge (by linarith [ht.1])) (fun _ => rfl) (fun _ => rfl)
    (fun x hx => P.βX hx) (fun x hx => P.βY hx) (fun t ht => P.αX ⟨ht.1, by linarith [ht.2]⟩)
    (fun t ht => P.αY ⟨by linarith [ht.1], ht.2⟩) (indep_gn S) (indep_gnY S) P.core_M
    (S.α_inj.mono P.Icc_core_T) P.hMinj hαΨ (isCompact_Icc.prod isCompact_Icc) subset_rfl hWlip
    (‖π₀‖ + ρπ)
  obtain ⟨B₂, hB₂, hπ₂⟩ := exists_bad_core_avoid (E := Fin (p' + 1) → ℝ) (α := S.α) (βs := P.βs)
    (nf := P.nf) (κ := P.κ) (μ := P.μ) h23 h3p.le P.t₃_le (S := Icc P.a₀ P.b₀ ×ˢ Icc 0 3)
    (L := max L₀ S.L) (C := max C₀ S.L) (le_max_of_le_left hL₀) (le_max_of_le_left hC₀)
    (fun b hb b' hb' => (hWL b hb b' hb').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg))
    (fun b hb => (hWB b hb).trans (le_max_left _ _)) (P := S.A) (f := S.F)
    (fun u hu u' hu' => (S.hFL u hu u' hu').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))
    (fun u hu => (S.hFb u hu).trans (le_max_right _ _))
  obtain ⟨B₃, hB₃, hπ₃⟩ := exists_bad_core_avoid (E := Fin q → ℝ) (α := S.α) (βs := P.βs)
    (nf := P.nf) (κ := P.κ) (μ := P.μ) h23 h3p.le P.t₃_le (S := Icc P.a₀ P.b₀ ×ˢ Icc 0 3)
    (L := max L₀ S.L) (C := max C₀ S.L) (le_max_of_le_left hL₀) (le_max_of_le_left hC₀)
    (fun b hb b' hb' => (hWL b hb b' hb').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg))
    (fun b hb => (hWB b hb).trans (le_max_left _ _)) (P := S.K) (f := S.G)
    (fun u hu u' hu' => (S.hGL u hu u' hu').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))
    (fun u hu => (S.hGb u hu).trans (le_max_right _ _))
  obtain ⟨B₄, hB₄, hπ₄⟩ := exists_bad_junction (S.AG₀ *ᵥ S.u₀) (S.P₀ *ᵥ e₀ p') P.mX
    (tailFrame S.P₀) S.indep_X
  obtain ⟨B₅, hB₅, hπ₅⟩ := exists_bad_junction_shift (S.AG₁ *ᵥ S.u₁) (S.P₁ *ᵥ e₀ p') P.mY
    (1 - 2 * P.t₃) (tailFrame S.P₁) S.indep_Y
  -- the middle of the partition
  obtain ⟨i₃, hi₃N, hi₃⟩ := hpts P.t₃ hb4 ⟨P.a₀_neg.le.trans h3p.le, by linarith [P.b₀_gt]⟩
  obtain ⟨i₄, hi₄N, hi₄⟩ := hpts (1 - P.t₃) hb5 ⟨by linarith [P.a₀_neg], by linarith [P.b₀_gt]⟩
  have hi34 : i₃ < i₄ := by
    by_contra hc
    have := tau_mono hgap hgap0 (not_lt.1 hc) hi₃N
    linarith
  set N' := i₄ - i₃ with hN'
  set τ' : ℕ → ℝ := fun k => τ (i₃ + k) with hτ'
  set a' : ℕ → ℕ → Fin d → ℝ := fun k i => sl₀ (i₃ + k) i with ha'
  have hτ'0 : τ' 0 = P.t₃ := by simp [hτ', hi₃]
  have hτ'N : τ' N' = 1 - P.t₃ := by simp only [hτ', hN']; rw [Nat.add_sub_cancel' hi34.le, hi₄]
  have hgap' : ∀ k < N', gap ≤ τ' (k + 1) - τ' k := fun k hk => hgap (i₃ + k) (by omega)
  have hmidI : ∀ t ∈ Icc (τ' 0) (τ' N'), t ∈ Icc P.a₀ P.b₀ := fun t ht => by
    rw [hτ'0, hτ'N] at ht
    exact ⟨by linarith [ht.1, P.a₀_neg], by linarith [ht.2, P.b₀_gt]⟩
  have hmidT : ∀ t ∈ Icc (τ' 0) (τ' N'), t ∈ Icc (-S.T) (1 + S.T) := fun t ht =>
    P.Icc_core_T (hmidI t ht)
  -- constants
  set Lm := L₀ + 3 * S.L + 2 with hLm
  set Cm := C₀ + S.L + slopeBound 3 N sl₀ + 2 with hCm
  have hLm0 : 0 ≤ Lm := by positivity
  have hsb := slopeBound_nonneg (n := 3) (N := N) (a := sl₀)
  have hCm0 : 0 ≤ Cm := by positivity
  -- slab slopes of `π = 0`
  obtain ⟨Bs, ns, ζ, hsl⟩ := P.slab_slopes hβB hnB hτ hτI hconsB (0, 0) hsl₀
  have hdp : p' + 4 ≤ d := by have := S.hpq; have := S.hq; omega
  have hfd : finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
  obtain ⟨π, hπb, hπB, v, hv⟩ := exists_generic_mid (by have := S.hp'; omega) hdp hgap0 hgap'
    (α := S.α) (A₂ := P.rails 0 2) (A₃ := P.rails 0 3) (a := a') (t₃ := P.t₃) (L := Lm)
    (C := Cm) hLm0 hCm0 hμ
    (fun k hk x hx => hsl₀ (i₃ + k) (by omega) 0 (by norm_num) x hx)
    (fun t ht t' ht' => ⟨(hrL 0 (by norm_num) t (hmidI t ht) t' (hmidI t' ht')).trans
        (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)),
      (hrL 2 (by norm_num) t (hmidI t ht) t' (hmidI t' ht')).trans
        (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)),
      (hrL 3 (by norm_num) t (hmidI t ht) t' (hmidI t' ht')).trans
        (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))⟩)
    (fun t ht => ⟨(hrB 0 (by norm_num) t (hmidI t ht)).trans (by linarith),
      (hrB 2 (by norm_num) t (hmidI t ht)).trans (by linarith),
      (hrB 3 (by norm_num) t (hmidI t ht)).trans (by linarith), by
        rw [hτ'0, hτ'N] at ht
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2]⟩)
    (fun k hk i hi => (norm_slope_le (n := 3) (a := sl₀) (show i₃ + k < N by omega) hi).trans
      (by linarith))
    (fun t ht he => by
      have htI := hmidI t ht
      rw [hτ'0, hτ'N] at ht
      have hd := P.depth_mem htI
      have hk : (P.s t, depth P.κ P.μ t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-P.M) P.M :=
        ⟨⟨(P.s_pos htI.1).le, (P.s_lt htI.2).le⟩, abs_le.1 (hd.trans (by linarith [P.hM]))⟩
      have h1 := hαΨ t htI _ hk he.symm
      have hs := P.s_mem htI
      unfold endR at h1
      split_ifs at h1 <;> rw [Prod.mk.injEq] at h1 <;> linarith [h1.1])
    (fun t ht t' ht' z => ((S.hαL t (hmidT t ht) t' (hmidT t' ht')).2 z).trans
      (by gcongr; linarith))
    (fun t ht z => (S.hDb t (hmidT t ht) z).trans (by gcongr; linarith)) S.hr
    (fun t ht => S.htr t (hmidT t ht)) (Nt := fun t => S.Nf (P.s t))
    (fun t _ t' _ z => (S.hNL _ _ z).trans (by
      have := P.abs_s_sub_le t t'
      have : S.L * |P.s t - P.s t'| ≤ Lm * |t - t'| := by nlinarith [abs_nonneg (t - t')]
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)))
    (fun t _ z => (S.hNb _ z).trans (by gcongr; linarith))
    (fun t _ => by simp only [rails, coreRail, nf]; module)
    (fun k hk k' hk' t ht θ hθ w z h0 => by
      have hk1 : i₃ + k < N := by omega
      have hk1' : i₃ + k' < N := by omega
      have hpk : P.κ + P.μ ≤ τ (i₃ + k) ∧ τ (i₃ + k + 1) ≤ 1 - (P.κ + P.μ) := by
        constructor
        · have := tau_mono hgap hgap0 (show i₃ ≤ i₃ + k by omega) hk1.le; linarith
        · have := tau_mono hgap hgap0 (show i₃ + k + 1 ≤ i₄ by omega) hi₄N; linarith
      have hpk' : P.κ + P.μ ≤ τ (i₃ + k') ∧ τ (i₃ + k' + 1) ≤ 1 - (P.κ + P.μ) := by
        constructor
        · have := tau_mono hgap hgap0 (show i₃ ≤ i₃ + k' by omega) hk1'.le; linarith
        · have := tau_mono hgap hgap0 (show i₃ + k' + 1 ≤ i₄ by omega) hi₄N; linarith
      obtain ⟨hBk, hnk, h2k, -, hζk⟩ := hsl (i₃ + k) hk1
      obtain ⟨hBk', hnk', h2k', -, hζk'⟩ := hsl (i₃ + k') hk1'
      have htd : depth P.κ P.μ t = -P.μ := depth_mid (hpk.1.trans ht.1.1) (ht.1.2.trans hpk.2)
      have e1 : a' k 2 = Bs (i₃ + k) + (-P.μ) • ns (i₃ + k) := by
        simp only [ha']
        rw [h2k t ht.1, hζk hpk.1 hpk.2, zero_smul, add_zero, htd]
      have e2 : a' k' 2 = Bs (i₃ + k') + (-P.μ) • ns (i₃ + k') := by
        simp only [ha']
        rw [h2k' t ht.2, hζk' hpk'.1 hpk'.2, zero_smul, add_zero, htd]
      rw [e1, e2] at h0
      have hmar := P.slab_margin hgap0 hgap hτI (fun κ hκN => (hsl κ hκN).1) hk1 hk1' ht.1
        ht.2 hθ w z
      set mB := θ • Bs (i₃ + k) + (1 - θ) • Bs (i₃ + k')
      set mn := θ • ns (i₃ + k) + (1 - θ) • ns (i₃ + k')
      have hmn : ‖mn‖ ≤ S.L := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hθ.1,
          abs_of_nonneg (by linarith [hθ.2])]
        nlinarith [hθ.1, hθ.2]
      have e3 : w • mB + S.Nf (P.s t) *ᵥ z = (w * P.μ) • mn := by
        rw [← sub_eq_zero, ← h0]; simp only [mB, mn]; module
      rw [e3, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hμ] at hmar
      have hMs := P.hMs
      have hCS := S.hCS
      have hμM : P.μ ≤ P.M := by unfold μ; linarith [P.hM]
      have hw : |w| = 0 := by
        have h0 : P.μ * ‖mn‖ ≤ P.M * (S.L + 1) := by nlinarith [norm_nonneg mn]
        have a1 : |w| * P.μ * ‖mn‖ ≤ |w| * (P.M * (S.L + 1)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h0 (abs_nonneg w)
        have a2 : 3 * (S.CS + 1) * (|w| * (P.M * (S.L + 1))) ≤ |w| / 2 := by
          calc 3 * (S.CS + 1) * (|w| * (P.M * (S.L + 1))) =
                |w| * (3 * (S.CS + 1) * (P.M * (S.L + 1))) := by ring
            _ ≤ |w| * (1 / 2) := mul_le_mul_of_nonneg_left hMs.le (abs_nonneg w)
            _ = |w| / 2 := by ring
        have h1 : 3 * (S.CS + 1) * (|w| * P.μ * ‖mn‖) ≤ |w| / 2 :=
          (mul_le_mul_of_nonneg_left a1 (by positivity)).trans a2
        nlinarith [norm_nonneg z, abs_nonneg w]
      have hw' := abs_eq_zero.1 hw
      subst hw'
      refine ⟨rfl, norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _))⟩
      rw [abs_zero, zero_mul, zero_mul, mul_zero, zero_add] at hmar
      exact hmar)
    (P.Mb_zero) (fun t => P.Mb_two t le_rfl) P.kap_zero (fun t => P.kap_two t le_rfl)
    (fun t ht σ hσ => P.kap_ne t σ (by rwa [hτ'0, hτ'N] at ht) hσ)
    (fun k hk b hb b' hb' => ((P.frame_lip 0 b ⟨hmidI _ ⟨(tau_mono hgap' hgap0 (Nat.zero_le k)
      hk.le).trans hb.1.1, hb.1.2.trans (tau_mono hgap' hgap0 (by omega) le_rfl)⟩,
        ⟨hb.2.1, by linarith [hb.2.2]⟩⟩ b' ⟨hmidI _ ⟨(tau_mono hgap' hgap0 (Nat.zero_le k)
      hk.le).trans hb'.1.1, hb'.1.2.trans (tau_mono hgap' hgap0 (by omega) le_rfl)⟩,
        ⟨hb'.2.1, by linarith [hb'.2.2]⟩⟩).2.1).trans
      (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg))
    (fun k hk b hb => ((P.frame_bound 0 b ⟨hmidI _ ⟨(tau_mono hgap' hgap0 (Nat.zero_le k)
      hk.le).trans hb.1.1, hb.1.2.trans (tau_mono hgap' hgap0 (by omega) le_rfl)⟩,
        ⟨hb.2.1, by linarith [hb.2.2]⟩⟩).2.1).trans (by linarith))
    (fun k hk b hb b' hb' => ((P.frame_lip 0 b ⟨hmidI _ ⟨(tau_mono hgap' hgap0 (Nat.zero_le k)
      hk.le).trans hb.1.1, hb.1.2.trans (tau_mono hgap' hgap0 (by omega) le_rfl)⟩,
        ⟨hb.2.1, by linarith [hb.2.2]⟩⟩ b' ⟨hmidI _ ⟨(tau_mono hgap' hgap0 (Nat.zero_le k)
      hk.le).trans hb'.1.1, hb'.1.2.trans (tau_mono hgap' hgap0 (by omega) le_rfl)⟩,
        ⟨hb'.2.1, by linarith [hb'.2.2]⟩⟩).2.2).trans
      (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg))
    (fun k hk b hb => ((P.frame_bound 0 b ⟨hmidI _ ⟨(tau_mono hgap' hgap0 (Nat.zero_le k)
      hk.le).trans hb.1.1, hb.1.2.trans (tau_mono hgap' hgap0 (by omega) le_rfl)⟩,
        ⟨hb.2.1, by linarith [hb.2.2]⟩⟩).2.2).trans (by linarith))
    (Bx := ![B₁, B₂, B₃, B₄, B₅]) (fun i => by
      have hq := S.hq
      have hp := S.hp'
      have hpq := S.hpq
      fin_cases i
      · refine lt_of_le_of_lt hB₁ ?_; rw [hfd]; exact_mod_cast (show 4 + d < 2 * d by omega)
      · refine lt_of_le_of_lt hB₂ ?_; rw [hfd, Module.finrank_fin_fun]
        exact_mod_cast (show 2 + (p' + 1) + d < 2 * d by omega)
      · refine lt_of_le_of_lt hB₃ ?_; rw [hfd, Module.finrank_fin_fun]
        exact_mod_cast (show 2 + q + d < 2 * d by omega)
      · refine lt_of_le_of_lt hB₄ ?_; rw [hfd, Module.finrank_fin_fun]
        exact_mod_cast (show d + p' + 3 < 2 * d by omega)
      · refine lt_of_le_of_lt hB₅ ?_; rw [hfd, Module.finrank_fin_fun]
        exact_mod_cast (show d + p' + 3 < 2 * d by omega)) π₀ hρπ
  have hπ1 : π ∉ B₁ := hπB 0
  have hπ2 : π ∉ B₂ := hπB 1
  have hπ3 : π ∉ B₃ := hπB 2
  have hπ4 : π ∉ B₄ := hπB 3
  have hπ5 : π ∉ B₅ := hπB 4
  -- the slopes of `π`
  obtain ⟨sl, hslA, hsl1⟩ := hslπ π
  have hπn : ‖π‖ ≤ ‖π₀‖ + ρπ := by
    have h1 := mem_ball_iff_norm.1 hπb
    have h2 := norm_sub_norm_le π π₀
    linarith
  -- the condition in the open middle, in the indices of the whole partition
  have hpm : ∀ κ < N, i₃ ≤ κ → κ < i₄ → ∀ x ∈ Icc (τ κ) (τ (κ + 1)),
      x ∈ Icc P.t₃ (1 - P.t₃) := fun κ hκ h1 h2 x hx =>
    ⟨by have := tau_mono hgap hgap0 h1 hκ.le; linarith [hx.1],
      by have := tau_mono hgap hgap0 (show κ + 1 ≤ i₄ by omega) hi₄N; linarith [hx.2]⟩
  have hmid : ∀ k < N, ∀ k' < N, ∀ j : ℕ, j < 3 → ∀ j' : ℕ, j' < 3 → ¬ (j = 2 ∧ j' = 2) →
      ∀ t ∈ Icc (τ k) (τ (k + 1)) ∩ Icc (τ k') (τ (k' + 1)), t ∈ Ioo P.t₃ (1 - P.t₃) →
      ∀ σ ∈ Icc (j : ℝ) (j + 1) ∩ Icc (j' : ℝ) (j' + 1), ∀ θ ∈ Icc (0 : ℝ) 1,
      ∀ θ' ∈ Icc (0 : ℝ) 1, ∀ w z,
        frameMap (θ • railS 3 sl k σ + (1 - θ) • railS 3 sl k' σ)
          (θ' • railU (P.rails π) j t + (1 - θ') • railU (P.rails π) j' t)
          (P.frame v (t, σ)) w z = 0 → w = 0 ∧ z = 0 := by
    intro k hk k' hk' j hj j' hj' hjj t ht htm σ hσ θ hθ θ' hθ' w z h
    have hmidk : ∀ κ < N, t ∈ Icc (τ κ) (τ (κ + 1)) → i₃ ≤ κ ∧ κ < i₄ := by
      intro κ hκ htκ
      constructor
      · by_contra hc
        have := tau_mono hgap hgap0 (show κ + 1 ≤ i₃ by omega) hi₃N
        linarith [htκ.2, htm.1]
      · by_contra hc
        have := tau_mono hgap hgap0 (not_lt.1 hc) hκ.le
        linarith [htκ.1, htm.2]
    obtain ⟨hk1, hk2⟩ := hmidk k hk ht.1
    obtain ⟨hk1', hk2'⟩ := hmidk k' hk' ht.2
    have hslm : ∀ κ < N, i₃ ≤ κ → κ < i₄ → ∀ i ≤ 3, sl κ i = midSlope a' π (κ - i₃) i := by
      intro κ hκ h1 h2 i hi
      by_cases hi1 : i = 1
      · subst hi1
        simp only [midSlope, ↓reduceIte]
        refine slope_unique (y₀ := π.1 + (τ κ - P.t₃) • π.2) (hτ κ hκ) (hslA κ hκ 1 hi)
          fun x hx => ?_
        simp only [rails, coreRail]
        rw [cRail_mid h23 _ _ (hpm κ hκ h1 h2 x hx)]
        module
      · simp only [midSlope, hi1, ↓reduceIte, ha']
        rw [hsl1 κ hκ i hi1, Nat.add_sub_cancel' h1]
    have hS : ∀ κ < N, i₃ ≤ κ → κ < i₄ →
        railS 3 sl κ σ = railS 3 (midSlope a' π) (κ - i₃) σ := fun κ hκ h1 h2 => by
      simp only [railS]
      exact Finset.sum_congr rfl fun i hi => by
        rw [hslm κ hκ h1 h2 i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    have hrail : ∀ i ≤ 3, P.rails π i t = midRail S.α (P.rails 0 2) (P.rails 0 3) P.t₃ π i t := by
      intro i hi
      interval_cases i
      · rfl
      · simp only [rails, coreRail, midRail]; exact cRail_mid h23 _ _ ⟨htm.1.le, htm.2.le⟩
      · rfl
      · rfl
    have hU : ∀ i < 3, railU (P.rails π) i t =
        railU (midRail S.α (P.rails 0 2) (P.rails 0 3) P.t₃ π) i t := fun i hi => by
      simp only [railU]; rw [hrail i hi.le, hrail (i + 1) (by omega)]
    rw [hS k hk hk1 hk2, hS k' hk' hk1' hk2', hU j hj, hU j' hj'] at h
    have hτk : ∀ κ, i₃ ≤ κ → τ' (κ - i₃) = τ κ ∧ τ' (κ - i₃ + 1) = τ (κ + 1) := fun κ h1 => by
      simp only [hτ']; constructor <;> congr 1 <;> omega
    obtain ⟨e1, e2⟩ := hτk k hk1
    obtain ⟨e3, e4⟩ := hτk k' hk1'
    exact hv (k - i₃) (by omega) (k' - i₃) (by omega) j hj j' hj' hjj t
      ⟨by rw [e1, e2]; exact ht.1, by rw [e3, e4]; exact ht.2⟩ (by rw [hτ'0, hτ'N]; exact htm)
      σ hσ θ hθ θ' hθ' w z h
  have hP := P.pointwise hβB hnB hgap0 hgap hτI hconsB π hslA (hπ₄ π hπ4) (hπ₅ π hπ5) v hmid
  have hRτ : ∀ b, b ∈ Icc (τ 0) (τ N) ×ˢ Icc (0 : ℝ) ((3 : ℕ) : ℝ) ↔
      b ∈ Icc P.a₀ P.b₀ ×ˢ Icc (0 : ℝ) 3 := fun b => by rw [hτ0, hτN]; norm_num
  obtain ⟨ε₀, hε₀, htube⟩ := injOn_railTube (n := 3) (by norm_num) hN hgap0 hgap hslA
    (Fr := P.frame v) (LF := 3 * S.L + 2 * ‖colMap v‖) (CF := S.L + ‖colMap v‖)
    (fun b hb b' hb' => (P.frame_lip v b ((hRτ b).1 hb) b' ((hRτ b').1 hb')).1)
    (fun b hb => (P.frame_bound v b ((hRτ b).1 hb)).1) hP (isCompact_Icc.prod isCompact_Icc)
    (fun b hb => (hRτ b).2 hb) (hπ₁ π hπn hπ1)
  refine ⟨π, v, hπb, ⟨ε₀, hε₀, htube⟩, fun b hb u hu he => hπ₂ π hπ2 b hb u hu he,
    fun b hb u hu he => hπ₃ π hπ3 b hb u hu he, ?_⟩
  obtain ⟨L₁, C₁, hL₁, -, -, -, hWL₁, -⟩ := exists_lip_rails (n := 3) hN hgap0 hgap hslA
  refine (LipschitzOnWith.of_dist_le_mul (K := L₁.toNNReal) fun b hb b' hb' => ?_).continuousOn
  rw [dist_eq_norm, Real.coe_toNNReal _ hL₁]
  exact hWL₁ b ((hRτ b).2 hb) b' ((hRτ b').2 hb')


end InjParams

end InjMove

end TopComb
