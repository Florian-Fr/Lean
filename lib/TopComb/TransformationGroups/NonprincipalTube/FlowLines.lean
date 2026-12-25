module

public import TopComb.TransformationGroups.NonprincipalTube.CutoffField

/-!
# Flow lines of the normalized gradient field

The flows of the cut-off fields for different `ε` agree where both follow the normalized gradient
field. They define the flow lines `Φ z s` of this field for `z ∈ Y`, `0 < f(z) ≤ c₁` and all `s`
with `f(z) eˢ ≤ c₁`, in particular for `s → -∞` (`exists_isFlowLines`). Along them
`f(Φ z s) = f(z) eˢ`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric
open scoped ContDiff RealInnerProductSpace NNReal

namespace TopComb.NonprincipalTube

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {ρ : G →* (V ≃L[ℝ] V)} {R : V → V} {H : Subgroup G} {J : Finset G}
  {N W : Set V}

theorem mul_exp_mem_Icc {a s r l u : ℝ} (ha : 0 ≤ a) (h1 : a ∈ Icc l u)
    (h2 : a * Real.exp s ∈ Icc l u) (hr : r ∈ uIcc 0 s) : a * Real.exp r ∈ Icc l u := by
  rcases le_total 0 s with hs | hs
  · rw [uIcc_of_le hs] at hr
    exact ⟨h1.1.trans (le_mul_of_one_le_right ha (Real.one_le_exp hr.1)),
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr.2) ha).trans h2.2⟩
  · rw [uIcc_of_ge hs] at hr
    exact ⟨h2.1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr.1) ha),
      (mul_le_of_le_one_right ha (Real.exp_le_one_iff.mpr hr.2)).trans h1.2⟩

/-- **Uniqueness of flow lines.** A curve in the region where the cut-off field equals the
normalized gradient field, and which solves the equation of this field, is a flow line of the
cut-off field. -/
theorem CutoffField.eq_flow {c₁ ε : ℝ} (v : CutoffField ρ R H J N W c₁ ε) {γ : ℝ → V} {s : ℝ}
    (hγ : ∀ r ∈ uIcc 0 s, HasDerivAt γ (eulerField ρ R J (γ r)) r)
    (hY : ∀ r ∈ uIcc 0 s, γ r ∈ fixedBase ρ H N)
    (hf : ∀ r ∈ uIcc 0 s, displacementProd ρ R J (γ r) ∈ Icc ε c₁) :
    ∀ r ∈ uIcc 0 s, γ r = v.flow (γ 0) r := by
  intro r hr
  have h1 : ∀ r ∈ uIcc 0 s, HasDerivWithinAt (fun r => γ r - v.flow (γ 0) r)
      (v.toFun (γ r) - v.toFun (v.flow (γ 0) r)) (uIcc 0 s) r := by
    intro r hr
    have h2 : v.toFun (γ r) = eulerField ρ R J (γ r) := by
      rw [v.eq_smul, v.factor_eq_one _ (hY r hr) (hf r hr).1 (hf r hr).2, one_smul]
    rw [h2]
    exact ((hγ r hr).sub (v.hasDerivAt_flow _ r)).hasDerivWithinAt
  have h2 := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc h1
    (fun r _ => v.lipschitz.norm_sub_le _ _) (c := 0) left_mem_uIcc
    (by simp only [v.flow_zero, sub_self]) r hr
  exact sub_eq_zero.mp h2

variable (ρ R H J N) in
/-- The flow lines of the normalized gradient field in `Y` below the level `c₁`. -/
structure IsFlowLines (c₁ : ℝ) (Φ : V → ℝ → V) : Prop where
  zero : ∀ z, Φ z 0 = z
  mem : ∀ z ∈ fixedBase ρ H N, 0 < displacementProd ρ R J z → displacementProd ρ R J z ≤ c₁ →
    ∀ s, displacementProd ρ R J z * Real.exp s ≤ c₁ → Φ z s ∈ fixedBase ρ H N
  prod : ∀ z ∈ fixedBase ρ H N, 0 < displacementProd ρ R J z → displacementProd ρ R J z ≤ c₁ →
    ∀ s, displacementProd ρ R J z * Real.exp s ≤ c₁ →
      displacementProd ρ R J (Φ z s) = displacementProd ρ R J z * Real.exp s
  hasDerivAt : ∀ z ∈ fixedBase ρ H N, 0 < displacementProd ρ R J z →
    displacementProd ρ R J z ≤ c₁ → ∀ s, displacementProd ρ R J z * Real.exp s < c₁ →
      HasDerivAt (Φ z) (eulerField ρ R J (Φ z s)) s
  add : ∀ z ∈ fixedBase ρ H N, 0 < displacementProd ρ R J z → displacementProd ρ R J z ≤ c₁ →
    ∀ s t, displacementProd ρ R J z * Real.exp s ≤ c₁ →
      displacementProd ρ R J z * Real.exp (s + t) ≤ c₁ → Φ (Φ z s) t = Φ z (s + t)
  smul : ∀ n ∈ Subgroup.normalizer (H : Set G), ∀ z ∈ fixedBase ρ H N,
    0 < displacementProd ρ R J z → displacementProd ρ R J z ≤ c₁ →
    ∀ s, displacementProd ρ R J z * Real.exp s ≤ c₁ → Φ (ρ n z) s = ρ n (Φ z s)
  smooth : ∀ z ∈ fixedBase ρ H N, 0 < displacementProd ρ R J z → displacementProd ρ R J z ≤ c₁ →
    ∀ s, displacementProd ρ R J z * Real.exp s ≤ c₁ → ∃ Ψ : V × ℝ → V, ContDiff ℝ ∞ Ψ ∧
      ∀ᶠ p in 𝓝 (z, s), p.1 ∈ fixedBase ρ H N → displacementProd ρ R J p.1 ≤ c₁ →
        displacementProd ρ R J p.1 * Real.exp p.2 ≤ c₁ → Φ p.1 p.2 = Ψ p

/-- **Existence of the flow lines.** -/
theorem exists_isFlowLines [Finite G] (h : InvariantRetraction ρ N W R)
    (hJ : ∀ g, g ∈ J ↔ g ∉ H) {c₁ c : ℝ} (hc : IsRegularNear ρ R H J N c₁ c) :
    ∃ Φ : V → ℝ → V, IsFlowLines ρ R H J N c₁ Φ := by
  classical
  set f := displacementProd ρ R J with hfdef
  let v : ∀ ε : ℝ, 0 < ε → CutoffField ρ R H J N W c₁ ε := fun ε hε =>
    (exists_cutoffField h hJ hc hε).some
  have hmin : ∀ {z : V}, 0 < f z → ∀ s, 0 < min (f z) (f z * Real.exp s) := fun hz s =>
    lt_min hz (mul_pos hz (Real.exp_pos s))
  let Φ : V → ℝ → V := fun z s =>
    if hz : 0 < f z then (v _ (hmin hz s)).flow z s else z
  -- a flow line of one cut-off field satisfies the equation of the normalized gradient field
  have hsol : ∀ {ε : ℝ} (hε : 0 < ε) {z : V}, z ∈ fixedBase ρ H N → ∀ {s : ℝ}, f z ∈ Icc ε c₁ →
      f z * Real.exp s ∈ Icc ε c₁ → ∀ r ∈ uIcc 0 s,
        HasDerivAt ((v ε hε).flow z) (eulerField ρ R J ((v ε hε).flow z r)) r ∧
        f ((v ε hε).flow z r) = f z * Real.exp r := by
    intro ε hε z hz s h1 h2 r hr
    obtain ⟨h3, h4⟩ := (v ε hε).flow_spec h hz h1.1 h1.2 h2.1 h2.2 r hr
    exact ⟨h4 ▸ (v ε hε).hasDerivAt_flow z r, h3⟩
  have hΦ : ∀ {ε : ℝ} (hε : 0 < ε) {z : V}, z ∈ fixedBase ρ H N → ∀ {s : ℝ}, f z ∈ Icc ε c₁ →
      f z * Real.exp s ∈ Icc ε c₁ → Φ z s = (v ε hε).flow z s := by
    intro ε hε z hz s h1 h2
    have hz0 : 0 < f z := hε.trans_le h1.1
    have h3 : f z ∈ Icc (min (f z) (f z * Real.exp s)) c₁ := ⟨min_le_left _ _, h1.2⟩
    have h4 : f z * Real.exp s ∈ Icc (min (f z) (f z * Real.exp s)) c₁ := ⟨min_le_right _ _, h2.2⟩
    have h5 : Φ z s = (v _ (hmin hz0 s)).flow z s := dite_eq_left hz0
    have h6 := (v _ (hmin hz0 s)).eq_flow (γ := (v ε hε).flow z) (s := s)
      (fun r hr => (hsol hε hz h1 h2 r hr).1) (fun r _ => (v ε hε).flow_mem_fixedBase h hz r)
      (fun r hr => by
        rw [← hfdef, (hsol hε hz h1 h2 r hr).2]
        exact mul_exp_mem_Icc hz0.le h3 h4 hr) s right_mem_uIcc
    rw [h5, h6, (v ε hε).flow_zero]
  have hprod : ∀ z ∈ fixedBase ρ H N, 0 < f z → f z ≤ c₁ → ∀ s, f z * Real.exp s ≤ c₁ →
      Φ z s ∈ fixedBase ρ H N ∧ f (Φ z s) = f z * Real.exp s := by
    intro z hz h0 h1 s h2
    have h3 : f z ∈ Icc (min (f z) (f z * Real.exp s)) c₁ := ⟨min_le_left _ _, h1⟩
    have h4 : f z * Real.exp s ∈ Icc (min (f z) (f z * Real.exp s)) c₁ := ⟨min_le_right _ _, h2⟩
    rw [hΦ (hmin h0 s) hz h3 h4]
    exact ⟨(v _ (hmin h0 s)).flow_mem_fixedBase h hz s,
      (hsol (hmin h0 s) hz h3 h4 s right_mem_uIcc).2⟩
  refine ⟨Φ, fun z => ?_, fun z hz h0 h1 s h2 => (hprod z hz h0 h1 s h2).1,
    fun z hz h0 h1 s h2 => (hprod z hz h0 h1 s h2).2, ?_, ?_, ?_, ?_⟩
  · simp only [Φ]
    split_ifs with hz
    · exact (v _ (hmin hz 0)).flow_zero z
    · rfl
  · intro z hz h0 h1 s h2
    set ε := min (f z) (f z * Real.exp s) / 2 with hε
    have hε0 : 0 < ε := half_pos (hmin h0 s)
    have hεm : ε < min (f z) (f z * Real.exp s) := half_lt_self (hmin h0 s)
    have h3 : f z ∈ Icc ε c₁ := ⟨(hεm.trans_le (min_le_left _ _)).le, h1⟩
    have hcont : Continuous fun r => f z * Real.exp r := continuous_const.mul Real.continuous_exp
    have h4 : ∀ᶠ r in 𝓝 s, f z * Real.exp r ∈ Icc ε c₁ := by
      filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds (hεm.trans_le (min_le_right _ _))),
        hcont.continuousAt.eventually (gt_mem_nhds h2)] with r h5 h6 using ⟨h5.le, h6.le⟩
    have h5 : Φ z =ᶠ[𝓝 s] (v ε hε0).flow z := by
      filter_upwards [h4] with r hr using hΦ hε0 hz h3 hr
    rw [h5.eq_of_nhds]
    exact (hsol hε0 hz h3 h4.self_of_nhds s right_mem_uIcc).1.congr_of_eventuallyEq h5
  · intro z hz h0 h1 s t h2 h3
    set ε := min (f z) (min (f z * Real.exp s) (f z * Real.exp (s + t))) with hε
    have hε0 : 0 < ε := lt_min h0
      (lt_min (mul_pos h0 (Real.exp_pos s)) (mul_pos h0 (Real.exp_pos _)))
    have h4 : f z ∈ Icc ε c₁ := ⟨min_le_left _ _, h1⟩
    have h5 : f z * Real.exp s ∈ Icc ε c₁ := ⟨(min_le_right _ _).trans (min_le_left _ _), h2⟩
    have h6 : f z * Real.exp (s + t) ∈ Icc ε c₁ :=
      ⟨(min_le_right _ _).trans (min_le_right _ _), h3⟩
    obtain ⟨h7, h8⟩ := hprod z hz h0 h1 s h2
    rw [hΦ hε0 hz h4 h6, hΦ hε0 h7 (by rwa [h8]) (by rwa [h8, mul_assoc, ← Real.exp_add]),
      hΦ hε0 hz h4 h5]
    exact (ODE.globalSolution_add _ _ z s t).symm
  · intro n hn z hz h0 h1 s h2
    have h3 : f z ∈ Icc (min (f z) (f z * Real.exp s)) c₁ := ⟨min_le_left _ _, h1⟩
    have h4 : f z * Real.exp s ∈ Icc (min (f z) (f z * Real.exp s)) c₁ := ⟨min_le_right _ _, h2⟩
    have h5 : f (ρ n z) = f z :=
      h.displacementProd_conj (mem_iff_conj_mem hJ hn) (h.subset hz.1)
    rw [hΦ (hmin h0 s) hz h3 h4, hΦ (hmin h0 s) (smul_mem_fixedBase h hn hz) (by rwa [h5])
      (by rwa [h5])]
    exact (v _ (hmin h0 s)).flow_smul hn z s
  · intro z hz h0 h1 s h2
    set ε := min (f z) (f z * Real.exp s) / 2 with hε
    have hε0 : 0 < ε := half_pos (hmin h0 s)
    have hεm : ε < min (f z) (f z * Real.exp s) := half_lt_self (hmin h0 s)
    refine ⟨fun p => (v ε hε0).flow p.1 p.2, (v ε hε0).contDiff_flow, ?_⟩
    have hfz : ContinuousAt f z := (h.contDiffOn_displacementProd.contDiffAt
      (h.isOpen.mem_nhds (h.subset hz.1))).continuousAt
    have h3 : ContinuousAt (fun p : V × ℝ => f p.1) (z, s) :=
      ContinuousAt.comp (g := f) (f := Prod.fst) hfz continuousAt_fst
    have h4 : ContinuousAt (fun p : V × ℝ => f p.1 * Real.exp p.2) (z, s) :=
      h3.mul (Real.continuous_exp.comp continuous_snd).continuousAt
    filter_upwards [h3.eventually (lt_mem_nhds (hεm.trans_le (min_le_left _ _))),
      h4.eventually (lt_mem_nhds (hεm.trans_le (min_le_right _ _)))] with p h5 h6 h7 h8 h9
    exact hΦ hε0 h7 ⟨h5.le, h8⟩ ⟨h6.le, h9⟩

end TopComb.NonprincipalTube
