import RandomThresholds.LocalGlobalMergerFactor

/-! Actual finite atlas family entropy for the near-surface,
small-boundary and rooted population estimates. The geometric
overhead is measured before applying the sharp exponential base. -/
set_option autoImplicit false
namespace RandomThresholds
open Filter Topology PlanarEnumeration Pruning
noncomputable section

theorem eventually_atlas_role_cost {ν ε C0 κ J : ℝ} {K k : ℕ}
    (hν : 1≤ν) (hε : 0<ε) (hC0 : 0≤C0) (hκ : 0<κ) (hJ : 0<J) (hK : 1≤K) :
    ∃ E : ℝ, 0<E ∧ ∀ᶠ n : ℕ in atTop, ∀ q H d D : ℕ,
      (d:ℝ)*Real.log (n:ℝ)≤J*q →
      D≤mergerRoleBudget K q (H+d) →
      ((q+D:ℕ):ℝ)≤κ*((crudeRoleCap C0 n:ℝ)+2)^k →
      (36+Real.log ν)*(D:ℝ)*(1+Real.log (((q+D:ℕ):ℝ)+2))≤
        ε*q+E*(H:ℝ)*smallBoundaryPenalty C0 n := by
  let C := (36+Real.log ν)*(K:ℝ)
  let A := 2*(1+Real.log (κ+2))+(k:ℝ)
  have hC : 0<C := by dsimp [C]; positivity [Real.log_nonneg hν]
  have hA : 0<A := by
    dsimp [A]
    have hlog := Real.log_nonneg (show 1≤κ+2 by linarith)
    positivity
  obtain ⟨E,hE,h⟩ := eventually_role_entropy_small_fraction hC0 hC hε
    (show 0<A^2 by positivity) hJ
  refine ⟨E,hE,h.mono ?_⟩
  intro n hn q H d D hd hbudget hQ
  let t := 1+Real.log (((q+D:ℕ):ℝ)+2)
  have hlog : 0≤Real.log (((q+D:ℕ):ℝ)+2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (q+D)])
  have ht : 1≤t := by dsimp [t]; linarith
  have ht2 : t^2≤A^2*smallBoundaryPenalty C0 n := by
    have hh := atlas_role_log_bound hκ.le hQ
    simpa only [crudeRoleCap,LocalGlobal.localChartCutoff,smallBoundaryPenalty,Nat.cast_mul,t,A] using hh
  have hD : (D:ℝ)≤(mergerRoleBudget K q (H+d):ℝ) := by exact_mod_cast hbudget
  calc
    _ ≤ (36+Real.log ν)*(mergerRoleBudget K q (H+d):ℝ)*t := by
      gcongr
      linarith [Real.log_nonneg hν]
    _ = C*((H+d+Nat.sqrt ((H+d)*q):ℕ):ℝ)*t := by
      unfold C mergerRoleBudget
      push_cast
      ring
    _ ≤ _ := hn q H d t hd ht ht2

theorem eventually_marked_atlas_event_count {t ν ε C0 κ J : ℝ} {K k : ℕ}
    (ht : 0<t) (ht' : t<1/2) (hν : ν=(fuseZ t)⁻¹) (hν1 : 1≤ν)
    (hε : 0<ε) (hC0 : 0≤C0) (hκ : 0<κ) (hJ : 0<J) (hK : 1≤K) :
    ∃ E : ℝ, 0<E ∧ ∀ᶠ n : ℕ in atTop, ∀ q W H d D : ℕ,
      1≤D → (d:ℝ)*Real.log (n:ℝ)≤J*q →
      D≤mergerRoleBudget K q (H+d) →
      ((q+D:ℕ):ℝ)≤κ*((crudeRoleCap C0 n:ℝ)+2)^k →
      (Nat.card (BoundedMarkedAtlas q W D):ℝ)≤(ν*Real.exp ε)^q*
        Real.exp (E*(H:ℝ)*smallBoundaryPenalty C0 n) := by
  obtain ⟨E,hE,h⟩ := eventually_atlas_role_cost (k:=k) hν1 hε hC0 hκ hJ hK
  refine ⟨E,hE,h.mono ?_⟩
  intro n hn q W H d D hD hd hbudget hQ
  calc
    _≤ν^q*Real.exp ((36+Real.log ν)*(D:ℝ)*(1+Real.log (((q+D:ℕ):ℝ)+2))) :=
      boundedMarkedAtlas_count ht ht' hν hν1 _ _ _ hD
    _≤ν^q*Real.exp (ε*q+E*(H:ℝ)*smallBoundaryPenalty C0 n) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hn q H d D hd hbudget hQ)) (by positivity)
    _=_ := by rw [Real.exp_add,mul_pow,← Real.exp_nat_mul,mul_comm (q:ℝ) ε]; ring

theorem eventually_ordinary_atlas_event_count {ε C0 κ J : ℝ} {K k : ℕ}
    (hε : 0<ε) (hC0 : 0≤C0) (hκ : 0<κ) (hJ : 0<J) (hK : 1≤K) :
    ∃ E : ℝ, 0<E ∧ ∀ᶠ n : ℕ in atTop, ∀ q W H d D : ℕ,
      1≤D → (d:ℝ)*Real.log (n:ℝ)≤J*q →
      D≤mergerRoleBudget K q (H+d) →
      ((q+D:ℕ):ℝ)≤κ*((crudeRoleCap C0 n:ℝ)+2)^k →
      (Nat.card (BoundedOrdinaryAtlas q W D):ℝ)≤((256/27:ℝ)*Real.exp ε)^q*
        Real.exp (E*(H:ℝ)*smallBoundaryPenalty C0 n) := by
  obtain ⟨E,hE,h⟩ := eventually_atlas_role_cost (k:=k) (ν:=256/27) (by norm_num) hε hC0 hκ hJ hK
  refine ⟨E,hE,h.mono ?_⟩
  intro n hn q W H d D hD hd hbudget hQ
  calc
    _≤(256/27:ℝ)^q*Real.exp ((36+Real.log (256/27))*(D:ℝ)*(1+Real.log (((q+D:ℕ):ℝ)+2))) :=
      boundedOrdinaryAtlas_count _ _ _ hD
    _≤(256/27:ℝ)^q*Real.exp (ε*q+E*(H:ℝ)*smallBoundaryPenalty C0 n) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hn q H d D hd hbudget hQ)) (by positivity)
    _=_ := by rw [Real.exp_add,mul_pow,← Real.exp_nat_mul,mul_comm (q:ℝ) ε]; ring

#print axioms eventually_atlas_role_cost
#print axioms eventually_marked_atlas_event_count
#print axioms eventually_ordinary_atlas_event_count
end
end RandomThresholds
