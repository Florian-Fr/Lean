module

public import TopComb.IndexClasses.Thickenings

@[expose] public section

/-!
# The class of a bundle

The index classes of the thickening of a normalized bundle `ξ` are unique, since the functionals of
the cycles separate the cohomology classes (`TopComb.IndexClasses.OrBundle.eq_zero_of_lam`). The
restriction to the base is the class `L_d(ξ) ∈ Hᵈ(K; ℝ)` (`TopComb.IndexClasses.OrBundle.L`).

* `TopComb.IndexClasses.OrBundle.isIndexClass_L`: it is an index class of `ξ`;
* `TopComb.IndexClasses.OrBundle.absPull_L`: it is natural;
* `TopComb.IndexClasses.OrBundle.L_zero`: `L₀(ξ) = 1`, and `L_d(ξ) = 0` if `4 ∤ d`.
-/

noncomputable section

open Set Function Topology Module Bornology
open TopComb.FramedManifolds TopComb.BaseBordism
open scoped unitInterval

namespace TopComb.IndexClasses

namespace OrBundle

variable {K K' : Type} [TopologicalSpace K] [TopologicalSpace K'] {d : ℕ}

/-- **The functionals of the cycles separate the classes** of the base of a thickening. -/
theorem eq_zero_of_lam (ξ : OrBundle K) (hr : d + 2 ≤ ξ.rk) {x : AbsH ℝ (K × OpBall ξ.E) d}
    {l : ℕ} (h : d + ξ.thick.rk = l + 1) {u : PairH ℝ (Fin (l + 1) → ℝ) {0}ᶜ (l + 1)}
    (hu : IsGenerator u)
    (hx : ∀ c : C(Fin (l + 1) → ℝ, ThomSpace ξ.thick.P), IsCubeCycle c →
      ξ.thick.lam h u c x = 0) : x = 0 := by
  have hl : d + ξ.rk = l + 1 := h
  obtain ⟨z, hz⟩ := (bijective_thomIncl (P := ξ.thick.P) (l + 1)).2 (ξ.thick.thomMap h x)
  have h₁ : toAbs (thomZero ξ.thick.P)ᶜ (l + 1) z = 0 := by
    refine eq_zero_of_evalInt fun w ↦ ?_
    obtain ⟨m, a, hm, ha⟩ := exists_hurewicz_eq_zsmul ThomSpace.infty (N := ξ.rk) (by omega)
      (ξ.thick.connectedBelow_thomSpace (show 0 < ξ.rk by omega)) (l := l) (by omega) (by omega) w
    obtain ⟨c, hc, hca⟩ : ∃ (c : C(Fin (l + 1) → ℝ, ThomSpace ξ.thick.P)) (hc : IsCubeCycle c),
        hc.cls = Additive.toMul a := exists_isCubeCycle ξ.idem ξ.exists_bound (Additive.toMul a)
    obtain ⟨κ, hκ⟩ := evalInt_cls (ξ := ξ.thick) hu
    have h₂ := hκ hc z
    rw [hz] at h₂
    have h₃ : integ u (zeroSet c) (thomPull c (ξ.thick.thomMap h x)) = 0 := hx c hc
    rw [h₃, mul_zero] at h₂
    have h₄ : evalHom (toAbs (thomZero ξ.thick.P)ᶜ (l + 1) z) (m • w) = 0 := by
      rw [← ha, ← h₂]
      exact congrArg (fun b ↦ evalInt (HomotopyGroup.hurewiczIntHom _ _ l (Additive.ofMul b)) _)
        hca.symm
    rw [map_zsmul, smul_eq_zero] at h₄
    exact h₄.resolve_left hm
  have h₂ : z = 0 := by
    have : ContractibleSpace ((thomZero ξ.thick.P)ᶜ : Set (ThomSpace ξ.thick.P)) :=
      contractibleSpace_zeroSection_compl
    have : Subsingleton (AbsH ℝ ((thomZero ξ.thick.P)ᶜ : Set (ThomSpace ξ.thick.P)) l) :=
      ModuleCat.subsingleton_of_isZero
        (TauCeti.isZero_singularCohomology_of_contractibleSpace _ _ _ _ (by omega))
    exact injective_toAbs _ rfl (h₁.trans (map_zero _).symm)
  rw [h₂, map_zero] at hz
  exact (ξ.thick.bijective_thomMap h).1 (hz.symm.trans (map_zero _).symm)

/-- **Index classes of a thickening are unique** in the even degrees. -/
theorem IsIndexClass.unique {ξ : OrBundle K} (hr : d + 2 ≤ ξ.rk) (hd : Even d)
    {ℓ ℓ' : AbsH ℝ (K × OpBall ξ.E) d} (hℓ : ξ.thick.IsIndexClass ℓ)
    (hℓ' : ξ.thick.IsIndexClass ℓ') : ℓ = ℓ' := by
  rcases isEmpty_or_nonempty K with hK | ⟨⟨x⟩⟩
  · have h₁ : Subsingleton (PairH ℝ (K × OpBall ξ.E) ∅ d) := by
      rw [show (∅ : Set (K × OpBall ξ.E)) = univ from Subsingleton.elim _ _]
      exact subsingleton_pairH_univ d
    have := (bijective_toAbs_empty (k := ℝ) (X := K × OpBall ξ.E) d).2.subsingleton
    exact Subsingleton.elim _ _
  · obtain ⟨m, hm⟩ := hd.add (ξ.unit x).even
    obtain ⟨u, hu⟩ := exists_isUnitClass (V := Fin (d + ξ.rk - 1 + 1) → ℝ) (k := m - 1)
      (n := d + ξ.rk - 1 + 1) (by omega) (finrank_fin_fun ℝ)
    have h : d + ξ.thick.rk = d + ξ.rk - 1 + 1 := by
      change d + ξ.rk = _
      omega
    refine sub_eq_zero.1 (ξ.eq_zero_of_lam hr h hu.gen fun c hc ↦ ?_)
    rw [map_sub, ← hℓ _ _ h u c hu hc.isCycle, ← hℓ' _ _ h u c hu hc.isCycle, sub_self]

open Classical in
/-- **The class `L_d(ξ)`** of a normalized bundle of rank at least `d + 2` for an even `d`: the
restriction to `K` of the index class of the thickening. In the other cases it is defined to be `0`.
-/
def L (ξ : OrBundle K) (d : ℕ) : AbsH ℝ K d :=
  if h : d + 2 ≤ ξ.rk ∧ Even d then
    absPull (thickIncl K ξ.E) d (exists_isIndexClass (d := d) ξ.thick h.1).choose else 0

theorem L_eq {ξ : OrBundle K} (hr : d + 2 ≤ ξ.rk) (hd : Even d) {ℓ : AbsH ℝ (K × OpBall ξ.E) d}
    (hℓ : ξ.thick.IsIndexClass ℓ) : ξ.L d = absPull (thickIncl K ξ.E) d ℓ := by
  rw [L, dite_eq_left ⟨hr, hd⟩]
  exact congrArg _ (IsIndexClass.unique hr hd
    (exists_isIndexClass (d := d) ξ.thick hr).choose_spec hℓ)

instance pathConnectedSpace_thick (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PathConnectedSpace K] : PathConnectedSpace (K × OpBall E) := by
  have : PathConnectedSpace (OpBall E) := isPathConnected_iff_pathConnectedSpace.1
    ((convex_ball _ _).isPathConnected ⟨1, Metric.mem_ball_self (by norm_num)⟩)
  infer_instance

theorem thickProj_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : C(K, E →L[ℝ] E)) (x : K) : thickProj P (thickIncl K E x) = P x :=
  ContinuousLinearMap.ext fun v ↦ congrArg (P x) (OpBall.inv_one v)

/-- **The class `L_d(ξ)` is an index class of `ξ`.** -/
theorem isIndexClass_L [PathConnectedSpace K] (ξ : OrBundle K) (hr : d + 2 ≤ ξ.rk)
    (hd : Even d) : ξ.IsIndexClass (ξ.L d) := by
  rw [L, dite_eq_left ⟨hr, hd⟩]
  exact (exists_isIndexClass (d := d) ξ.thick hr).choose_spec.pullBack (thickIncl K ξ.E)
    (.id ℝ _) (.id ℝ _) (fun _ ↦ rfl)
    fun x v ↦ congrArg (fun φ : ξ.E →L[ℝ] ξ.E ↦ φ v) (thickProj_one ξ.P x)

/-! ### Naturality -/

section Natural

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [CompleteSpace E] [CompleteSpace E']

/-- The operators `1 + j (u - 1) π`. -/
def extendOp (j : E →L[ℝ] E') (π : E' →L[ℝ] E) (hj : ‖j‖ ≤ 1) (hπ : ‖π‖ ≤ 1) :
    C(OpBall E, OpBall E') :=
  ⟨fun u ↦ ⟨1 + (j.comp ((u : E →L[ℝ] E) - 1)).comp π, by
    have hu : ‖(u : E →L[ℝ] E) - 1‖ < 1 / 2 := dist_eq_norm (u : E →L[ℝ] E) 1 ▸ u.2
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    refine lt_of_le_of_lt ?_ hu
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) hπ).trans ?_
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hj)⟩, by fun_prop⟩

variable {j : E →L[ℝ] E'} {π : E' →L[ℝ] E} {hj : ‖j‖ ≤ 1} {hπ : ‖π‖ ≤ 1}

omit [CompleteSpace E] [CompleteSpace E'] in
theorem extendOp_apply (hπj : ∀ v, π (j v) = v) (u : OpBall E) (v : E) :
    (extendOp j π hj hπ u : E' →L[ℝ] E') (j v) = j ((u : E →L[ℝ] E) v) := by
  change j v + j ((u : E →L[ℝ] E) (π (j v)) - π (j v)) = _
  rw [hπj, map_sub, add_sub_cancel]

theorem inv_extendOp (hπj : ∀ v, π (j v) = v) (u : OpBall E) (v : E') :
    π (OpBall.inv (extendOp j π hj hπ u) v) = OpBall.inv u (π v) := by
  obtain ⟨w, rfl⟩ : ∃ w, (extendOp j π hj hπ u : E' →L[ℝ] E') w = v :=
    ⟨_, OpBall.apply_inv _ v⟩
  have h : π ((extendOp j π hj hπ u : E' →L[ℝ] E') w) = (u : E →L[ℝ] E) (π w) := by
    change π (w + j ((u : E →L[ℝ] E) (π w) - π w)) = _
    rw [map_add, hπj, add_sub_cancel]
  rw [h, OpBall.inv_apply, OpBall.inv_apply]

theorem thickProj_extendOp (hπj : ∀ v, π (j v) = v) {P : C(K, E →L[ℝ] E)}
    {P' : C(K', E' →L[ℝ] E')} {f : C(K, K')} (h : ∀ x v, P' (f x) v = j (P x (π v)))
    (z : K × OpBall E) (v : E') : thickProj P' (f z.1, extendOp j π hj hπ z.2) v =
      j (thickProj P z (π v)) := by
  rw [thickProj_apply, thickProj_apply, h, inv_extendOp hπj, extendOp_apply hπj]

end Natural

/-- **Naturality of the class `L_d`**: if `P'(f(x)) = j P(x) π` for operators `j` and `π` of norm at
most `1` with `π j = 1`, then `f^* L_d(ξ') = L_d(ξ)`. -/
theorem absPull_L [PathConnectedSpace K] {ξ : OrBundle K} {η : OrBundle K'} (hd : Even d)
    (hr : d + 2 ≤ ξ.rk) (hr' : d + 2 ≤ η.rk) (f : C(K, K')) (j : ξ.E →L[ℝ] η.E)
    (π : η.E →L[ℝ] ξ.E) (hj : ‖j‖ ≤ 1) (hπ : ‖π‖ ≤ 1) (hπj : ∀ v, π (j v) = v)
    (h : ∀ x v, η.P (f x) v = j (ξ.P x (π v))) : absPull f d (η.L d) = ξ.L d := by
  let F : C(K × OpBall ξ.E, K' × OpBall η.E) := f.prodMap (extendOp j π hj hπ)
  obtain ⟨ℓ, hℓ⟩ := exists_isIndexClass (d := d) η.thick hr'
  have hℓ' : ξ.thick.IsIndexClass (absPull F d ℓ) := hℓ.pullBack (ξ := ξ.thick) F j π hπj
    fun z v ↦ thickProj_extendOp hπj h z v
  rw [L_eq hr' hd hℓ, L_eq hr hd hℓ', absPull_absPull, absPull_absPull]
  refine congrArg (fun g ↦ absPull g d ℓ) (ContinuousMap.ext fun x ↦ Prod.ext rfl ?_)
  refine Subtype.ext ?_
  change 1 = 1 + (j.comp ((1 : ξ.E →L[ℝ] ξ.E) - 1)).comp π
  rw [sub_self, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero]

/-- The class `L_d` depends only on the projections. -/
theorem L_congr [PathConnectedSpace K] {ξ : OrBundle K} {r : ℕ} (Θ' : PairH ℝ ξ.T ξ.T₀ r)
    (hΘ' : ∀ x, IsUnitClass (fibreClass ξ.idem Θ' x)) (hd : Even d) (hr : d + 2 ≤ ξ.rk) :
    (ξ.withClass Θ' hΘ').L d = ξ.L d := by
  obtain ⟨x⟩ : Nonempty K := inferInstance
  have hrr : ξ.rk = r := (ξ.unit x).finrank_eq.symm.trans (hΘ' x).finrank_eq
  exact ((absPull_id _ _).symm.trans (absPull_L (ξ := ξ) (η := ξ.withClass Θ' hΘ') hd hr
    (hrr ▸ hr) (.id K) (.id ℝ _) (.id ℝ _) ContinuousLinearMap.norm_id_le
      ContinuousLinearMap.norm_id_le (fun _ ↦ rfl) fun _ _ ↦ rfl))

/-- The class in degree zero is the unit. -/
theorem L_zero (ξ : OrBundle K) (hr : 2 ≤ ξ.rk) : ξ.L 0 = cohomologyOne := by
  rw [L_eq (by omega) Even.zero ξ.thick.isIndexClass_one]
  exact cohomologyMap_one _

/-- The class vanishes in the degrees that are not multiples of `4`. -/
theorem L_eq_zero (ξ : OrBundle K) (h : ¬4 ∣ d) : ξ.L d = 0 := by
  by_cases hr : d + 2 ≤ ξ.rk ∧ Even d
  · rw [L_eq (ℓ := 0) hr.1 hr.2, map_zero]
    intro X _ _ n hn u c _ _
    rw [idx_eq_zero hn h, map_zero, Int.cast_zero]
  · rw [L, dite_eq_right hr]

end OrBundle

end TopComb.IndexClasses
