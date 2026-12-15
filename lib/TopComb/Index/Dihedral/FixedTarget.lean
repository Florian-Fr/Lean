module

public import TopComb.Index.Dihedral.Action

@[expose] public section

/-!
# The target representation fixed by the swap

On the diagonal of `(S^n)²`, a `D₄`-map takes values in the subspace fixed by the swap.
In Walsh coordinates this subspace consists of the vectors
`((a_l, a_l, b_l), (g, g))`, and has real dimension `2m + e`. The simultaneous antipodal
map acts on its coordinates by `(a, b, g) ↦ (-a, b, -g)`.

These are the fixed representations in Proposition 5.3 and Remark 5.4 of arXiv:2210.15423.
The coordinate maps below identify the subspace explicitly and restrict the joined test map
to the diagonal of its ambient space.
-/

noncomputable section

namespace TopComb.Dihedral

variable {n m e : ℕ}

/-- Coordinates `(a, b, g)` for the swap-fixed part of `U₂^{⊕m} ⊕ (ℝ^e)²`. -/
abbrev DiagCrd (m e : ℕ) := (Fin m → Fin 2 → ℝ) × (Fin e → ℝ)

/-- The inclusion `(a, b, g) ↦ ((a, a, b), (g, g))` of the swap-fixed target. -/
def diagCrdIncl (m e : ℕ) : DiagCrd m e →L[ℝ] Crd m e :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (fun l => ![v.1 l 0, v.1 l 0, v.1 l 1], fun _ => v.2)
      map_add' := fun v w => by
        ext l k
        · fin_cases k <;> rfl
        · rfl
      map_smul' := fun c v => by
        ext l k
        · fin_cases k <;> rfl
        · rfl }

/-- Projection to the Walsh coordinates at `{0}`, `{0,1}`, and the first `ℝ^e` factor. -/
def diagCrdProj (m e : ℕ) : Crd m e →L[ℝ] DiagCrd m e :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (fun l => ![v.1 l 0, v.1 l 2], v.2 0)
      map_add' := fun v w => by
        ext l k
        · fin_cases k <;> rfl
        · rfl
      map_smul' := fun c v => by
        ext l k
        · fin_cases k <;> rfl
        · rfl }

theorem diagCrdIncl_apply (v : DiagCrd m e) :
    diagCrdIncl m e v = (fun l => ![v.1 l 0, v.1 l 0, v.1 l 1], fun _ => v.2) := rfl

theorem diagCrdProj_apply (v : Crd m e) :
    diagCrdProj m e v = (fun l => ![v.1 l 0, v.1 l 2], v.2 0) := rfl

@[simp]
theorem diagCrdProj_diagCrdIncl (v : DiagCrd m e) :
    diagCrdProj m e (diagCrdIncl m e v) = v := by
  ext l k
  · fin_cases k <;> rfl
  · rfl

theorem diagCrdIncl_injective : Function.Injective (diagCrdIncl m e) :=
  Function.LeftInverse.injective (diagCrdProj_diagCrdIncl (m := m) (e := e))

@[simp]
theorem crdSwap_diagCrdIncl (v : DiagCrd m e) :
    crdSwap m e (diagCrdIncl m e v) = diagCrdIncl m e v := by
  ext l k
  · fin_cases k <;> simp [crdSwap_apply, diagCrdIncl_apply, swap3, Equiv.swap_apply_def]
  · rfl

/-- The inclusion and projection are inverse on vectors fixed by the swap. -/
theorem diagCrdIncl_diagCrdProj {v : Crd m e} (hv : crdSwap m e v = v) :
    diagCrdIncl m e (diagCrdProj m e v) = v := by
  have hF (l : Fin m) : v.1 l 1 = v.1 l 0 := by
    simpa [crdSwap_apply, swap3] using congrArg (fun w : Crd m e => w.1 l 0) hv
  have hG (k : Fin e) : v.2 1 k = v.2 0 k := by
    simpa [crdSwap_apply] using congrArg (fun w : Crd m e => w.2 0 k) hv
  ext l k
  · fin_cases k <;> simp [diagCrdIncl_apply, diagCrdProj_apply, hF]
  · fin_cases l <;> simp [diagCrdIncl_apply, diagCrdProj_apply, hG]

theorem diagCrdProj_eq_zero_iff {v : Crd m e} (hv : crdSwap m e v = v) :
    diagCrdProj m e v = 0 ↔ v = 0 := by
  constructor
  · intro h
    rw [← diagCrdIncl_diagCrdProj hv, h, map_zero]
  · rintro rfl
    exact map_zero _

@[simp]
theorem diagCrdIncl_eq_zero_iff (v : DiagCrd m e) : diagCrdIncl m e v = 0 ↔ v = 0 := by
  exact diagCrdIncl_injective.eq_iff' (map_zero _)

/-- The inclusion of the diagonal coordinates in the joined target, with zero `W₂` coordinate. -/
def diagTgtIncl (m e : ℕ) : DiagCrd m e →L[ℝ] Tgt m e :=
  (0 : DiagCrd m e →L[ℝ] ℝ).prod (diagCrdIncl m e)

theorem diagTgtIncl_apply (v : DiagCrd m e) :
    diagTgtIncl m e v = (0, diagCrdIncl m e v) := rfl

@[simp]
theorem diagTgtIncl_eq_zero_iff (v : DiagCrd m e) : diagTgtIncl m e v = 0 ↔ v = 0 := by
  constructor
  · intro h
    exact (diagCrdIncl_eq_zero_iff v).1 (congrArg Prod.snd h)
  · rintro rfl
    exact map_zero _

@[simp]
theorem tgtSwap_diagTgtIncl (v : DiagCrd m e) :
    tgtSwap m e (diagTgtIncl m e v) = diagTgtIncl m e v := by
  simp [tgtSwap_apply, diagTgtIncl_apply]

/-- Simultaneous negation of the two source points acts by `(a, b, g) ↦ (-a, b, -g)`. -/
def diagCrdNeg (m e : ℕ) : DiagCrd m e ≃L[ℝ] DiagCrd m e :=
  (LinearEquiv.ofInvolutive
    ({ toFun := fun v => (fun l => ![-v.1 l 0, v.1 l 1], -v.2)
       map_add' := fun v w => by
         ext l k
         · fin_cases k <;> simp [add_comm]
         · simp [add_comm]
       map_smul' := fun c v => by
         ext l k
         · fin_cases k <;> simp
         · simp } : DiagCrd m e →ₗ[ℝ] DiagCrd m e)
    fun v => by
      ext l k
      · fin_cases k <;> simp
      · simp).toContinuousLinearEquiv

theorem diagCrdNeg_apply (v : DiagCrd m e) :
    diagCrdNeg m e v = (fun l => ![-v.1 l 0, v.1 l 1], -v.2) := rfl

theorem diagCrdNeg_involutive : Function.Involutive (diagCrdNeg m e) := by
  intro v
  ext l k
  · fin_cases k <;> simp [diagCrdNeg_apply]
  · simp [diagCrdNeg_apply]

theorem crdNeg_both_diagCrdIncl (v : DiagCrd m e) :
    crdNeg m e 0 (crdNeg m e 1 (diagCrdIncl m e v)) =
      diagCrdIncl m e (diagCrdNeg m e v) := by
  ext l k
  · fin_cases k <;> simp [crdNeg_apply, diagCrdIncl_apply, diagCrdNeg_apply, walshSet]
  · fin_cases l <;> simp [crdNeg_apply, diagCrdIncl_apply, diagCrdNeg_apply]

theorem diagCrdProj_crdNeg_both (v : Crd m e) :
    diagCrdProj m e (crdNeg m e 0 (crdNeg m e 1 v)) =
      diagCrdNeg m e (diagCrdProj m e v) := by
  ext l k
  · fin_cases k <;> simp [crdNeg_apply, diagCrdProj_apply, diagCrdNeg_apply, walshSet]
  · simp [crdNeg_apply, diagCrdProj_apply, diagCrdNeg_apply]

theorem tgtNeg_both_diagTgtIncl (v : DiagCrd m e) :
    tgtNeg m e 0 (tgtNeg m e 1 (diagTgtIncl m e v)) =
      diagTgtIncl m e (diagCrdNeg m e v) := by
  simp only [tgtNeg_apply, diagTgtIncl_apply, crdNeg_both_diagCrdIncl]

theorem tgtNeg_one_diagTgtIncl_neg (v : DiagCrd m e) :
    tgtNeg m e 1 (diagTgtIncl m e (diagCrdNeg m e v)) =
      tgtNeg m e 0 (diagTgtIncl m e v) := by
  ext l k
  · rfl
  · fin_cases k <;> simp [tgtNeg_apply, diagTgtIncl_apply, crdNeg_apply,
      diagCrdIncl_apply, diagCrdNeg_apply, walshSet]
  · fin_cases l <;> simp [tgtNeg_apply, diagTgtIncl_apply, crdNeg_apply,
      diagCrdIncl_apply, diagCrdNeg_apply]

/-- The swap-fixed target has dimension `2m + e` (arXiv:2210.15423, Proposition 5.3). -/
theorem finrank_diagCrd : Module.finrank ℝ (DiagCrd m e) = 2 * m + e := by
  simp [DiagCrd, Module.finrank_prod, Module.finrank_pi_fintype]
  ring

/-! ### The joined map on the diagonal -/

/-- The joined map on `(v,v)`, in coordinates of the swap-fixed target. -/
def diagJoinMap (F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ)
    (G : Pt n → Fin 2 → Fin e → ℝ) (v : EuclideanSpace ℝ (Fin (n + 1))) : DiagCrd m e :=
  diagCrdProj m e (joinMap F G (fun _ => v)).2

@[simp]
theorem diagJoinMap_zero (F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ)
    (G : Pt n → Fin 2 → Fin e → ℝ) : diagJoinMap F G 0 = 0 := by
  simp [diagJoinMap, joinMap]

theorem continuous_diagJoinMap {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (hF : Continuous F) (hG : Continuous G) :
    Continuous (diagJoinMap F G) :=
  (diagCrdProj m e).continuous.comp
    (continuous_snd.comp ((continuous_joinMap hF hG).comp (by fun_prop)))

theorem crdSwap_joinMap_diag {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (h : IsD4Map F G)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    crdSwap m e (joinMap F G (fun _ => v)).2 = (joinMap F G (fun _ => v)).2 := by
  exact (congrArg Prod.snd (joinMap_comp_swap h (fun _ => v))).symm

/-- The joined diagonal value has zero `W₂` coordinate and the given fixed coordinates. -/
theorem joinMap_diag_eq {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (h : IsD4Map F G)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    joinMap F G (fun _ => v) = (0, diagCrdIncl m e (diagJoinMap F G v)) := by
  refine Prod.ext (by simp [joinMap]) ?_
  exact (diagCrdIncl_diagCrdProj (crdSwap_joinMap_diag h v)).symm

/-- The diagonal map is equivariant for simultaneous negation. -/
theorem diagJoinMap_neg {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (h : IsD4Map F G)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    diagJoinMap F G (-v) = diagCrdNeg m e (diagJoinMap F G v) := by
  let z : Amb n := fun _ => v
  have hz : Function.update (Function.update z 1 (-z 1)) 0
      (-(Function.update z 1 (-z 1)) 0) = fun _ => -v := by
    ext i
    fin_cases i <;> simp [z]
  have hh := joinMap_update_neg h (Function.update z 1 (-z 1)) 0
  rw [hz, joinMap_update_neg h z 1] at hh
  have hc := congrArg (fun y : Tgt m e => diagCrdProj m e y.2) hh
  simpa [diagJoinMap, tgtNeg_apply, diagCrdProj_crdNeg_both, z] using hc

/-- A joined diagonal value is nonzero whenever the product map is nonzero on the diagonal. -/
theorem diagJoinMap_ne_zero {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (h : IsD4Map F G)
    (hdiag : ∀ x : Pt n, x 1 = x 0 → x ∉ zeroSet F G)
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0) : diagJoinMap F G v ≠ 0 := by
  intro hz
  have hJ : (joinMap F G (fun _ => v)).2 = 0 := by
    rw [joinMap_diag_eq h v]
    simp [hz]
  have hnorm : ‖v‖ * ‖v‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.2 hv) (norm_ne_zero_iff.2 hv)
  have hC : coordMap F G (ptOf (fun _ => v)) = 0 := by
    exact (smul_eq_zero.1 hJ).resolve_left hnorm
  exact hdiag (ptOf (fun _ => v)) rfl ((coordMap_eq_zero_iff h.sum_eq_zero _).1 hC)

theorem diagJoinMap_ne_zero_of_mem_sphere {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (h : IsD4Map F G)
    (hdiag : ∀ x : Pt n, x 1 = x 0 → x ∉ zeroSet F G)
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ∈ Metric.sphere 0 1) :
    diagJoinMap F G v ≠ 0 := by
  apply diagJoinMap_ne_zero h hdiag
  intro hv0
  simp [hv0] at hv

end TopComb.Dihedral
