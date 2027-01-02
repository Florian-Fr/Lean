import SphericalRips.RipsAttachGroup
import SphericalRips.RipsAttHomGauge
import SphericalRips.RipsLawSpace
import TauCeti.Topology.Homotopy.Extension.NDRPair

/-!
# The balancing polytope as a disk and the disk bundle `SO(d) ×_{G⁺_X} P(X)`

Manuscript, Lemma `lem:attach`: "Radial projection from the barycenter of `P(X_j)`, which is
invariant under the permutations induced by `G⁺_{X_j}`, identifies `P(X_j)` equivariantly with a
round disk in its affine direction space, so `D_j` is a disk bundle."

For an injective configuration `X : ι → ℝ^m`:

* `permL σ`: the relabeling `p ↦ p ∘ σ⁻¹` of weight vectors; the symmetries in `G⁺_X` preserve
  the balancing polytope (`isBal_permL`) and its direction space `plane X` (the affine
  dependences of `X`, `permL_mem_plane`).
* `ctr hX`: the average over the relabelings induced by `G⁺_X` of an interior point of `P(X)`;
  it is balanced (`ctr_isBal`), positive (`ctr_pos`) and fixed by `G⁺_X` (`permL_ctr`).
* `pBody hX = P(X) - ctr` inside `plane X`: a closed bounded convex neighbourhood of `0`, whose
  gauge `pGauge hX` is a disk gauge (`isDiskGauge_pGauge`) with disk exactly `pBody`
  (`mem_diskSet_pGauge_iff`); `pRep hX` is the action of `G⁺_X` on `plane X`, preserving the
  gauge (`pGauge_pRep`).
* `DStar hX = SO(m) ×_{G⁺_X} P(X)` and its boundary `SStar hX = SO(m) ×_{G⁺_X} ∂P(X)`, in the form
  of `SphericalRips.AttHom.AttDisk` and `SphericalRips.AttHom.attSphere`. The boundary has
  explicit NDR data (`sStarNDR`, control `2(1 - gauge)`, deformation the radial push), hence the
  homotopy extension property (`hasHomotopyExtensionProperty_sStar`).
-/

noncomputable section

open Finset Topology
open scoped RealInnerProductSpace

namespace SphericalRips.Attach

open SphericalRips.AttHom SphericalRips.Law

variable {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Eu m}

/-! ## Relabeling weight vectors -/

/-- Relabeling of weight vectors, `p ↦ p ∘ σ⁻¹`. -/
def permL (σ : Equiv.Perm ι) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := LinearMap.funLeft ℝ ℝ σ.symm

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem permL_apply (σ : Equiv.Perm ι) (p : ι → ℝ) (e : ι) :
    permL σ p e = p (σ.symm e) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem permL_mul (σ τ : Equiv.Perm ι) (p : ι → ℝ) :
    permL (σ * τ) p = permL σ (permL τ p) := by
  funext e; simp [Equiv.Perm.mul_def]

omit [Fintype ι] [DecidableEq ι] in
theorem permL_one (p : ι → ℝ) : permL 1 p = p := by funext e; rfl

omit [DecidableEq ι] in
/-- The moment of a relabeled weight vector. -/
theorem sum_permL_smul (hX : Function.Injective X) (h : attGrp X) (p : ι → ℝ) :
    ∑ e, permL (attPerm hX h) p e • X e = rot m h (∑ e, p e • X e) := by
  set σ := attPerm hX h
  rw [← Equiv.sum_comp σ]
  simp only [permL_apply, Equiv.symm_apply_apply, map_sum, map_smul]
  refine sum_congr rfl fun e _ => ?_
  rw [rot_attPerm hX]

omit [DecidableEq ι] in
theorem sum_permL (σ : Equiv.Perm ι) (p : ι → ℝ) : ∑ e, permL σ p e = ∑ e, p e := by
  rw [← Equiv.sum_comp σ]; simp

omit [DecidableEq ι] in
theorem isBal_permL (hX : Function.Injective X) (h : attGrp X) {p : ι → ℝ}
    (hp : IsBal X univ p) : IsBal X univ (permL (attPerm hX h) p) := by
  refine ⟨fun e => hp.1 _, fun e he => absurd (mem_univ e) he, ?_, ?_⟩
  · rw [sum_permL]; exact hp.2.2.1
  · rw [sum_permL_smul, hp.2.2.2, map_zero]

/-! ## The direction space -/

/-- The direction space of `P(X)`: affine dependences of `X`. -/
abbrev plane (X : ι → Eu m) : Submodule ℝ (ι → ℝ) := depSub X univ

omit [DecidableEq ι] in
theorem permL_mem_plane (hX : Function.Injective X) (h : attGrp X) {v : ι → ℝ}
    (hv : v ∈ plane X) : permL (attPerm hX h) v ∈ plane X := by
  obtain ⟨-, h1, h2⟩ := hv
  refine ⟨fun e he => absurd (mem_univ e) he, ?_, ?_⟩
  · rw [sum_permL]; exact h1
  · rw [sum_permL_smul, h2, map_zero]

/-! ## The invariant centre -/

/-- An interior point of `P(X)` (if there is one). -/
def intPt (X : ι → Eu m) : ι → ℝ :=
  Classical.epsilon fun p => IsBal X univ p ∧ ∀ e, 0 < p e

/-- `X` has a positive dependence with full support (full positive span). -/
def HasIntPt (X : ι → Eu m) : Prop := ∃ p, IsBal X univ p ∧ ∀ e, 0 < p e

omit [DecidableEq ι] in
theorem intPt_spec (hP : HasIntPt X) : IsBal X univ (intPt X) ∧ ∀ e, 0 < intPt X e :=
  Classical.epsilon_spec hP

/-- The relabelings induced by `G⁺_X`. -/
abbrev permGrp (hX : Function.Injective X) : Subgroup (Equiv.Perm ι) := (attPerm hX).range

instance (hX : Function.Injective X) : Fintype (permGrp hX) := by
  classical exact inferInstance

/-- **The centre of `P(X)`**: the average of an interior point over the relabelings by `G⁺_X`. -/
def ctr (hX : Function.Injective X) : ι → ℝ :=
  (Fintype.card (permGrp hX) : ℝ)⁻¹ • ∑ σ : permGrp hX, permL σ (intPt X)

theorem card_permGrp_pos (hX : Function.Injective X) :
    (0 : ℝ) < Fintype.card (permGrp hX) := by
  exact_mod_cast Fintype.card_pos

theorem ctr_isBal (hX : Function.Injective X) (hP : HasIntPt X) : IsBal X univ (ctr hX) := by
  have h := isBal_sum (x := X) (S := univ) (Finset.univ : Finset (permGrp hX))
    (fun _ => (Fintype.card (permGrp hX) : ℝ)⁻¹) (fun σ => permL σ (intPt X))
    (fun _ _ => inv_nonneg.mpr (card_permGrp_pos hX).le)
    (by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp [(card_permGrp_pos hX).ne'])
    (fun σ _ => by
      obtain ⟨h, hh⟩ := σ.2
      rw [← hh]; exact isBal_permL hX h (intPt_spec hP).1)
  convert h using 1
  rw [ctr, smul_sum]

theorem ctr_pos (hX : Function.Injective X) (hP : HasIntPt X) (e : ι) : 0 < ctr hX e := by
  rw [ctr, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  refine mul_pos (inv_pos.mpr (card_permGrp_pos hX)) ?_
  exact sum_pos (fun σ _ => (intPt_spec hP).2 _) univ_nonempty

theorem permL_ctr (hX : Function.Injective X) (h : attGrp X) :
    permL (attPerm hX h) (ctr hX) = ctr hX := by
  rw [ctr, map_smul, map_sum]
  congr 1
  let k : permGrp hX := ⟨attPerm hX h, h, rfl⟩
  refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun σ => ?_
  change permL (attPerm hX h) (permL σ (intPt X)) =
    permL ((attPerm hX h) * (σ : Equiv.Perm ι)) (intPt X)
  rw [permL_mul]

/-! ## The body `P(X) - ctr` and its gauge -/

/-- `P(X)` translated by its centre, inside the direction space. -/
def pBody (hX : Function.Injective X) : Set (plane X) :=
  {v | IsBal X univ (ctr hX + (v : ι → ℝ))}

theorem convex_pBody (hX : Function.Injective X) : Convex ℝ (pBody hX) := by
  intro v hv w hw a b ha hb hab
  change IsBal X univ (ctr hX + ((a • v + b • w : plane X) : ι → ℝ))
  have h := isBal_sum (x := X) (S := univ) (Finset.univ : Finset (Fin 2)) ![a, b]
    ![ctr hX + (v : ι → ℝ), ctr hX + (w : ι → ℝ)]
    (fun k _ => by fin_cases k <;> simp [ha, hb]) (by simp [hab])
    (fun k _ => by fin_cases k; exacts [hv, hw])
  convert h using 1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Submodule.coe_add,
    Submodule.coe_smul, smul_add]
  funext e
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (ctr hX e) * hab.symm

omit [DecidableEq ι] in
theorem isClosed_setOf_isBal : IsClosed {p : ι → ℝ | IsBal X univ p} := by
  have h := SphericalRips.Law.isClosed_isBal (m := m) (ι := ι) univ
  exact h.preimage (show Continuous fun p : ι → ℝ => (X, p) by fun_prop)

theorem isClosed_pBody (hX : Function.Injective X) : IsClosed (pBody hX) :=
  isClosed_setOf_isBal.preimage (continuous_const.add continuous_subtype_val)

omit [DecidableEq ι] in
theorem norm_le_one_of_isBal {p : ι → ℝ} (hp : IsBal X univ p) : ‖p‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun e => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hp.1 e), ← hp.2.2.1]
  exact single_le_sum (fun i _ => hp.1 i) (mem_univ e)

theorem isBounded_pBody (hX : Function.Injective X) : Bornology.IsBounded (pBody hX) := by
  refine (Metric.isBounded_closedBall (x := (0 : plane X)) (r := 1 + ‖ctr hX‖)).subset ?_
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : ‖ctr hX + (v : ι → ℝ)‖ ≤ 1 := norm_le_one_of_isBal hv
  have h2 : ‖(v : ι → ℝ)‖ ≤ ‖ctr hX + (v : ι → ℝ)‖ + ‖ctr hX‖ := by
    have e : (v : ι → ℝ) = (ctr hX + (v : ι → ℝ)) - ctr hX := by abel
    conv_lhs => rw [e]
    exact norm_sub_le _ _
  rw [← Submodule.norm_coe]
  linarith

theorem pBody_mem_nhds (hX : Function.Injective X) (hP : HasIntPt X) :
    pBody hX ∈ 𝓝 (0 : plane X) := by
  have hne : (univ : Finset ι).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have := (ctr_isBal hX hP).2.2.1
    rw [h, sum_empty] at this
    exact zero_ne_one this
  set δ := univ.inf' hne (ctr hX)
  have hδ : 0 < δ := (lt_inf'_iff hne).mpr fun e _ => ctr_pos hX hP e
  refine Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun v hv => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hv
  obtain ⟨-, h1, h2⟩ := v.2
  have hb := ctr_isBal hX hP
  refine ⟨fun e => ?_, fun e he => absurd (mem_univ e) he, ?_, ?_⟩
  · have hve : |(v : ι → ℝ) e| ≤ ‖v‖ := by
      have := norm_le_pi_norm (v : ι → ℝ) e
      rw [Real.norm_eq_abs] at this
      exact this
    have hce : δ ≤ ctr hX e := inf'_le _ (mem_univ e)
    have := neg_abs_le ((v : ι → ℝ) e)
    simp only [Pi.add_apply]
    linarith
  · simp only [Pi.add_apply, sum_add_distrib, hb.2.2.1, h1, add_zero]
  · simp only [Pi.add_apply, add_smul, sum_add_distrib, hb.2.2.2, h2, add_zero]

/-- The gauge of `P(X) - ctr` on the direction space. -/
def pGauge (hX : Function.Injective X) : plane X → ℝ := gauge (pBody hX)

theorem isDiskGauge_pGauge (hX : Function.Injective X) (hP : HasIntPt X) :
    IsDiskGauge (pGauge hX) :=
  isDiskGauge_gauge (convex_pBody hX) (pBody_mem_nhds hX hP) (isBounded_pBody hX)

theorem mem_diskSet_pGauge_iff (hX : Function.Injective X) (hP : HasIntPt X) (v : plane X) :
    v ∈ diskSet (pGauge hX) ↔ IsBal X univ (ctr hX + (v : ι → ℝ)) := by
  rw [pGauge, diskSet_gauge (convex_pBody hX) (pBody_mem_nhds hX hP) (isClosed_pBody hX)]
  rfl

/-! ## The action of `G⁺_X` on the direction space -/

/-- The relabeling by an element of `G⁺_X`, on the direction space. -/
def pRepL (hX : Function.Injective X) (h : attGrp X) : plane X →ₗ[ℝ] plane X :=
  ((permL (attPerm hX h)).domRestrict (plane X)).codRestrict (plane X)
    fun v => permL_mem_plane hX h v.2

omit [DecidableEq ι] in
@[simp] theorem coe_pRepL (hX : Function.Injective X) (h : attGrp X) (v : plane X) :
    ((pRepL hX h v : plane X) : ι → ℝ) = permL (attPerm hX h) v := rfl

omit [DecidableEq ι] in
theorem pRepL_mul (hX : Function.Injective X) (a b : attGrp X) (v : plane X) :
    pRepL hX (a * b) v = pRepL hX a (pRepL hX b v) := by
  apply Subtype.ext
  simp only [coe_pRepL, map_mul, permL_mul]

omit [DecidableEq ι] in
theorem pRepL_one (hX : Function.Injective X) (v : plane X) : pRepL hX 1 v = v := by
  apply Subtype.ext
  simp only [coe_pRepL, map_one, permL_one]

/-- **The action `ρ` of `G⁺_X` on the direction space of `P(X)`**, by permuting coordinates. -/
def pRep (hX : Function.Injective X) : attGrp X →* (plane X ≃L[ℝ] plane X) where
  toFun h := LinearEquiv.toContinuousLinearEquiv
    { pRepL hX h with
      invFun := pRepL hX h⁻¹
      left_inv := fun v => by
        change pRepL hX h⁻¹ (pRepL hX h v) = v
        rw [← pRepL_mul, inv_mul_cancel, pRepL_one]
      right_inv := fun v => by
        change pRepL hX h (pRepL hX h⁻¹ v) = v
        rw [← pRepL_mul, mul_inv_cancel, pRepL_one] }
  map_one' := ContinuousLinearEquiv.ext (funext fun v => pRepL_one hX v)
  map_mul' a b := ContinuousLinearEquiv.ext (funext fun v => pRepL_mul hX a b v)

omit [DecidableEq ι] in
@[simp] theorem coe_pRep_apply (hX : Function.Injective X) (h : attGrp X) (v : plane X) :
    ((pRep hX h v : plane X) : ι → ℝ) = permL (attPerm hX h) v := rfl

theorem pRep_mem_pBody_iff (hX : Function.Injective X) (h : attGrp X) (v : plane X) :
    pRep hX h v ∈ pBody hX ↔ v ∈ pBody hX := by
  change IsBal X univ (ctr hX + permL (attPerm hX h) v) ↔ IsBal X univ (ctr hX + v)
  constructor
  · intro hb
    have := isBal_permL hX h⁻¹ hb
    rwa [map_add, ← permL_mul, ← map_mul, inv_mul_cancel, map_one, permL_one, permL_ctr] at this
  · intro hb
    have := isBal_permL hX h hb
    rwa [map_add, permL_ctr] at this

/-- `G⁺_X` preserves the gauge. -/
theorem pGauge_pRep (hX : Function.Injective X) (h : attGrp X) (v : plane X) :
    pGauge hX (pRep hX h v) = pGauge hX v :=
  gauge_apply_eq _ (pRep_mem_pBody_iff hX h) v

/-! ## The disk bundle and its boundary -/

/-- **The disk bundle `D = SO(m) ×_{G⁺_X} P(X)`** of Lemma `lem:attach`. -/
abbrev DStar (hX : Function.Injective X) :=
  AttDisk (attGrp X) (pRep hX) (pGauge_pRep hX)

/-- **The boundary sphere bundle `S = SO(m) ×_{G⁺_X} ∂P(X)`.** -/
abbrev SStar (hX : Function.Injective X) : Set (DStar hX) :=
  attSphere (attGrp X) (pRep hX) (pGauge_pRep hX)

/-- The gauge of a point of the disk bundle. -/
abbrev dGauge (hX : Function.Injective X) : DStar hX → ℝ :=
  attGauge (attGrp X) (pRep hX) (pGauge_pRep hX)

theorem dGauge_le_one (hX : Function.Injective X) (y : DStar hX) : dGauge hX y ≤ 1 := by
  induction y using Quotient.ind with
  | _ x => exact (x : SOg m × Disk (pGauge hX)).2.2

theorem dGauge_nonneg (hX : Function.Injective X) (hP : HasIntPt X) (y : DStar hX) :
    0 ≤ dGauge hX y := by
  induction y using Quotient.ind with
  | _ x => exact (isDiskGauge_pGauge hX hP).nonneg _

/-- The control function `2 (1 - gauge)` of the boundary. -/
def sStarControl (hX : Function.Injective X) (hP : HasIntPt X) : C(DStar hX, unitInterval) :=
  ⟨fun y => Set.projIcc 0 1 zero_le_one (2 * (1 - dGauge hX y)), by
    have := continuous_attGauge (attGrp X) (pRep hX) (pGauge_pRep hX) (isDiskGauge_pGauge hX hP)
    fun_prop⟩

/-- **NDR data for `S ⊂ D`**: the control `2 (1 - gauge)` and the radial push. -/
def sStarNDR (hX : Function.Injective X) (hP : HasIntPt X) : TauCeti.NDRPair (SStar hX) where
  control := sStarControl hX hP
  control_eq_zero_iff y := by
    have h1 := dGauge_le_one hX y
    change Set.projIcc 0 1 zero_le_one (2 * (1 - dGauge hX y)) = 0 ↔ dGauge hX y = 1
    rw [← Subtype.coe_inj, Set.coe_projIcc, Set.Icc.coe_zero]
    constructor
    · intro h
      have : min 1 (2 * (1 - dGauge hX y)) ≤ 0 := by
        rw [← h]; exact le_max_right _ _
      rcases min_le_iff.mp this with h' | h'
      · norm_num at h'
      · linarith
    · intro h; rw [h]; norm_num
  deformation := attPush (attGrp X) (pRep hX) (pGauge_pRep hX) (isDiskGauge_pGauge hX hP)
  deformation_zero y := by
    induction y using Quotient.ind with
    | _ x =>
      change attMk _ _ _ (totPush _ _ _ _ (0, x)) = attMk _ _ _ x
      congr 1
      refine Prod.ext rfl (Subtype.ext ?_)
      change pushFactor 0 _ • _ = _
      rw [pushFactor_zero, one_smul]
  deformation_of_mem t y hy := by
    induction y using Quotient.ind with
    | _ x =>
      change attMk _ _ _ (totPush _ _ _ _ (t, x)) = attMk _ _ _ x
      congr 1
      refine Prod.ext rfl (Subtype.ext ?_)
      change pushFactor t (pGauge hX (x : SOg m × Disk (pGauge hX)).2.1) • _ = _
      have hy' : pGauge hX (x : SOg m × Disk (pGauge hX)).2.1 = 1 := hy
      rw [hy', pushFactor_of_one, one_smul]
  deformation_one_mem {y} hy := by
    induction y using Quotient.ind with
    | _ x =>
      have hg : 1 / 2 < pGauge hX (x : SOg m × Disk (pGauge hX)).2.1 := by
        have h2 : (sStarControl hX hP (Quotient.mk _ x) : ℝ) < 1 := hy
        change (Set.projIcc 0 1 zero_le_one (2 * (1 - dGauge hX (Quotient.mk _ x))) : ℝ) < 1
          at h2
        rw [Set.coe_projIcc] at h2
        have h3 : min 1 (2 * (1 - dGauge hX (Quotient.mk _ x))) < 1 :=
          lt_of_le_of_lt (le_max_right _ _) h2
        rcases min_lt_iff.mp h3 with h' | h'
        · norm_num at h'
        · change 2 * (1 - pGauge hX (x : SOg m × Disk (pGauge hX)).2.1) < 1 at h'
          linarith
      have key := μ_diskPush (isDiskGauge_pGauge hX hP) 1 (x : SOg m × Disk (pGauge hX)).2
      rw [pushFactor_one_mul hg] at key
      exact key

/-- **`S ⊂ D` is a cofibration.** -/
theorem hasHomotopyExtensionProperty_sStar (hX : Function.Injective X) (hP : HasIntPt X) :
    TauCeti.HasHomotopyExtensionProperty (SStar hX) :=
  (sStarNDR hX hP).hasHomotopyExtensionProperty

theorem isClosed_sStar (hX : Function.Injective X) (hP : HasIntPt X) : IsClosed (SStar hX) :=
  isClosed_attSphere _ _ _ (isDiskGauge_pGauge hX hP)

end SphericalRips.Attach
