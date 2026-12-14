module

public import TopComb.Basic.Defs
public import TopComb.Basic.Action
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# The configuration space `(ℝᵈ)ʳ − δ_r` and its retraction onto `S(W_r^{⊕d})`

`OffDiag r d B` is the set of `r`-tuples of points of `B ⊆ ℝᵈ` that are not all equal
(`B^{×r} − δ_r`). `W_r^{⊕d}` is the subspace `Wmod r d` of tuples with zero
sum, and `SWsup r d` its unit sphere for the sup norm of `Fin r → Fin d → ℝ`.

Main results ([Sk17, Remark 1.3 (b)]):
* `TopComb.offDiagRetraction : C(OffDiag r d univ, SWsup r d)`, `y ↦ (y − ȳ)/‖y − ȳ‖`, with
  `offDiagRetraction_tupAct` (it commutes with the `𝔖_r`-action `tupAct`) and
  `offDiagRetraction_of_mem` (it fixes `SWsup`);
* `TopComb.offDiagHomotopy`: the straight-line homotopy from `incl ∘ offDiagRetraction` to the
  identity of `OffDiag r d univ`, which stays off the diagonal and commutes with `tupAct`. So
  `SWsup r d` is an equivariant strong deformation retract of `(ℝᵈ)ʳ − δ_r`;
* `TopComb.finrank_Wmod : finrank ℝ (Wmod r d) = (r − 1) * d` (`1 ≤ r`), so `SWsup r d` is a
  `((r − 1)d − 1)`-sphere;
* `TopComb.isPathConnected_offDiag`.

The sup norm is used (rather than the Euclidean norm of `TopComb.SW`) because the
program's ball model is the sup-norm cube and TauCeti's sphere lemmas hold for any norm. The
Euclidean sphere `SW r d` lies in `OffDiag r d univ` (`TopComb.SW_subset_offDiag`), which is all the
globalization needs to compose `𝔖_r`-maps into `SW r d` with `offDiagRetraction`.
-/

noncomputable section

namespace TopComb

open Set Metric Module Finset

variable {r d : ℕ}

/-- `B^{×r} − δ_r`: `r`-tuples of points of `B` that are not all equal. -/
def OffDiag (r d : ℕ) (B : Set (Fin d → ℝ)) : Set (Fin r → Fin d → ℝ) :=
  {y | (∀ i, y i ∈ B) ∧ ∃ i j, y i ≠ y j}

/-- The sum map `(y₁, …, y_r) ↦ ∑ yᵢ`. -/
def sumMap (r d : ℕ) : (Fin r → Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  ∑ i : Fin r, LinearMap.proj i

theorem sumMap_apply (y : Fin r → Fin d → ℝ) : sumMap r d y = ∑ i, y i := by
  simp [sumMap, LinearMap.sum_apply]

/-- `W_r^{⊕d}`: tuples of `r` vectors of `ℝᵈ` with zero sum. -/
def Wmod (r d : ℕ) : Submodule ℝ (Fin r → Fin d → ℝ) := LinearMap.ker (sumMap r d)

/-- The unit sphere of `W_r^{⊕d}` for the sup norm: a `((r−1)d − 1)`-sphere (`finrank_Wmod`). -/
abbrev SWsup (r d : ℕ) := sphere (0 : Wmod r d) 1

theorem mem_Wmod {y : Fin r → Fin d → ℝ} : y ∈ Wmod r d ↔ ∑ i, y i = 0 := by
  rw [Wmod, LinearMap.mem_ker, sumMap_apply]

/-- **Dimension of `W_r^{⊕d}`**: `(r − 1) d` for `r ≥ 1`. -/
theorem finrank_Wmod (hr : 1 ≤ r) : finrank ℝ (Wmod r d) = (r - 1) * d := by
  have hsurj : Function.Surjective (sumMap r d) := by
    intro v
    refine ⟨fun i => if i = ⟨0, hr⟩ then v else 0, ?_⟩
    simp [sumMap_apply]
  have h := LinearMap.finrank_range_add_finrank_ker (sumMap r d)
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h
  have h1 : finrank ℝ (Fin r → Fin d → ℝ) = r * d := by
    rw [Module.finrank_pi_fintype]
    simp
  have h2 : finrank ℝ (Fin d → ℝ) = d := by simp
  rw [h1, h2] at h
  change finrank ℝ (LinearMap.ker (sumMap r d)) = _
  rw [Nat.sub_mul, one_mul]
  omega

/-- The barycentre `ȳ = (1/r) ∑ yᵢ`. -/
def mean (r d : ℕ) (y : Fin r → Fin d → ℝ) : Fin d → ℝ := (r : ℝ)⁻¹ • ∑ i, y i

/-- The centering map `y ↦ y − ȳ`, a linear map onto `W_r^{⊕d}`. -/
def center (r d : ℕ) : (Fin r → Fin d → ℝ) →ₗ[ℝ] (Fin r → Fin d → ℝ) :=
  LinearMap.id - (r : ℝ)⁻¹ • ((LinearMap.pi fun _ : Fin r => LinearMap.id) ∘ₗ sumMap r d)

theorem center_apply (y : Fin r → Fin d → ℝ) (i : Fin r) : center r d y i = y i - mean r d y := by
  simp [center, mean, sumMap_apply]

theorem center_mem_Wmod (hr : 1 ≤ r) (y : Fin r → Fin d → ℝ) : center r d y ∈ Wmod r d := by
  rw [mem_Wmod]
  simp only [center_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, mean]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ (by exact_mod_cast (by omega : r ≠ 0)), one_smul, sub_self]

theorem center_eq_self_of_mem {y : Fin r → Fin d → ℝ} (hy : y ∈ Wmod r d) :
    center r d y = y := by
  ext i j
  simp [center_apply, mean, (mem_Wmod.1 hy)]

/-- A tuple is off the diagonal iff its centering is nonzero. -/
theorem center_ne_zero_iff (hr : 1 ≤ r) {y : Fin r → Fin d → ℝ} :
    center r d y ≠ 0 ↔ ∃ i j, y i ≠ y j := by
  constructor
  · intro h
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply h
    have hm : mean r d y = y ⟨0, hr⟩ := by
      have : ∑ i, y i = ∑ _i : Fin r, y ⟨0, hr⟩ := Finset.sum_congr rfl fun i _ => hall i _
      rw [mean, this, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast (by omega : r ≠ 0)), one_smul]
    ext i j
    simp [center_apply, hm, hall i ⟨0, hr⟩]
  · rintro ⟨i, j, hij⟩ h
    apply hij
    have hi := congrFun h i
    have hj := congrFun h j
    simp only [center_apply, Pi.zero_apply, sub_eq_zero] at hi hj
    rw [hi, hj]

theorem mem_offDiag_univ (hr : 1 ≤ r) {y : Fin r → Fin d → ℝ} :
    y ∈ OffDiag r d univ ↔ center r d y ≠ 0 := by
  simp [OffDiag, center_ne_zero_iff hr]

/-! ### Equivariance under `tupAct` -/

open TopComb

theorem mean_tupAct (π : Equiv.Perm (Fin r)) (y : Fin r → Fin d → ℝ) :
    mean r d (tupAct π y) = mean r d y := by
  simp only [mean, sum_tupAct]

theorem center_tupAct (π : Equiv.Perm (Fin r)) (y : Fin r → Fin d → ℝ) :
    center r d (tupAct π y) = tupAct π (center r d y) := by
  ext i j
  simp [center_apply, mean_tupAct, tupAct]

theorem norm_tupAct (π : Equiv.Perm (Fin r)) (y : Fin r → Fin d → ℝ) :
    ‖tupAct π y‖ = ‖y‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm y _
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have : y i = tupAct π y (π i) := by simp [tupAct]
    rw [this]
    exact norm_le_pi_norm _ _

theorem tupAct_mem_offDiag_univ (π : Equiv.Perm (Fin r)) {y : Fin r → Fin d → ℝ}
    (hy : y ∈ OffDiag r d univ) : tupAct π y ∈ OffDiag r d univ := by
  obtain ⟨-, i, j, hij⟩ := hy
  exact ⟨fun _ => mem_univ _, π i, π j, by simpa [tupAct] using hij⟩

/-! ### The retraction -/

variable (r d) in
/-- The radial retraction `y ↦ (y − ȳ)/‖y − ȳ‖` as a plain function. -/
def retrFun (y : Fin r → Fin d → ℝ) : Fin r → Fin d → ℝ :=
  ‖center r d y‖⁻¹ • center r d y

theorem retrFun_mem_Wmod (hr : 1 ≤ r) (y : Fin r → Fin d → ℝ) : retrFun r d y ∈ Wmod r d :=
  (Wmod r d).smul_mem _ (center_mem_Wmod hr y)

theorem norm_retrFun (hr : 1 ≤ r) {y : Fin r → Fin d → ℝ} (hy : y ∈ OffDiag r d univ) :
    ‖retrFun r d y‖ = 1 := by
  have h := (mem_offDiag_univ hr).1 hy
  rw [retrFun, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

theorem continuousOn_retrFun (hr : 1 ≤ r) : ContinuousOn (retrFun r d) (OffDiag r d univ) := by
  have hc : Continuous (center r d) := (center r d).continuous_of_finiteDimensional
  have hn : ContinuousOn (fun y => ‖center r d y‖⁻¹) (OffDiag r d univ) :=
    (hc.norm.continuousOn).inv₀ fun y hy => norm_ne_zero_iff.2 ((mem_offDiag_univ hr).1 hy)
  exact ContinuousOn.smul (f := fun y => ‖center r d y‖⁻¹) (g := center r d) hn hc.continuousOn

/-- The retraction as a map into `W_r^{⊕d}`. -/
def retrW (hr : 1 ≤ r) (y : OffDiag r d univ) : Wmod r d :=
  ⟨retrFun r d (y : Fin r → Fin d → ℝ), retrFun_mem_Wmod hr (y : Fin r → Fin d → ℝ)⟩

theorem norm_retrW (hr : 1 ≤ r) (y : OffDiag r d univ) : ‖retrW hr y‖ = 1 :=
  (Submodule.norm_coe (retrW hr y)).symm.trans (norm_retrFun hr y.2)

theorem continuous_retrW (hr : 1 ≤ r) : Continuous (retrW (d := d) hr) :=
  (continuousOn_iff_continuous_domRestrict.1 (continuousOn_retrFun hr)).subtype_mk _

/-- **The equivariant retraction** `(ℝᵈ)ʳ − δ_r → S(W_r^{⊕d})`, `y ↦ (y − ȳ)/‖y − ȳ‖`. -/
def offDiagRetraction (hr : 1 ≤ r) : C(OffDiag r d univ, SWsup r d) where
  toFun y := ⟨retrW hr y, mem_sphere_zero_iff_norm.2 (norm_retrW hr y)⟩
  continuous_toFun := (continuous_retrW hr).subtype_mk _

theorem coe_offDiagRetraction (hr : 1 ≤ r) (y : OffDiag r d univ) :
    ((offDiagRetraction hr y : Wmod r d) : Fin r → Fin d → ℝ) = retrFun r d y := rfl

/-- The unit sphere of `W` lies off the diagonal. -/
theorem SWsup_subset_offDiag (hr : 1 ≤ r) (y : SWsup r d) :
    ((y : Wmod r d) : Fin r → Fin d → ℝ) ∈ OffDiag r d univ := by
  rw [mem_offDiag_univ hr, center_eq_self_of_mem (y : Wmod r d).2]
  intro h
  have := mem_sphere_zero_iff_norm.1 y.2
  rw [← Submodule.norm_coe, h, norm_zero] at this
  exact zero_ne_one this

/-- The inclusion `S(W) ⊆ (ℝᵈ)ʳ − δ_r`. -/
def sphereIncl (hr : 1 ≤ r) : C(SWsup r d, OffDiag r d univ) where
  toFun y := ⟨_, SWsup_subset_offDiag hr y⟩
  continuous_toFun := by fun_prop

/-- The retraction fixes the sphere. -/
theorem offDiagRetraction_sphereIncl (hr : 1 ≤ r) (y : SWsup r d) :
    offDiagRetraction hr (sphereIncl hr y) = y := by
  have hn : ‖((y : Wmod r d) : Fin r → Fin d → ℝ)‖ = 1 := by
    rw [Submodule.norm_coe]
    exact mem_sphere_zero_iff_norm.1 y.2
  apply Subtype.ext
  apply Subtype.ext
  change retrFun r d ((y : Wmod r d) : Fin r → Fin d → ℝ) = _
  rw [retrFun, center_eq_self_of_mem (y : Wmod r d).2, hn, inv_one, one_smul]

/-- The retraction commutes with the `𝔖_r`-action. -/
theorem retrFun_tupAct (π : Equiv.Perm (Fin r)) (y : Fin r → Fin d → ℝ) :
    retrFun r d (tupAct π y) = tupAct π (retrFun r d y) := by
  rw [retrFun, retrFun, center_tupAct, norm_tupAct]
  ext i j
  simp [tupAct]

/-- **The straight-line deformation** of `(ℝᵈ)ʳ − δ_r` onto `S(W)`: from `incl ∘ retraction` to
the identity, through `(1 − t) ρ(y) + t y`, which stays off the diagonal. It commutes with
`tupAct` (`offDiagHomotopy_tupAct`) and is stationary on `S(W)`. -/
def offDiagHomotopy (hr : 1 ≤ r) :
    ((sphereIncl hr).comp (offDiagRetraction hr)).Homotopy (ContinuousMap.id (OffDiag r d univ)) where
  toFun p := ⟨(1 - (p.1 : ℝ)) • retrFun r d p.2 + (p.1 : ℝ) • (p.2 : Fin r → Fin d → ℝ), by
    rw [mem_offDiag_univ hr]
    have hy := (mem_offDiag_univ hr).1 p.2.2
    have hc : center r d (retrFun r d p.2) = retrFun r d p.2 :=
      center_eq_self_of_mem (retrFun_mem_Wmod hr _)
    rw [map_add, map_smul, map_smul, hc, retrFun, smul_smul, ← add_smul]
    refine smul_ne_zero (ne_of_gt ?_) hy
    have h0 : 0 < ‖center r d p.2‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hy)
    have ht0 : (0 : ℝ) ≤ p.1 := p.1.2.1
    have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
    rcases eq_or_lt_of_le ht0 with h | h
    · rw [← h]
      simpa using h0
    · nlinarith [mul_nonneg (sub_nonneg.2 ht1) h0.le]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun p : unitInterval × OffDiag r d univ => retrFun r d p.2 :=
      (continuousOn_iff_continuous_domRestrict.1 (continuousOn_retrFun hr)).comp continuous_snd
    fun_prop
  map_zero_left y := Subtype.ext (by simp [sphereIncl, offDiagRetraction, retrW])
  map_one_left y := Subtype.ext (by simp)

theorem offDiagHomotopy_apply (hr : 1 ≤ r) (t : unitInterval) (y : OffDiag r d univ) :
    ((offDiagHomotopy hr (t, y) : OffDiag r d univ) : Fin r → Fin d → ℝ) =
      (1 - (t : ℝ)) • retrFun r d y + (t : ℝ) • (y : Fin r → Fin d → ℝ) := rfl

theorem offDiagHomotopy_tupAct (hr : 1 ≤ r) (π : Equiv.Perm (Fin r)) (t : unitInterval)
    (y : OffDiag r d univ) :
    ((offDiagHomotopy hr (t, ⟨tupAct π y, tupAct_mem_offDiag_univ π y.2⟩) :
        OffDiag r d univ) : Fin r → Fin d → ℝ) =
      tupAct π (offDiagHomotopy hr (t, y)) := by
  rw [offDiagHomotopy_apply, offDiagHomotopy_apply]
  rw [retrFun_tupAct]
  ext i j
  simp [tupAct]

/-- `(ℝᵈ)ʳ − δ_r` is path-connected when `(r − 1) d ≥ 2`. -/
theorem isPathConnected_offDiag (hr : 1 ≤ r) (hrd : 2 ≤ (r - 1) * d) :
    PathConnectedSpace (OffDiag r d univ) := by
  have hS : PathConnectedSpace (SWsup r d) := by
    have hrank : 1 < Module.rank ℝ (Wmod r d) := by
      rw [← Module.finrank_eq_rank, finrank_Wmod hr]
      exact_mod_cast (by omega : 1 < (r - 1) * d)
    exact isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_sphere hrank (0 : Wmod r d) zero_le_one)
  have hne : Nonempty (OffDiag r d univ) := by
    obtain ⟨y⟩ := hS.nonempty
    exact ⟨sphereIncl hr y⟩
  refine ⟨hne, fun x y => ?_⟩
  have hx : Joined (sphereIncl hr (offDiagRetraction hr x)) x :=
    ⟨(offDiagHomotopy hr).evalAt x⟩
  have hy : Joined (sphereIncl hr (offDiagRetraction hr y)) y :=
    ⟨(offDiagHomotopy hr).evalAt y⟩
  have hxy : Joined (offDiagRetraction hr x) (offDiagRetraction hr y) :=
    PathConnectedSpace.joined _ _
  exact hx.symm.trans ((hxy.map (sphereIncl hr).continuous).trans hy)

/-- 2612.02152's Euclidean sphere `SW r d` lies in `(ℝᵈ)ʳ − δ_r`. -/
theorem SW_subset_offDiag (hr : 1 ≤ r) : SW r d ⊆ OffDiag r d univ := by
  rintro y ⟨hW, hsq⟩
  rw [mem_offDiag_univ hr, center_eq_self_of_mem (mem_Wmod.2 hW)]
  rintro rfl
  simp at hsq

end TopComb
