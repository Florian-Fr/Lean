module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

/-!
# Regular zeros on a product of spheres times a line

Let `W = (ℝ^{m+1})^k`, `Y = W × ℝ`, and `Z = (S^m)^k × ℝ ⊆ Y`. A map `H : Y → V` is read on `Z`
through the factorwise normalization `nrm w = (wᵢ / |wᵢ|)ᵢ`: the map `Ĥ = H ∘ (nrm × id)` is
defined (and smooth when `H` is) on the open set of points with all `wᵢ ≠ 0`, and is constant
along the `k` radial directions. A point `z ∈ Z` is a *regular point* of `H` if the derivative of
`Ĥ` at `z` is onto (`IsRegPt`). If `dim V = km + 1 = dim Z`, the zeros of `H` on `Z` at regular
points are isolated in `Z` (`eventually_ne_of_isRegPt`): the thickened map
`y ↦ (Ĥ y, (|wᵢ|² − 1)ᵢ)` has an injective derivative at such a point.

This is the regularity notion of the equivariant perturbation in
`Index/EquivHopf/Perturb.lean`.
-/

noncomputable section

open Set Metric Function Topology Module Filter
open scoped ContDiff

namespace TopComb.EquivHopf

variable {k m : ℕ}

/-- The ambient space `W = (ℝ^{m+1})^k`. -/
abbrev Amb (k m : ℕ) := Fin k → EuclideanSpace ℝ (Fin (m + 1))

/-- The factorwise normalization `w ↦ (wᵢ / |wᵢ|)ᵢ`. -/
def nrm (w : Amb k m) : Amb k m := fun i => ‖w i‖⁻¹ • w i

/-- The points of `W` with all factors nonzero. -/
def Dom (k m : ℕ) : Set (Amb k m) := {w | ∀ i, w i ≠ 0}

/-- The product of unit spheres `(S^m)^k ⊆ W`. -/
def Sph (k m : ℕ) : Set (Amb k m) := {w | ∀ i, ‖w i‖ = 1}

theorem isOpen_dom : IsOpen (Dom k m) := by
  have : Dom k m = ⋂ i, {w : Amb k m | w i ≠ 0} := by ext; simp [Dom]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply i) continuous_const

theorem sph_subset_dom : Sph k m ⊆ Dom k m := fun w hw i h => by
  have := hw i; rw [h, norm_zero] at this; exact zero_ne_one this

theorem isClosed_sph : IsClosed (Sph k m) := by
  have : Sph k m = ⋂ i, {w : Amb k m | ‖w i‖ = 1} := by ext; simp [Sph]
  rw [this]
  exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const

theorem nrm_of_mem_sph {w : Amb k m} (hw : w ∈ Sph k m) : nrm w = w :=
  funext fun i => by simp [nrm, hw i]

theorem nrm_mem_sph {w : Amb k m} (hw : w ∈ Dom k m) : nrm w ∈ Sph k m := fun i => by
  simp only [nrm, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw i))

theorem contDiffAt_nrm {w : Amb k m} (hw : w ∈ Dom k m) : ContDiffAt ℝ ∞ nrm w := by
  rw [contDiffAt_pi]
  intro i
  have h : ContDiffAt ℝ ∞ (fun w : Amb k m => w i) w := (contDiff_apply ℝ _ i).contDiffAt
  exact ((contDiffAt_norm ℝ (hw i)).comp w h).inv (norm_ne_zero_iff.2 (hw i)) |>.smul h

theorem continuousOn_nrm : ContinuousOn (nrm (k := k) (m := m)) (Dom k m) :=
  fun _ hw => (contDiffAt_nrm hw).continuousAt.continuousWithinAt

/-- Scaling one factor by a positive number does not change the normalization. -/
theorem nrm_update_smul {w : Amb k m} (i : Fin k) {a : ℝ} (ha : 0 < a) :
    nrm (Function.update w i (a • w i)) = nrm w := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [nrm, Function.update_self, norm_smul, Real.norm_of_nonneg ha.le, mul_inv,
      smul_smul]
    rw [mul_comm a⁻¹, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]
  · simp [nrm, Function.update_of_ne hj]

/-! ### The normalization on `Y = W × ℝ` -/

/-- `Y = W × ℝ`. -/
abbrev AmbY (k m : ℕ) := Amb k m × ℝ

/-- `(w, t) ↦ (nrm w, t)`. -/
def nrmY (y : AmbY k m) : AmbY k m := (nrm y.1, y.2)

theorem contDiffAt_nrmY {y : AmbY k m} (hy : y.1 ∈ Dom k m) : ContDiffAt ℝ ∞ nrmY y :=
  ((contDiffAt_nrm hy).comp y contDiffAt_fst).prodMk contDiffAt_snd

theorem nrmY_of_mem {y : AmbY k m} (hy : y.1 ∈ Sph k m) : nrmY y = y := by
  simp [nrmY, nrm_of_mem_sph hy]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The map `Ĥ = H ∘ (nrm × id)`. -/
def hat (H : AmbY k m → V) : AmbY k m → V := fun y => H (nrmY y)

theorem contDiffAt_hat {H : AmbY k m → V} (hH : ContDiff ℝ ∞ H) {y : AmbY k m}
    (hy : y.1 ∈ Dom k m) : ContDiffAt ℝ ∞ (hat H) y :=
  hH.contDiffAt.comp y (contDiffAt_nrmY hy)

/-- The radial direction of factor `i` at `y`. -/
def radial (y : AmbY k m) (i : Fin k) : AmbY k m := (Pi.single i (y.1 i), 0)

/-- **`Ĥ` is constant in the radial directions**: its derivative at a point of `Z` kills them. -/
theorem fderiv_hat_radial {H : AmbY k m → V} (hH : ContDiff ℝ ∞ H) {y : AmbY k m}
    (hy : y.1 ∈ Sph k m) (i : Fin k) : fderiv ℝ (hat H) y (radial y i) = 0 := by
  have hd : DifferentiableAt ℝ (hat H) y :=
    (contDiffAt_hat hH (sph_subset_dom hy)).differentiableAt (by simp)
  have hl : HasDerivAt (fun s : ℝ => y + s • radial y i) (radial y i) 0 := by
    have h := HasDerivAt.add (hasDerivAt_const (0 : ℝ) y)
      (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) (radial y i))
    convert h using 1
    · funext s; simp
    · simp
  have hd' : HasFDerivAt (hat H) (fderiv ℝ (hat H) y) ((fun s : ℝ => y + s • radial y i) 0) := by
    simpa using hd.hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => hat H (y + s • radial y i))
      (fderiv ℝ (hat H) y (radial y i)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := hat H) (f := fun s : ℝ => y + s • radial y i) (0 : ℝ) hd' hl
  have h2 : (fun s : ℝ => hat H (y + s • radial y i)) =ᶠ[𝓝 0] fun _ => hat H y := by
    have : ∀ᶠ s : ℝ in 𝓝 0, 0 < 1 + s := by
      have := (continuous_const.add continuous_id).continuousAt (x := (0 : ℝ))
        |>.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 + 0))
      simpa using this
    filter_upwards [this] with s hs
    have : (y + s • radial y i).1 = Function.update y.1 i ((1 + s) • y.1 i) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [radial, add_smul]
      · simp [radial, hj]
    simp only [hat, nrmY, this, nrm_update_smul i hs]
    simp [radial]
  exact h1.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq h2)

/-! ### Regular points and isolated zeros -/

/-- `z` is a **regular point** of `H` if the derivative of `Ĥ` at `z` is onto. -/
def IsRegPt (H : AmbY k m → V) (z : AmbY k m) : Prop :=
  Surjective (fderiv ℝ (hat H) z)

/-- The thickened map `y ↦ (Ĥ y, (|wᵢ|² − 1)ᵢ)`. -/
def thick (H : AmbY k m → V) (y : AmbY k m) : V × (Fin k → ℝ) :=
  (hat H y, fun i => ‖y.1 i‖ ^ 2 - 1)

/-- The derivative of the thickened map at `z`: `v ↦ (DĤ_z v, (2⟨zᵢ, vᵢ⟩)ᵢ)`. -/
def thickD (H : AmbY k m → V) (z : AmbY k m) : AmbY k m →L[ℝ] V × (Fin k → ℝ) :=
  (fderiv ℝ (hat H) z).prod
    (ContinuousLinearMap.pi fun i =>
      ((2 : ℝ) • innerSL ℝ (z.1 i)).comp ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.fst ℝ (Amb k m) ℝ)))

/-- `z` is a **regular zero point** of `H`: the derivative of the thickened map at `z` is an
isomorphism. -/
def IsRegZ (H : AmbY k m → V) (z : AmbY k m) : Prop :=
  thickD H z ∈ range (ContinuousLinearEquiv.toContinuousLinearMap :
    (AmbY k m ≃L[ℝ] V × (Fin k → ℝ)) → _)

variable [FiniteDimensional ℝ V]

theorem finrank_ambY_eq (hV : finrank ℝ V = k * m + 1) :
    finrank ℝ (AmbY k m) = finrank ℝ (V × (Fin k → ℝ)) := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_fin_fun,
    hV, Module.finrank_self]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    smul_eq_mul]
  ring

/-- At a regular point of `Z`, the derivative of the thickened map is onto, hence an isomorphism
when `dim V = km + 1`. -/
theorem isRegZ_of_isRegPt {H : AmbY k m → V} (hH : ContDiff ℝ ∞ H) (hV : finrank ℝ V = k * m + 1)
    {z : AmbY k m} (hz : z.1 ∈ Sph k m) (hreg : IsRegPt H z) : IsRegZ H z := by
  have hdim := finrank_ambY_eq hV
  have hsurj : Surjective (thickD H z) := by
    rintro ⟨a, b⟩
    obtain ⟨v, hv⟩ := hreg a
    refine ⟨v + ∑ i, (b i / 2 - inner ℝ (z.1 i) (v.1 i)) • radial z i, ?_⟩
    have hrad : ∀ i, fderiv ℝ (hat H) z (radial z i) = 0 := fun i => fderiv_hat_radial hH hz i
    ext1
    · simp [thickD, map_sum, map_smul, hrad, hv]
    · funext j
      simp only [thickD, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.coe_fst', innerSL_apply_apply, Prod.fst_add, Prod.fst_sum,
        Prod.smul_fst, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, inner_add_right,
        inner_sum, inner_smul_right, radial, Pi.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j (fun i _ hij => by simp [Ne.symm hij]) (by simp)]
      simp only [ite_true, real_inner_self_eq_norm_sq, hz j]
      ring
  have hinj : Injective (thickD H z) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (thickD H z).toLinearMap)).2 hsurj
  refine ⟨(LinearEquiv.ofBijective (thickD H z).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun v => rfl⟩

omit [FiniteDimensional ℝ V] in
/-- The thickened map has derivative `thickD H y` at every point with all factors nonzero. -/
theorem hasFDerivAt_thick {H : AmbY k m → V} (hH : ContDiff ℝ ∞ H) {y : AmbY k m}
    (hy : y.1 ∈ Dom k m) : HasFDerivAt (thick H) (thickD H y) y := by
  refine ((contDiffAt_hat hH hy).differentiableAt (by simp)).hasFDerivAt.prodMk
    (hasFDerivAt_pi.2 fun i => ?_)
  have h1 := (hasStrictFDerivAt_norm_sq (y.1 i)).hasFDerivAt.comp y
    (((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Amb k m) ℝ)).hasFDerivAt)
  convert h1.sub_const 1 using 1
  all_goals first
    | rfl
    | (ext v <;> simp [two_smul])

omit [FiniteDimensional ℝ V] in
theorem contDiffAt_thick {H : AmbY k m → V} (hH : ContDiff ℝ ∞ H) {y : AmbY k m}
    (hy : y.1 ∈ Dom k m) : ContDiffAt ℝ ∞ (thick H) y :=
  (contDiffAt_hat hH hy).prodMk (contDiffAt_pi.2 fun i =>
    ((((contDiff_apply ℝ _ i).comp contDiff_fst).norm_sq ℝ).contDiffAt.sub contDiffAt_const))

omit [FiniteDimensional ℝ V] in
/-- **Zeros at regular zero points are isolated in `Z`.** If `z ∈ Z` is a regular zero point of a
smooth `H`, then near `z` no other point of `Z` has the value `H z`. -/
theorem eventually_ne_of_isRegZ {H : AmbY k m → V} (hH : ContDiff ℝ ∞ H) {z : AmbY k m}
    (hz : z.1 ∈ Sph k m) (hreg : IsRegZ H z) :
    ∀ᶠ y in 𝓝[≠] z, y.1 ∈ Sph k m → H y ≠ H z := by
  have hT : HasFDerivAt (thick H) (thickD H z) z := hasFDerivAt_thick hH (sph_subset_dom hz)
  obtain ⟨e, he⟩ := hreg
  have hanti : ∃ C, AntilipschitzWith C (thickD H z) := by
    rw [← he]; exact ⟨_, e.antilipschitzWith⟩
  filter_upwards [hT.eventually_ne (c := thick H z) hanti] with y hy hyS
  intro hyz
  apply hy
  simp only [thick, hat, nrmY_of_mem hyS, nrmY_of_mem hz, hyz]
  simp [Sph] at hyS hz
  simp [hyS, hz]

end TopComb.EquivHopf
