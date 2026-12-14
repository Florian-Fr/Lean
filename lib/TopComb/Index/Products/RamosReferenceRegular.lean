module

public import TopComb.Index.Products.RamosReference
public import TopComb.Index.Products.RamosDegree.Chart
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.IsLocalHomeomorph

/-!
# Regularity of the Ramos moment-curve reference map

The derivative at a reference zero has one nonzero block in each row: the factor selected
by its root allocation. A kernel vector would give a polynomial with the same maximal
root set as each sphere factor, hence would be radial. Tangency to the unit sphere then
forces that vector to vanish. This proves regularity of the zeros used in the reference
degree computation for arXiv:1902.00935, Section 2.
-/

@[expose] public section

noncomputable section

open Finset Polynomial Set Metric
open Filter Topology
open TopComb.MassPartition
open scoped RealInnerProductSpace

namespace TopComb.Products.RamosReference

variable {k N : ℕ}

/-- Evaluation of the coefficient polynomial, as a continuous linear functional. -/
def evaluationCLM (d : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (refPoly d 0 v).eval t
      map_add' := fun v w => by
        simp only [eval_refPoly, PiLp.add_apply, add_mul, sum_add_distrib]
      map_smul' := fun r v => by
        simp only [eval_refPoly, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        exact sum_congr rfl fun _ _ => mul_assoc _ _ _ }

@[simp] theorem evaluationCLM_apply (d : ℕ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin (d + 1))) :
    evaluationCLM d t v = (refPoly d 0 v).eval t := rfl

theorem refPoly_injective (d : ℕ) :
    Function.Injective (refPoly d 0) := by
  intro v w h
  rw [eq_embedPoly_refPoly (c := d) (e := 0) (x := v) (fun i => Fin.elim0 i),
    eq_embedPoly_refPoly (c := d) (e := 0) (x := w) (fun i => Fin.elim0 i), h]

/-- Vectors satisfying a full set of independent moment-curve equations lie on the
same line. This follows from the polynomial root bound. -/
theorem exists_smul_of_sample_roots {d : ℕ} (a : Fin N → ℝ) (ha : Function.Injective a)
    (x : Examples.Sphere d) (v : EuclideanSpace ℝ (Fin (d + 1))) (S : Finset (Fin N))
    (hS : S.card = d) (hx : ∀ j ∈ S, (refPoly d 0 x).eval (a j) = 0)
    (hv : ∀ j ∈ S, (refPoly d 0 v).eval (a j) = 0) :
    ∃ r : ℝ, v = r • (x : EuclideanSpace ℝ (Fin (d + 1))) := by
  classical
  by_cases hv0 : refPoly d 0 v = 0
  · refine ⟨0, ?_⟩
    rw [zero_smul]
    apply refPoly_injective d
    simpa [refPoly] using hv0
  let P := refPoly d 0 x
  let Q := refPoly d 0 v
  have hP := polynomial_eq_leadingCoeff_mul_rootPoly a ha P (sphere_refPoly_ne_zero x) S hx
    (by rw [hS]; exact natDegree_refPoly_le _)
  have hQ := polynomial_eq_leadingCoeff_mul_rootPoly a ha Q hv0 S hv
    (by rw [hS]; exact natDegree_refPoly_le _)
  have hxv : (x : EuclideanSpace ℝ (Fin (d + 1))) =
      P.leadingCoeff • embedPoly d 0 (rootPoly (S.image a)) := by
    calc
      (x : EuclideanSpace ℝ (Fin (d + 1))) = embedPoly d 0 P :=
        eq_embedPoly_refPoly (fun i => Fin.elim0 i)
      _ = _ := by
        conv_lhs => rw [hP]
        rw [embedPoly_C_mul]
  have hvv : v = Q.leadingCoeff • embedPoly d 0 (rootPoly (S.image a)) := by
    calc
      v = embedPoly d 0 Q := eq_embedPoly_refPoly (fun i => Fin.elim0 i)
      _ = _ := by
        conv_lhs => rw [hQ]
        rw [embedPoly_C_mul]
  refine ⟨Q.leadingCoeff / P.leadingCoeff, ?_⟩
  rw [hxv, smul_smul, div_mul_cancel₀ _
    (leadingCoeff_ne_zero.mpr (sphere_refPoly_ne_zero x)), hvv]

/-- The derivative of a product of evaluations, applied to an ambient tangent vector. -/
def differential (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k)) (a : Fin N → ℝ)
    (x : ∀ i, Examples.Sphere (n i))
    (v : ∀ i, EuclideanSpace ℝ (Fin (n i + 1))) (j : Fin N) : ℝ :=
  ∑ i ∈ χ j, (∏ l ∈ (χ j).erase i, (refPoly (n l) 0 (x l)).eval (a j)) *
    (refPoly (n i) 0 (v i)).eval (a j)

/-- At a reference zero, the differential has trivial kernel on the product of
sphere tangent spaces. -/
theorem differential_tangent_injective (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k))
    (a : Fin N → ℝ) (ha : Function.Injective a) (hN : N = ∑ i, n i)
    (x : ∀ i, Examples.Sphere (n i)) (hx : referenceMap n χ a x = 0)
    (v : ∀ i, EuclideanSpace ℝ (Fin (n i + 1)))
    (htan : ∀ i, ⟪(x i).val, v i⟫ = 0)
    (hv : ∀ j, differential n χ a x v j = 0) : v = 0 := by
  classical
  obtain ⟨c, hc, hcard, hinc⟩ := exists_choice_of_polynomial_zeros n χ a ha hN
    (fun i => refPoly (n i) 0 (x i)) (fun i => sphere_refPoly_ne_zero (x i))
    (fun i => natDegree_refPoly_le _) (fun j => congrFun (congrArg WithLp.ofLp hx) j)
  have heval : ∀ j, (refPoly (n (c j)) 0 (v (c j))).eval (a j) = 0 := by
    intro j
    have hs : differential n χ a x v j =
        (∏ l ∈ (χ j).erase (c j), (refPoly (n l) 0 (x l)).eval (a j)) *
          (refPoly (n (c j)) 0 (v (c j))).eval (a j) := by
      apply sum_eq_single (c j)
      · intro i hi hne
        have hz : ∏ l ∈ (χ j).erase i, (refPoly (n l) 0 (x l)).eval (a j) = 0 :=
          prod_eq_zero (mem_erase.mpr ⟨hne.symm, hc j⟩) ((hinc (c j) j).mpr rfl)
        rw [hz, zero_mul]
      · exact fun h => (h (hc j)).elim
    have hne : (∏ l ∈ (χ j).erase (c j), (refPoly (n l) 0 (x l)).eval (a j)) ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro l hl hz
      exact (mem_erase.mp hl).1 ((hinc l j).mp hz).symm
    exact (mul_eq_zero.mp (hs ▸ hv j)).resolve_left hne
  funext i
  obtain ⟨r, hr⟩ := exists_smul_of_sample_roots a ha (x i) (v i)
    (univ.filter fun j => c j = i) (hcard i)
    (fun j hj => (hinc i j).mpr (mem_filter.mp hj).2)
    (fun j hj => by
      have hh : c j = i := (mem_filter.mp hj).2
      exact (congrArg (fun l => (refPoly (n l) 0 (v l)).eval (a j)) hh).symm.trans (heval j))
  have ht := htan i
  rw [hr, inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (x i),
    one_pow, mul_one] at ht
  rw [hr, ht, zero_smul]
  rfl

theorem contDiffOn_referenceMap_chartB (n : Fin k → ℕ)
    (χ : Fin N → Finset (Fin k)) (a : Fin N → ℝ) (r : WithTop ℕ∞) :
    ContDiffOn ℝ r (referenceMap n χ a ∘ chartB n) (ball (0 : DegreeSpace n) 1) := by
  apply contDiffOn_euclidean.mpr
  intro j
  exact contDiffOn_prod fun i _ =>
    (evaluationCLM (n i) (a j)).contDiff.comp_contDiffOn (contDiffOn_chartB n i r)

theorem hasFDerivAt_chartB (n : Fin k → ℕ) (i : Fin k) (w : DegreeSpace n)
    (hw : w ∈ ball (0 : DegreeSpace n) 1) :
    HasFDerivAt (fun z => (chartB n z i).val)
      (fderiv ℝ (fun z => (chartB n z i).val) w) w :=
  ((contDiffOn_chartB n i 1 w hw).contDiffAt
    (isOpen_ball.mem_nhds hw)).differentiableAt one_ne_zero |>.hasFDerivAt

/-- The derivative of a sphere-valued chart is tangent to the sphere. -/
theorem inner_chartB_fderiv_eq_zero (n : Fin k → ℕ) (i : Fin k) (w : DegreeSpace n)
    (hw : w ∈ ball (0 : DegreeSpace n) 1) (v : DegreeSpace n) :
    ⟪(chartB n w i).val, fderiv ℝ (fun z => (chartB n z i).val) w v⟫ = 0 := by
  have hd := (hasFDerivAt_chartB n i w hw).norm_sq
  have hconst : (fun z : DegreeSpace n => ‖(chartB n z i).val‖ ^ 2) = fun _ => 1 := by
    funext z
    rw [norm_eq_of_mem_sphere (chartB n z i), one_pow]
  rw [hconst] at hd
  have hh := congrArg (fun T : DegreeSpace n →L[ℝ] ℝ => T v)
    (hd.unique (hasFDerivAt_const (1 : ℝ) w))
  have he : 2 * ⟪(chartB n w i).val, fderiv ℝ (fun z => (chartB n z i).val) w v⟫ = 0 := by
    simpa using hh
  linarith

/-- Projection to the first coordinates is a left inverse of the chart derivative. -/
theorem fderiv_chartB_first (n : Fin k → ℕ) (i : Fin k) (w : DegreeSpace n)
    (hw : w ∈ ball (0 : DegreeSpace n) 1) (v : DegreeSpace n) (j : Fin (n i)) :
    fderiv ℝ (fun z => (chartB n z i).val) w v j.castSucc = v i j := by
  have hfun : (fun z : DegreeSpace n => (chartB n z i).val j.castSucc) =ᶠ[𝓝 w]
      fun z => z i j := by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    simp only [chartB, hemisphereChart_castSucc]
    rw [RadialCollar.retract_eq_self ((norm_le_pi_norm z i).trans (mem_ball_zero_iff.mp hz).le)]
  have hleft := (EuclideanSpace.proj j.castSucc).hasFDerivAt.comp w
    (hasFDerivAt_chartB n i w hw)
  let p : DegreeSpace n →L[ℝ] ℝ :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin (n i)) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i : DegreeSpace n →L[ℝ] EuclideanSpace ℝ (Fin (n i)))
  have hright := p.hasFDerivAt (x := w)
  have hh := congrArg (fun T : DegreeSpace n →L[ℝ] ℝ => T v)
    (hleft.unique (hright.congr_of_eventuallyEq hfun))
  exact hh

/-- Every reference zero is regular in the hemisphere coordinates, for every linear
identification of the target with the coordinate space. -/
theorem fderiv_referenceMap_chartB_injective (n : Fin k → ℕ)
    (χ : Fin N → Finset (Fin k)) (a : Fin N → ℝ) (ha : Function.Injective a)
    (hN : N = ∑ i, n i) (L : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace n)
    (w : DegreeSpace n) (hw : w ∈ ball (0 : DegreeSpace n) 1)
    (hz : referenceMap n χ a (chartB n w) = 0) :
    Function.Injective (fderiv ℝ (L ∘ referenceMap n χ a ∘ chartB n) w) := by
  classical
  let f := L ∘ referenceMap n χ a ∘ chartB n
  let D := fderiv ℝ f w
  have hcd : ContDiffAt ℝ 1 f w :=
    L.contDiff.contDiffAt.comp w
      ((contDiffOn_referenceMap_chartB n χ a 1 w hw).contDiffAt (isOpen_ball.mem_nhds hw))
  have hd : HasFDerivAt f D w := (hcd.differentiableAt one_ne_zero).hasFDerivAt
  have hback : HasFDerivAt (referenceMap n χ a ∘ chartB n)
      (L.symm.toContinuousLinearMap.comp D) w := by
    convert L.symm.hasFDerivAt.comp w hd using 1
    funext z
    simp [f, Function.comp_def]
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have htan := fun i => inner_chartB_fderiv_eq_zero n i w hw v
  have hdiff : ∀ j, differential n χ a (chartB n w)
      (fun i => fderiv ℝ (fun z => (chartB n z i).val) w v) j = 0 := by
    intro j
    have hprod := HasFDerivAt.finsetProd (u := χ j) fun i _ =>
      (evaluationCLM (n i) (a j)).hasFDerivAt.comp w (hasFDerivAt_chartB n i w hw)
    have hrow := (EuclideanSpace.proj j).hasFDerivAt.comp w hback
    have hh := congrArg (fun T : DegreeSpace n →L[ℝ] ℝ => T v) (hprod.unique hrow)
    have hv' : D v = 0 := hv
    simpa [differential, hv'] using hh
  have hall := differential_tangent_injective n χ a ha hN (chartB n w) hz
    (fun i => fderiv ℝ (fun z => (chartB n z i).val) w v) htan hdiff
  funext i
  ext j
  have hi := congrFun hall i
  have hij := congrArg (fun u : EuclideanSpace ℝ (Fin (n i + 1)) => u j.castSucc) hi
  simpa [fderiv_chartB_first n i w hw v j] using hij

/-- The reference map is a local homeomorphism at every zero in the open product of
hemispheres, by its invertible derivative. -/
theorem isLocalHomeomorphOn_referenceMap_chartB (n : Fin k → ℕ)
    (χ : Fin N → Finset (Fin k)) (a : Fin N → ℝ) (ha : Function.Injective a)
    (hN : N = ∑ i, n i) (L : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace n) :
    IsLocalHomeomorphOn (L ∘ referenceMap n χ a ∘ chartB n)
      {w ∈ ball (0 : DegreeSpace n) 1 | referenceMap n χ a (chartB n w) = 0} := by
  intro w hw
  let f := L ∘ referenceMap n χ a ∘ chartB n
  have hcd : ContDiffAt ℝ 1 f w :=
    L.contDiff.contDiffAt.comp w
      ((contDiffOn_referenceMap_chartB n χ a 1 w hw.1).contDiffAt
        (isOpen_ball.mem_nhds hw.1))
  have hinj := fderiv_referenceMap_chartB_injective n χ a ha hN L w hw.1 hw.2
  have hdet : (fderiv ℝ f w).det ≠ 0 := fun h =>
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr hinj)
  let T := (fderiv ℝ f w).toContinuousLinearEquivOfDetNeZero hdet
  have hd : HasFDerivAt f (T : DegreeSpace n →L[ℝ] DegreeSpace n) w := by
    simpa [T] using (hcd.differentiableAt one_ne_zero).hasFDerivAt
  exact ⟨hcd.toOpenPartialHomeomorph f hd one_ne_zero,
    hcd.mem_toOpenPartialHomeomorph_source hd one_ne_zero, rfl⟩

end TopComb.Products.RamosReference
