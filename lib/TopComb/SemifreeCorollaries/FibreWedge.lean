module

public import TauCeti.Geometry.Manifold.Complex.SublevelHomology
public import TopComb.BrieskornFibres.FibreHomotopyType
public import TopComb.CW.SphereWedge
public import TopComb.Homotopy.ManifoldCWType

@[expose] public section

/-!
# Brieskorn fibres are wedges of spheres

Let `f(u) = ∑ uᵢ^{aᵢ}` be a polynomial in `n + 1` variables.

* `TopComb.SemifreeCorollaries.rePosEquivAffine`: the set `Re f > 0`, which is homotopy equivalent
  to the compact fibre, is homotopy equivalent to the affine variety `f = 1`;
* `TopComb.SemifreeCorollaries.exists_fibre_homotopyEquiv_sphereWedge`: if all but two exponents
  are two, then the fibre is homotopy equivalent to a wedge of spheres of dimension `n ≥ 2`.

**Proof.** The affine variety is a closed complex submanifold of dimension `n` of `ℂⁿ⁺¹`, so its
integral homology vanishes above the degree `n` and is free in the degree `n` (Andreotti and
Frankel). The fibre is `(n - 1)`-connected.
-/

noncomputable section

open Set Function Topology ContinuousMap TauCeti TopologicalSpace CategoryTheory
open scoped unitInterval ContDiff Manifold

namespace TopComb.SemifreeCorollaries

open BrieskornFibres
open MvPolynomial (eval pderiv pderiv_pow pderiv_X_of_ne)

variable {ι : Type} [Fintype ι] (a : ι → ℕ) [ha : ∀ i, NeZero (a i)]

omit ha in
/-- The equation `∑ uᵢ^{aᵢ} - 1`. -/
def fibrePolynomial (_ : Unit) : MvPolynomial ι ℂ := ∑ i, MvPolynomial.X i ^ a i - 1

omit ha in
theorem mem_affine_iff (x : ι → ℂ) :
    x ∈ affineZeroLocus (fibrePolynomial a) ↔ BrieskornFibres.poly a (WithLp.toLp 2 x) = 1 := by
  rw [mem_affineZeroLocus]
  have h : eval x (fibrePolynomial a ()) = BrieskornFibres.poly a (WithLp.toLp 2 x) - 1 := by
    simp [fibrePolynomial, BrieskornFibres.poly]
  exact ⟨fun h1 => sub_eq_zero.1 (h.symm.trans (h1 ())), fun h1 _ => h.trans (sub_eq_zero.2 h1)⟩

/-- The affine variety is smooth. -/
theorem surjective_jacobiMatrixAt (x : ι → ℂ) (hx : x ∈ affineZeroLocus (fibrePolynomial a)) :
    Surjective (jacobiMatrixAt (fibrePolynomial a) x).mulVec := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    have h1 := (mem_affine_iff a x).1 hx
    have h2 : BrieskornFibres.poly a (WithLp.toLp 2 x) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [h i, NeZero.ne (a i)]
    exact one_ne_zero (h1.symm.trans h2)
  have h3 : jacobiMatrixAt (fibrePolynomial a) x () i = a i * x i ^ (a i - 1) := by
    rw [jacobiMatrixAt_apply, fibrePolynomial, map_sub, map_sum]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [pderiv_pow, pderiv_X_of_ne hj, mul_zero])
      (by simp)]
    simp
  have h4 : (a i : ℂ) * x i ^ (a i - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne _)) (pow_ne_zero _ hi)
  intro w
  refine ⟨Pi.single i (w () / (a i * x i ^ (a i - 1))), funext fun u => ?_⟩
  rw [Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply, h3]
  exact div_mul_cancel₀ _ h4 |> (mul_comm _ _).trans

/-- The map `u ↦ (f(u)^{-1/aᵢ} uᵢ)` to the affine variety. -/
def toAffine : C(↥(cone a).rePos, ↥(affineZeroLocus (fibrePolynomial a))) :=
  ⟨fun u => ⟨(divide a (BrieskornFibres.poly a u.1) u.1).ofLp,
    (mem_affine_iff a (divide a (BrieskornFibres.poly a u.1) u.1).ofLp).2 (poly_retractPoint u)⟩,
    ((PiLp.continuous_ofLp 2 _).comp (continuous_divide (continuous_poly.comp
      continuous_subtype_val) (fun u => u.2) continuous_subtype_val)).subtype_mk _⟩

/-- The inclusion of the affine variety in the set `Re f > 0`. -/
def ofAffine : C(↥(affineZeroLocus (fibrePolynomial a)), ↥(cone a).rePos) :=
  ⟨fun x => ⟨WithLp.toLp 2 x.1, lt_of_lt_of_eq one_pos
    (congrArg Complex.re ((mem_affine_iff a x.1).1 x.2)).symm⟩,
    ((PiLp.continuous_toLp 2 _).comp continuous_subtype_val).subtype_mk _⟩

theorem toAffine_ofAffine : (toAffine a).comp (ofAffine a) = .id _ := by
  refine ContinuousMap.ext fun x => Subtype.ext ?_
  change (divide a (BrieskornFibres.poly a (WithLp.toLp 2 x.1)) (WithLp.toLp 2 x.1)).ofLp = x.1
  rw [(mem_affine_iff a _).1 x.2, divide_one]

/-- **The compact fibre and the affine variety**: the set `Re f > 0` is homotopy equivalent to the
affine variety `f = 1`. -/
def rePosEquivAffine : ↥(cone a).rePos ≃ₕ ↥(affineZeroLocus (fibrePolynomial a)) where
  toFun := toAffine a
  invFun := ofAffine a
  left_inv := by
    let w : I × ↥(cone a).rePos → ℂ := fun p =>
      ((1 - (p.1 : ℝ) : ℝ) + (p.1 : ℝ) * BrieskornFibres.poly a p.2.1 : ℂ)
    have hw : Continuous w := by
      have := (continuous_poly (a := a)).comp (continuous_subtype_val.comp
        (continuous_snd (X := I) (Y := ↥(cone a).rePos)))
      fun_prop
    have hw1 (p) : 0 < (w p).re := by
      have h := (quotient_re_pos p.2.2 p.1).1
      have h2 : (w p).re = 1 - (p.1 : ℝ) + p.1 * (BrieskornFibres.poly a p.2.1).re := by
        simp only [w, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
      exact h.trans_eq h2.symm
    refine (WeightedCone.homotopic_of_family (fun p => divide a (w p) p.2.1)
      (continuous_divide hw hw1 (continuous_subtype_val.comp continuous_snd)) (fun p => ?_)
      (g₀ := .id _) (fun u => ?_) fun u => ?_).symm
    · change 0 < (BrieskornFibres.poly a _).re
      rw [poly_divide]
      exact (quotient_re_pos p.2.2 p.1).2
    · change u.1 = divide a (w (0, u)) u.1
      rw [show w (0, u) = 1 by simp [w], divide_one]
    · change divide a (BrieskornFibres.poly a u.1) u.1 = divide a (w (1, u)) u.1
      rw [show w (1, u) = BrieskornFibres.poly a u.1 by simp [w]]
  right_inv := (toAffine_ofAffine a) ▸ .refl _

variable {a}

/-- **Brieskorn fibres are wedges of spheres**: let all exponents of the polynomial `f` in `m + 2`
variables, `m ≥ 1`, except two be two. Then the fibre is homotopy equivalent to a wedge of spheres
of dimension `m + 1`. -/
theorem exists_fibre_homotopyEquiv_sphereWedge {n : ℕ} [DecidableEq ι]
    [hn : Fact (2 * Fintype.card ι = n + 3)] [Nonempty (Brieskorn a)] {m : ℕ} (hm1 : 1 ≤ m)
    (hm : Fintype.card ι = m + 2) {u v : ι} (huv : u ≠ v) (h₂ : ∀ j, j ≠ u → j ≠ v → a j = 2) :
    ∃ J : Type, Nonempty (Fibre a ≃ₕ TopCat.sphereWedge.{0} fun _ : J => m + 1) := by
  obtain ⟨e⟩ := nonempty_fibreEquivRePos (a := a) (n := n)
  let e' := e.trans (rePosEquivAffine a)
  have hc : IsConnBelow (m + 1) (affineZeroLocus (fibrePolynomial a)) :=
    (IsConnBelow.homotopyEquiv_iff e' _).1 (isConnBelow_fibre (n := n) hm huv h₂)
  have hs := surjective_jacobiMatrixAt a
  let _ := affineZeroLocusChartedSpace hs
  have : CWType (affineZeroLocus (fibrePolynomial a)) := cwType_of_chartedSpace
    𝓘(ℝ, Fin (Fintype.card ι - Fintype.card Unit) → ℂ) _
  have : SimplyConnectedSpace (affineZeroLocus (fibrePolynomial a)) :=
    isConnBelow_two_iff_simplyConnectedSpace.1 (hc.mono (by omega))
  have hd : Fintype.card ι - Fintype.card Unit = m + 1 := by simp [hm]
  have := free_singularHomology_affineZeroLocus hs (ModuleCat.of ℤ ℤ)
  rw [hd] at this
  obtain ⟨J, ⟨g⟩⟩ := TopCat.exists_homotopyEquiv_sphereWedge_of_free_homology
    (X := affineZeroLocus (fibrePolynomial a)) (d := m + 1) (by omega) fun j hj hjk => by
      obtain hlt | hgt := lt_or_gt_of_ne hjk
      · exact IsConnBelow.isZero_homology hc (by omega) (by omega)
      · exact isZero_singularHomology_affineZeroLocus hs (ModuleCat.of ℤ ℤ) (by omega)
  exact ⟨J, ⟨e'.trans g⟩⟩

end TopComb.SemifreeCorollaries
