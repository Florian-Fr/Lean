module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.AlgebraicTopology.Singular.LocalHomology.RegularValue
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Algebra.Order.Star.Real

/-!
# An equivariant map of degree zero on the symmetric matrices of trace zero

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Exercise I.7
(p. 69). The rotation group `SO(3)` acts on the `5`-dimensional real vector space `X` of symmetric
`3 × 3` matrices of trace `0` by `x ↦ g x g⁻¹` (Section I.4, pp. 42–43). There is an equivariant
proper map `f : X → X` with `f⁻¹(0) = {0}` and of degree `0`. The map is

  `f(x) = x² - (tr(x²)/3) I`.

It is equivariant and homogeneous of degree `2`; if `f(x) = 0`, then `x² = c I`, so
`3 det x = tr(x³) = c tr x = 0` and `c³ = det(x²) = 0`, whence `tr(xᵀ x) = 0` and `x = 0`. A
homogeneous map with the only zero `0` is proper. Finally `f(-x) = f(x)`, and `x ↦ -x` has degree
`(-1)⁵ = -1`, so `deg f = -deg f`.

* `degree_neg_map`: the map `x ↦ -x` of an `n`-dimensional real vector space has degree `(-1)ⁿ`;
* `degree_eq_zero_of_even`: an even proper self-map of an odd-dimensional real vector space has
  degree `0`;
* `isProperMap_of_homogeneous_two`: a continuous map `f` between finite-dimensional real vector
  spaces with `f(t x) = t² f(x)` whose only zero is `0` is proper;
* `symmetricTraceless n`, `symmetricTracelessRepresentation n`: the space of symmetric `n × n`
  matrices of trace `0` with the action of `SO(n)`, and its dimension for `n = 3`;
* `tracelessSquare`: the map `f`.

The degree is that of a proper map between oriented manifolds,
`TauCeti.HomologicalOrientation.degree`.
-/

@[expose] public section

noncomputable section

open Set Topology Module TauCeti Matrix

namespace TopComb

/-! ### Even maps have degree zero -/

section Degree

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

/-- **The degree of `x ↦ -x`** on an `n`-dimensional real vector space is `(-1)ⁿ`. -/
theorem degree_neg_map (o : HomologicalOrientation E E n) (hE : finrank ℝ E = n) :
    o.degree o hE (⟨Neg.neg, continuous_neg⟩ : C(E, E)) = (-1) ^ n := by
  classical
  have hpre : (⟨Neg.neg, continuous_neg⟩ : C(E, E)) ⁻¹' {0} = {0} := by
    ext x
    exact neg_eq_zero
  have hdet : (-ContinuousLinearMap.id ℝ E : E →L[ℝ] E).det = (-1) ^ n := by
    change LinearMap.det (-LinearMap.id : E →ₗ[ℝ] E) = _
    rw [← neg_one_smul ℝ (LinearMap.id : E →ₗ[ℝ] E), LinearMap.det_smul, LinearMap.det_id, hE,
      mul_one]
  have hfin : ((⟨Neg.neg, continuous_neg⟩ : C(E, E)) ⁻¹' {0}).Finite := by
    rw [hpre]
    exact finite_singleton _
  rw [o.degree_eq_sum_sign_det hE (Homeomorph.neg E).isProperMap
    (f' := fun _ => -ContinuousLinearMap.id ℝ E) hfin
    (fun x _ => (hasFDerivAt_id x).neg) fun x _ => by
      rw [hdet]
      exact pow_ne_zero _ (by norm_num)]
  have hS : hfin.toFinset = {0} := by
    ext x
    simp
  rw [hS, Finset.sum_singleton, hdet]
  rcases Nat.even_or_odd n with h | h
  · simp [h.neg_one_pow]
  · simp [h.neg_one_pow]

/-- **An even proper self-map of an odd-dimensional real vector space has degree `0`**: the degree
of `x ↦ f(-x)` is `(-1)ⁿ deg f`. -/
theorem degree_eq_zero_of_even (o o' : HomologicalOrientation E E n) (hE : finrank ℝ E = n)
    (hn : Odd n) {f : C(E, E)} (hf : IsProperMap f) (heven : ∀ x, f (-x) = f x) :
    o.degree o' hE f = 0 := by
  have h := o.degree_comp o o' hE hE hE hf
    (f := (⟨Neg.neg, continuous_neg⟩ : C(E, E))) (Homeomorph.neg E).isProperMap
  rw [degree_neg_map o hE, hn.neg_one_pow,
    show f.comp (⟨Neg.neg, continuous_neg⟩ : C(E, E)) = f from ContinuousMap.ext heven] at h
  omega

end Degree

/-! ### Homogeneous maps are proper -/

/-- **A homogeneous map of degree two whose only zero is `0` is proper.** -/
theorem isProperMap_of_homogeneous_two {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} (hf : Continuous f) (hh : ∀ (t : ℝ) x, f (t • x) = t ^ 2 • f x)
    (h0 : ∀ x, f x = 0 → x = 0) : IsProperMap f := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : ProperSpace F := FiniteDimensional.proper_real F
  -- a lower bound for `‖f x‖`
  obtain ⟨c, hc, hcf⟩ : ∃ c > 0, ∀ x, c * ‖x‖ ^ 2 ≤ ‖f x‖ := by
    rcases (Metric.sphere (0 : E) 1).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun x => ?_⟩
      have hx : x = 0 := by
        by_contra hx
        have : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
        rw [he] at this
        exact this
      rw [hx, norm_zero]
      simp
    · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne hf.norm.continuousOn
      have hu0 : u ≠ 0 := fun h => by simp [h] at hu
      refine ⟨‖f u‖, norm_pos_iff.2 fun h => hu0 (h0 u h), fun x => ?_⟩
      by_cases hx : x = 0
      · simp [hx]
      · have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
        have h1 : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn]
        have h2 : ‖f u‖ ≤ ‖f (‖x‖⁻¹ • x)‖ := hmin h1
        rw [hh, norm_smul, norm_pow, norm_inv, norm_norm] at h2
        calc ‖f u‖ * ‖x‖ ^ 2 ≤ (‖x‖⁻¹ ^ 2 * ‖f x‖) * ‖x‖ ^ 2 := by gcongr
          _ = ‖f x‖ := by field_simp
  refine isProperMap_iff_tendsto_cocompact.2 ⟨hf, ?_⟩
  refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : F) ?_
  simp only [dist_zero_right]
  exact Filter.tendsto_atTop_mono hcf (((Filter.tendsto_pow_atTop two_ne_zero).comp
    tendsto_norm_cocompact_atTop).const_mul_atTop hc)

/-! ### The symmetric matrices of trace zero -/

/-- **The space of symmetric real `n × n` matrices of trace `0`.** -/
def symmetricTraceless (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {x | xᵀ = x ∧ x.trace = 0}
  add_mem' := fun {x y} hx hy => ⟨by rw [transpose_add, hx.1, hy.1], by
    rw [trace_add, hx.2, hy.2, add_zero]⟩
  zero_mem' := ⟨transpose_zero, trace_zero _ _⟩
  smul_mem' := fun t x hx => ⟨by rw [transpose_smul, hx.1], by
    rw [trace_smul, hx.2, smul_zero]⟩

theorem mem_symmetricTraceless {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ} :
    x ∈ symmetricTraceless n ↔ xᵀ = x ∧ x.trace = 0 := Iff.rfl

theorem conj_mem_symmetricTraceless {n : ℕ} (g : specialOrthogonalGroup (Fin n) ℝ)
    {x : Matrix (Fin n) (Fin n) ℝ} (hx : x ∈ symmetricTraceless n) :
    (g : Matrix (Fin n) (Fin n) ℝ) * x * (g : Matrix (Fin n) (Fin n) ℝ)ᵀ ∈
      symmetricTraceless n := by
  have hg : (g : Matrix (Fin n) (Fin n) ℝ)ᵀ * (g : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (mem_orthogonalGroup_iff' (Fin n) ℝ).1 (mem_specialOrthogonalGroup_iff.1 g.2).1
  refine ⟨?_, ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, hx.1, Matrix.mul_assoc]
  · rw [trace_mul_comm, ← Matrix.mul_assoc, hg, Matrix.one_mul, hx.2]

/-- **The representation of `SO(n)` on the symmetric matrices of trace `0`** by `x ↦ g x g⁻¹`, where
`g⁻¹ = gᵀ` (Bredon, *Introduction to Compact Transformation Groups*, example in Section I.4,
p. 42, for `n = 3`). -/
def symmetricTracelessRepresentation (n : ℕ) :
    Representation ℝ (specialOrthogonalGroup (Fin n) ℝ) (symmetricTraceless n) where
  toFun g :=
    { toFun := fun x => ⟨_, conj_mem_symmetricTraceless g x.2⟩
      map_add' := fun x y => Subtype.ext (by
        change _ * ((x : Matrix (Fin n) (Fin n) ℝ) + y) * _ = _ * _ * _ + _ * _ * _
        rw [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun t x => Subtype.ext (by
        change _ * (t • (x : Matrix (Fin n) (Fin n) ℝ)) * _ = t • (_ * _ * _)
        rw [Matrix.mul_smul, Matrix.smul_mul]) }
  map_one' := by
    ext x : 2
    change (1 : Matrix (Fin n) (Fin n) ℝ) * x * (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ = x
    rw [transpose_one, Matrix.one_mul, Matrix.mul_one]
  map_mul' g h := by
    ext x : 2
    change ((g : Matrix (Fin n) (Fin n) ℝ) * (h : Matrix (Fin n) (Fin n) ℝ)) * x.1 *
        ((g : Matrix (Fin n) (Fin n) ℝ) * (h : Matrix (Fin n) (Fin n) ℝ))ᵀ =
      (g : Matrix (Fin n) (Fin n) ℝ) * ((h : Matrix (Fin n) (Fin n) ℝ) * x.1 *
        (h : Matrix (Fin n) (Fin n) ℝ)ᵀ) * (g : Matrix (Fin n) (Fin n) ℝ)ᵀ
    rw [transpose_mul]
    simp only [Matrix.mul_assoc]

theorem symmetricTracelessRepresentation_apply (n : ℕ) (g : specialOrthogonalGroup (Fin n) ℝ)
    (x : symmetricTraceless n) :
    (symmetricTracelessRepresentation n g x : Matrix (Fin n) (Fin n) ℝ) =
      g * x * (g⁻¹ : specialOrthogonalGroup (Fin n) ℝ) := rfl

/-- The action `(g, x) ↦ g x g⁻¹` is continuous. -/
theorem continuous_symmetricTracelessRepresentation (n : ℕ) :
    Continuous fun p : specialOrthogonalGroup (Fin n) ℝ × symmetricTraceless n =>
      symmetricTracelessRepresentation n p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun p : specialOrthogonalGroup (Fin n) ℝ × symmetricTraceless n =>
      (p.1 : Matrix (Fin n) (Fin n) ℝ) := continuous_subtype_val.comp continuous_fst
  exact (h1.matrix_mul (continuous_subtype_val.comp continuous_snd)).matrix_mul h1.matrix_transpose

/-- The coordinates `x₀₀, x₁₁, x₀₁, x₀₂, x₁₂` of a symmetric `3 × 3` matrix of trace `0`. -/
def symmetricTracelessEquiv : symmetricTraceless 3 ≃ₗ[ℝ] (Fin 5 → ℝ) where
  toFun x := ![x.1 0 0, x.1 1 1, x.1 0 1, x.1 0 2, x.1 1 2]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' t x := by ext i; fin_cases i <;> rfl
  invFun v := ⟨!![v 0, v 2, v 3; v 2, v 1, v 4; v 3, v 4, -v 0 - v 1], by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl, by
    simp [trace_fin_three]⟩
  left_inv x := by
    obtain ⟨x, hx, ht⟩ := x
    have h : ∀ i j, x i j = x j i := fun i j => congrFun (congrFun hx.symm i) j
    rw [trace_fin_three] at ht
    refine Subtype.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h 1 0, h 2 0, h 2 1]
    linarith
  right_inv v := by ext i; fin_cases i <;> rfl

/-- **The symmetric `3 × 3` matrices of trace `0` form a real vector space of dimension `5`.** -/
theorem finrank_symmetricTraceless_three : finrank ℝ (symmetricTraceless 3) = 5 := by
  rw [symmetricTracelessEquiv.finrank_eq, finrank_fin_fun]

/-! ### The map `x ↦ x² - (tr(x²)/3) I` -/

/-- **The map `f(x) = x² - (tr(x²)/3) I`** on the symmetric `3 × 3` matrices of trace `0`. -/
def tracelessSquare : C(symmetricTraceless 3, symmetricTraceless 3) where
  toFun x := ⟨(x : Matrix (Fin 3) (Fin 3) ℝ) * x -
      (((x : Matrix (Fin 3) (Fin 3) ℝ) * x).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ), by
    rw [transpose_sub, transpose_mul, transpose_smul, transpose_one, x.2.1], by
    rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    push_cast
    ring⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h : Continuous fun x : symmetricTraceless 3 =>
        (x : Matrix (Fin 3) (Fin 3) ℝ) * (x : Matrix (Fin 3) (Fin 3) ℝ) :=
      continuous_subtype_val.matrix_mul continuous_subtype_val
    exact h.sub ((h.matrix_trace.div_const _).smul continuous_const)

theorem tracelessSquare_coe (x : symmetricTraceless 3) :
    (tracelessSquare x : Matrix (Fin 3) (Fin 3) ℝ) =
      (x : Matrix (Fin 3) (Fin 3) ℝ) * x -
        (((x : Matrix (Fin 3) (Fin 3) ℝ) * x).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := rfl

/-- The map `f` is equivariant: `f(g x g⁻¹) = g f(x) g⁻¹`. -/
theorem tracelessSquare_equivariant (g : specialOrthogonalGroup (Fin 3) ℝ)
    (x : symmetricTraceless 3) :
    tracelessSquare (symmetricTracelessRepresentation 3 g x) =
      symmetricTracelessRepresentation 3 g (tracelessSquare x) := by
  have hg : (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (g : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    (mem_orthogonalGroup_iff' (Fin 3) ℝ).1 (mem_specialOrthogonalGroup_iff.1 g.2).1
  have hg' : (g : Matrix (Fin 3) (Fin 3) ℝ) * (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 :=
    (mem_orthogonalGroup_iff (Fin 3) ℝ).1 (mem_specialOrthogonalGroup_iff.1 g.2).1
  obtain ⟨x, hx⟩ := x
  obtain ⟨A, hA⟩ := g
  change Aᵀ * A = 1 at hg
  change A * Aᵀ = 1 at hg'
  refine Subtype.ext ?_
  change A * x * Aᵀ * (A * x * Aᵀ) - ((A * x * Aᵀ * (A * x * Aᵀ)).trace / 3) • 1 =
    A * (x * x - ((x * x).trace / 3) • 1) * Aᵀ
  have h1 : A * x * Aᵀ * (A * x * Aᵀ) = A * (x * x) * Aᵀ := by
    calc A * x * Aᵀ * (A * x * Aᵀ) = A * x * (Aᵀ * A) * (x * Aᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = A * (x * x) * Aᵀ := by
          rw [hg, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  have h2 : (A * (x * x) * Aᵀ).trace = (x * x).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hg, Matrix.one_mul]
  rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    hg']

theorem tracelessSquare_smul (t : ℝ) (x : symmetricTraceless 3) :
    tracelessSquare (t • x) = t ^ 2 • tracelessSquare x := by
  refine Subtype.ext ?_
  change (t • (x : Matrix (Fin 3) (Fin 3) ℝ)) * (t • (x : Matrix (Fin 3) (Fin 3) ℝ)) -
      (((t • (x : Matrix (Fin 3) (Fin 3) ℝ)) * (t • (x : Matrix (Fin 3) (Fin 3) ℝ))).trace / 3) •
        (1 : Matrix (Fin 3) (Fin 3) ℝ) = t ^ 2 • (_ - _)
  rw [smul_mul_smul_comm, trace_smul, ← pow_two, smul_sub, smul_smul, smul_eq_mul, mul_div_assoc]

/-- **The only zero of `f` is `0`.** -/
theorem tracelessSquare_eq_zero_iff {x : symmetricTraceless 3} :
    tracelessSquare x = 0 ↔ x = 0 := by
  constructor
  · intro h
    obtain ⟨x, hx, ht⟩ := x
    set c : ℝ := (x * x).trace / 3 with hc
    have h1 : x * x = c • (1 : Matrix (Fin 3) (Fin 3) ℝ) := sub_eq_zero.1 (congrArg Subtype.val h)
    -- `3 det x = tr(x³) = c tr x = 0`
    have h2 : (x * x * x).trace = 0 := by
      rw [h1, Matrix.smul_mul, Matrix.one_mul, trace_smul, ht, smul_zero]
    have h3 : x.det = 0 := by
      have h4 : (x * x * x).trace = 3 * x.det := by
        rw [trace_fin_three] at ht
        have h22 : x 2 2 = -x 0 0 - x 1 1 := by linarith
        rw [det_fin_three]
        simp only [trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, h22]
        ring
      linarith
    have h5 : c = 0 := by
      have h6 := congrArg Matrix.det h1
      rw [det_mul, h3, det_smul, det_one, Fintype.card_fin, mul_one, mul_zero] at h6
      exact pow_eq_zero_iff three_ne_zero |>.1 h6.symm
    refine Subtype.ext ?_
    have h7 : (xᴴ * x).trace = 0 := by
      rw [conjTranspose_eq_transpose_of_trivial, hx, h1, h5, zero_smul, trace_zero]
    exact trace_conjTranspose_mul_self_eq_zero_iff.1 h7
  · rintro rfl
    have := tracelessSquare_smul 0 0
    simpa using this

/-- The map `f` is even. -/
theorem tracelessSquare_neg (x : symmetricTraceless 3) :
    tracelessSquare (-x) = tracelessSquare x := by
  have h := tracelessSquare_smul (-1) x
  rwa [neg_one_smul ℝ x, neg_one_sq, one_smul] at h

/-- The map `f` is proper. -/
theorem isProperMap_tracelessSquare : IsProperMap tracelessSquare := by
  let e : symmetricTraceless 3 ≃L[ℝ] (Fin 5 → ℝ) :=
    symmetricTracelessEquiv.toContinuousLinearEquiv
  have h : IsProperMap (e ∘ tracelessSquare ∘ e.symm) := by
    refine isProperMap_of_homogeneous_two (by fun_prop) (fun t v => ?_) fun v hv => ?_
    · simp only [Function.comp_apply, map_smul, tracelessSquare_smul]
    · exact e.symm.map_eq_zero_iff.1 (tracelessSquare_eq_zero_iff.1 (e.map_eq_zero_iff.1 hv))
  have h' := e.symm.toHomeomorph.isProperMap.comp (h.comp e.toHomeomorph.isProperMap)
  convert h' using 1
  ext x : 1
  simp

/-- **The degree of `f` is `0`**, in linear coordinates `e : X ≅ ℝ⁵` and for any orientations of
`ℝ⁵`. -/
theorem degree_tracelessSquare (e : symmetricTraceless 3 ≃L[ℝ] EuclideanSpace ℝ (Fin 5))
    (o o' : HomologicalOrientation (EuclideanSpace ℝ (Fin 5)) (EuclideanSpace ℝ (Fin 5)) 5) :
    o.degree o' finrank_euclideanSpace_fin
      ((⟨e, e.continuous⟩ : C(symmetricTraceless 3, EuclideanSpace ℝ (Fin 5))).comp
        (tracelessSquare.comp
          (⟨e.symm, e.symm.continuous⟩ : C(EuclideanSpace ℝ (Fin 5), symmetricTraceless 3)))) =
        0 := by
  refine degree_eq_zero_of_even o o' _ (by decide) ?_ fun v => ?_
  · exact e.toHomeomorph.isProperMap.comp
      (isProperMap_tracelessSquare.comp e.symm.toHomeomorph.isProperMap)
  · change e (tracelessSquare (e.symm (-v))) = e (tracelessSquare (e.symm v))
    rw [map_neg, tracelessSquare_neg]

end TopComb
