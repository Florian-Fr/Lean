module

public import TopComb.Dimension.ManifoldDimension
public import TopComb.TransformationGroups.LocallySmoothDifferentiable
public import TopComb.TransformationGroups.OneOrbitType
public import TauCeti.AlgebraicTopology.FundamentalGroup.Product
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

/-!
# The rotation of the unit sphere bundle of `ℂ ⊕ TS²`

The sum of the tangent bundle of `S²` and of a trivial plane bundle is trivial: the vectors
`(a, b, w)`, `w ⊥ n`, over `n ∈ S²` correspond to the vectors `(a, b n + w)` of `ℝ ⊕ ℝ³`. So the unit
sphere bundle of `ℂ ⊕ TS²` is the product `S² × S³`. The circle acts on it by the complex
multiplication on the tangent planes of `S²`, that is, by the rotations of `ℝ³` about the axis `n`.

* `Source`: the product `S² × S³` with this action, a closed connected smooth manifold;
* `contMDiffSMul_source`, `isLocallySmooth_source`: the action is smooth and locally smooth;
* `tangential`: the tangential part `w - i (n × w)` of a point, as a vector of `ℂ³`, on which the
  circle acts by multiplication (`tangential_smul`); it is isotropic (`tangential_isotropic`);
* `smul_eq_self_iff`: the action is free outside the set of the points with `w = 0`;
* `fixedHomeomorph`: the fixed set is homeomorphic to `S² × S¹`; it is connected and has dimension
  three.
-/

@[expose] public section

noncomputable section

open Set Metric Module Topology MulAction
open scoped Manifold ContDiff

namespace TopComb.TangentRotation

/-! ### The space -/

/-- The product `S² × S³` of unit spheres. -/
def Source : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The model space of `S² × S³`. -/
abbrev Model : Type := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)

instance : TopologicalSpace Source := inferInstanceAs (TopologicalSpace (sphere _ _ × sphere _ _))

instance : T2Space Source := inferInstanceAs (T2Space (sphere _ _ × sphere _ _))

instance : CompactSpace Source := inferInstanceAs (CompactSpace (sphere _ _ × sphere _ _))

instance : SecondCountableTopology Source :=
  inferInstanceAs (SecondCountableTopology (sphere _ _ × sphere _ _))

theorem finrank_model : finrank ℝ Model = 5 := by
  rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]

instance : ChartedSpace Model Source :=
  prodChartedSpace (EuclideanSpace ℝ (Fin 2)) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (EuclideanSpace ℝ (Fin 3)) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

instance : IsManifold 𝓘(ℝ, Model) ∞ Source := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

instance : SimplyConnectedSpace Source := by
  have h1 := TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
  have h2 := TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 3) (Nat.le_succ 2)
  exact inferInstanceAs (SimplyConnectedSpace (sphere _ _ × sphere _ _))

instance : ConnectedSpace Source := inferInstance

variable (z z' : ℂ) (n : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 4))

/-! ### The rotation -/

/-- The component `⟨n, v⟩` of `x = (a, v)` in the direction of the axis `n`. -/
def axial : ℝ := n 0 * x 1 + n 1 * x 2 + n 2 * x 3

/-- The tangential part `w = v - ⟨n, v⟩ n` of `x = (a, v)`. -/
def tang : Fin 3 → ℝ :=
  ![x 1 - axial n x * n 0, x 2 - axial n x * n 1, x 3 - axial n x * n 2]

/-- The vector product `n × v` for `x = (a, v)`. -/
def turn : Fin 3 → ℝ :=
  ![n 1 * x 3 - n 2 * x 2, n 2 * x 1 - n 0 * x 3, n 0 * x 2 - n 1 * x 1]

/-- The vector `(a, v)` is mapped to `(a, v + (Re z - 1) w + Im z (n × v))`. For `|z| = 1` this is
the rotation of `v` about the axis `n`. -/
def rot : EuclideanSpace ℝ (Fin 4) :=
  !₂[x 0, x 1 + (z.re - 1) * tang n x 0 + z.im * turn n x 0,
    x 2 + (z.re - 1) * tang n x 1 + z.im * turn n x 1,
    x 3 + (z.re - 1) * tang n x 2 + z.im * turn n x 2]

variable {z z' n x}

theorem sum_sq_eq_one {k : ℕ} {y : EuclideanSpace ℝ (Fin k)} (h : y ∈ sphere (0 : _) (1 : ℝ)) :
    ∑ i, y i ^ 2 = 1 := by
  rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.1 h, one_pow]

theorem mem_sphere_of_sum_sq {k : ℕ} {y : EuclideanSpace ℝ (Fin k)} (h : ∑ i, y i ^ 2 = 1) :
    y ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := by
  rw [← EuclideanSpace.real_norm_sq_eq] at h
  exact mem_sphere_zero_iff_norm.2 ((pow_eq_one_iff_of_nonneg (norm_nonneg y) two_ne_zero).1 h)

theorem axis_sq (hn : n ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
  simpa [Fin.sum_univ_three] using sum_sq_eq_one hn

theorem point_sq (hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
  simpa [Fin.sum_univ_four] using sum_sq_eq_one hx

theorem circle_sq (c : Circle) : (c : ℂ).re ^ 2 + (c : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe c
  rw [Complex.normSq_apply] at h
  linarith

@[simp] theorem rot_zero : rot z n x 0 = x 0 := rfl

theorem rot_mem (hz : z.re ^ 2 + z.im ^ 2 = 1) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1)
    (hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    rot z n x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  refine mem_sphere_of_sum_sq ((?_ : _ = _).trans (sum_sq_eq_one hx))
  simp only [Fin.sum_univ_four, rot, tang, turn, axial, PiLp.toLp_apply, Matrix.cons_val]
  linear_combination
    (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - (n 0 * x 1 + n 1 * x 2 + n 2 * x 3) ^ 2) * hz +
    ((n 0 * x 1 + n 1 * x 2 + n 2 * x 3) ^ 2 * (1 + z.re ^ 2 - 2 * z.re) +
      z.im ^ 2 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) * hn

theorem rot_one : rot 1 n x = x := by
  ext i
  fin_cases i <;> simp [rot]

theorem rot_mul (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    rot (z * z') n x = rot z n (rot z' n x) := by
  let s := n 0 * x 1 + n 1 * x 2 + n 2 * x 3
  ext i
  fin_cases i <;> simp only [rot, tang, turn, axial, PiLp.toLp_apply, Matrix.cons_val,
    Complex.mul_re, Complex.mul_im, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination ((z.re - 1) * s * (1 - z'.re) * n 0 + z.im * z'.im * x 1) * hn
  · linear_combination ((z.re - 1) * s * (1 - z'.re) * n 1 + z.im * z'.im * x 2) * hn
  · linear_combination ((z.re - 1) * s * (1 - z'.re) * n 2 + z.im * z'.im * x 3) * hn

instance : MulAction Circle Source where
  smul c p := (p.1, ⟨rot c p.1.1 p.2.1, rot_mem (circle_sq c) (axis_sq p.1.2) p.2.2⟩)
  one_smul _ := Prod.ext rfl (Subtype.ext rot_one)
  mul_smul _ _ p := Prod.ext rfl (Subtype.ext (rot_mul (axis_sq p.1.2)))

theorem smul_fst (c : Circle) (p : Source) : (c • p).1 = p.1 := rfl

theorem coe_smul_snd (c : Circle) (p : Source) : (c • p).2.1 = rot c p.1.1 p.2.1 := rfl

/-! ### Smoothness -/

section Smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem contDiff_coordinates {r t : X → ℝ} {m : Fin 3 → X → ℝ} {y : Fin 4 → X → ℝ}
    (hr : ContDiff ℝ ∞ r) (ht : ContDiff ℝ ∞ t) (hm : ∀ j, ContDiff ℝ ∞ (m j))
    (hy : ∀ j, ContDiff ℝ ∞ (y j)) (j j' j'' : Fin 3) (k k' k'' : Fin 4) :
    ContDiff ℝ ∞ fun q => y k q + (r q - 1) * (y k q -
      (m 0 q * y 1 q + m 1 q * y 2 q + m 2 q * y 3 q) * m j q) +
        t q * (m j' q * y k' q - m j'' q * y k'' q) := by
  fun_prop

theorem contDiff_rot : ContDiff ℝ ∞
    fun q : ℂ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 4) => rot q.1 q.2.1 q.2.2 := by
  have hr : ContDiff ℝ ∞ fun q : ℂ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 4) =>
      q.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have hi : ContDiff ℝ ∞ fun q : ℂ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 4) =>
      q.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have hn : ∀ j, ContDiff ℝ ∞ fun q : ℂ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 4) =>
      q.2.1 j := contDiff_euclidean.1 (contDiff_fst.comp contDiff_snd)
  have hx : ∀ j, ContDiff ℝ ∞ fun q : ℂ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 4) =>
      q.2.2 j := contDiff_euclidean.1 (contDiff_snd.comp contDiff_snd)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact hx 0
  · exact contDiff_coordinates hr hi hn hx 0 1 2 1 3 2
  · exact contDiff_coordinates hr hi hn hx 1 2 0 2 1 3
  · exact contDiff_coordinates hr hi hn hx 2 0 1 3 2 1

end Smooth

theorem contMDiff_axis : ContMDiff 𝓘(ℝ, Model) (𝓡 2) ∞ fun p : Source => p.1 := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_fst (I := 𝓡 2) (J := 𝓡 3)

theorem contMDiff_point : ContMDiff 𝓘(ℝ, Model) (𝓡 3) ∞ fun p : Source => p.2 := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd (I := 𝓡 2) (J := 𝓡 3)

theorem continuous_axis : Continuous fun p : Source => p.1 := contMDiff_axis.continuous

theorem continuous_point : Continuous fun p : Source => p.2 := contMDiff_point.continuous

/-- A map to `S² × S³` is smooth if its components are smooth. -/
theorem contMDiff_mk {X' H' X : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ X' H'} [TopologicalSpace X] [ChartedSpace H' X]
    {h : X → Source} (hf : ContMDiff J (𝓡 2) ∞ fun x => (h x).1)
    (hg : ContMDiff J (𝓡 3) ∞ fun x => (h x).2) : ContMDiff J 𝓘(ℝ, Model) ∞ h := by
  rw [modelWithCornersSelf_prod]
  exact hf.prodMk hg

attribute [local instance] finrank_real_complex_fact'

/-- The action of the circle on `S² × S³` is smooth. -/
instance contMDiffSMul_source : ContMDiffSMul (𝓡 1) 𝓘(ℝ, Model) ∞ Circle Source where
  contMDiff_smul := by
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
    have h1 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, Model)) (𝓡 2) ∞ fun q : Circle × Source => q.2.1 :=
      contMDiff_axis.comp contMDiff_snd
    have h2 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, Model)) (𝓡 3) ∞ fun q : Circle × Source => q.2.2 :=
      contMDiff_point.comp contMDiff_snd
    have h3 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, Model)) 𝓘(ℝ, ℂ) ∞
        fun q : Circle × Source => (q.1 : ℂ) :=
      (contMDiff_coe_sphere (n := 1) (E := ℂ)).comp contMDiff_fst
    have h4 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, Model)) (𝓡 3) ∞
        fun q : Circle × Source => (q.1 • q.2).2 :=
      ContMDiff.codRestrict_sphere (n := 3) (contDiff_rot.contMDiff.comp (h3.prodMk_space
        ((contMDiff_coe_sphere.comp h1).prodMk_space (contMDiff_coe_sphere.comp h2)))) _
    exact contMDiff_mk h1 h4

instance : ContinuousSMul Circle Source :=
  ContMDiffSMul.continuousSMul (I := 𝓡 1) (I' := 𝓘(ℝ, Model)) ∞

theorem isLocallySmooth_source : IsLocallySmooth Circle Source :=
  isLocallySmooth_of_contMDiffSMul (𝓡 1) 𝓘(ℝ, Model) Circle Source

/-! ### The tangential part -/

variable (n x) in
/-- The tangential part of a point as the vector `w - i (n × v)` of `ℂ³`. -/
def tangential (i : Fin 3) : ℂ := ⟨tang n x i, -turn n x i⟩

/-- The circle acts on the tangential part by multiplication. -/
theorem tangential_smul (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (i : Fin 3) :
    tangential n (rot z n x) i = z * tangential n x i := by
  let s := n 0 * x 1 + n 1 * x 2 + n 2 * x 3
  refine Complex.ext ?_ ?_ <;> fin_cases i <;>
    simp only [tangential, rot, tang, turn, axial, PiLp.toLp_apply, Matrix.cons_val,
      Complex.mul_re, Complex.mul_im, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination ((z.re - 1) * s * n 0) * hn
  · linear_combination ((z.re - 1) * s * n 1) * hn
  · linear_combination ((z.re - 1) * s * n 2) * hn
  · linear_combination (z.im * x 1) * hn
  · linear_combination (z.im * x 2) * hn
  · linear_combination (z.im * x 3) * hn

theorem axial_rot (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) : axial n (rot z n x) = axial n x := by
  let s := n 0 * x 1 + n 1 * x 2 + n 2 * x 3
  simp only [rot, tang, turn, axial, PiLp.toLp_apply, Matrix.cons_val]
  linear_combination (s * (1 - z.re)) * hn

/-- The tangential part is an isotropic vector. -/
theorem tangential_isotropic (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    tangential n x 0 ^ 2 + tangential n x 1 ^ 2 + tangential n x 2 ^ 2 = 0 := by
  let s := n 0 * x 1 + n 1 * x 2 + n 2 * x 3
  refine Complex.ext ?_ ?_ <;>
    simp only [tangential, tang, turn, axial, Matrix.cons_val, pow_two, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.zero_re, Complex.zero_im]
  · linear_combination (s ^ 2 - (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) * hn
  · ring

/-- `|x|² = a² + ⟨n, v⟩² + |w|²`. -/
theorem sum_tang_sq (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    x 0 ^ 2 + axial n x ^ 2 + (tang n x 0 ^ 2 + tang n x 1 ^ 2 + tang n x 2 ^ 2) =
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  simp only [tang, axial, Matrix.cons_val]
  linear_combination ((n 0 * x 1 + n 1 * x 2 + n 2 * x 3) ^ 2) * hn

/-- `|w|² n = w × (n × v)`. -/
theorem cross_tang_turn (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    (tang n x 0 ^ 2 + tang n x 1 ^ 2 + tang n x 2 ^ 2) * n 0 =
        tang n x 1 * turn n x 2 - tang n x 2 * turn n x 1 ∧
      (tang n x 0 ^ 2 + tang n x 1 ^ 2 + tang n x 2 ^ 2) * n 1 =
        tang n x 2 * turn n x 0 - tang n x 0 * turn n x 2 ∧
      (tang n x 0 ^ 2 + tang n x 1 ^ 2 + tang n x 2 ^ 2) * n 2 =
        tang n x 0 * turn n x 1 - tang n x 1 * turn n x 0 := by
  let s := n 0 * x 1 + n 1 * x 2 + n 2 * x 3
  simp only [tang, turn, axial, Matrix.cons_val]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (s ^ 2 * n 0 - s * x 1) * hn
  · linear_combination (s ^ 2 * n 1 - s * x 2) * hn
  · linear_combination (s ^ 2 * n 2 - s * x 3) * hn

/-- If the tangential part `w` is zero, the vector `v` is `⟨n, v⟩ n`. -/
theorem apply_succ_eq (i : Fin 3) : x i.succ = tang n x i + axial n x * n i := by
  fin_cases i <;> simp [tang]

theorem turn_eq_zero (h : tang n x = 0) : turn n x = 0 := by
  have h0 := apply_succ_eq (n := n) (x := x) 0
  have h1 := apply_succ_eq (n := n) (x := x) 1
  have h2 := apply_succ_eq (n := n) (x := x) 2
  rw [h, Pi.zero_apply, zero_add] at h0 h1 h2
  change x 1 = _ at h0
  change x 2 = _ at h1
  change x 3 = _ at h2
  ext i
  fin_cases i <;> simp [turn, h0, h1, h2] <;> ring

/-! ### The fixed set -/

theorem rot_eq_self (h : tang n x = 0) : rot z n x = x := by
  ext i
  fin_cases i <;> simp [rot, h, turn_eq_zero h]

/-- **The isotropy groups.** An element `c ≠ 1` of the circle fixes the point `(n, (a, v))` if and
only if the tangential part of `v` is zero. -/
theorem smul_eq_self_iff {c : Circle} (hc : c ≠ 1) (p : Source) :
    c • p = p ↔ tang p.1.1 p.2.1 = 0 := by
  refine ⟨fun h => ?_, fun h => Prod.ext rfl (Subtype.ext (rot_eq_self h))⟩
  have h1 : rot c p.1.1 p.2.1 = p.2.1 := congrArg (fun q : Source => q.2.1) h
  funext i
  have h2 := tangential_smul (z := c) (x := p.2.1) (axis_sq p.1.2) i
  rw [h1] at h2
  have h3 : ((c : ℂ) - 1) * tangential p.1.1 p.2.1 i = 0 := by rw [sub_mul, one_mul, ← h2, sub_self]
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact (hc (Circle.coe_eq_one.1 (sub_eq_zero.1 h4))).elim
  · exact congrArg Complex.re h4

theorem exists_ne_one : ∃ c : Circle, c ≠ 1 := ⟨-1, fun h => by
  have := congrArg (fun c : Circle => (c : ℂ).re) h
  norm_num at this⟩

theorem mem_fixed_top_iff (p : Source) :
    p ∈ fixedSubMulAction (⊤ : Subgroup Circle) Source ↔ tang p.1.1 p.2.1 = 0 := by
  obtain ⟨c, hc⟩ := exists_ne_one
  refine ⟨fun h => (smul_eq_self_iff hc p).1 (h c (Subgroup.mem_top c)), fun h c' _ => ?_⟩
  exact Prod.ext rfl (Subtype.ext (rot_eq_self h))

/-- The action is semi-free. -/
theorem stabilizer_eq (p : Source) :
    stabilizer Circle p = ⊥ ∨ stabilizer Circle p = ⊤ := by
  by_cases h : tang p.1.1 p.2.1 = 0
  · exact .inr ((Subgroup.eq_top_iff' _).2 fun c =>
      (mem_fixed_top_iff p).2 h c (Subgroup.mem_top c))
  · refine .inl ((Subgroup.eq_bot_iff_forall _).2 fun c hc => ?_)
    by_contra hc1
    exact h ((smul_eq_self_iff hc1 p).1 (mem_stabilizer_iff.1 hc))

/-- **The fixed set** is homeomorphic to `S² × S¹`: it consists of the points `(n, (a, b n))` with
`a² + b² = 1`. -/
def fixedHomeomorph : fixedSubMulAction (⊤ : Subgroup Circle) Source ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 where
  toFun p := (p.1.1, ⟨!₂[p.1.2.1 0, axial p.1.1.1 p.1.2.1], mem_sphere_of_sum_sq (by
    have h := sum_tang_sq (x := p.1.2.1) (axis_sq p.1.1.2)
    rw [(mem_fixed_top_iff p.1).1 p.2, point_sq p.1.2.2] at h
    simpa [Fin.sum_univ_two] using h)⟩)
  invFun q := ⟨(q.1, ⟨!₂[q.2.1 0, q.2.1 1 * q.1.1 0, q.2.1 1 * q.1.1 1, q.2.1 1 * q.1.1 2],
    mem_sphere_of_sum_sq (by
      have h1 := axis_sq q.1.2
      have h2 := sum_sq_eq_one q.2.2
      rw [Fin.sum_univ_two] at h2
      simp only [Fin.sum_univ_four, Matrix.cons_val]
      linear_combination h2 + q.2.1 1 ^ 2 * h1)⟩), (mem_fixed_top_iff _).2 (by
      have h1 := axis_sq q.1.2
      funext i
      fin_cases i <;> simp only [tang, axial, Matrix.cons_val, Pi.zero_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · linear_combination (-q.2.1 1 * q.1.1 0) * h1
      · linear_combination (-q.2.1 1 * q.1.1 1) * h1
      · linear_combination (-q.2.1 1 * q.1.1 2) * h1)⟩
  left_inv p := by
    have h := (mem_fixed_top_iff p.1).1 p.2
    refine Subtype.ext (Prod.ext rfl (Subtype.ext (PiLp.ext fun i => ?_)))
    have h1 (i : Fin 3) := apply_succ_eq (n := p.1.1.1) (x := p.1.2.1) i
    rw [h] at h1
    simp only [Pi.zero_apply, zero_add] at h1
    refine Fin.cases rfl (fun i => Eq.trans ?_ (h1 i).symm) i
    fin_cases i <;> rfl
  right_inv q := by
    refine Prod.ext rfl (Subtype.ext (PiLp.ext fun i => ?_))
    fin_cases i
    · rfl
    · simp only [axial, Matrix.cons_val, Fin.mk_one]
      linear_combination q.2.1 1 * axis_sq q.1.2
  continuous_toFun := by
    refine (continuous_axis.comp continuous_subtype_val).prodMk (Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _)
    have h1 : Continuous fun p : fixedSubMulAction (⊤ : Subgroup Circle) Source => p.1.1.1 :=
      continuous_subtype_val.comp (continuous_axis.comp continuous_subtype_val)
    have h2 : Continuous fun p : fixedSubMulAction (⊤ : Subgroup Circle) Source => p.1.2.1 :=
      continuous_subtype_val.comp (continuous_point.comp continuous_subtype_val)
    have h3 (j : Fin 3) := (PiLp.continuous_apply 2 _ j).comp h1
    have h4 (j : Fin 4) := (PiLp.continuous_apply 2 _ j).comp h2
    fin_cases i
    · exact h4 0
    · exact (((h3 0).mul (h4 1)).add ((h3 1).mul (h4 2))).add ((h3 2).mul (h4 3))
  continuous_invFun := by
    refine (continuous_fst.prodMk (Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _)).subtype_mk _
    fin_cases i <;> simp <;> fun_prop

theorem connectedSpace_fixed :
    ConnectedSpace (fixedSubMulAction (⊤ : Subgroup Circle) Source) := by
  have h1 : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  have h2 : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  exact fixedHomeomorph.symm.surjective.connectedSpace fixedHomeomorph.symm.continuous

/-- The fixed set has dimension three. -/
theorem coveringDim_fixed :
    coveringDim (fixedSubMulAction (⊤ : Subgroup Circle) Source) = (3 : ℕ) := by
  rw [fixedHomeomorph.coveringDim_congr]
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    prodChartedSpace (EuclideanSpace ℝ (Fin 2)) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (EuclideanSpace ℝ (Fin 1)) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    connectedSpace_fixed.toNonempty.map fixedHomeomorph
  rw [coveringDim_eq_of_chartedSpace
    (E := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)), finrank_prod,
    finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]

end TopComb.TangentRotation
