module

public import TopComb.Hedetniemi.KU.FixedDegree
public import Mathlib.Analysis.Complex.Isometry

/-!
# Divisibility of fixed point degrees by complex K-theory

The degrees on the fixed circles of the equivariant maps `S^{1+nσ} → S^{1+Kσ}` are the elements of
the group `nullDegrees n K` (`fixedCircleDegree_mem_nullDegrees`). For `K ≥ 1` this group contains
`2 ^ a` if `n = K + a`, by the iterates of the quadratic map
`ℂ × ℂ → ℂ × ℝ`, `(u, c) ↦ (u² + c², Im(c̄ u))`, which is odd in `c` and has no nontrivial zero
(`exists_quadraticMap`). Hence the greatest common divisor of `2 ^ a` and the degree of an
equivariant map `S^{1+(K+a)σ} → S^{1+Kσ}` is again such a degree.

* `landweberDivisibility_iff`: the degrees are divisible by `2 ^ ν` if and only if there are no
  families of nullhomotopies of the map of degree `2 ^ r` for all `r < ν`.
* `landweberDivisibility_two_mul_add_two`: for `a = 2r + 2` the degrees are divisible by
  `2 ^ (r + 1)`. This is the part of the theorem of Landweber that complex K-theory detects.
-/

@[expose] public section

noncomputable section
open Set hiding inclusion
open Metric Topology
open scoped unitInterval ComplexConjugate
open TopComb.Hedetniemi.Height
open TauCeti.EuclideanSpace (sphereHomeomorphCircle)

namespace TopComb.Hedetniemi.NullFamily

section Rotation
variable {n K : ℕ}

theorem planeIsometry_mem (A : Height.V ≃ₗᵢ[ℝ] Height.V) (x : ModelSphere K) :
    (A x.val.1, x.val.2) ∈ Metric.sphere (0 : Height.V × Height.W K) 1 := by
  have hx := mem_sphere_zero_iff_norm.mp x.2
  rw [mem_sphere_zero_iff_norm, Prod.norm_def, LinearIsometryEquiv.norm_map]
  exact hx

/-- The linear isometry of the model sphere given by an isometry of the plane of the trivial
coordinates. -/
def planeIsometry (A : Height.V ≃ₗᵢ[ℝ] Height.V) : C(ModelSphere K, ModelSphere K) :=
  ⟨fun x => ⟨(A x.val.1, x.val.2), planeIsometry_mem A x⟩,
    ((A.continuous.comp continuous_subtype_val.fst).prodMk
      continuous_subtype_val.snd).subtype_mk _⟩

/-- A self-map of the fixed circle becomes based after a rotation of the plane. -/
theorem exists_rotation_based (g : C(FixedCircle, FixedCircle)) :
    ∃ (A : Height.V ≃ₗᵢ[ℝ] Height.V) (b : C(FixedCircle, FixedCircle)), b circlePt = circlePt ∧
      fixedCircleDegree b = fixedCircleDegree g ∧ ∀ x, A (g x).val = (b x).val := by
  let ρ : Circle := (sphereHomeomorphCircle (g circlePt))⁻¹
  have hb : ∀ x, sphereHomeomorphCircle (ofCircleMap (ContinuousMap.const Circle ρ *
      toCircleMap g) x) = ρ * sphereHomeomorphCircle (g x) := by
    intro x
    change sphereHomeomorphCircle (sphereHomeomorphCircle.symm (ρ * sphereHomeomorphCircle
      (g (sphereHomeomorphCircle.symm (sphereHomeomorphCircle x))))) = _
    rw [Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
  refine ⟨(planeCoord.trans (rotation ρ)).trans planeCoord.symm,
    ofCircleMap (ContinuousMap.const Circle ρ * toCircleMap g), ?_,
    fixedCircleDegree_mul_left ρ g, fun x => ?_⟩
  · apply sphereHomeomorphCircle.injective
    rw [hb, inv_mul_cancel, sphereHomeomorphCircle_circlePt]
  · apply planeCoord.injective
    have h1 := congrArg Subtype.val (hb x)
    rw [Circle.coe_mul, TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_apply,
      TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_apply] at h1
    refine Eq.trans ?_ h1.symm
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply, rotation_apply]

theorem continuous_contract_comp {X : Type} [TopologicalSpace X] (p : FixedCircle)
    {h : X → Metric.sphere (0 : Height.W n) 1 × FixedCircle × I} (hh : Continuous h) :
    Continuous fun q => Height.contract p (h q).2.1 (h q).1 (h q).2.2 :=
  (contract_continuous p).comp hh

theorem continuous_contractMap (n : ℕ) :
    Continuous fun q : FixedCircle × (I × Metric.sphere (0 : Height.W n) 1) =>
      contract circlePt q.1 q.2.2 q.2.1 := by
  have h := continuous_contract_comp (n := n) circlePt
    (h := fun q : FixedCircle × (I × Metric.sphere (0 : Height.W n) 1) => (q.2.2, (q.1, q.2.1)))
    (by fun_prop)
  dsimp only at h
  exact h

/-- The family `contract` of nullhomotopies as one map. -/
def contractMap (n : ℕ) :
    C(FixedCircle × (I × Metric.sphere (0 : Height.W n) 1), ModelSphere n) :=
  ⟨fun q => contract circlePt q.1 q.2.2 q.2.1, continuous_contractMap n⟩

/-- The degree on the fixed circles of an equivariant map of model spheres is the degree of a based
map with an odd family of nullhomotopies. -/
theorem fixedCircleDegree_mem_nullDegrees (f : C(ModelSphere n, ModelSphere K))
    (hf : ∀ x, f (reflect x) = reflect (f x)) (g : C(FixedCircle, FixedCircle))
    (hg : ∀ x, f (inclusion x) = inclusion (g x)) : fixedCircleDegree g ∈ nullDegrees n K := by
  obtain ⟨A, b, hbp, hbd, hA'⟩ := exists_rotation_based g
  have hA : ∀ x, planeIsometry A (inclusion (k := K) (g x)) = inclusion (b x) := fun x =>
    Subtype.ext (Prod.ext (hA' x) rfl)
  have hG : ∀ x t z, ((planeIsometry A).comp (f.comp (contractMap n))) (x, (t, z)) =
      planeIsometry A (f (contract circlePt x z t)) := fun _ _ _ => rfl
  have hrefl : ∀ y : ModelSphere K, planeIsometry A (reflect y) = reflect (planeIsometry A y) :=
    fun _ => rfl
  refine mem_nullDegrees.mpr ⟨b, hbp, hbd, ?_⟩
  refine hasOddFamily_of_map ((planeIsometry A).comp (f.comp (contractMap n))) ?_ ?_ ?_ ?_
  · intro x z
    rw [hG, contract_zero, hg, hA]
  · intro x z
    rw [hG, contract_one, hg, hA, hbp]
  · intro t z
    rw [hG, contract_basepoint, hg, hA, hbp]
  · intro x t z
    rw [hG, hG, contract_neg, hf, hrefl]

end Rotation

section Quadratic

/-- The quadratic map `ℂ × (ℂ × ℝ^q) → ℂ × (ℝ × ℝ^q)`,
`(u, c, y) ↦ (u² + c², Im(c̄ u), y)`. -/
def quadraticVector {q : ℕ} (u c : ℂ) (y : Height.W q) : ℂ × (ℝ × Height.W q) :=
  (u ^ 2 + c ^ 2, ((conj c * u).im, y))

theorem quadraticVector_eq_zero {q : ℕ} {u c : ℂ} {y : Height.W q}
    (h : quadraticVector u c y = 0) : u = 0 ∧ c = 0 ∧ y = 0 := by
  have h1 : u ^ 2 + c ^ 2 = 0 := congrArg Prod.fst h
  have h2 : (conj c * u).im = 0 := congrArg (fun p => p.2.1) h
  have h3 : y = 0 := congrArg (fun p => p.2.2) h
  have hf : (u - Complex.I * c) * (u + Complex.I * c) = 0 := by
    linear_combination h1 - c ^ 2 * Complex.I_sq
  have hc : c = 0 := by
    have hn : ∀ s : ℝ, (conj c * ((s : ℂ) * (Complex.I * c))).im = s * Complex.normSq c := by
      intro s
      simp [Complex.normSq_apply]
      ring
    refine Complex.normSq_eq_zero.mp ?_
    rcases mul_eq_zero.mp hf with h | h
    · have := hn 1
      rw [Complex.ofReal_one, one_mul, ← sub_eq_zero.mp h, h2] at this
      linarith
    · have := hn (-1)
      rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← eq_neg_of_add_eq_zero_left h,
        h2] at this
      linarith
  subst c
  refine ⟨?_, rfl, h3⟩
  simpa using h1

/-- For `q ≥ 0` there is an equivariant map `S^{1+(q+2)σ} → S^{1+(q+1)σ}` that restricts to the
squaring map of the fixed circles. -/
theorem exists_quadraticMap (q : ℕ) :
    ∃ f : C(ModelSphere (q + 1 + 1), ModelSphere (q + 1)),
      (∀ x, f (reflect x) = reflect (f x)) ∧
      ∀ x, f (inclusion x) = inclusion (circleSquare x) := by
  let T : Height.W (q + 1 + 1) ≃L[ℝ] (ℂ × Height.W q) :=
    (LinearEquiv.ofFinrankEq _ _ (by
      simp [Height.W, Complex.finrank_real_complex]; omega)).toContinuousLinearEquiv
  let T' : (ℝ × Height.W q) ≃L[ℝ] Height.W (q + 1) :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [Height.W]; omega)).toContinuousLinearEquiv
  let Q : Height.V × Height.W (q + 1 + 1) → Height.V × Height.W (q + 1) := fun x =>
    let v := quadraticVector (planeCoord x.1) (T x.2).1 (T x.2).2
    (planeCoord.symm v.1, T' v.2)
  have hQ : Continuous Q := by
    have hu : Continuous fun x : Height.V × Height.W (q + 1 + 1) => planeCoord x.1 :=
      planeCoord.continuous.comp continuous_fst
    have hT : Continuous fun x : Height.V × Height.W (q + 1 + 1) => T x.2 :=
      T.continuous.comp continuous_snd
    exact (planeCoord.symm.continuous.comp ((hu.pow 2).add (hT.fst.pow 2))).prodMk
      (T'.continuous.comp ((Complex.continuous_im.comp
        ((Complex.continuous_conj.comp hT.fst).mul hu)).prodMk hT.snd))
  have h0 : ∀ x : ModelSphere (q + 1 + 1), Q x.val ≠ 0 := by
    intro x hx
    have h1 := planeCoord.symm.injective ((congrArg Prod.fst hx).trans (map_zero _).symm)
    have h2 := T'.injective ((congrArg Prod.snd hx).trans (map_zero _).symm)
    obtain ⟨hu, hc, hy⟩ := quadraticVector_eq_zero (Prod.ext h1 h2)
    refine unitSphere_val_ne_zero x (Prod.ext ?_ ?_)
    · exact planeCoord.injective (hu.trans (map_zero _).symm)
    · exact T.injective ((Prod.ext hc hy : T x.val.2 = 0).trans (map_zero _).symm)
  refine ⟨normalizedFamily (fun x : ModelSphere (q + 1 + 1) => Q x.val)
    (hQ.comp continuous_subtype_val) h0, fun x => ?_, fun x => ?_⟩
  · have hr : Q (reflect x).val = ((Q x.val).1, -(Q x.val).2) := by
      change (planeCoord.symm (_ ^ 2 + (T (-x.val.2)).1 ^ 2),
        T' ((conj (T (-x.val.2)).1 * _).im, (T (-x.val.2)).2)) = _
      rw [map_neg]
      refine Prod.ext ?_ ?_
      · change planeCoord.symm (_ + (-(T x.val.2).1) ^ 2) = _
        rw [neg_pow_two]
        rfl
      · change T' ((conj (-(T x.val.2).1) * _).im, -(T x.val.2).2) = -T' _
        rw [← map_neg]
        congr 1
        refine Prod.ext ?_ rfl
        change (conj (-(T x.val.2).1) * planeCoord x.val.1).im =
          -(conj (T x.val.2).1 * planeCoord x.val.1).im
        rw [map_neg, neg_mul, Complex.neg_im]
    apply Subtype.ext
    change NormedSpace.normalize (Q (reflect x).val) = ((NormedSpace.normalize (Q x.val)).1,
      -(NormedSpace.normalize (Q x.val)).2)
    rw [hr]
    simp only [NormedSpace.normalize, Prod.norm_def, norm_neg, Prod.smul_mk, smul_neg,
      Prod.smul_fst, Prod.smul_snd]
  · have hs : Q (inclusion x).val = (inclusion (k := q + 1) (circleSquare x)).val := by
      change (planeCoord.symm (planeCoord x.val ^ 2 + (T 0).1 ^ 2),
        T' ((conj (T 0).1 * planeCoord x.val).im, (T 0).2)) = ((circleSquare x).val, 0)
      have h2 : planeCoord x.val ^ 2 = planeCoord (circleSquare x).val := by
        have h3 := congrArg Subtype.val (iterateCircle_square 1 x)
        rw [pow_one, Circle.coe_pow, TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_apply,
          TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_apply] at h3
        exact h3.symm
      rw [map_zero, h2]
      refine Prod.ext ?_ ?_
      · change planeCoord.symm (planeCoord (circleSquare x).val + (0 : ℂ) ^ 2) = _
        rw [zero_pow two_ne_zero, add_zero, LinearIsometryEquiv.symm_apply_apply]
      · change T' ((conj (0 : ℂ) * planeCoord x.val).im, 0) = 0
        rw [map_zero, zero_mul, Complex.zero_im]
        exact map_zero T'
    apply Subtype.ext
    change NormedSpace.normalize (Q (inclusion x).val) = _
    rw [hs, NormedSpace.normalize, norm_eq_of_mem_sphere, inv_one, one_smul]

/-- There is an equivariant map `S^{1+(q+1+a)σ} → S^{1+(q+1)σ}` of degree `2 ^ a` on the fixed
circles. -/
theorem exists_iterated_quadraticMap (q a : ℕ) :
    ∃ f : C(ModelSphere (q + 1 + a), ModelSphere (q + 1)),
      (∀ x, f (reflect x) = reflect (f x)) ∧
      ∀ x, f (inclusion x) = inclusion (iterateCircle circleSquare a x) := by
  induction a with
  | zero => exact ⟨ContinuousMap.id _, fun _ => rfl, fun _ => rfl⟩
  | succ a ih =>
    obtain ⟨f, hf, hfi⟩ := ih
    have h : ∃ g : C(ModelSphere (q + 1 + a + 1), ModelSphere (q + 1 + a)),
        (∀ x, g (reflect x) = reflect (g x)) ∧
        ∀ x, g (inclusion x) = inclusion (circleSquare x) := by
      have := exists_quadraticMap (q + a)
      rwa [show q + a + 1 = q + 1 + a by omega] at this
    obtain ⟨g, hg, hgi⟩ := h
    refine ⟨f.comp g, fun x => ?_, fun x => ?_⟩
    · rw [ContinuousMap.comp_apply, hg, hf]
      rfl
    · rw [ContinuousMap.comp_apply, hgi, hfi]
      rfl

theorem two_pow_mem_nullDegrees (q a : ℕ) : (2 : ℤ) ^ a ∈ nullDegrees (q + 1 + a) (q + 1) := by
  obtain ⟨f, hf, hfi⟩ := exists_iterated_quadraticMap q a
  rw [← fixedCircleDegree_iterateCircle_square]
  exact fixedCircleDegree_mem_nullDegrees f hf _ hfi

end Quadratic

theorem nullDegrees_le_succ (n K : ℕ) : nullDegrees n K ≤ nullDegrees (n + 1) (K + 1) := by
  rintro _ ⟨b, hb, rfl, f, hf⟩
  obtain ⟨g, hg⟩ := exists_suspension (Height.W n) hb f hf
  let e : Height.W (n + 1) ≃L[ℝ] (Height.W n × ℝ) :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [Height.W])).toContinuousLinearEquiv
  refine ⟨b, hb, rfl, g.comp (sphereTransport e), fun z => ?_⟩
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ← hg]
  exact congrArg g (sphereTransport_neg e z)

end TopComb.Hedetniemi.NullFamily

namespace TopComb.Hedetniemi
open NullFamily

/-- If there are no families of nullhomotopies of the map of degree `2 ^ r` for all `r < ν`, then
the fixed point degrees of all equivariant maps `S^{1+(q+a)σ} → S^{1+qσ}` are divisible by
`2 ^ ν`. -/
theorem landweberDivisibility_of_nullFamilyObstruction {a ν : ℕ}
    (h : ∀ r < ν, NullFamilyObstruction r a) : LandweberDivisibility a ν := by
  intro q f hf g hg
  set d := fixedCircleDegree g with hd
  have h1 : d ∈ nullDegrees (q + 1 + a) (q + 1) := by
    have h := nullDegrees_le_succ _ _ (fixedCircleDegree_mem_nullDegrees f hf g hg)
    rwa [show q + a + 1 = q + 1 + a by omega] at h
  have h2 := two_pow_mem_nullDegrees q a
  have h3 : (Int.gcd d (2 ^ a) : ℤ) ∈ nullDegrees (q + 1 + a) (q + 1) := by
    rw [Int.gcd_eq_gcd_ab, mul_comm d, mul_comm (2 ^ a : ℤ), ← smul_eq_mul, ← smul_eq_mul]
    exact add_mem (zsmul_mem h1 _) (zsmul_mem h2 _)
  have h4 : Int.gcd d (2 ^ a) ∣ 2 ^ a := by
    have := Int.gcd_dvd_right d (2 ^ a)
    exact_mod_cast this
  obtain ⟨s, -, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h4
  have h5 : (2 : ℤ) ^ s ∣ d := by
    have := Int.gcd_dvd_left d (2 ^ a)
    rw [hs] at this
    exact_mod_cast this
  by_cases hsν : s < ν
  · refine absurd (exists_family_of_mem_nullDegrees (iterateCircle_square_circlePt s) ?_)
      (h s hsν (q + 1))
    rw [fixedCircleDegree_iterateCircle_square]
    rw [hs] at h3
    exact_mod_cast h3
  · exact (pow_dvd_pow 2 (not_lt.mp hsν)).trans h5

/-- The fixed point degrees of all equivariant maps `S^{1+(q+a)σ} → S^{1+qσ}` are divisible by
`2 ^ ν` if and only if for all `r < ν` there are no families of nullhomotopies of the map of degree
`2 ^ r` over spheres of dimension `K + a - 1`. -/
theorem landweberDivisibility_iff {a ν : ℕ} :
    LandweberDivisibility a ν ↔ ∀ r < ν, NullFamilyObstruction r a :=
  ⟨fun h _ hr => h.nullFamilyObstruction hr, landweberDivisibility_of_nullFamilyObstruction⟩

/-- The fixed point degrees of all equivariant maps `S^{1+(q+2r+2)σ} → S^{1+qσ}` are divisible by
`2 ^ (r + 1)`. The theorem of Landweber gives a larger exponent for most `r`. -/
theorem landweberDivisibility_two_mul_add_two (r : ℕ) :
    LandweberDivisibility (2 * r + 2) (r + 1) :=
  landweberDivisibility_of_nullFamilyObstruction fun s hs =>
    (nullFamilyObstruction_two_mul_add_two s).mono (by omega)

end TopComb.Hedetniemi
