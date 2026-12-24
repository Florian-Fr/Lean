module

public import TopComb.CechBorel.CayleyPlane.MoufangAction
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The cyclic permutation of the triples with product `1`

Let `A` be one of the algebras of the complex numbers, the quaternions and the Cayley numbers, with
unit sphere `Sⁿ`, `n = 1, 3, 7`. The space of the triples `(x, y, z)` of elements of `Sⁿ` with
`(xy)z = 1` is homeomorphic to `Sⁿ × Sⁿ` by `(x, y, z) ↦ (x, y)`, since `z` is the conjugate of
`xy`. It is invariant under the permutation `(x, y, z) ↦ (z, x, y)`, which defines an action of
`ℤ₃`, and the fixed point set `{x ∈ Sⁿ | x³ = 1}` is the disjoint union of a point and a sphere
`Sⁿ⁻¹` (Bredon, *Introduction to Compact Transformation Groups*, Section VII.9, p. 420).

The proofs use the properties of the product collected in `TopComb.KTheory.IsUnitalProduct`.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti
open scoped Quaternion InnerProductSpace Manifold ContDiff

namespace TopComb.KTheory

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [Mul A] [One A]

/-- The conjugate `x̄ = 2 (x · 1) 1 - x`. -/
def conjugate (x : A) : A := (2 * ⟪x, 1⟫_ℝ) • (1 : A) - x

variable (A) in
/-- The properties of the products of the complex numbers, the quaternions and the Cayley numbers
which are used in this file: smoothness, `|xy| = |x| |y|`, a unit of norm `1`, and
`x̄(xy) = |x|² y = (yx)x̄`. -/
structure IsUnitalProduct : Prop where
  contDiff_mul : ContDiff ℝ ∞ fun q : A × A => q.1 * q.2
  norm_mul : ∀ x y : A, ‖x * y‖ = ‖x‖ * ‖y‖
  norm_one : ‖(1 : A)‖ = 1
  one_mul : ∀ x : A, 1 * x = x
  mul_one : ∀ x : A, x * 1 = x
  mul_self : ∀ x : A, x * x = (2 * ⟪x, 1⟫_ℝ) • x - ‖x‖ ^ 2 • (1 : A)
  conjugate_mul : ∀ x y : A, conjugate x * (x * y) = ‖x‖ ^ 2 • y
  mul_conjugate : ∀ x y : A, (y * x) * conjugate x = ‖x‖ ^ 2 • y

variable (A) in
/-- The triples `(x, y, z)` of unit vectors with `(xy)z = 1` (Bredon, *Introduction to Compact
Transformation Groups*, p. 420). -/
def UnitTriples : Type :=
  {t : A × A × A // ‖t.1‖ = 1 ∧ ‖t.2.1‖ = 1 ∧ ‖t.2.2‖ = 1 ∧ (t.1 * t.2.1) * t.2.2 = 1}

instance : TopologicalSpace (UnitTriples A) := inferInstanceAs (TopologicalSpace (Subtype _))

namespace IsUnitalProduct

variable (hA : IsUnitalProduct A)

include hA

theorem inner_one_one : ⟪(1 : A), 1⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, hA.norm_one, one_pow]

theorem norm_conjugate (x : A) : ‖conjugate x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), conjugate, norm_sub_sq_real, norm_smul,
    hA.norm_one, real_inner_smul_left, real_inner_comm, _root_.mul_one, Real.norm_eq_abs, sq_abs]
  ring

theorem conjugate_conjugate (x : A) : conjugate (conjugate x) = x := by
  have h : ⟪conjugate x, 1⟫_ℝ = ⟪x, 1⟫_ℝ := by
    rw [conjugate, inner_sub_left, real_inner_smul_left, hA.inner_one_one]
    ring
  rw [conjugate, h, conjugate, sub_sub_cancel]

/-- For unit vectors, `(xy)z = 1` exactly when `z` is the conjugate of `xy`. -/
theorem mul_eq_one_iff {w z : A} (hw : ‖w‖ = 1) : w * z = 1 ↔ z = conjugate w := by
  constructor
  · intro h
    have h1 := hA.conjugate_mul w z
    rwa [h, hA.mul_one, hw, one_pow, one_smul, eq_comm] at h1
  · rintro rfl
    have h1 := hA.mul_conjugate w 1
    rwa [hA.one_mul, hw, one_pow, one_smul] at h1

/-- The triples with product `1` are invariant under the cyclic permutation. -/
theorem mul_mul_eq_one_cyclic {x y z : A} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : (x * y) * z = 1) :
    (z * x) * y = 1 := by
  have hw : ‖x * y‖ = 1 := by rw [hA.norm_mul, hx, hy, _root_.one_mul]
  have hz := (hA.mul_eq_one_iff hw).1 h
  have h1 := hA.mul_conjugate y x
  rw [hy, one_pow, one_smul] at h1
  have h2 := hA.conjugate_mul (x * y) (conjugate y)
  rw [h1, hw, one_pow, one_smul, ← hz] at h2
  have h3 : ‖conjugate y‖ = 1 := (hA.norm_conjugate y).trans hy
  rw [h2]
  exact (hA.mul_eq_one_iff h3).2 (hA.conjugate_conjugate y).symm

/-- For unit vectors with `(xy)z = 1` also `x(yz) = 1` and `z(xy) = 1`. -/
theorem mul_mul_eq_one_assoc {x y z : A} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (h : (x * y) * z = 1) : x * (y * z) = 1 ∧ z * (x * y) = 1 := by
  have key {u v : A} (hu : ‖u‖ = 1) (h : u * v = 1) : v * u = 1 := by
    have h1 := hA.conjugate_mul u 1
    rwa [hA.mul_one, hu, one_pow, one_smul, ← (hA.mul_eq_one_iff hu).1 h] at h1
  have n (u v : A) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖u * v‖ = 1 := by
    rw [hA.norm_mul, hu, hv, _root_.one_mul]
  exact ⟨key (n y z hy hz)
    (hA.mul_mul_eq_one_cyclic hz hx (hA.mul_mul_eq_one_cyclic hx hy h)), key (n x y hx hy) h⟩

omit [Mul A] hA in
theorem continuous_conjugate : Continuous (conjugate : A → A) := by
  unfold conjugate
  fun_prop

/-- **The space of the triples is `Sⁿ × Sⁿ`**, by `(x, y, z) ↦ (x, y)`. -/
def triplesHomeomorph : UnitTriples A ≃ₜ sphere (0 : A) 1 × sphere (0 : A) 1 where
  toFun t := (⟨t.1.1, mem_sphere_zero_iff_norm.2 t.2.1⟩,
    ⟨t.1.2.1, mem_sphere_zero_iff_norm.2 t.2.2.1⟩)
  invFun q := ⟨(q.1, q.2, conjugate (q.1.1 * q.2.1)), by
    have hx := mem_sphere_zero_iff_norm.1 q.1.2
    have hy := mem_sphere_zero_iff_norm.1 q.2.2
    have hw : ‖q.1.1 * q.2.1‖ = 1 := by rw [hA.norm_mul, hx, hy, _root_.one_mul]
    exact ⟨hx, hy, (hA.norm_conjugate _).trans hw, (hA.mul_eq_one_iff hw).2 rfl⟩⟩
  left_inv t := Subtype.ext (Prod.ext rfl (Prod.ext rfl ((hA.mul_eq_one_iff (by
    rw [hA.norm_mul, t.2.1, t.2.2.1, _root_.one_mul])).1 t.2.2.2.2).symm))
  right_inv _ := rfl
  continuous_toFun := by
    have h : Continuous (Subtype.val : UnitTriples A → A × A × A) := continuous_subtype_val
    have h1 : Continuous fun t : UnitTriples A => t.1.1 := continuous_fst.comp h
    have h2 : Continuous fun t : UnitTriples A => t.1.2.1 :=
      continuous_fst.comp (continuous_snd.comp h)
    exact (h1.subtype_mk _).prodMk (h2.subtype_mk _)
  continuous_invFun := by
    have h1 : Continuous fun q : sphere (0 : A) 1 × sphere (0 : A) 1 => (q.1.1, q.2.1) := by
      fun_prop
    have h2 : Continuous fun q : sphere (0 : A) 1 × sphere (0 : A) 1 =>
        (q.1.1, q.2.1, conjugate (q.1.1 * q.2.1)) :=
      h1.fst.prodMk (h1.snd.prodMk
        (continuous_conjugate.comp (hA.contDiff_mul.continuous.comp h1)))
    exact h2.subtype_mk _

/-- **The cyclic permutation** `(x, y, z) ↦ (z, x, y)` of the triples with product `1`. -/
def cyclicPermutation : UnitTriples A ≃ₜ UnitTriples A where
  toFun t := ⟨(t.1.2.2, t.1.1, t.1.2.1), t.2.2.2.1, t.2.1, t.2.2.1,
    hA.mul_mul_eq_one_cyclic t.2.1 t.2.2.1 t.2.2.2.2⟩
  invFun t := ⟨(t.1.2.1, t.1.2.2, t.1.1), t.2.2.1, t.2.2.2.1, t.2.1,
    hA.mul_mul_eq_one_cyclic t.2.2.2.1 t.2.1
      (hA.mul_mul_eq_one_cyclic t.2.1 t.2.2.1 t.2.2.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have h : Continuous (Subtype.val : UnitTriples A → A × A × A) := continuous_subtype_val
    exact Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := by
    have h : Continuous (Subtype.val : UnitTriples A → A × A × A) := continuous_subtype_val
    exact Continuous.subtype_mk (by fun_prop) _

theorem cyclicPermutation_pow : hA.cyclicPermutation ^ 3 = 1 := rfl

/-- **The action of `ℤ₃` on the triples** by the powers of the cyclic permutation. -/
@[instance_reducible]
def triplesAction : MulAction (Multiplicative (ZMod 3)) (UnitTriples A) :=
  MulAction.compHom _ (cyclicHom hA.cyclicPermutation hA.cyclicPermutation_pow)

/-- The generator of `ℤ₃` acts as the cyclic permutation. -/
theorem triplesAction_generator (t : UnitTriples A) :
    letI := hA.triplesAction
    (Multiplicative.ofAdd (1 : ZMod 3) • t : UnitTriples A) = hA.cyclicPermutation t := by
  have h := cyclicHom_natCast hA.cyclicPermutation hA.cyclicPermutation_pow 1
  rw [pow_one, Nat.cast_one] at h
  exact congrArg (fun f : UnitTriples A ≃ₜ UnitTriples A => f t) h

theorem continuousConstSMul_triplesAction :
    letI := hA.triplesAction
    ContinuousConstSMul (Multiplicative (ZMod 3)) (UnitTriples A) := by
  let := hA.triplesAction
  exact ⟨fun g => (cyclicHom hA.cyclicPermutation hA.cyclicPermutation_pow g).continuous⟩

/-- An element of the group acts as a power of the cyclic permutation. -/
theorem exists_smul_eq_pow (g : Multiplicative (ZMod 3)) : ∃ k : ℕ, ∀ t : UnitTriples A,
    letI := hA.triplesAction
    (g • t : UnitTriples A) = (hA.cyclicPermutation ^ k) t := by
  obtain ⟨k, rfl⟩ := exists_eq_natCast g
  exact ⟨k, fun t => congrArg (fun f : UnitTriples A ≃ₜ UnitTriples A => f t)
    (cyclicHom_natCast hA.cyclicPermutation hA.cyclicPermutation_pow k)⟩

/-! ### The fixed point set -/

theorem mem_fixedPoints_triples_iff (t : UnitTriples A) :
    letI := hA.triplesAction
    t ∈ MulAction.fixedPoints (Multiplicative (ZMod 3)) (UnitTriples A) ↔
      hA.cyclicPermutation t = t := by
  let := hA.triplesAction
  refine ⟨fun h => (hA.triplesAction_generator t).symm.trans (h _), fun h g => ?_⟩
  obtain ⟨k, hk⟩ := hA.exists_smul_eq_pow g
  refine (hk t).trans ?_
  clear hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ]
    exact (congrArg (hA.cyclicPermutation ^ k) h).trans ih

/-- **The solutions of `x³ = 1`** in the unit sphere are `1` and the unit vectors `x` with
`x · 1 = -1/2`. -/
theorem mul_mul_self_eq_one_iff {x : A} (hx : ‖x‖ = 1) :
    (x * x) * x = 1 ↔ x = 1 ∨ ⟪x, 1⟫_ℝ = -(1 / 2) := by
  have hw : ‖x * x‖ = 1 := by rw [hA.norm_mul, hx, _root_.one_mul]
  have h1 : x * x = (2 * ⟪x, 1⟫_ℝ) • x - (1 : A) := by
    rw [hA.mul_self, hx, one_pow, one_smul]
  have h2 : (x * x) * x = 1 ↔ x * x = conjugate x := by
    rw [hA.mul_eq_one_iff hw]
    exact ⟨fun h => (hA.conjugate_conjugate _).symm.trans (congrArg conjugate h.symm),
      fun h => (hA.conjugate_conjugate x).symm.trans (congrArg conjugate h.symm)⟩
  rw [h2, h1, conjugate, ← sub_eq_zero]
  have h3 : (2 * ⟪x, 1⟫_ℝ) • x - (1 : A) - ((2 * ⟪x, 1⟫_ℝ) • (1 : A) - x) =
      (2 * ⟪x, 1⟫_ℝ + 1) • (x - 1) := by
    rw [add_smul, one_smul, smul_sub]
    abel
  rw [h3, smul_eq_zero, sub_eq_zero, or_comm]
  refine or_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩ <;> linarith

/-- The fixed point set is the set of the solutions of `x³ = 1` in the sphere. -/
def fixedTriplesHomeomorph :
    letI := hA.triplesAction
    {x : A // ‖x‖ = 1 ∧ (x * x) * x = 1} ≃ₜ
      MulAction.fixedPoints (Multiplicative (ZMod 3)) (UnitTriples A) :=
  letI := hA.triplesAction
  { toFun := fun x => ⟨⟨(x.1, x.1, x.1), x.2.1, x.2.1, x.2.1, x.2.2⟩,
      (hA.mem_fixedPoints_triples_iff _).2 rfl⟩
    invFun := fun t => ⟨t.1.1.1, t.1.2.1, by
      have h := congrArg Subtype.val ((hA.mem_fixedPoints_triples_iff _).1 t.2)
      have h1 : t.1.1.2.2 = t.1.1.1 := congrArg Prod.fst h
      have h2 : t.1.1.1 = t.1.1.2.1 := congrArg (fun q : A × A × A => q.2.1) h
      have h3 := t.1.2.2.2.2
      rwa [h1, ← h2] at h3⟩
    left_inv := fun _ => rfl
    right_inv := fun t => by
      have h := congrArg Subtype.val ((hA.mem_fixedPoints_triples_iff _).1 t.2)
      have h1 : t.1.1.2.2 = t.1.1.1 := congrArg Prod.fst h
      have h2 : t.1.1.1 = t.1.1.2.1 := congrArg (fun q : A × A × A => q.2.1) h
      exact Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext h2 h1.symm)))
    continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _
    continuous_invFun := by
      have h : Continuous (Subtype.val : UnitTriples A → A × A × A) := continuous_subtype_val
      exact Continuous.subtype_mk (continuous_fst.comp (h.comp continuous_subtype_val)) _ }

/-- **The fixed point set of the cyclic permutation** (Bredon, *Introduction to Compact
Transformation Groups*, p. 420): for `dim A = n + 1` it is the disjoint union of a point and a
sphere `Sⁿ⁻¹`, the unit sphere of `ℝⁿ`. -/
theorem nonempty_homeomorph_fixedPoints_triples [FiniteDimensional ℝ A] {n : ℕ}
    (hn : finrank ℝ A = n + 1) :
    letI := hA.triplesAction
    Nonempty (MulAction.fixedPoints (Multiplicative (ZMod 3)) (UnitTriples A) ≃ₜ
      PUnit.{1} ⊕ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  let := hA.triplesAction
  let P : Submodule ℝ A := (ℝ ∙ (1 : A))ᗮ
  have h10 : (1 : A) ≠ 0 := fun h => by simpa [h] using hA.norm_one
  have hP : finrank ℝ P = n := by
    have h : finrank ℝ (ℝ ∙ (1 : A)) + finrank ℝ P = finrank ℝ A :=
      (ℝ ∙ (1 : A)).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton h10] at h
    omega
  let c : ℝ := √3 / 2
  have hc : c ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hc0 : 0 < c := by positivity
  let f (u : P) : A := -(1 / 2 : ℝ) • (1 : A) + c • (u : A)
  have hu (u : P) : ⟪(1 : A), u⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_right.1 u.2)
  have hfi (u : P) : ⟪f u, 1⟫_ℝ = -(1 / 2) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hA.inner_one_one,
      real_inner_comm, hu]
    ring
  have hfn (u : P) (h : ‖u‖ = 1) : ‖f u‖ = 1 := by
    have h' : ‖(u : A)‖ = 1 := h
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_add_sq_real, norm_smul, norm_smul,
      hA.norm_one, h', real_inner_smul_left, inner_smul_right, hu, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hc]
    norm_num
  let k : PUnit.{1} ⊕ sphere (0 : P) 1 → {x : A // ‖x‖ = 1 ∧ (x * x) * x = 1} := Sum.elim
    (fun _ => ⟨1, hA.norm_one, (hA.mul_mul_self_eq_one_iff hA.norm_one).2 (Or.inl rfl)⟩)
    fun u => ⟨f u.1, hfn _ (mem_sphere_zero_iff_norm.1 u.2),
      (hA.mul_mul_self_eq_one_iff (hfn _ (mem_sphere_zero_iff_norm.1 u.2))).2 (Or.inr (hfi _))⟩
  have hk : Continuous k := continuous_const.sumElim (Continuous.subtype_mk (by fun_prop) _)
  have hf1 (u : P) : f u ≠ 1 := fun h => by
    have := hfi u
    rw [h, hA.inner_one_one] at this
    norm_num at this
  have hki : Function.Injective k := by
    rintro (⟨⟩ | u) (⟨⟩ | v) h
    · rfl
    · exact absurd (congrArg Subtype.val h).symm (hf1 _)
    · exact absurd (congrArg Subtype.val h) (hf1 _)
    · have h1 : c • (u.1 : A) = c • (v.1 : A) := add_left_cancel (congrArg Subtype.val h)
      exact congrArg Sum.inr (Subtype.ext (Subtype.ext (smul_right_injective A hc0.ne' h1)))
  have hks : Function.Surjective k := by
    rintro ⟨x, hx, hx3⟩
    rcases (hA.mul_mul_self_eq_one_iff hx).1 hx3 with rfl | h
    · exact ⟨Sum.inl PUnit.unit, rfl⟩
    · let v : A := c⁻¹ • (x + (1 / 2 : ℝ) • (1 : A))
      have hv : v ∈ P := by
        refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
        rw [inner_smul_right, inner_add_right, inner_smul_right, hA.inner_one_one, real_inner_comm,
          h]
        ring
      have hfv : f ⟨v, hv⟩ = x := by
        change -(1 / 2 : ℝ) • (1 : A) + c • c⁻¹ • (x + (1 / 2 : ℝ) • (1 : A)) = x
        rw [smul_inv_smul₀ hc0.ne', neg_smul]
        abel
      have hvn : ‖v‖ = 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hc0.le, inv_mul_eq_one₀ hc0.ne',
          ← sq_eq_sq₀ hc0.le (norm_nonneg _), norm_add_sq_real, inner_smul_right, h, norm_smul,
          hA.norm_one, hx, hc, Real.norm_eq_abs]
        norm_num
      exact ⟨Sum.inr ⟨⟨v, hv⟩, mem_sphere_zero_iff_norm.2 hvn⟩, Subtype.ext hfv⟩
  let e₁ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective k ⟨hki, hks⟩) hk
  let e₂ : sphere (0 : P) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    TauCeti.sphereHomeomorphOfFinrankEq (hP.trans finrank_euclideanSpace_fin.symm)
  exact ⟨hA.fixedTriplesHomeomorph.symm.trans
    (e₁.symm.trans ((Homeomorph.refl _).sumCongr e₂))⟩

/-! ### Smoothness -/

omit [Mul A] hA in
theorem contDiff_conjugate : ContDiff ℝ ∞ (conjugate : A → A) :=
  ((contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)).smul contDiff_const).sub contDiff_id

/-- **The action of `ℤ₃` on `Sⁿ × Sⁿ` is smooth** (Bredon, *Introduction to Compact Transformation
Groups*, p. 420), where the space of the triples is identified with `Sⁿ × Sⁿ` by
`(x, y, z) ↦ (x, y)`. -/
theorem contMDiff_triplesAction {n : ℕ} [Fact (finrank ℝ A = n + 1)]
    (g : Multiplicative (ZMod 3)) :
    letI := hA.triplesAction
    ContMDiff ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      fun q => hA.triplesHomeomorph (g • hA.triplesHomeomorph.symm q) := by
  let := hA.triplesAction
  let e := hA.triplesHomeomorph
  obtain ⟨k, hk⟩ := hA.exists_smul_eq_pow g
  have h0 : (fun q => e (g • e.symm q)) = fun q => e ((hA.cyclicPermutation ^ k) (e.symm q)) :=
    funext fun q => congrArg e (hk _)
  rw [h0]
  have h1 : ContMDiff ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      fun q => e (hA.cyclicPermutation (e.symm q)) := by
    have hc : ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, A) ∞
        fun q : sphere (0 : A) 1 × sphere (0 : A) 1 => conjugate (q.1.1 * q.2.1) := by
      refine (contDiff_conjugate.comp hA.contDiff_mul).contMDiff.comp
        (f := fun q : sphere (0 : A) 1 × sphere (0 : A) 1 => (q.1.1, q.2.1)) ?_
      exact (contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space
        (contMDiff_coe_sphere.comp contMDiff_snd)
    have hn (q : sphere (0 : A) 1 × sphere (0 : A) 1) :
        conjugate (q.1.1 * q.2.1) ∈ sphere (0 : A) 1 := by
      rw [mem_sphere_zero_iff_norm, hA.norm_conjugate, hA.norm_mul,
        mem_sphere_zero_iff_norm.1 q.1.2, mem_sphere_zero_iff_norm.1 q.2.2, _root_.one_mul]
    exact (hc.codRestrict_sphere hn).prodMk contMDiff_fst
  clear hk h0
  induction k with
  | zero =>
    have h2 : (fun q => e ((hA.cyclicPermutation ^ 0) (e.symm q))) = id :=
      funext fun q => e.apply_symm_apply q
    rw [h2]
    exact contMDiff_id
  | succ k ih =>
    have h2 : (fun q => e ((hA.cyclicPermutation ^ (k + 1)) (e.symm q))) =
        (fun q => e ((hA.cyclicPermutation ^ k) (e.symm q))) ∘
          fun q => e (hA.cyclicPermutation (e.symm q)) := funext fun q => by
      rw [pow_succ]
      exact congrArg (fun t => e ((hA.cyclicPermutation ^ k) t)) (e.symm_apply_apply _).symm
    rw [h2]
    exact ih.comp h1

end IsUnitalProduct

/-! ### The three algebras -/

/-- The product of a finite-dimensional algebra is smooth. -/
theorem contDiff_mul_of_finiteDimensional {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (m : E →ₗ[ℝ] E →ₗ[ℝ] E) : ContDiff ℝ ∞ fun q : E × E => m q.1 q.2 := by
  let L : E →ₗ[ℝ] E →L[ℝ] E := LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ m
  have h : ContDiff ℝ ∞ fun q : E × E => (LinearMap.toContinuousLinearMap L) q.1 q.2 :=
    ((LinearMap.toContinuousLinearMap L).contDiff.comp contDiff_fst).clm_apply contDiff_snd
  exact h

theorem conjugate_complex (x : ℂ) : conjugate x = star x := by
  apply Complex.ext <;> simp [conjugate, Complex.inner, two_mul]

theorem conjugate_quaternion (x : ℍ) : conjugate x = star x := by
  ext <;> simp [conjugate, Quaternion.inner_def, two_mul]

theorem conjugate_cayley (x : Cayley) : conjugate x = star x := by
  rw [star_cayley, conjugate, real_inner_comm, inner_one_eq_re]

theorem isUnitalProduct_complex : IsUnitalProduct ℂ where
  contDiff_mul := contDiff_mul
  norm_mul := norm_mul
  norm_one := norm_one
  one_mul := one_mul
  mul_one := mul_one
  mul_self x := by
    rw [← Complex.normSq_eq_norm_sq]
    apply Complex.ext <;> simp [Complex.inner, Complex.normSq_apply] <;> ring
  conjugate_mul x y := by
    rw [conjugate_complex, ← mul_assoc, mul_comm (star x) x, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.real_smul]
  mul_conjugate x y := by
    rw [conjugate_complex, mul_assoc, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.real_smul, mul_comm]

theorem isUnitalProduct_quaternion : IsUnitalProduct ℍ where
  contDiff_mul := contDiff_mul
  norm_mul := norm_mul
  norm_one := norm_one
  one_mul := one_mul
  mul_one := mul_one
  mul_self x := by
    rw [pow_two ‖x‖, ← Quaternion.normSq_eq_norm_mul_self]
    ext <;> simp [Quaternion.inner_def, Quaternion.normSq_def'] <;> ring
  conjugate_mul x y := by
    rw [conjugate_quaternion, ← mul_assoc, Quaternion.star_mul_self,
      Quaternion.normSq_eq_norm_mul_self, ← pow_two, Quaternion.coe_mul_eq_smul]
  mul_conjugate x y := by
    rw [conjugate_quaternion, mul_assoc, Quaternion.self_mul_star,
      Quaternion.normSq_eq_norm_mul_self, ← pow_two, Quaternion.mul_coe_eq_smul]

theorem isUnitalProduct_cayley : IsUnitalProduct Cayley where
  contDiff_mul := contDiff_mul_of_finiteDimensional (LinearMap.mul ℝ Cayley)
  norm_mul := norm_mul
  norm_one := norm_cayley_one
  one_mul := one_mul
  mul_one := mul_one
  mul_self x := by
    have h := CayleyDickson.star_mul_self x
    rw [← conjugate_cayley, conjugate, sub_mul, smul_mul_assoc, one_mul, sub_eq_iff_eq_add] at h
    rw [CayleyDickson.norm_sq_eq_normSq, h]
    abel
  conjugate_mul x y := by
    rw [conjugate_cayley, CayleyDickson.star_mul_mul_left, CayleyDickson.norm_sq_eq_normSq]
  mul_conjugate x y := by
    rw [conjugate_cayley, CayleyDickson.mul_mul_star_right, CayleyDickson.norm_sq_eq_normSq]

end TopComb.KTheory
