module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Homotopy.Contractible
public import TopComb.Covering.PrincipalCharts

@[expose] public section

/-!
# The Euclidean space `ℝ^∞`, its unit sphere and its configuration spaces

`InfiniteEuclidean` is the space `ℝ^∞` of the sequences of real numbers with finitely many nonzero
terms, with the finest topology for which it is a topological vector space (Mathlib's
`moduleTopology`). Every linear map from `ℝ^∞` to a topological vector space is continuous; in
particular the shift `(x₀, x₁, …) ↦ (0, x₀, x₁, …)` and the Euclidean norm `eucNorm` are.

* `InfiniteSphere`: the unit sphere `S^∞` of `ℝ^∞`; it is contractible, and `ℤ/2 = {±1}` acts
  freely by the antipodal map (`InfiniteSphere.isQuotientCoveringMap_projection`), with the orbit
  space `InfiniteProjective`, the space `ℝP^∞`.
* `InfiniteConfiguration ι`: the space `F(ℝ^∞, ι)` of the injective maps `ι → ℝ^∞`, for a finite set
  `ι`. It is contractible, and the group of permutations of `ι` acts freely
  (`InfiniteConfiguration.isQuotientCoveringMap_quotientMk`).

Both spaces are contracted by the same homotopies: the segments from the identity to the shift, and
then the segments from the shift to multiples of the first unit vector.

These are the spaces for `d = ∞` in Section 2 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb,
W. Lück, G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021),
arXiv:2004.12350.
-/

noncomputable section

open Topology Function MulAction

namespace TopComb

/-- **The Euclidean space `ℝ^∞`**: sequences of real numbers with finitely many nonzero terms, with
the finest topology of a topological vector space. -/
def InfiniteEuclidean : Type := ℕ →₀ ℝ

namespace InfiniteEuclidean

instance : AddCommGroup InfiniteEuclidean := inferInstanceAs (AddCommGroup (ℕ →₀ ℝ))

instance : Module ℝ InfiniteEuclidean := inferInstanceAs (Module ℝ (ℕ →₀ ℝ))

instance : TopologicalSpace InfiniteEuclidean := moduleTopology ℝ InfiniteEuclidean

instance : IsModuleTopology ℝ InfiniteEuclidean := ⟨rfl⟩

instance : ContinuousSMul ℝ InfiniteEuclidean := IsModuleTopology.toContinuousSMul ℝ _

instance : IsTopologicalAddGroup InfiniteEuclidean := IsModuleTopology.isTopologicalAddGroup ℝ _

/-- The coordinates of a point of `ℝ^∞`. -/
def coord (n : ℕ) : InfiniteEuclidean →ₗ[ℝ] ℝ := Finsupp.lapply n

theorem ext_coord {x y : InfiniteEuclidean} (h : ∀ n, coord n x = coord n y) : x = y :=
  Finsupp.ext h

/-- The unit vectors `e_0, e_1, …`. -/
def unitVector (n : ℕ) : InfiniteEuclidean := Finsupp.single n (1 : ℝ)

theorem coord_unitVector_self (n : ℕ) : coord n (unitVector n) = 1 := Finsupp.single_eq_same

theorem coord_unitVector_of_ne {m n : ℕ} (h : m ≠ n) : coord m (unitVector n) = 0 :=
  Finsupp.single_eq_of_ne h

/-- The shift `(x₀, x₁, …) ↦ (0, x₀, x₁, …)`. -/
def shift : InfiniteEuclidean →ₗ[ℝ] InfiniteEuclidean := Finsupp.lmapDomain ℝ ℝ Nat.succ

@[simp] theorem coord_zero_shift (x : InfiniteEuclidean) : coord 0 (shift x) = 0 :=
  Finsupp.mapDomain_of_notMem_range (f := Nat.succ) x 0 (by simp)

@[simp] theorem coord_succ_shift (n : ℕ) (x : InfiniteEuclidean) :
    coord (n + 1) (shift x) = coord n x :=
  Finsupp.mapDomain_apply_of_injective Nat.succ_injective x n

@[fun_prop] theorem continuous_shift : Continuous shift :=
  IsModuleTopology.continuous_of_linearMap shift

/-! ### The Euclidean norm -/

/-- The inclusion of `ℝ^∞` in the Hilbert space `ℓ²`. -/
def toLp : InfiniteEuclidean →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  Finsupp.linearCombination ℝ fun n : ℕ ↦ (default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) n

theorem toLp_injective : Injective toLp :=
  (default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).orthonormal.linearIndependent

@[fun_prop] theorem continuous_toLp : Continuous toLp :=
  IsModuleTopology.continuous_of_linearMap toLp

instance : T2Space InfiniteEuclidean := .of_injective_continuous toLp_injective continuous_toLp

/-- The Euclidean norm `(∑ x_n²)^{1/2}` of a point of `ℝ^∞`. -/
def eucNorm (x : InfiniteEuclidean) : ℝ := ‖toLp x‖

@[fun_prop] theorem continuous_eucNorm : Continuous eucNorm := continuous_toLp.norm

/-- The square of the norm is the sum of the squares of the coordinates. -/
theorem eucNorm_sq (x : InfiniteEuclidean) :
    eucNorm x ^ 2 = Finsupp.sum (M := ℝ) x fun _ a ↦ a ^ 2 := by
  have h :=
    (default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).orthonormal.inner_finsupp_eq_sum_left x x
  rw [eucNorm, ← real_inner_self_eq_norm_sq]
  refine h.trans (Finsupp.sum_congr fun n _ ↦ ?_)
  simp only [conj_trivial]
  exact (sq _).symm

theorem eucNorm_eq_zero {x : InfiniteEuclidean} : eucNorm x = 0 ↔ x = 0 :=
  norm_eq_zero.trans (map_eq_zero_iff toLp toLp_injective)

theorem eucNorm_nonneg (x : InfiniteEuclidean) : 0 ≤ eucNorm x := norm_nonneg _

theorem eucNorm_smul (r : ℝ) (x : InfiniteEuclidean) : eucNorm (r • x) = |r| * eucNorm x := by
  rw [eucNorm, map_smul, norm_smul, Real.norm_eq_abs, eucNorm]

theorem eucNorm_add_le (x y : InfiniteEuclidean) : eucNorm (x + y) ≤ eucNorm x + eucNorm y := by
  rw [eucNorm, map_add]
  exact norm_add_le _ _

@[simp] theorem eucNorm_neg (x : InfiniteEuclidean) : eucNorm (-x) = eucNorm x := by
  rw [eucNorm, map_neg, norm_neg, eucNorm]

@[simp] theorem eucNorm_unitVector (n : ℕ) : eucNorm (unitVector n) = 1 := by
  have h : eucNorm (unitVector n) ^ 2 = 1 := by
    rw [eucNorm_sq]
    exact (Finsupp.sum_single_index (by norm_num)).trans (one_pow 2)
  nlinarith [eucNorm_nonneg (unitVector n)]

theorem eucNorm_normalize {x : InfiniteEuclidean} (hx : x ≠ 0) :
    eucNorm ((eucNorm x)⁻¹ • x) = 1 := by
  have h : eucNorm x ≠ 0 := mt eucNorm_eq_zero.mp hx
  rw [eucNorm_smul, abs_of_nonneg (inv_nonneg.mpr (eucNorm_nonneg x)), inv_mul_cancel₀ h]

/-! ### The two segments -/

/-- The segment from a vector `x ≠ 0` to its shift does not contain zero. -/
theorem eq_zero_of_segment_shift {t : ℝ} {x : InfiniteEuclidean}
    (h : (1 - t) • x + t • shift x = 0) : x = 0 := by
  have h0 : (1 - t) * coord 0 x = 0 := by
    have := congrArg (coord 0) h
    rwa [map_add, map_smul, map_smul, coord_zero_shift, smul_zero, add_zero, map_zero] at this
  have h1 (n : ℕ) : (1 - t) * coord (n + 1) x + t * coord n x = 0 := by
    have := congrArg (coord (n + 1)) h
    rwa [map_add, map_smul, map_smul, coord_succ_shift, map_zero] at this
  refine ext_coord fun n ↦ ?_
  rw [map_zero]
  by_cases ht : 1 - t = 0
  · have := h1 n
    rw [ht, zero_mul, zero_add] at this
    exact (mul_eq_zero.mp this).resolve_left (by linarith)
  · induction n with
    | zero => exact (mul_eq_zero.mp h0).resolve_left ht
    | succ n ih =>
      have := h1 n
      rw [ih, mul_zero, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_left ht

/-- The segment from the shift of a vector `x ≠ 0` to `c e₀`, `c ≠ 0`, does not contain zero. -/
theorem eq_zero_of_segment_unitVector {t c : ℝ} (hc : c ≠ 0) {x : InfiniteEuclidean}
    (h : (1 - t) • shift x + (t * c) • unitVector 0 = 0) : x = 0 := by
  have h0 : t * c = 0 := by
    have := congrArg (coord 0) h
    rwa [map_add, map_smul, map_smul, coord_zero_shift, smul_zero, zero_add,
      coord_unitVector_self, smul_eq_mul, mul_one, map_zero] at this
  have ht : t = 0 := (mul_eq_zero.mp h0).resolve_right hc
  refine ext_coord fun n ↦ ?_
  have := congrArg (coord (n + 1)) h
  rwa [ht, zero_mul, zero_smul, add_zero, sub_zero, one_smul, coord_succ_shift, map_zero] at this

end InfiniteEuclidean

open InfiniteEuclidean

/-! ### The infinite sphere -/

/-- **The sphere `S^∞`**, the unit sphere of `ℝ^∞`. -/
def InfiniteSphere : Type := {x : InfiniteEuclidean // eucNorm x = 1}

namespace InfiniteSphere

instance : TopologicalSpace InfiniteSphere :=
  inferInstanceAs (TopologicalSpace {x : InfiniteEuclidean // eucNorm x = 1})

instance : T2Space InfiniteSphere :=
  inferInstanceAs (T2Space {x : InfiniteEuclidean // eucNorm x = 1})

/-- The inclusion `S^∞ ⊆ ℝ^∞`. -/
def val (s : InfiniteSphere) : InfiniteEuclidean := s.1

@[fun_prop] theorem continuous_val : Continuous val := continuous_subtype_val

theorem val_injective : Injective val := Subtype.val_injective

@[simp] theorem eucNorm_val (s : InfiniteSphere) : eucNorm s.val = 1 := s.2

theorem val_ne_zero (s : InfiniteSphere) : s.val ≠ 0 := fun h ↦ by
  have := eucNorm_val s
  rw [h, eucNorm_eq_zero.mpr rfl] at this
  exact zero_ne_one this

instance : Neg InfiniteSphere := ⟨fun s ↦ ⟨-s.val, by rw [eucNorm_neg, eucNorm_val]⟩⟩

@[simp] theorem val_neg (s : InfiniteSphere) : (-s).val = -s.val := rfl

instance : InvolutiveNeg InfiniteSphere := ⟨fun s ↦ val_injective (neg_neg s.val)⟩

instance : ContinuousNeg InfiniteSphere := ⟨continuous_val.neg.subtype_mk _⟩

instance : Nonempty InfiniteSphere := ⟨⟨unitVector 0, eucNorm_unitVector 0⟩⟩

/-- A point of the sphere is not its antipode. -/
theorem ne_neg (s : InfiniteSphere) : s ≠ -s := fun h ↦ by
  have h1 : s.val = -s.val := congrArg val h
  refine val_ne_zero s ?_
  have h2 : (2 : ℝ) • s.val = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h1]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The normalization `z ↦ a(z)/‖a(z)‖` of a map with nonzero values. -/
def normalize {Z : Type*} [TopologicalSpace Z] (a : C(Z, InfiniteEuclidean)) (ha : ∀ z, a z ≠ 0) :
    C(Z, InfiniteSphere) where
  toFun z := ⟨(eucNorm (a z))⁻¹ • a z, eucNorm_normalize (ha z)⟩
  continuous_toFun := by
    have h : Continuous fun z ↦ eucNorm (a z) := continuous_eucNorm.comp a.continuous
    exact ((h.inv₀ fun z ↦ mt eucNorm_eq_zero.mp (ha z)).smul a.continuous).subtype_mk _

theorem normalize_eq {Z : Type*} [TopologicalSpace Z] (a : C(Z, InfiniteEuclidean))
    (ha : ∀ z, a z ≠ 0) {z : Z} {s : InfiniteSphere} (h : a z = s.val) : normalize a ha z = s :=
  val_injective (by
    change (eucNorm (a z))⁻¹ • a z = _
    rw [h, eucNorm_val, inv_one, one_smul])

/-- **The infinite sphere is contractible.** The segments from `x` to its shift, and from the shift
to the first unit vector, do not contain zero. -/
instance : ContractibleSpace InfiniteSphere := by
  let S : C(InfiniteSphere, InfiniteEuclidean) := ⟨fun x ↦ shift x.val, by fun_prop⟩
  have hS (x) : S x ≠ 0 := fun h ↦ x.val_ne_zero (eq_zero_of_segment_shift (t := 1) (by
    rw [sub_self, zero_smul, zero_add, one_smul]
    exact h))
  let a₁ : C(unitInterval × InfiniteSphere, InfiniteEuclidean) :=
    ⟨fun p ↦ (1 - (p.1 : ℝ)) • p.2.val + (p.1 : ℝ) • shift p.2.val, by fun_prop⟩
  let a₂ : C(unitInterval × InfiniteSphere, InfiniteEuclidean) :=
    ⟨fun p ↦ (1 - (p.1 : ℝ)) • shift p.2.val + ((p.1 : ℝ) * 1) • unitVector 0, by fun_prop⟩
  have h₁ (p) : a₁ p ≠ 0 := fun h ↦ p.2.val_ne_zero (eq_zero_of_segment_shift h)
  have h₂ (p) : a₂ p ≠ 0 := fun h ↦ p.2.val_ne_zero (eq_zero_of_segment_unitVector one_ne_zero h)
  refine (contractible_iff_id_nullhomotopic _).mpr
    ⟨⟨unitVector 0, eucNorm_unitVector 0⟩, .trans (g := normalize S hS) ⟨⟨normalize a₁ h₁, ?_, ?_⟩⟩
      ⟨⟨normalize a₂ h₂, ?_, ?_⟩⟩⟩
  · refine fun x ↦ normalize_eq _ _ ?_
    change (1 - (0 : ℝ)) • x.val + (0 : ℝ) • shift x.val = x.val
    rw [sub_zero, one_smul, zero_smul, add_zero]
  · refine fun x ↦ congrArg (fun v ↦ (eucNorm v)⁻¹ • v) ?_ |> val_injective
    change (1 - (1 : ℝ)) • x.val + (1 : ℝ) • shift x.val = shift x.val
    rw [sub_self, one_smul, zero_smul, zero_add]
  · refine fun x ↦ congrArg (fun v ↦ (eucNorm v)⁻¹ • v) ?_ |> val_injective
    change (1 - (0 : ℝ)) • shift x.val + ((0 : ℝ) * 1) • unitVector 0 = shift x.val
    rw [sub_zero, one_smul, zero_mul, zero_smul, add_zero]
  · refine fun x ↦ normalize_eq _ _ ?_
    change (1 - (1 : ℝ)) • shift x.val + ((1 : ℝ) * 1) • unitVector 0 = unitVector 0
    rw [sub_self, zero_smul, mul_one, one_smul, zero_add]

/-! ### The antipodal action -/

/-- The action of `ℤ/2 = {±1}` for which `-1` is the antipodal map. -/
instance : MulAction ℤˣ InfiniteSphere where
  smul u s := if u = 1 then s else -s
  one_smul _ := ite_eq_left rfl
  mul_smul u v s := by
    change (if u * v = 1 then s else -s) = if u = 1 then (if v = 1 then s else -s) else
      -(if v = 1 then s else -s)
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp

@[simp] theorem neg_one_smul (s : InfiniteSphere) : (-1 : ℤˣ) • s = -s := ite_eq_right (by decide)

instance : ContinuousConstSMul ℤˣ InfiniteSphere := ⟨fun u ↦ by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa only [one_smul] using continuous_id'
  · simpa only [neg_one_smul] using continuous_neg⟩

/-- The antipodal action on `S^∞` is free. -/
theorem isFreeAction : IsFreeAction ℤˣ InfiniteSphere := fun u s h ↦ by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rfl
  · exact absurd ((neg_one_smul s).symm.trans h).symm (ne_neg s)

end InfiniteSphere

/-- **The projective space `ℝP^∞`**, the orbit space of the antipodal map of `S^∞`. -/
def InfiniteProjective : Type := orbitRel.Quotient ℤˣ InfiniteSphere

namespace InfiniteSphere

instance : TopologicalSpace InfiniteProjective :=
  inferInstanceAs (TopologicalSpace (orbitRel.Quotient ℤˣ InfiniteSphere))

/-- The projection `S^∞ → ℝP^∞`. -/
def projection : C(InfiniteSphere, InfiniteProjective) := ⟨Quotient.mk _, continuous_quotient_mk'⟩

/-- The projection `S^∞ → ℝP^∞` is a principal double cover. -/
theorem isQuotientCoveringMap_projection : IsQuotientCoveringMap projection ℤˣ :=
  isFreeAction.isQuotientCoveringMap_of_finite

end InfiniteSphere

/-! ### Configuration spaces -/

/-- **The configuration space `F(ℝ^∞, ι)`** of the injective maps `ι → ℝ^∞`. -/
def InfiniteConfiguration (ι : Type) : Type := {x : ι → InfiniteEuclidean // Injective x}

namespace InfiniteConfiguration

variable {ι : Type}

instance : TopologicalSpace (InfiniteConfiguration ι) :=
  inferInstanceAs (TopologicalSpace {x : ι → InfiniteEuclidean // Injective x})

instance : T2Space (InfiniteConfiguration ι) :=
  inferInstanceAs (T2Space {x : ι → InfiniteEuclidean // Injective x})

/-- The points `x_i` of a configuration `x`. -/
def point (x : InfiniteConfiguration ι) (i : ι) : InfiniteEuclidean := x.1 i

theorem point_injective (x : InfiniteConfiguration ι) : Injective x.point := x.2

theorem ext_point {x y : InfiniteConfiguration ι} (h : ∀ i, x.point i = y.point i) : x = y :=
  Subtype.ext (funext h)

theorem continuous_point (i : ι) : Continuous fun x : InfiniteConfiguration ι ↦ x.point i :=
  (continuous_apply i).comp continuous_subtype_val

/-- The action of the group of permutations of `ι`: `(σ x)_i = x_{σ⁻¹ i}`. -/
instance : MulAction (Equiv.Perm ι) (InfiniteConfiguration ι) where
  smul σ x := ⟨x.point ∘ σ.symm, x.2.comp σ.symm.injective⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem point_smul (σ : Equiv.Perm ι) (x : InfiniteConfiguration ι) (i : ι) :
    (σ • x).point i = x.point (σ⁻¹ i) := rfl

instance : ContinuousConstSMul (Equiv.Perm ι) (InfiniteConfiguration ι) := ⟨fun σ ↦
  (continuous_pi fun i ↦ continuous_point (σ⁻¹ i)).subtype_mk _⟩

/-- The action of the group of permutations is free. -/
theorem isFreeAction : IsFreeAction (Equiv.Perm ι) (InfiniteConfiguration ι) := fun σ x h ↦ by
  refine Equiv.ext fun i ↦ (x.point_injective ?_).symm
  have := congrArg (fun y ↦ y.point (σ i)) h
  rwa [point_smul, ← Equiv.Perm.mul_apply, inv_mul_cancel] at this

/-- **The action of the symmetric group on `F(ℝ^∞, ι)` is a covering space action**, for a finite
set `ι`. -/
theorem isQuotientCoveringMap_quotientMk [Finite ι] :
    IsQuotientCoveringMap (Quotient.mk (orbitRel (Equiv.Perm ι) (InfiniteConfiguration ι)))
      (Equiv.Perm ι) :=
  isFreeAction.isQuotientCoveringMap_of_finite

/-- A configuration on the first coordinate axis, for an injective family of numbers. -/
def onAxis (c : ι → ℝ) (hc : Injective c) : InfiniteConfiguration ι :=
  ⟨fun i ↦ c i • unitVector 0, fun i j h ↦ hc (by
    have := congrArg (coord 0) h
    dsimp only at this
    rwa [map_smul, map_smul, coord_unitVector_self, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one] at this)⟩

/-- **The configuration spaces of `ℝ^∞` are contractible.** All points are moved along the segments
to their shifts, and then to different multiples of the first unit vector. -/
instance [Countable ι] : ContractibleSpace (InfiniteConfiguration ι) := by
  obtain ⟨e, he⟩ := exists_injective_nat ι
  have hc : Injective fun i ↦ (e i : ℝ) := Nat.cast_injective.comp he
  let S : C(InfiniteConfiguration ι, InfiniteConfiguration ι) :=
    ⟨fun x ↦ ⟨fun i ↦ shift (x.point i), fun i j h ↦ x.point_injective (sub_eq_zero.mp
      (eq_zero_of_segment_shift (t := 1) (by
        rw [sub_self, zero_smul, zero_add, one_smul, map_sub]
        exact sub_eq_zero.mpr h)))⟩,
      (continuous_pi fun i ↦ continuous_shift.comp (continuous_point i)).subtype_mk _⟩
  let H₁ : C(unitInterval × InfiniteConfiguration ι, InfiniteConfiguration ι) :=
    ⟨fun p ↦ ⟨fun i ↦ (1 - (p.1 : ℝ)) • p.2.point i + (p.1 : ℝ) • shift (p.2.point i),
      fun i j h ↦ p.2.point_injective (sub_eq_zero.mp (eq_zero_of_segment_shift (t := p.1) (by
        rw [map_sub, smul_sub, smul_sub, sub_add_sub_comm]
        exact sub_eq_zero.mpr h)))⟩,
      (continuous_pi fun i ↦ by
        have := (continuous_point i).comp (continuous_snd (X := unitInterval))
        simp only [comp_def] at this
        fun_prop).subtype_mk _⟩
  let H₂ : C(unitInterval × InfiniteConfiguration ι, InfiniteConfiguration ι) :=
    ⟨fun p ↦ ⟨fun i ↦ (1 - (p.1 : ℝ)) • shift (p.2.point i) +
        ((p.1 : ℝ) * (e i : ℝ)) • unitVector 0, fun i j h ↦ by
      by_contra hij
      refine hij (p.2.point_injective (sub_eq_zero.mp (eq_zero_of_segment_unitVector
        (t := p.1) (sub_ne_zero.mpr (hc.ne hij)) ?_)))
      rw [map_sub, smul_sub, mul_sub, sub_smul ((p.1 : ℝ) * _), sub_add_sub_comm]
      exact sub_eq_zero.mpr h⟩,
      (continuous_pi fun i ↦ by
        have := (continuous_point i).comp (continuous_snd (X := unitInterval))
        simp only [comp_def] at this
        fun_prop).subtype_mk _⟩
  refine (contractible_iff_id_nullhomotopic _).mpr
    ⟨onAxis _ hc, .trans (g := S) ⟨⟨H₁, ?_, ?_⟩⟩ ⟨⟨H₂, ?_, ?_⟩⟩⟩
  · refine fun x ↦ ext_point fun i ↦ ?_
    change (1 - (0 : ℝ)) • x.point i + (0 : ℝ) • shift (x.point i) = x.point i
    rw [sub_zero, one_smul, zero_smul, add_zero]
  · refine fun x ↦ ext_point fun i ↦ ?_
    change (1 - (1 : ℝ)) • x.point i + (1 : ℝ) • shift (x.point i) = shift (x.point i)
    rw [sub_self, one_smul, zero_smul, zero_add]
  · refine fun x ↦ ext_point fun i ↦ ?_
    change (1 - (0 : ℝ)) • shift (x.point i) + ((0 : ℝ) * (e i : ℝ)) • unitVector 0 =
      shift (x.point i)
    rw [sub_zero, one_smul, zero_mul, zero_smul, add_zero]
  · refine fun x ↦ ext_point fun i ↦ ?_
    change (1 - (1 : ℝ)) • shift (x.point i) + ((1 : ℝ) * (e i : ℝ)) • unitVector 0 =
      (e i : ℝ) • unitVector 0
    rw [sub_self, zero_smul, one_mul, zero_add]

end InfiniteConfiguration

end TopComb
