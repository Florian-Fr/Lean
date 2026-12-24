module

public import TopComb.ClassifyingSpaces.Circle.CircleGysin
public import TopComb.ClassifyingSpaces.Circle.UniversalCircle
public import TauCeti.Topology.Algebra.Quaternion.Unitary

/-!
# The quaternionic line bundle of a principal `S³`-bundle

Let `S³` be the group of quaternions of norm one, and let `P` be a numerable principal `S³`-space
with orbit space `Y`. We construct the bundle `P ×_{S³} ℍ → Y`, where `S³` acts on `ℍ` by left
multiplication. The right multiplication by complex numbers makes it a complex vector bundle of rank
two, and so it has a Thom class. Its unit sphere bundle is `P → Y`. This gives the Gysin sequence

`⋯ → Hᵖ(Y; M) --(⌣ d)--> Hᵖ⁺⁴(Y; M) → Hᵖ⁺⁴(P; M) → Hᵖ⁺¹(Y; M) → ⋯`.

* `TopComb.QuaternionNumeration`: a partition of unity with equivariant coordinates;
* `TopComb.QuaternionNumeration.line`, `TopComb.QuaternionNumeration.balancedHomeomorph`: the bundle
  and the homeomorphism of its total space with `P ×_{S³} ℍ`;
* `TopComb.QuaternionNumeration.sphereHomeomorph`: its sphere bundle is `P`;
* `TopComb.QuaternionNumeration.IsEulerClass`, `TopComb.QuaternionNumeration.exists_gysin`.

## References

* T. tom Dieck, *Transformation Groups*, III.2, p. 184, and III.(2.7), Exercise 3, p. 189.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology MulAction TauCeti Bundle Module
open scoped Quaternion

namespace TopComb

/-- The group `S³` of quaternions of norm one. -/
abbrev UnitQuaternion : Type := unitary ℍ

/-- The quaternions as a vector space over `ℂ` by multiplication from the right. -/
def RightQuaternion : Type := ℍ

namespace RightQuaternion

/-- The norm of `ℍ`. -/
instance : NormedAddCommGroup RightQuaternion := inferInstanceAs (NormedAddCommGroup ℍ)

/-- The real normed space `ℍ`. -/
instance : NormedSpace ℝ RightQuaternion := inferInstanceAs (NormedSpace ℝ ℍ)

/-- The quaternion underlying a vector. -/
abbrev val (q : RightQuaternion) : ℍ := q

/-- The vector given by a quaternion. -/
abbrev of (q : ℍ) : RightQuaternion := q

/-- The multiplication by complex numbers from the right. -/
instance : Module ℂ RightQuaternion where
  smul z q := of (val q * (z : ℍ))
  one_smul q := show val q * ((1 : ℂ) : ℍ) = val q by rw [Quaternion.coeComplex_one, mul_one]
  mul_smul z w q := show val q * ((z * w : ℂ) : ℍ) = val q * (w : ℍ) * (z : ℍ) by
    rw [mul_comm z w, Quaternion.coeComplex_mul, mul_assoc]
  smul_zero z := show (0 : ℍ) * (z : ℍ) = 0 from zero_mul _
  smul_add z q r := show (val q + val r) * (z : ℍ) = val q * (z : ℍ) + val r * (z : ℍ) from
    add_mul _ _ _
  add_smul z w q := show val q * ((z + w : ℂ) : ℍ) = val q * (z : ℍ) + val q * (w : ℍ) by
    rw [Quaternion.coeComplex_add, mul_add]
  zero_smul q := show val q * ((0 : ℂ) : ℍ) = 0 by rw [Quaternion.coeComplex_zero, mul_zero]

/-- The scalar multiplication is the multiplication from the right. -/
theorem smul_def (z : ℂ) (q : RightQuaternion) : val (z • q) = val q * (z : ℍ) := rfl

/-- The norm of a complex number is its norm as a quaternion. -/
theorem norm_coeComplex (z : ℂ) : ‖(z : ℍ)‖ = ‖z‖ := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_def',
    Complex.norm_eq_sqrt_sq_add_sq]
  simp

/-- The norm is compatible with the multiplication by complex numbers. -/
instance : NormedSpace ℂ RightQuaternion where
  norm_smul_le z q := by
    change ‖val q * (z : ℍ)‖ ≤ ‖z‖ * ‖val q‖
    rw [norm_mul, norm_coeComplex, mul_comm]

/-- The real structure is the restriction of the complex one. -/
instance : IsScalarTower ℝ ℂ RightQuaternion where
  smul_assoc r z q := by
    change val q * ((r • z : ℂ) : ℍ) = r • (val q * (z : ℍ))
    rw [Complex.real_smul, Quaternion.coeComplex_mul, Quaternion.coeComplex_coe,
      ← Quaternion.coe_mul_eq_smul, ← mul_assoc, ← mul_assoc, Quaternion.coe_commutes]

/-- The real dimension of `ℍ` is four. -/
theorem finrank_real : finrank ℝ RightQuaternion = 4 := Quaternion.finrank_eq_four

/-- The quaternions are a finite-dimensional real vector space. -/
instance : FiniteDimensional ℝ RightQuaternion :=
  Module.finite_of_finrank_pos (by rw [finrank_real]; norm_num)

/-- The quaternions are a finite-dimensional complex vector space. -/
instance : FiniteDimensional ℂ RightQuaternion := FiniteDimensional.right ℝ ℂ _

/-- The action of `S³` by multiplication from the left. -/
instance : MulAction UnitQuaternion RightQuaternion where
  smul g q := of ((g : ℍ) * val q)
  one_smul q := one_mul (val q)
  mul_smul g h q := mul_assoc (g : ℍ) (h : ℍ) (val q)

/-- The action of `S³` is the multiplication from the left. -/
theorem unit_smul_def (g : UnitQuaternion) (q : RightQuaternion) :
    val (g • q) = (g : ℍ) * val q := rfl

/-- The action of `S³` is continuous. -/
instance : ContinuousSMul UnitQuaternion RightQuaternion where
  continuous_smul := show Continuous fun x : UnitQuaternion × ℍ ↦ (x.1 : ℍ) * x.2 by fun_prop

/-- Unit quaternions have norm one. -/
theorem norm_unit (g : UnitQuaternion) : ‖(g : ℍ)‖ = 1 :=
  mem_sphere_zero_iff_norm.1 ((Quaternion.mem_unitary_iff_mem_sphere_zero_one _).1 g.2)

/-- The action of `S³` preserves the norm. -/
theorem norm_unit_smul (g : UnitQuaternion) (q : RightQuaternion) : ‖g • q‖ = ‖q‖ := by
  change ‖(g : ℍ) * val q‖ = ‖val q‖
  rw [norm_mul, norm_unit, one_mul]

/-- The element of `S³` given by a vector of norm one. -/
def unit (q : RightQuaternion) (hq : ‖q‖ = 1) : UnitQuaternion :=
  ⟨val q, (Quaternion.mem_unitary_iff_mem_sphere_zero_one _).2 (mem_sphere_zero_iff_norm.2 hq)⟩

/-- The multiplication by an element of `S³` as a complex linear map. -/
def leftMul (g : UnitQuaternion) : RightQuaternion →L[ℂ] RightQuaternion where
  toFun q := g • q
  map_add' q r := mul_add (g : ℍ) (val q) (val r)
  map_smul' z q := (mul_assoc (g : ℍ) (val q) (z : ℍ)).symm
  cont := continuous_const_smul g

/-- The linear map is the action. -/
@[simp] theorem leftMul_apply (g : UnitQuaternion) (q : RightQuaternion) : leftMul g q = g • q :=
  rfl

/-- The linear map depends continuously on the element of `S³`. -/
theorem continuous_leftMul : Continuous leftMul :=
  continuous_clm_apply.2 fun _ ↦ continuous_id.smul continuous_const

end RightQuaternion

/-! ### Numerations -/

/-- A **numeration** of an `S³`-space: a countable invariant partition of unity with an equivariant
coordinate in `S³` on the positive set of each of its members. -/
structure QuaternionNumeration (P : Type*) [TopologicalSpace P] [MulAction UnitQuaternion P] where
  /-- The partition of unity on the total space. -/
  rho : PartitionOfUnity ℕ P
  rho_smul : ∀ n (g : UnitQuaternion) x, rho n (g • x) = rho n x
  /-- The equivariant coordinate on the positive set of the `n`-th function. -/
  coord : ∀ n, C({x : P // 0 < rho n x}, UnitQuaternion)
  coord_smul : ∀ n (g : UnitQuaternion) x (hx : 0 < rho n (g • x.val)),
    coord n ⟨g • x.val, hx⟩ = g * coord n x

namespace QuaternionNumeration

section Basic

variable {P : Type*} [TopologicalSpace P] [MulAction UnitQuaternion P]

/-- A numerable principal `S³`-space has a numeration. -/
theorem nonempty (h : MilnorJoin.IsNumerablePrincipal UnitQuaternion P) :
    Nonempty (QuaternionNumeration P) := by
  obtain ⟨ρ, hi, hs⟩ := MilnorJoin.isNumerablePrincipal_iff.1 h
  choose s he using hs
  exact ⟨⟨ρ, hi, s, he⟩⟩

variable (N : QuaternionNumeration P)

/-- The orbit projection. -/
abbrev proj (x : P) : orbitRel.Quotient UnitQuaternion P := Quotient.mk (orbitRel _ P) x

/-- The `n`-th coordinate as a function on the total space, with value `1` outside of its domain. -/
def c (n : ℕ) (x : P) : UnitQuaternion := by
  classical exact if h : 0 < N.rho n x then N.coord n ⟨x, h⟩ else 1

/-- On the positive set the extended coordinate is the coordinate. -/
theorem c_of_pos {n : ℕ} {x : P} (h : 0 < N.rho n x) : N.c n x = N.coord n ⟨x, h⟩ := by
  simp only [c, dite_eq_left h]

/-- The coordinates are equivariant on their domain. -/
theorem c_smul {n : ℕ} {x : P} (h : 0 < N.rho n x) (g : UnitQuaternion) :
    N.c n (g • x) = g * N.c n x := by
  have h' : 0 < N.rho n (g • x) := by rwa [N.rho_smul]
  rw [N.c_of_pos h, N.c_of_pos h']
  exact N.coord_smul n g ⟨x, h⟩ h'

/-- The coordinate is continuous on the positive set. -/
theorem continuousOn_c (n : ℕ) : ContinuousOn (N.c n) {x | 0 < N.rho n x} := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (N.coord n).continuous.congr fun x ↦ (N.c_of_pos x.2).symm

/-- Every point lies in a positive set. -/
theorem exists_pos (x : P) : ∃ n, 0 < N.rho n x := by
  by_contra! h
  have := N.rho.sum_eq_one (mem_univ x)
  rw [finsum_eq_zero_of_forall_eq_zero fun n ↦ le_antisymm (h n) (N.rho.nonneg n x)] at this
  exact zero_ne_one this

/-- The `n`-th function on the orbit space. -/
def weight (n : ℕ) : C(orbitRel.Quotient UnitQuaternion P, ℝ) where
  toFun := Quotient.lift (N.rho n) fun _ y ⟨g, hg⟩ ↦ by rw [← hg]; exact N.rho_smul n g y
  continuous_toFun := (N.rho n).continuous.quotient_lift _

/-- The coordinate domain on the orbit space. -/
def base (n : ℕ) : Set (orbitRel.Quotient UnitQuaternion P) := {b | 0 < N.weight n b}

/-- The charts of the orbit space are open. -/
theorem isOpen_base (n : ℕ) : IsOpen (N.base n) :=
  isOpen_lt continuous_const (N.weight n).continuous

/-- The charts cover the orbit space. -/
theorem exists_mem_base (b : orbitRel.Quotient UnitQuaternion P) : ∃ n, b ∈ N.base n :=
  Quotient.inductionOn b N.exists_pos

/-- The change of coordinates `c_j⁻¹ c_i` on the orbit space. -/
def change (i j : ℕ) (b : orbitRel.Quotient UnitQuaternion P) : UnitQuaternion :=
  (N.c j b.out)⁻¹ * N.c i b.out

/-- The change of coordinates can be computed at every point of the orbit. -/
theorem change_proj {i j : ℕ} {x : P} (hi : 0 < N.rho i x) (hj : 0 < N.rho j x) :
    N.change i j (proj x) = (N.c j x)⁻¹ * N.c i x := by
  obtain ⟨g, hg⟩ : ∃ g : UnitQuaternion, g • x = (proj x).out :=
    Quotient.mk_out (s := orbitRel UnitQuaternion P) x
  rw [change, ← hg, N.c_smul hi, N.c_smul hj, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- The transition function from a chart to itself is `1`. -/
@[simp] theorem change_self (i : ℕ) (b) : N.change i i b = 1 := inv_mul_cancel _

/-- The cocycle identity of the transition functions. -/
theorem change_mul_change (i j k : ℕ) (b) : N.change j k b * N.change i j b = N.change i k b := by
  rw [change, change, change, mul_assoc, mul_inv_cancel_left]

/-- The changes of coordinates are continuous. -/
theorem continuousOn_change (i j : ℕ) : ContinuousOn (N.change i j) (N.base i ∩ N.base j) := by
  refine (isQuotientMap_quotient_mk'.continuousOn_isOpen_iff
    ((N.isOpen_base i).inter (N.isOpen_base j))).2 ?_
  have h : ContinuousOn (fun x ↦ (N.c j x)⁻¹ * N.c i x)
      ({x | 0 < N.rho i x} ∩ {x | 0 < N.rho j x}) :=
    ((N.continuousOn_c j).mono inter_subset_right).inv.mul
      ((N.continuousOn_c i).mono inter_subset_left)
  exact h.congr fun x hx ↦ N.change_proj hx.1 hx.2

/-- The section `[x] ↦ c_i(x)⁻¹ x` over the `i`-th coordinate domain. -/
def localSection (i : ℕ) (b : orbitRel.Quotient UnitQuaternion P) : P := (N.c i b.out)⁻¹ • b.out

/-- The section can be computed at every point of the orbit. -/
theorem localSection_proj {i : ℕ} {x : P} (hi : 0 < N.rho i x) :
    N.localSection i (proj x) = (N.c i x)⁻¹ • x := by
  obtain ⟨g, hg⟩ : ∃ g : UnitQuaternion, g • x = (proj x).out :=
    Quotient.mk_out (s := orbitRel UnitQuaternion P) x
  rw [localSection, ← hg, N.c_smul hi, mul_inv_rev, mul_smul, inv_smul_smul]

/-- The section is continuous on the coordinate domain. -/
theorem continuousOn_localSection [ContinuousSMul UnitQuaternion P] (i : ℕ) :
    ContinuousOn (N.localSection i) (N.base i) := by
  refine (isQuotientMap_quotient_mk'.continuousOn_isOpen_iff (N.isOpen_base i)).2 ?_
  have h : ContinuousOn (fun x ↦ (N.c i x)⁻¹ • x) {x | 0 < N.rho i x} :=
    (N.continuousOn_c i).inv.smul continuousOn_id
  exact h.congr fun x hx ↦ N.localSection_proj hx

/-- The partition of unity on the orbit space. -/
def partition [ContinuousConstSMul UnitQuaternion P] :
    PartitionOfUnity ℕ (orbitRel.Quotient UnitQuaternion P) where
  toFun := N.weight
  locallyFinite' b := by
    induction b using Quotient.inductionOn with | _ x
    obtain ⟨U, hU, hfin⟩ := N.rho.locallyFinite x
    refine ⟨proj '' U, (MulAction.isOpenQuotientMap_quotientMk (Γ := UnitQuaternion)
      (T := P)).isOpenMap.image_mem_nhds hU, hfin.subset ?_⟩
    rintro n ⟨_, hb, y, hy, rfl⟩
    exact ⟨y, hb, hy⟩
  nonneg' n b := Quotient.inductionOn b fun x ↦ N.rho.nonneg n x
  sum_eq_one' b _ := Quotient.inductionOn b fun x ↦ N.rho.sum_eq_one (mem_univ x)
  sum_le_one' b := Quotient.inductionOn b fun x ↦ N.rho.sum_le_one x

end Basic

/-! ### The bundle -/

variable {P : Type} [TopologicalSpace P] [MulAction UnitQuaternion P] (N : QuaternionNumeration P)

/-- **The quaternionic line bundle** over `P/S³` with the transition functions `c_j⁻¹ c_i`, as a
complex vector bundle of rank two. -/
def line : VectorBundleCore ℂ (orbitRel.Quotient UnitQuaternion P) RightQuaternion ℕ where
  baseSet := N.base
  isOpen_baseSet := N.isOpen_base
  indexAt b := (N.exists_mem_base b).choose
  mem_baseSet_at b := (N.exists_mem_base b).choose_spec
  coordChange i j b := RightQuaternion.leftMul (N.change i j b)
  coordChange_self i b _ q := by
    rw [RightQuaternion.leftMul_apply, N.change_self, one_smul]
  continuousOn_coordChange i j :=
    RightQuaternion.continuous_leftMul.comp_continuousOn (N.continuousOn_change i j)
  coordChange_comp i j k b _ q := by
    rw [RightQuaternion.leftMul_apply, RightQuaternion.leftMul_apply,
      RightQuaternion.leftMul_apply, ← mul_smul, N.change_mul_change]

/-- The fibre of the bundle is `ℍ` with its norm. -/
instance (b : orbitRel.Quotient UnitQuaternion P) : NormedAddCommGroup (N.line.Fiber b) :=
  inferInstanceAs (NormedAddCommGroup RightQuaternion)

/-- The fibres are complex normed spaces. -/
instance (b : orbitRel.Quotient UnitQuaternion P) : NormedSpace ℂ (N.line.Fiber b) :=
  inferInstanceAs (NormedSpace ℂ RightQuaternion)

/-- The fibres are real normed spaces. -/
instance normedSpaceReal (b : orbitRel.Quotient UnitQuaternion P) :
    NormedSpace ℝ (N.line.Fiber b) :=
  inferInstanceAs (NormedSpace ℝ RightQuaternion)

/-- The real structure of the fibres is the restriction of the complex one. -/
instance (b : orbitRel.Quotient UnitQuaternion P) : IsScalarTower ℝ ℂ (N.line.Fiber b) :=
  inferInstanceAs (IsScalarTower ℝ ℂ RightQuaternion)

/-- The bundle as a real vector bundle of rank four. -/
instance vectorBundleReal : VectorBundle ℝ RightQuaternion N.line.Fiber :=
  VectorBundle.restrictScalars ℝ ℂ RightQuaternion N.line.Fiber

/-- The `i`-th trivialization. -/
theorem localTriv_eq (i : ℕ) (v : TotalSpace RightQuaternion N.line.Fiber) :
    N.line.localTriv i v = (v.proj, N.change (N.line.indexAt v.proj) i v.proj •
      (show RightQuaternion from v.2)) := rfl

/-- The value of the `i`-th trivialization has the norm of the vector. -/
theorem norm_localTriv (i : ℕ) (v : TotalSpace RightQuaternion N.line.Fiber) :
    ‖(N.line.localTriv i v).2‖ = ‖v.2‖ :=
  RightQuaternion.norm_unit_smul _ _

/-- The norm of `ℍ` gives a continuous norm on the fibres. -/
instance : ContinuousFiberNorm RightQuaternion N.line.Fiber where
  continuous_norm := by
    refine continuous_iff_continuousAt.2 fun v ↦ ?_
    let i := N.line.indexAt v.proj
    have hv : v ∈ (N.line.localTriv i).source := N.line.mem_baseSet_at v.proj
    refine ((continuous_norm.comp continuous_snd).continuousAt.comp
      ((N.line.localTriv i).continuousOn.continuousAt
        ((N.line.localTriv i).open_source.mem_nhds hv))).congr
      (Filter.Eventually.of_forall fun w ↦ N.norm_localTriv i w)

/-- The map `P × ℍ → E`, where the vector `[x, q]` over the orbit of `x` has the coordinate
`c_i(x)⁻¹ q`. -/
def toLine (y : P × RightQuaternion) : TotalSpace RightQuaternion N.line.Fiber :=
  ⟨proj y.1, (N.c (N.line.indexAt (proj y.1)) y.1)⁻¹ • y.2⟩

/-- The map to the total space in the `i`-th trivialization. -/
theorem localTriv_toLine {i : ℕ} (y : P × RightQuaternion) (hi : 0 < N.rho i y.1) :
    N.line.localTriv i (N.toLine y) = (proj y.1, (N.c i y.1)⁻¹ • y.2) := by
  have h : 0 < N.rho (N.line.indexAt (proj y.1)) y.1 := N.line.mem_baseSet_at (proj y.1)
  refine Prod.ext rfl ?_
  change N.change (N.line.indexAt (proj y.1)) i (proj y.1) •
    (N.c (N.line.indexAt (proj y.1)) y.1)⁻¹ • y.2 = _
  rw [← mul_smul, N.change_proj h hi, mul_inv_cancel_right]

/-- The map to the total space is constant on orbits. -/
theorem toLine_smul (g : UnitQuaternion) (y : P × RightQuaternion) :
    N.toLine (g • y) = N.toLine y := by
  obtain ⟨i, hi⟩ := N.exists_pos y.1
  have hi' : 0 < N.rho i (g • y).1 := by rwa [Prod.smul_fst, N.rho_smul]
  refine (N.line.localTriv i).injOn hi' hi ?_
  refine (N.localTriv_toLine _ hi').trans (Eq.trans ?_ (N.localTriv_toLine _ hi).symm)
  refine Prod.ext (Quotient.sound ⟨g, rfl⟩) ?_
  change (N.c i (g • y.1))⁻¹ • g • y.2 = (N.c i y.1)⁻¹ • y.2
  rw [N.c_smul hi, mul_inv_rev, mul_smul, inv_smul_smul]

variable [ContinuousSMul UnitQuaternion P]

omit [ContinuousSMul UnitQuaternion P] in
/-- The map to the total space is continuous. -/
theorem continuous_toLine : Continuous N.toLine := by
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  obtain ⟨i, hi⟩ := N.exists_pos y.1
  let D : Set (P × RightQuaternion) := {y | 0 < N.rho i y.1}
  have hD : IsOpen D := isOpen_lt continuous_const ((N.rho i).continuous.comp continuous_fst)
  let f : P × RightQuaternion → orbitRel.Quotient UnitQuaternion P × RightQuaternion := fun y ↦
    (proj y.1, (N.c i y.1)⁻¹ • y.2)
  have hf : ContinuousOn f D :=
    (continuous_quotient_mk'.comp continuous_fst).continuousOn.prodMk
      (((N.continuousOn_c i).comp continuousOn_fst fun _ h ↦ h).inv.smul continuousOn_snd)
  have h : ContinuousOn N.toLine D := by
    refine ((N.line.localTriv i).toOpenPartialHomeomorph.continuousOn_symm.comp hf
      fun y hy ↦ (N.line.mem_localTriv_target i _).2 hy).congr fun y hy ↦ ?_
    exact ((N.line.localTriv i).toOpenPartialHomeomorph.left_inv
      (x := N.toLine y) hy).symm.trans (congrArg _ (N.localTriv_toLine y hy))
  exact h.continuousAt (hD.mem_nhds hi)

/-- The class in `P ×_{S³} ℍ` of a vector of the bundle. -/
def toBalanced (v : TotalSpace RightQuaternion N.line.Fiber) :
    BalancedProduct UnitQuaternion P RightQuaternion :=
  BalancedProduct.mk UnitQuaternion (N.localSection (N.line.indexAt v.proj) v.proj)
    (show RightQuaternion from v.2)

omit [ContinuousSMul UnitQuaternion P] in
/-- The class of a vector can be computed in every trivialization. -/
theorem toBalanced_eq {i : ℕ} (v : TotalSpace RightQuaternion N.line.Fiber)
    (hv : v.proj ∈ N.base i) : N.toBalanced v =
      BalancedProduct.mk UnitQuaternion (N.localSection i v.proj) (N.line.localTriv i v).2 := by
  obtain ⟨b, q⟩ := v
  induction b using Quotient.inductionOn with | _ x
  have hj : 0 < N.rho (N.line.indexAt (proj x)) x := N.line.mem_baseSet_at (proj x)
  change BalancedProduct.mk UnitQuaternion (N.localSection (N.line.indexAt (proj x)) (proj x))
    (show RightQuaternion from q) = BalancedProduct.mk UnitQuaternion (N.localSection i (proj x))
      (N.change (N.line.indexAt (proj x)) i (proj x) • (show RightQuaternion from q))
  rw [N.localSection_proj hj, N.localSection_proj hv, N.change_proj hj hv,
    BalancedProduct.mk_smul_left, BalancedProduct.mk_smul_left, inv_inv, inv_inv, ← mul_smul,
    mul_inv_cancel_left]

/-- The class of a vector depends continuously on the vector. -/
theorem continuous_toBalanced : Continuous N.toBalanced := by
  refine continuous_iff_continuousAt.2 fun v ↦ ?_
  let i := N.line.indexAt v.proj
  have hv : v ∈ (N.line.localTriv i).source := N.line.mem_baseSet_at v.proj
  have h : ContinuousOn (fun w : TotalSpace RightQuaternion N.line.Fiber ↦
      BalancedProduct.mk UnitQuaternion (N.localSection i w.proj) (N.line.localTriv i w).2)
        (N.line.localTriv i).source :=
    (continuous_quotient_mk' (s := orbitRel UnitQuaternion (P × RightQuaternion))).comp_continuousOn
      (((N.continuousOn_localSection i).comp (FiberBundle.continuous_proj _ _).continuousOn
        fun _ hw ↦ hw).prodMk (continuous_snd.comp_continuousOn (N.line.localTriv i).continuousOn))
  exact (h.congr fun w hw ↦ N.toBalanced_eq w hw).continuousAt
    ((N.line.localTriv i).open_source.mem_nhds hv)

/-- **The total space of the bundle is `P ×_{S³} ℍ`.** -/
def balancedHomeomorph : BalancedProduct UnitQuaternion P RightQuaternion ≃ₜ
    TotalSpace RightQuaternion N.line.Fiber where
  toFun := Quotient.lift N.toLine fun _ y ⟨g, hg⟩ ↦ hg ▸ N.toLine_smul g y
  invFun := N.toBalanced
  left_inv z := Quotient.inductionOn z fun ⟨x, q⟩ ↦ by
    have hj : 0 < N.rho (N.line.indexAt (proj x)) x := N.line.mem_baseSet_at (proj x)
    change BalancedProduct.mk UnitQuaternion (N.localSection (N.line.indexAt (proj x)) (proj x))
      ((N.c (N.line.indexAt (proj x)) x)⁻¹ • q) = BalancedProduct.mk UnitQuaternion x q
    rw [N.localSection_proj hj, BalancedProduct.mk_smul_left, inv_inv, smul_inv_smul]
  right_inv v := by
    obtain ⟨b, q⟩ := v
    induction b using Quotient.inductionOn with | _ x
    have hj : 0 < N.rho (N.line.indexAt (proj x)) x := N.line.mem_baseSet_at (proj x)
    change N.toLine (N.localSection (N.line.indexAt (proj x)) (proj x),
      (show RightQuaternion from q)) = _
    have h : N.toLine (N.localSection (N.line.indexAt (proj x)) (proj x),
        (show RightQuaternion from q)) =
          N.toLine (x, N.c (N.line.indexAt (proj x)) x • (show RightQuaternion from q)) := by
      rw [← N.toLine_smul (N.c (N.line.indexAt (proj x)) x), N.localSection_proj hj]
      exact congrArg (fun y ↦ N.toLine (y, _)) (smul_inv_smul _ x)
    rw [h]
    exact congrArg (TotalSpace.mk (proj x)) (inv_smul_smul _ (show RightQuaternion from q))
  continuous_toFun := N.continuous_toLine.quotient_lift _
  continuous_invFun := N.continuous_toBalanced

/-- The homeomorphism maps the class of `(x, q)` to the vector over the orbit of `x` with
coordinate `c_i(x)⁻¹ q`. -/
@[simp] theorem balancedHomeomorph_mk (x : P) (q : RightQuaternion) :
    N.balancedHomeomorph (BalancedProduct.mk UnitQuaternion x q) = N.toLine (x, q) := rfl

/-- The map `x ↦ [x, 1]` from `P` to the unit sphere bundle. -/
def toSphere (x : P) : sphereBundle RightQuaternion N.line.Fiber :=
  ⟨N.toLine (x, RightQuaternion.of 1), mem_sphereBundle.2
    ((RightQuaternion.norm_unit_smul _ _).trans (norm_one (α := ℍ)))⟩

/-- The point `x` of `P` with `[x, 1] = v`, for a unit vector `v`. -/
def ofSphere (v : sphereBundle RightQuaternion N.line.Fiber) : P :=
  (RightQuaternion.unit (show RightQuaternion from v.1.2) (mem_sphereBundle.1 v.2))⁻¹ •
    N.localSection (N.line.indexAt v.1.proj) v.1.proj

omit [ContinuousSMul UnitQuaternion P] in
/-- The point given by a unit vector can be computed in every trivialization. -/
theorem ofSphere_eq {i : ℕ} (v : sphereBundle RightQuaternion N.line.Fiber)
    (hv : v.1.proj ∈ N.base i) : N.ofSphere v =
      (RightQuaternion.unit (N.line.localTriv i v.1).2
        ((N.norm_localTriv i v.1).trans (mem_sphereBundle.1 v.2)))⁻¹ •
          N.localSection i v.1.proj := by
  obtain ⟨⟨b, q⟩, hq⟩ := v
  induction b using Quotient.inductionOn with | _ x
  have hj : 0 < N.rho (N.line.indexAt (proj x)) x := N.line.mem_baseSet_at (proj x)
  have h : RightQuaternion.unit (N.line.localTriv i ⟨proj x, q⟩).2
      ((N.norm_localTriv i ⟨proj x, q⟩).trans (mem_sphereBundle.1 hq)) =
        N.change (N.line.indexAt (proj x)) i (proj x) *
          RightQuaternion.unit (show RightQuaternion from q) (mem_sphereBundle.1 hq) :=
    Subtype.ext rfl
  change (RightQuaternion.unit (show RightQuaternion from q) (mem_sphereBundle.1 hq))⁻¹ •
    N.localSection (N.line.indexAt (proj x)) (proj x) =
      (RightQuaternion.unit (N.line.localTriv i ⟨proj x, q⟩).2 _)⁻¹ • N.localSection i (proj x)
  rw [h, N.localSection_proj hj, N.localSection_proj hv, N.change_proj hj hv, mul_inv_rev,
    mul_inv_rev, inv_inv, mul_smul, mul_smul, smul_inv_smul]

/-- The point given by a unit vector depends continuously on the vector. -/
theorem continuous_ofSphere : Continuous N.ofSphere := by
  refine continuous_iff_continuousAt.2 fun v ↦ ?_
  let i := N.line.indexAt v.1.proj
  let D : Set (sphereBundle RightQuaternion N.line.Fiber) :=
    Subtype.val ⁻¹' (N.line.localTriv i).source
  have hD : IsOpen D := (N.line.localTriv i).open_source.preimage continuous_subtype_val
  have hv : v ∈ D := N.line.mem_baseSet_at v.1.proj
  have h₁ : ContinuousOn (fun w : sphereBundle RightQuaternion N.line.Fiber ↦
      RightQuaternion.unit (N.line.localTriv i w.1).2
        ((N.norm_localTriv i w.1).trans (mem_sphereBundle.1 w.2))) D := by
    refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    exact continuous_snd.comp_continuousOn ((N.line.localTriv i).continuousOn.comp
      continuous_subtype_val.continuousOn fun _ h ↦ h)
  have h₂ : ContinuousOn (fun w : sphereBundle RightQuaternion N.line.Fiber ↦
      N.localSection i w.1.proj) D :=
    (N.continuousOn_localSection i).comp
      ((FiberBundle.continuous_proj _ _).comp continuous_subtype_val).continuousOn fun _ hw ↦ hw
  exact ((h₁.inv.smul h₂).congr fun w hw ↦ N.ofSphere_eq w hw).continuousAt (hD.mem_nhds hv)

/-- **The principal bundle as a sphere bundle**: `x ↦ [x, 1]` is a homeomorphism from `P` onto the
unit sphere bundle of `P ×_{S³} ℍ`. -/
def sphereHomeomorph : P ≃ₜ sphereBundle RightQuaternion N.line.Fiber where
  toFun := N.toSphere
  invFun := N.ofSphere
  left_inv x := by
    have hj : 0 < N.rho (N.line.indexAt (proj x)) x := N.line.mem_baseSet_at (proj x)
    have h : RightQuaternion.unit ((N.c (N.line.indexAt (proj x)) x)⁻¹ • RightQuaternion.of 1)
        ((RightQuaternion.norm_unit_smul _ _).trans (norm_one (α := ℍ))) =
          (N.c (N.line.indexAt (proj x)) x)⁻¹ := Subtype.ext (mul_one _)
    change (RightQuaternion.unit ((N.c (N.line.indexAt (proj x)) x)⁻¹ • RightQuaternion.of 1)
      ((RightQuaternion.norm_unit_smul _ _).trans (norm_one (α := ℍ))))⁻¹ •
        N.localSection (N.line.indexAt (proj x)) (proj x) = x
    rw [h, N.localSection_proj hj, inv_inv, smul_inv_smul]
  right_inv v := by
    obtain ⟨⟨b, q⟩, hq⟩ := v
    induction b using Quotient.inductionOn with | _ x
    have hj : 0 < N.rho (N.line.indexAt (proj x)) x := N.line.mem_baseSet_at (proj x)
    let u : UnitQuaternion :=
      RightQuaternion.unit (show RightQuaternion from q) (mem_sphereBundle.1 hq)
    refine Subtype.ext ?_
    have h : N.toLine (u⁻¹ • N.localSection (N.line.indexAt (proj x)) (proj x),
        RightQuaternion.of 1) = N.toLine (x, N.c (N.line.indexAt (proj x)) x • u •
          RightQuaternion.of 1) := by
      rw [← N.toLine_smul (N.c (N.line.indexAt (proj x)) x * u), N.localSection_proj hj]
      refine congrArg N.toLine (Prod.ext ?_ (mul_smul _ _ _))
      change (N.c (N.line.indexAt (proj x)) x * u) • u⁻¹ •
        (N.c (N.line.indexAt (proj x)) x)⁻¹ • x = x
      rw [mul_smul, smul_inv_smul, smul_inv_smul]
    refine h.trans (congrArg (TotalSpace.mk (proj x)) ?_)
    refine (inv_smul_smul (N.c (N.line.indexAt (proj x)) x) (u • RightQuaternion.of 1)).trans ?_
    exact mul_one (RightQuaternion.val q)
  continuous_toFun :=
    (N.continuous_toLine.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  continuous_invFun := N.continuous_ofSphere

/-! ### Euler classes and the Gysin sequence -/

omit [ContinuousSMul UnitQuaternion P] in
/-- The bundle has a countable partition of unity subordinate to trivializing sets. -/
theorem isCountablyNumerable [ContinuousConstSMul UnitQuaternion P] :
    IsCountablyNumerable RightQuaternion N.line.Fiber :=
  ⟨N.partition, fun i ↦ ⟨N.line.localTriv i,
    Trivialization.isLinear_restrictScalars ℝ ℂ _, fun _ h ↦ h⟩⟩

variable {K : Type} [CommRing K]

omit [ContinuousSMul UnitQuaternion P] in
/-- A class in `H⁴(P/S³; K)` is an **Euler class of the bundle `P ×_{S³} ℍ`** if it is the Euler
class of a class in `H⁴(E, E ∖ 0; K)` that restricts to a generator of the relative cohomology of
every fibre. -/
def IsEulerClass (e : (TopCat.of (orbitRel.Quotient UnitQuaternion P)).singularCohomology
    (ModuleCat.of K K) K (ModuleCat.of K K) 4) : Prop :=
  ∃ u : (thomPair RightQuaternion N.line.Fiber).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) 4,
    GeneratesOnFibers RightQuaternion N.line.Fiber u ∧
      eulerOf RightQuaternion N.line.Fiber u = e

omit [ContinuousSMul UnitQuaternion P] in
variable (K) in
/-- The bundle `P ×_{S³} ℍ` has an Euler class with coefficients in every commutative ring. -/
theorem exists_isEulerClass :
    ∃ e : (TopCat.of (orbitRel.Quotient UnitQuaternion P)).singularCohomology
    (ModuleCat.of K K) K (ModuleCat.of K K) 4, N.IsEulerClass e := by
  suffices H : ∀ r, finrank ℝ RightQuaternion = r →
      ∃ u : (thomPair RightQuaternion N.line.Fiber).singularCohomology (ModuleCat.of K K) K
        (ModuleCat.of K K) r, GeneratesOnFibers RightQuaternion N.line.Fiber u by
    obtain ⟨u, hu⟩ := H 4 RightQuaternion.finrank_real
    exact ⟨_, u, hu, rfl⟩
  rintro r rfl
  obtain ⟨u, hu⟩ :=
    (VectorBundleOrientation.complex RightQuaternion N.line.Fiber).exists_isThomClass
    (by rw [Fintype.card_fin, finrank_real_eq_two_mul_finrank_complex]) K
  exact ⟨u, (isThomClass_iff.1 hu).2⟩

variable {N}

/-- **The Gysin sequence of a principal `S³`-bundle `P → P/S³`**, for an Euler class `e` of the
bundle `P ×_{S³} ℍ` and all coefficients `M`. The pullback to `P` is injective in the degrees below
four. -/
theorem IsEulerClass.exists_gysin
    {e : (TopCat.of (orbitRel.Quotient UnitQuaternion P)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) 4} (M : ModuleCat.{0} K) (he : N.IsEulerClass e) :
    (∃ ψ : ∀ n p, n + 1 = p + 4 →
      ((TopCat.of P).singularCohomology (ModuleCat.of K K) K M n
        →ₗ[K] (TopCat.of (orbitRel.Quotient UnitQuaternion P)).singularCohomology
          (ModuleCat.of K K) K M p),
      (∀ p n (h : p + 4 = n), Function.Exact (cupRight M e p n h)
        (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
          (TopCat.ofHom ⟨proj (P := P), continuous_quotient_mk'⟩) n)) ∧
      (∀ n p (h : n + 1 = p + 4), Function.Exact
        (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
          (TopCat.ofHom ⟨proj (P := P), continuous_quotient_mk'⟩) n) (ψ n p h)) ∧
      ∀ n p (h : n + 1 = p + 4),
        Function.Exact (ψ n p h) (cupRight M e p (n + 1) h.symm)) ∧
    ∀ n < 4, Function.Injective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := M) (TopCat.ofHom ⟨proj (P := P), continuous_quotient_mk'⟩) n) := by
  obtain ⟨u, hu, rfl⟩ := he
  let a := N.sphereHomeomorph.toHomotopyEquiv.trans
    (gaugeSphereBundleHomotopyEquiv (E := N.line.Fiber)
      (isFiberGauge_norm ContinuousFiberNorm.continuous_norm))
  have hq : TopCat.ofHom a.toFun ≫ puncturedProj RightQuaternion N.line.Fiber =
      TopCat.ofHom ⟨proj (P := P), continuous_quotient_mk'⟩ := by
    refine TopCat.ext fun x ↦ ?_
    refine (thomPairProj_apply RightQuaternion N.line.Fiber _).trans ?_
    exact congrArg TotalSpace.proj (coe_gaugeSphereBundleHomotopyEquiv
      (isFiberGauge_norm ContinuousFiberNorm.continuous_norm) (N.toSphere x))
  refine ⟨TopComb.exists_gysin (fun p n h ↦ bijective_thomMap_of_generatesOnFibers M
    N.isCountablyNumerable RightQuaternion.finrank_real (by norm_num) hu h) a _ hq,
    fun n hn ↦ injective_of_isZero_thomPair ?_ a _ hq⟩
  exact isZero_singularCohomology_thomPair (F := RightQuaternion) (E := N.line.Fiber)
    (ModuleCat.of K K) M (by rwa [RightQuaternion.finrank_real])

end QuaternionNumeration

end TopComb
