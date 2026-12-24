module

public import TopComb.ClassifyingSpaces.Circle.Numeration
public import TauCeti.Topology.Covering.BalancedProduct.Basic
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
public import TauCeti.Topology.VectorBundle.SphereBundle.Basic
public import Mathlib.Topology.Algebra.Group.OpenMapping

/-!
# Powers of the line bundle of a circle action, and their sphere bundles

Let `P` be a circle space with a numeration, for example a numerable principal circle bundle, and
let `V_m` be the complex numbers with the action `λ · z = λᵐ z`. We construct the complex line
bundle over `P/S¹` whose transition functions are the `m`-th powers of those of `P ×_{S¹} V₁`. Its
total space is `P ×_{S¹} V_m`, and its unit sphere bundle is `P/μ_m → P/S¹`, where `μ_m ⊂ S¹` is the
group of the `m`-th roots of unity: this is Lemma (2.3) of T. tom Dieck, *Transformation Groups*
(de Gruyter 1987), III.2, p. 185.

* `TopComb.CircleNumeration.powerLine`: the line bundle;
* `TopComb.CircleNumeration.balancedHomeomorph`: its total space is `P ×_{S¹} V_m`;
* `TopComb.CircleNumeration.rootsQuotientHomeomorph`: its sphere bundle is `P/μ_m`;
* `TopComb.CircleNumeration.sphereHomeomorph`: the case `m = 1`, `P ≅ S(P ×_{S¹} ℂ)`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti Bundle

namespace TopComb

/-- The complex numbers with the circle action `λ · z = λᵐ z`. -/
def CirclePowerRep (_ : ℕ) : Type := ℂ

namespace CirclePowerRep

variable (m : ℕ)

/-- The norm of `ℂ`. -/
instance : NormedAddCommGroup (CirclePowerRep m) := inferInstanceAs (NormedAddCommGroup ℂ)

/-- The complex number underlying a vector of `V_m`. -/
abbrev val (z : CirclePowerRep m) : ℂ := z

/-- The underlying complex number is continuous. -/
theorem continuous_val : Continuous (val m) := continuous_id

/-- The action `λ · z = λᵐ z`. -/
instance : MulAction Circle (CirclePowerRep m) where
  smul g z := (((g ^ m : Circle) : ℂ) * val m z : ℂ)
  one_smul z := show ((1 ^ m : Circle) : ℂ) * val m z = z by
    rw [one_pow, Circle.coe_one, one_mul]
  mul_smul g h z := show (((g * h) ^ m : Circle) : ℂ) * val m z = ((g ^ m : Circle) : ℂ) *
    (((h ^ m : Circle) : ℂ) * val m z) by rw [mul_pow, Circle.coe_mul, mul_assoc]

/-- The action on `V_m`. -/
theorem smul_def (g : Circle) (z : CirclePowerRep m) :
    val m (g • z) = ((g ^ m : Circle) : ℂ) * val m z := rfl

/-- The action `λ · z = λᵐ z` is continuous. -/
instance : ContinuousSMul Circle (CirclePowerRep m) where
  continuous_smul := show Continuous fun z : Circle × ℂ ↦ ((z.1 ^ m : Circle) : ℂ) * z.2 by fun_prop

end CirclePowerRep

/-- The group of the `m`-th roots of unity in the circle. -/
def circleRoots (m : ℕ) : Subgroup Circle := (powMonoidHom m : Circle →* Circle).ker

/-- Membership in the group of the `m`-th roots of unity. -/
@[simp] theorem mem_circleRoots {m : ℕ} {g : Circle} : g ∈ circleRoots m ↔ g ^ m = 1 := Iff.rfl

/-- Every point of the circle has an `m`-th root, `m ≥ 1`. -/
theorem exists_circle_pow_eq {m : ℕ} (hm : m ≠ 0) (z : Circle) : ∃ w : Circle, w ^ m = z := by
  refine ⟨Circle.exp (Complex.arg z / m), ?_⟩
  rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm), Circle.exp_arg]

/-- The `m`-th power map of the circle is open, `m ≥ 1`. -/
theorem isOpenMap_circle_pow {m : ℕ} (hm : m ≠ 0) : IsOpenMap fun z : Circle ↦ z ^ m := by
  exact (powMonoidHom m : Circle →* Circle).isOpenMap_of_sigmaCompact (exists_circle_pow_eq hm)
    (continuous_pow m)

namespace CircleNumeration

variable {P : Type} [TopologicalSpace P] [MulAction Circle P] (N : CircleNumeration P) (m : ℕ)

/-- The complex line bundle over `P/S¹` with transition functions `(c_j / c_i)⁻ᵐ`. For `m = 1` it
is the line bundle associated with `P`, and for general `m` it is the `m`-th tensor power of
that one, given by the `m`-th powers of the transition functions. -/
def powerLine : VectorBundleCore ℂ (orbitRel.Quotient Circle P) ℂ ℕ where
  baseSet := N.base
  isOpen_baseSet := N.isOpen_base
  indexAt b := (N.exists_mem_base b).choose
  mem_baseSet_at b := (N.exists_mem_base b).choose_spec
  coordChange i j b := ContinuousLinearMap.mul ℂ ℂ (((N.change i j b)⁻¹ ^ m : Circle) : ℂ)
  coordChange_self i b _ z := by
    change (((N.change i i b)⁻¹ ^ m : Circle) : ℂ) * z = z
    simp
  continuousOn_coordChange i j :=
    (ContinuousLinearMap.mul ℂ ℂ).continuous.comp_continuousOn
      (continuous_subtype_val.comp_continuousOn ((N.continuousOn_change i j).inv.pow m))
  coordChange_comp i j k b _ z := by
    change (((N.change j k b)⁻¹ ^ m : Circle) : ℂ) * ((((N.change i j b)⁻¹ ^ m : Circle) : ℂ) * z) =
      (((N.change i k b)⁻¹ ^ m : Circle) : ℂ) * z
    rw [← mul_assoc, ← Circle.coe_mul, ← mul_pow, ← mul_inv, N.change_mul_change]

/-- The change of coordinates of the line bundle. -/
theorem powerLine_coordChange (i j : ℕ) (b) (z : ℂ) :
    (N.powerLine m).coordChange i j b z = (((N.change i j b)⁻¹ ^ m : Circle) : ℂ) * z := rfl

/-- The transition functions of the `m`-th power line on a product of `m` vectors are the product
of the transition functions of the first power: the map `(z₁, …, z_m) ↦ z₁ ⋯ z_m` from the `m`-fold
tensor power is compatible with the changes of coordinates. -/
theorem powerLine_coordChange_prod (i j : ℕ) (b) (z : Fin m → ℂ) :
    (N.powerLine m).coordChange i j b (∏ k, z k) =
      ∏ k, (N.powerLine 1).coordChange i j b (z k) := by
  simp only [powerLine_coordChange, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_one, Circle.coe_pow]

/-- The fibre of the power line is `ℂ` with its norm. -/
instance (b : orbitRel.Quotient Circle P) : NormedAddCommGroup ((N.powerLine m).Fiber b) :=
  inferInstanceAs (NormedAddCommGroup ℂ)

/-- The fibres are normed complex lines. -/
instance (b : orbitRel.Quotient Circle P) : NormedSpace ℂ ((N.powerLine m).Fiber b) :=
  inferInstanceAs (NormedSpace ℂ ℂ)

/-- The value of the `i`-th trivialization has the norm of the vector. -/
theorem norm_localTriv (i : ℕ) (v : TotalSpace ℂ (N.powerLine m).Fiber) :
    ‖((N.powerLine m).localTriv i v).2‖ = ‖v.2‖ := by
  change ‖(((N.change _ i v.1)⁻¹ ^ m : Circle) : ℂ) * (show ℂ from v.2)‖ = ‖(show ℂ from v.2)‖
  rw [norm_mul, Circle.norm_coe, one_mul]

/-- The norm of `ℂ` gives a continuous norm on the fibres. -/
instance : ContinuousFiberNorm ℂ (N.powerLine m).Fiber where
  continuous_norm := by
    refine continuous_iff_continuousAt.2 fun v ↦ ?_
    let i := (N.powerLine m).indexAt v.proj
    have hv : v ∈ ((N.powerLine m).localTriv i).source := (N.powerLine m).mem_baseSet_at v.proj
    refine ((continuous_norm.comp continuous_snd).continuousAt.comp
      (((N.powerLine m).localTriv i).continuousOn.continuousAt
        (((N.powerLine m).localTriv i).open_source.mem_nhds hv))).congr
      (Filter.Eventually.of_forall fun w ↦ N.norm_localTriv m i w)

/-- The map `P × V_m → L_m` onto the total space of the line bundle: the vector over `[x]` with
coordinate `c_i(x)⁻ᵐ z`. -/
def toLine (y : P × CirclePowerRep m) : TotalSpace ℂ (N.powerLine m).Fiber :=
  ⟨proj y.1, (((N.c ((N.powerLine m).indexAt (proj y.1)) y.1)⁻¹ ^ m : Circle) : ℂ) *
    CirclePowerRep.val m y.2⟩

/-- The map to the total space in the `i`-th trivialization. -/
theorem localTriv_toLine {i : ℕ} (y : P × CirclePowerRep m) (hi : 0 < N.rho i y.1) :
    (N.powerLine m).localTriv i (N.toLine m y) =
      (proj y.1, (((N.c i y.1)⁻¹ ^ m : Circle) : ℂ) * CirclePowerRep.val m y.2) := by
  refine Prod.ext rfl ?_
  have h : 0 < N.rho ((N.powerLine m).indexAt (proj y.1)) y.1 :=
    (N.powerLine m).mem_baseSet_at (proj y.1)
  change (((N.change ((N.powerLine m).indexAt (proj y.1)) i (proj y.1))⁻¹ ^ m : Circle) : ℂ) *
    ((((N.c ((N.powerLine m).indexAt (proj y.1)) y.1)⁻¹ ^ m : Circle) : ℂ) *
      CirclePowerRep.val m y.2) = (((N.c i y.1)⁻¹ ^ m : Circle) : ℂ) * CirclePowerRep.val m y.2
  rw [← mul_assoc, ← Circle.coe_mul, ← mul_pow, ← mul_inv, N.change_proj h hi, div_mul_cancel]

/-- The map to the total space is constant on orbits. -/
theorem toLine_smul (g : Circle) (y : P × CirclePowerRep m) :
    N.toLine m (g • y) = N.toLine m y := by
  obtain ⟨i, hi⟩ := N.exists_pos y.1
  have hi' : 0 < N.rho i (g • y).1 := by rwa [Prod.smul_fst, N.rho_smul]
  refine ((N.powerLine m).localTriv i).injOn hi' hi ?_
  refine (N.localTriv_toLine m _ hi').trans (Eq.trans ?_ (N.localTriv_toLine m _ hi).symm)
  refine Prod.ext (Quotient.sound ⟨g, rfl⟩) ?_
  change (((N.c i (g • y.1))⁻¹ ^ m : Circle) : ℂ) *
    (((g ^ m : Circle) : ℂ) * CirclePowerRep.val m y.2) = _
  rw [← mul_assoc, ← Circle.coe_mul, ← mul_pow, N.c_smul hi, mul_inv_rev, inv_mul_cancel_right]

/-- Two points have the same image in the total space exactly if they lie in one orbit. -/
theorem toLine_eq_iff {y z : P × CirclePowerRep m} :
    N.toLine m y = N.toLine m z ↔ ∃ g : Circle, g • z = y := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ ↦ by rw [← hg, N.toLine_smul]⟩
  obtain ⟨g, hg⟩ : ∃ g : Circle, g • z.1 = y.1 :=
    Quotient.exact (s := orbitRel Circle P) (congrArg TotalSpace.proj h)
  refine ⟨g, Prod.ext hg ?_⟩
  obtain ⟨i, hi⟩ := N.exists_pos y.1
  have hi' : 0 < N.rho i (g • z).1 := by rwa [Prod.smul_fst, hg]
  have h' := congrArg (fun v ↦ ((N.powerLine m).localTriv i v).2)
    ((N.toLine_smul m g z).trans h.symm)
  rw [congrArg Prod.snd (N.localTriv_toLine m _ hi'), congrArg Prod.snd (N.localTriv_toLine m _ hi),
    show (g • z).1 = y.1 from hg] at h'
  exact mul_left_cancel₀ (M₀ := ℂ) (Circle.coe_ne_zero _) h'

/-- The map to the total space is onto. -/
theorem toLine_surjective : Function.Surjective (N.toLine m) := by
  rintro ⟨b, z⟩
  induction b using Quotient.inductionOn with | _ x
  let w : Circle := N.c ((N.powerLine m).indexAt (proj x)) x
  let z' : ℂ := z
  let y : ℂ := ((w ^ m : Circle) : ℂ) * z'
  let y' : CirclePowerRep m := y
  refine ⟨(x, y'), congrArg (TotalSpace.mk (proj x)) ?_⟩
  change ((w⁻¹ ^ m : Circle) : ℂ) * (((w ^ m : Circle) : ℂ) * z') = z'
  rw [← mul_assoc, ← Circle.coe_mul, ← mul_pow, inv_mul_cancel, one_pow, Circle.coe_one,
        one_mul]

/-- The map to the total space is continuous. -/
theorem continuous_toLine : Continuous (N.toLine m) := by
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  obtain ⟨i, hi⟩ := N.exists_pos y.1
  let D : Set (P × CirclePowerRep m) := {y | 0 < N.rho i y.1}
  have hD : IsOpen D := (N.isOpen_pos i).preimage continuous_fst
  let f : P × CirclePowerRep m → orbitRel.Quotient Circle P × ℂ := fun y ↦
    (proj y.1, (((N.c i y.1)⁻¹ ^ m : Circle) : ℂ) * CirclePowerRep.val m y.2)
  have hf : ContinuousOn f D :=
    (continuous_quotient_mk'.comp continuous_fst).continuousOn.prodMk
      ((continuous_subtype_val.comp_continuousOn
        (((N.continuousOn_c i).comp continuousOn_fst fun _ h ↦ h).inv.pow m)).mul
          (show Continuous fun y : P × ℂ ↦ y.2 from continuous_snd).continuousOn)
  have h : ContinuousOn (N.toLine m) D := by
    refine (((N.powerLine m).localTriv i).toOpenPartialHomeomorph.continuousOn_symm.comp hf
      fun y hy ↦ ((N.powerLine m).mem_localTriv_target i _).2 hy).congr fun y hy ↦ ?_
    refine (((N.powerLine m).localTriv i).toOpenPartialHomeomorph.left_inv
      (x := N.toLine m y) hy).symm.trans (congrArg _ (N.localTriv_toLine m y hy))
  exact h.continuousAt (hD.mem_nhds hi)

/-- The unit vector `1` of `V_m`. -/
abbrev _root_.TopComb.CirclePowerRep.one : CirclePowerRep m := (1 : ℂ)

/-- The map `x ↦ [x, 1]` from `P` to the unit sphere bundle of the line bundle. -/
def toSphere (x : P) : sphereBundle ℂ (N.powerLine m).Fiber :=
  ⟨N.toLine m (x, CirclePowerRep.one m), mem_sphereBundle.2 (by
    change ‖(((N.c ((N.powerLine m).indexAt (proj x)) x)⁻¹ ^ m : Circle) : ℂ) * (1 : ℂ)‖ = 1
    rw [mul_one, Circle.norm_coe])⟩

/-- The map to the sphere bundle lies over the orbit projection. -/
theorem sphereBundleProj_toSphere (x : P) :
    sphereBundleProj ℂ (N.powerLine m).Fiber (N.toSphere m x) = proj x :=
  sphereBundleProj_apply _ _ _

/-- The map to the sphere bundle is continuous. -/
theorem continuous_toSphere : Continuous (N.toSphere m) :=
  ((N.continuous_toLine m).comp (continuous_id.prodMk continuous_const)).subtype_mk _

/-- Two points have the same image in the sphere bundle exactly if they differ by an `m`-th root
of unity. -/
theorem toSphere_eq_iff {x y : P} :
    N.toSphere m x = N.toSphere m y ↔ ∃ g : circleRoots m, g • y = x := by
  rw [Subtype.ext_iff]
  refine (N.toLine_eq_iff m).trans ⟨fun ⟨g, hg⟩ ↦ ⟨⟨g, ?_⟩, congrArg Prod.fst hg⟩, fun ⟨g, hg⟩ ↦
    ⟨g, Prod.ext hg ?_⟩⟩
  · have h : ((g ^ m : Circle) : ℂ) * 1 = 1 := congrArg Prod.snd hg
    exact mem_circleRoots.2 (Circle.ext (by simpa using h))
  · change ((g.1 ^ m : Circle) : ℂ) * 1 = 1
    rw [mem_circleRoots.1 g.2, Circle.coe_one, mul_one]

/-- The map to the sphere bundle is onto for `m ≥ 1`. -/
theorem toSphere_surjective (hm : m ≠ 0) : Function.Surjective (N.toSphere m) := by
  rintro ⟨v, hv⟩
  obtain ⟨⟨x, z⟩, rfl⟩ := N.toLine_surjective m v
  have hz : ‖CirclePowerRep.val m z‖ = 1 := by
    have h : ‖(((N.c ((N.powerLine m).indexAt (proj x)) x)⁻¹ ^ m : Circle) : ℂ) *
      CirclePowerRep.val m z‖ = 1 := mem_sphereBundle.1 hv
    rwa [norm_mul, Circle.norm_coe, one_mul] at h
  obtain ⟨g, hg⟩ := exists_circle_pow_eq hm ⟨CirclePowerRep.val m z, mem_sphere_zero_iff_norm.2 hz⟩
  refine ⟨g⁻¹ • x, Subtype.ext ((N.toLine_eq_iff m).2 ⟨g⁻¹, Prod.ext rfl ?_⟩)⟩
  change ((g⁻¹ ^ m : Circle) : ℂ) * CirclePowerRep.val m z = 1
  rw [show CirclePowerRep.val m z = ((g ^ m : Circle) : ℂ) from (congrArg Subtype.val hg).symm,
    ← Circle.coe_mul, ← mul_pow, inv_mul_cancel, one_pow, Circle.coe_one]

variable [ContinuousSMul Circle P]

/-- The map `P × V_m → L_m` is open. -/
theorem isOpenMap_toLine : IsOpenMap (N.toLine m) := by
  intro W hW
  let T := (N.powerLine m).localTriv
  let D (i : ℕ) : Set (P × CirclePowerRep m) := {y | 0 < N.rho i y.1}
  let f (i : ℕ) (y : P × CirclePowerRep m) : orbitRel.Quotient Circle P × ℂ :=
    (proj y.1, (((N.c i y.1)⁻¹ ^ m : Circle) : ℂ) * CirclePowerRep.val m y.2)
  have hf (i : ℕ) : IsOpen (f i '' (W ∩ D i)) := by
    let E : Set P := {x | 0 < N.rho i x}
    let v : E × ℂ → ℂ := fun z ↦ ((N.c i z.1 ^ m : Circle) : ℂ) * z.2
    have hv : Continuous v := (continuous_subtype_val.comp
      (((continuousOn_iff_continuous_domRestrict.1 (N.continuousOn_c i)).comp
        continuous_fst).pow m)).mul continuous_snd
    let a : E × ℂ → P × CirclePowerRep m := fun z ↦ (z.1.1, v z)
    have ha : Continuous a := (continuous_subtype_val.comp continuous_fst).prodMk hv
    have ho : IsOpenMap (Prod.map (fun x : E ↦ proj x.1) (id : ℂ → ℂ)) :=
      (isOpenQuotientMap_proj.isOpenMap.comp (N.isOpen_pos i).isOpenMap_subtype_val).prodMap .id
    convert ho _ (hW.preimage ha) using 1
    ext ⟨b, z⟩
    constructor
    · rintro ⟨⟨x, w⟩, ⟨hx, hi⟩, hxz⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hxz
      refine ⟨(⟨x, hi⟩, _), ?_, rfl⟩
      refine (congrArg (fun y ↦ (x, y) ∈ W) ?_).mpr hx
      change ((N.c i x ^ m : Circle) : ℂ) * ((((N.c i x)⁻¹ ^ m : Circle) : ℂ) *
        CirclePowerRep.val m w) = CirclePowerRep.val m w
      rw [← mul_assoc, ← Circle.coe_mul, ← mul_pow, mul_inv_cancel, one_pow, Circle.coe_one,
        one_mul]
    · rintro ⟨⟨⟨x, hi⟩, w⟩, hw, hxz⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hxz
      refine ⟨_, ⟨hw, hi⟩, Prod.ext rfl ?_⟩
      change (((N.c i x)⁻¹ ^ m : Circle) : ℂ) * (((N.c i x ^ m : Circle) : ℂ) * w) = w
      rw [← mul_assoc, ← Circle.coe_mul, ← mul_pow, inv_mul_cancel, one_pow, Circle.coe_one,
        one_mul]
  have hu : N.toLine m '' W = ⋃ i, (T i).source ∩ T i ⁻¹' (f i '' (W ∩ D i)) := by
    ext v
    simp only [mem_iUnion]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, hi⟩ := N.exists_pos y.1
      exact ⟨i, hi, y, ⟨hy, hi⟩, (N.localTriv_toLine m y hi).symm⟩
    · rintro ⟨i, hv, y, ⟨hy, hi⟩, hyv⟩
      exact ⟨y, hy, (T i).injOn hi hv ((N.localTriv_toLine m y hi).trans hyv)⟩
  rw [hu]
  exact isOpen_iUnion fun i ↦
    (T i).toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage (T i).open_source (hf i)

/-- **The total space of the power line is `P ×_{S¹} V_m`** (T. tom Dieck, *Transformation Groups*,
III.2, proof of (2.3), p. 185). -/
def balancedHomeomorph :
    BalancedProduct Circle P (CirclePowerRep m) ≃ₜ TotalSpace ℂ (N.powerLine m).Fiber :=
  (Equiv.ofBijective
    (Quotient.lift (N.toLine m) fun _ _ h ↦ (N.toLine_eq_iff m).2 h)
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ h ↦ Quotient.sound ((N.toLine_eq_iff m).1 h),
      fun v ↦ (N.toLine_surjective m v).imp' (Quotient.mk _)
        fun _ h ↦ h⟩).toHomeomorphOfContinuousOpen
    ((N.continuous_toLine m).quotient_lift _)
    (IsOpenMap.of_comp (f := Quotient.mk (orbitRel Circle (P × CirclePowerRep m)))
      continuous_quotient_mk' Quotient.mk_surjective (N.isOpenMap_toLine m))

/-- The homeomorphism from the balanced product maps the class of `(x, z)` to the vector with
coordinates `c_i(x)⁻ᵐ z`. -/
@[simp] theorem balancedHomeomorph_mk (x : P) (z : CirclePowerRep m) :
    N.balancedHomeomorph m (BalancedProduct.mk Circle x z) = N.toLine m (x, z) := rfl

/-- The map `P → S(L_m)`, `x ↦ [x, 1]`, is open for `m ≥ 1`. -/
theorem isOpenMap_toSphere (hm : m ≠ 0) : IsOpenMap (N.toSphere m) := by
  intro W hW
  let T := (N.powerLine m).localTriv
  let D (i : ℕ) : Set P := {x | 0 < N.rho i x}
  let j : orbitRel.Quotient Circle P × Circle → orbitRel.Quotient Circle P × ℂ :=
    Prod.map id Subtype.val
  have hj : IsEmbedding j := IsEmbedding.id.prodMap .subtypeVal
  let f (i : ℕ) (x : P) : orbitRel.Quotient Circle P × Circle := (proj x, (N.c i x)⁻¹ ^ m)
  have hf (i : ℕ) : IsOpen (f i '' (W ∩ D i)) := by
    have h := (IsOpenMap.id.prodMap ((isOpenMap_circle_pow hm).comp
      (Homeomorph.inv Circle).isOpenMap)) _
        (N.isOpen_image_chart i (hW.inter (N.isOpen_pos i)) fun x hx ↦ hx.2)
    rw [← image_comp] at h
    exact h
  choose O hO hOf using fun i ↦ hj.isInducing.isOpen_iff.1 (hf i)
  have hT (i : ℕ) (x : P) (hi : 0 < N.rho i x) : T i (N.toSphere m x).1 = j (f i x) := by
    refine (N.localTriv_toLine m (x, CirclePowerRep.one m) hi).trans (Prod.ext rfl ?_)
    exact mul_one _
  have hu : N.toSphere m '' W = ⋃ i, Subtype.val ⁻¹' ((T i).source ∩ T i ⁻¹' O i) := by
    ext v
    simp only [mem_iUnion]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := N.exists_pos x
      refine ⟨i, hi, ?_⟩
      change T i (N.toSphere m x).1 ∈ O i
      rw [hT i x hi]
      exact (hOf i).ge ⟨x, ⟨hx, hi⟩, rfl⟩
    · rintro ⟨i, hv, hvO⟩
      have hn : ‖(T i v.1).2‖ = 1 := (N.norm_localTriv m i v.1).trans (mem_sphereBundle.1 v.2)
      let u : orbitRel.Quotient Circle P × Circle :=
        ((T i v.1).1, ⟨(T i v.1).2, mem_sphere_zero_iff_norm.2 hn⟩)
      obtain ⟨x, ⟨hx, hi⟩, hxu⟩ := (hOf i).le (show u ∈ j ⁻¹' O i from hvO)
      refine ⟨x, hx, Subtype.ext ((T i).injOn hi hv ((hT i x hi).trans ?_))⟩
      rw [hxu]
      rfl
  rw [hu]
  exact isOpen_iUnion fun i ↦ ((T i).toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
    (T i).open_source (hO i)).preimage continuous_subtype_val

/-- **The sphere bundle of the `m`-th power line** (T. tom Dieck, *Transformation Groups*,
III.(2.3), p. 185). For `m ≥ 1` the map `[x] ↦ [x, 1]` is a homeomorphism from the quotient `P/μ_m`
by the `m`-th roots of unity onto the unit sphere bundle of `P ×_{S¹} V_m`. -/
def rootsQuotientHomeomorph (hm : m ≠ 0) :
    orbitRel.Quotient (circleRoots m) P ≃ₜ sphereBundle ℂ (N.powerLine m).Fiber :=
  (Equiv.ofBijective
    (Quotient.lift (N.toSphere m) fun _ _ h ↦ (N.toSphere_eq_iff m).2 h)
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ h ↦ Quotient.sound ((N.toSphere_eq_iff m).1 h),
      fun v ↦ (N.toSphere_surjective m hm v).imp' (Quotient.mk _)
        fun _ h ↦ h⟩).toHomeomorphOfContinuousOpen
    ((N.continuous_toSphere m).quotient_lift _)
    (IsOpenMap.of_comp (f := Quotient.mk (orbitRel (circleRoots m) P))
      continuous_quotient_mk' Quotient.mk_surjective (N.isOpenMap_toSphere m hm))

/-- The value of the homeomorphism on the class of a point. -/
@[simp] theorem rootsQuotientHomeomorph_mk (hm : m ≠ 0) (x : P) :
    N.rootsQuotientHomeomorph m hm (Quotient.mk _ x) = N.toSphere m x := rfl

/-- The homeomorphism `P/μ_m ≅ S(L_m)` lies over the orbit space `P/S¹`. -/
theorem sphereBundleProj_rootsQuotientHomeomorph (hm : m ≠ 0) (x : P) :
    sphereBundleProj ℂ (N.powerLine m).Fiber
      (N.rootsQuotientHomeomorph m hm (Quotient.mk _ x)) = proj x :=
  sphereBundleProj_apply _ _ _

/-- **The principal bundle as a sphere bundle**: `x ↦ [x, 1]` is a homeomorphism from `P` onto the
unit sphere bundle of the associated line bundle `P ×_{S¹} ℂ`. -/
def sphereHomeomorph : P ≃ₜ sphereBundle ℂ (N.powerLine 1).Fiber :=
  (Equiv.ofBijective (N.toSphere 1)
    ⟨fun x y h ↦ by
      obtain ⟨g, rfl⟩ := (N.toSphere_eq_iff 1).1 h
      have : g = 1 := Subtype.ext ((pow_one _).symm.trans (mem_circleRoots.1 g.2))
      rw [this, one_smul],
      N.toSphere_surjective 1 one_ne_zero⟩).toHomeomorphOfContinuousOpen
    (N.continuous_toSphere 1) (N.isOpenMap_toSphere 1 one_ne_zero)

/-- The values of the homeomorphism. -/
@[simp] theorem sphereHomeomorph_apply (x : P) : N.sphereHomeomorph x = N.toSphere 1 x := rfl

end CircleNumeration

end TopComb
