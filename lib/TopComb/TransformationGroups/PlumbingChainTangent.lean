module

public import TopComb.TransformationGroups.PlumbingOneTangent

/-!
# The tangent disk bundle of the sphere and its equivariant charts at the fixed points

Section V.8 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), pp. 267–268. The tangent disk bundle `E(τ_n)` of `Sⁿ ⊆ ℝ × ℝⁿ` consists of the pairs
`(u, v)` with `|u| = 1`, `|v| ≤ 1` and `u ⊥ v`. The group `O(n) ⊆ O(n + 1)` acts on it, and `Sⁿ` has
the two fixed points `±x₀`, `x₀ = (1, 0)`. The tangent disk at `x₀` is `Dⁿ`, with `O(n)` acting
linearly; parallel transport along the great circles through `x₀` gives the equivariant chart

  `φ : Dⁿ × Dⁿ → p⁻¹(Dⁿ)`, `φ(x, y) = ((c, z), (-⟪z, y⟫, y - ⟪z, y⟫/(1 + c) z))`,
  `z = (3/5) x`, `c = √(1 - |z|²)`,

over the invariant disk `{(a, z) ∈ Sⁿ | a ≥ 4/5}` about `x₀` (`TopComb.TangentDisk.chart`). The
reflection `(a, z) ↦ (-a, z)` of `ℝ × ℝⁿ` (`TopComb.TangentDisk.reflect`) carries it to a chart over
the disjoint disk `{a ≤ -4/5}` about `-x₀`.

* `TopComb.sphereTransport a x y`: the parallel transport of `y ∈ T_{x₀} Sⁿ = ℝⁿ` to the point
  `(a, x)` of `Sⁿ`, and `TopComb.poleCoord`, the transport back to `x₀`.
* `TopComb.poleCoord_reflect`: the transports `y`, `y'` of a tangent vector at `(a, x)`, `x ≠ 0`, to
  `x₀` and to `-x₀` are related by `y' = -θ_{x/|x|}(y)`; this is the clutching function of the
  tangent bundle.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix

open scoped RealInnerProductSpace

namespace TopComb

/-! ### Parallel transport along great circles -/

section Transport

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Parallel transport from the pole**: the transport of the tangent vector `y ∈ V` of the unit
sphere of `ℝ × V` at `(1, 0)` to the point `(a, x)`, along the great circle. -/
def sphereTransport (a : ℝ) (x y : V) : ℝ × V := (-⟪x, y⟫, y - (⟪x, y⟫ / (1 + a)) • x)

/-- **Parallel transport to the pole**: for a tangent vector `v = (b, w)` at `u = (a, x)`, the
transport `w - b/(1 + a) x` to the tangent space `V` at `(1, 0)`. -/
def poleCoord (p : (ℝ × V) × (ℝ × V)) : V := p.2.2 - (p.2.1 / (1 + p.1.1)) • p.1.2

/-- The reflection `(a, x) ↦ (-a, x)` in both vectors. -/
def poleReflect (p : (ℝ × V) × (ℝ × V)) : (ℝ × V) × (ℝ × V) :=
  ((-p.1.1, p.1.2), (-p.2.1, p.2.2))

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem poleReflect_poleReflect (p : (ℝ × V) × (ℝ × V)) : poleReflect (poleReflect p) = p :=
  Prod.ext (Prod.ext (neg_neg _) rfl) (Prod.ext (neg_neg _) rfl)

omit [InnerProductSpace ℝ V] in
theorem continuous_poleReflect :
    Continuous (poleReflect : (ℝ × V) × (ℝ × V) → (ℝ × V) × (ℝ × V)) := by
  unfold poleReflect
  fun_prop

variable {a : ℝ} {x : V}

theorem mul_add_inner_sphereTransport (h : a ^ 2 + ‖x‖ ^ 2 = 1) (ha : 1 + a ≠ 0) (y : V) :
    a * (sphereTransport a x y).1 + ⟪x, (sphereTransport a x y).2⟫ = 0 := by
  rw [sphereTransport, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    eq_sub_of_add_eq' h]
  field_simp
  ring

theorem norm_sq_sphereTransport (h : a ^ 2 + ‖x‖ ^ 2 = 1) (ha : 1 + a ≠ 0) (y : V) :
    (sphereTransport a x y).1 ^ 2 + ‖(sphereTransport a x y).2‖ ^ 2 = ‖y‖ ^ 2 := by
  rw [sphereTransport, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right, real_inner_comm, eq_sub_of_add_eq' h]
  field_simp
  ring

theorem poleCoord_sphereTransport (a : ℝ) (x y : V) :
    poleCoord ((a, x), sphereTransport a x y) = y := by
  change y - (⟪x, y⟫ / (1 + a)) • x - (-⟪x, y⟫ / (1 + a)) • x = y
  rw [neg_div, neg_smul]
  abel

theorem sphereTransport_poleCoord (h : a ^ 2 + ‖x‖ ^ 2 = 1) (ha : 1 + a ≠ 0) {v : ℝ × V}
    (hv : a * v.1 + ⟪x, v.2⟫ = 0) : sphereTransport a x (poleCoord ((a, x), v)) = v := by
  have h₁ : ⟪x, v.2 - (v.1 / (1 + a)) • x⟫ = -v.1 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, eq_sub_of_add_eq' h,
      eq_neg_of_add_eq_zero_right hv]
    field_simp
    ring
  refine Prod.ext ?_ ?_
  · change -⟪x, v.2 - (v.1 / (1 + a)) • x⟫ = _
    rw [h₁, neg_neg]
  · change v.2 - (v.1 / (1 + a)) • x - (⟪x, v.2 - (v.1 / (1 + a)) • x⟫ / (1 + a)) • x = _
    rw [h₁, neg_div, neg_smul]
    abel

theorem norm_poleCoord (h : a ^ 2 + ‖x‖ ^ 2 = 1) (ha : 1 + a ≠ 0) {v : ℝ × V}
    (hv : a * v.1 + ⟪x, v.2⟫ = 0) : ‖poleCoord ((a, x), v)‖ ^ 2 = v.1 ^ 2 + ‖v.2‖ ^ 2 := by
  have h₁ := norm_sq_sphereTransport h ha (poleCoord ((a, x), v))
  rwa [sphereTransport_poleCoord h ha hv, eq_comm] at h₁

/-- **The clutching function of the tangent bundle**: the transports `y`, `y'` of a tangent vector
at `(a, x)`, `x ≠ 0`, to `x₀` and to `-x₀` are related by `y' = -θ_{x/|x|}(y)`. -/
theorem poleCoord_poleReflect (h : a ^ 2 + ‖x‖ ^ 2 = 1) (hx : x ≠ 0) {v : ℝ × V}
    (hv : a * v.1 + ⟪x, v.2⟫ = 0) :
    poleCoord (poleReflect ((a, x), v)) = -sigmaTheta (‖x‖⁻¹ • x) (poleCoord ((a, x), v)) := by
  have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have h₀ : (1 + a) * (1 - a) ≠ 0 := by
    intro h'
    exact hn (by linarith)
  have ha : 1 + a ≠ 0 := left_ne_zero_of_mul h₀
  have ha' : 1 + -a ≠ 0 := by rw [← sub_eq_add_neg]; exact right_ne_zero_of_mul h₀
  have h₁ : ⟪x, v.2 - (v.1 / (1 + a)) • x⟫ = -v.1 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, eq_sub_of_add_eq' h,
      eq_neg_of_add_eq_zero_right hv]
    field_simp
    ring
  change v.2 - (-v.1 / (1 + -a)) • x = -sigmaTheta (‖x‖⁻¹ • x) (v.2 - (v.1 / (1 + a)) • x)
  rw [sigmaTheta, real_inner_smul_left, h₁, smul_smul, neg_sub, sub_sub, ← add_smul]
  congr 2
  have h₂ : 2 * (‖x‖⁻¹ * -v.1) * ‖x‖⁻¹ = -(2 * v.1 / ‖x‖ ^ 2) := by
    rw [div_eq_mul_inv, ← inv_pow]
    ring
  rw [h₂, eq_sub_of_add_eq' h, show (1 : ℝ) - a ^ 2 = (1 + a) * (1 + -a) by ring]
  field_simp
  ring

end Transport

/-! ### The tangent disk bundle -/

variable {n : ℕ}

variable (n) in
/-- The pairs `((a, x), (b, y))` with `(a, x)` a unit vector of `ℝ × ℝⁿ`, `(b, y)` of norm at most
`1` and `a b + ⟪x, y⟫ = 0`. -/
def tangentDiskSet : Set ((ℝ × EuclideanSpace ℝ (Fin n)) × (ℝ × EuclideanSpace ℝ (Fin n))) :=
  {p | p.1.1 ^ 2 + ‖p.1.2‖ ^ 2 = 1 ∧ p.2.1 ^ 2 + ‖p.2.2‖ ^ 2 ≤ 1 ∧
    p.1.1 * p.2.1 + ⟪p.1.2, p.2.2⟫ = 0}

variable (n) in
/-- **The tangent disk bundle `E(τ_n)` of `Sⁿ`** (Bredon, p. 267): the pairs `(u, v)`, `u ∈ Sⁿ` and
`v` a tangent vector of `Sⁿ ⊆ ℝ × ℝⁿ` at `u` of norm at most `1`. -/
def TangentDisk : Type := ↥(tangentDiskSet n)

namespace TangentDisk

instance : TopologicalSpace (TangentDisk n) := inferInstanceAs (TopologicalSpace (tangentDiskSet n))

instance : T2Space (TangentDisk n) := inferInstanceAs (T2Space (tangentDiskSet n))

/-- The pair `((a, x), (b, y))`. -/
def val (p : TangentDisk n) : (ℝ × EuclideanSpace ℝ (Fin n)) × (ℝ × EuclideanSpace ℝ (Fin n)) :=
  Subtype.val (p : tangentDiskSet n)

/-- The point of `E(τ_n)` of a pair of vectors. -/
def mk (p : (ℝ × EuclideanSpace ℝ (Fin n)) × (ℝ × EuclideanSpace ℝ (Fin n)))
    (hp : p ∈ tangentDiskSet n) : TangentDisk n :=
  (⟨p, hp⟩ : tangentDiskSet n)

@[simp] theorem val_mk (p : (ℝ × EuclideanSpace ℝ (Fin n)) × (ℝ × EuclideanSpace ℝ (Fin n)))
    (hp : p ∈ tangentDiskSet n) : (mk p hp).val = p := rfl

theorem val_injective : Function.Injective (val : TangentDisk n → _) := Subtype.val_injective

theorem continuous_val : Continuous (val : TangentDisk n → _) := continuous_subtype_val

theorem val_mem (p : TangentDisk n) : p.val ∈ tangentDiskSet n :=
  Subtype.prop (p : tangentDiskSet n)

/-- The height `a ∈ [-1, 1]` of the base point `(a, x)`. -/
def height (p : TangentDisk n) : ℝ := p.val.1.1

/-- The component `x ∈ ℝⁿ` of the base point `(a, x)`. -/
def base (p : TangentDisk n) : EuclideanSpace ℝ (Fin n) := p.val.1.2

theorem continuous_height : Continuous (height : TangentDisk n → ℝ) :=
  continuous_fst.fst.comp continuous_val

theorem continuous_base : Continuous (base : TangentDisk n → _) :=
  continuous_fst.snd.comp continuous_val

theorem height_sq_add (p : TangentDisk n) : p.height ^ 2 + ‖p.base‖ ^ 2 = 1 := p.val_mem.1

theorem norm_sq_le (p : TangentDisk n) : p.val.2.1 ^ 2 + ‖p.val.2.2‖ ^ 2 ≤ 1 := p.val_mem.2.1

theorem mul_add_inner (p : TangentDisk n) : p.height * p.val.2.1 + ⟪p.base, p.val.2.2⟫ = 0 :=
  p.val_mem.2.2

theorem abs_height_le (p : TangentDisk n) : -1 ≤ p.height ∧ p.height ≤ 1 := by
  have h := p.height_sq_add
  constructor <;> nlinarith [sq_nonneg ‖p.base‖]

/-- **The action of `O(n) ⊆ O(n + 1)` on `E(τ_n)`** (Bredon, p. 268): `O(n)` acts on the last `n`
coordinates of both vectors. -/
instance : MulAction (orthogonalGroup (Fin n) ℝ) (TangentDisk n) where
  smul A p := mk ((p.val.1.1, A • p.val.1.2), (p.val.2.1, A • p.val.2.2)) (by
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_orthogonalGroup_smul]; exact p.val_mem.1
    · rw [norm_orthogonalGroup_smul]; exact p.val_mem.2.1
    · rw [inner_orthogonalGroup_smul]; exact p.val_mem.2.2)
  one_smul p := val_injective <| by
    change ((p.val.1.1, (1 : orthogonalGroup (Fin n) ℝ) • p.val.1.2),
      (p.val.2.1, (1 : orthogonalGroup (Fin n) ℝ) • p.val.2.2)) = p.val
    rw [one_smul, one_smul]
  mul_smul A B p := val_injective <| by
    change ((p.val.1.1, (A * B) • p.val.1.2), (p.val.2.1, (A * B) • p.val.2.2)) =
      ((p.val.1.1, A • B • p.val.1.2), (p.val.2.1, A • B • p.val.2.2))
    rw [mul_smul, mul_smul]

@[simp] theorem val_smul (A : orthogonalGroup (Fin n) ℝ) (p : TangentDisk n) :
    (A • p).val = ((p.val.1.1, A • p.val.1.2), (p.val.2.1, A • p.val.2.2)) :=
  rfl

@[simp] theorem height_smul (A : orthogonalGroup (Fin n) ℝ) (p : TangentDisk n) :
    (A • p).height = p.height :=
  rfl

@[simp] theorem base_smul (A : orthogonalGroup (Fin n) ℝ) (p : TangentDisk n) :
    (A • p).base = A • p.base :=
  rfl

theorem continuous_mk {Z : Type*} [TopologicalSpace Z]
    {f : Z → (ℝ × EuclideanSpace ℝ (Fin n)) × (ℝ × EuclideanSpace ℝ (Fin n))}
    (hf : Continuous f) (h : ∀ z, f z ∈ tangentDiskSet n) : Continuous fun z => mk (f z) (h z) :=
  hf.subtype_mk _

instance : ContinuousSMul (orthogonalGroup (Fin n) ℝ) (TangentDisk n) := by
  have := continuousSMul_orthogonalGroup_euclideanSpace n
  have hv : Continuous fun q : orthogonalGroup (Fin n) ℝ × TangentDisk n => q.2.val :=
    continuous_val.comp continuous_snd
  refine ⟨continuous_mk (((hv.fst.fst).prodMk ?_).prodMk ((hv.snd.fst).prodMk ?_)) _⟩
  · exact continuous_fst.smul hv.fst.snd
  · exact continuous_fst.smul hv.snd.snd

theorem isCompact_tangentDiskSet : IsCompact (tangentDiskSet n) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · let W := EuclideanSpace ℝ (Fin n)
    have h₁ : Continuous fun p : (ℝ × W) × (ℝ × W) => p.1.1 ^ 2 + ‖p.1.2‖ ^ 2 := by fun_prop
    have h₂ : Continuous fun p : (ℝ × W) × (ℝ × W) => p.2.1 ^ 2 + ‖p.2.2‖ ^ 2 := by fun_prop
    have h₃ : Continuous fun p : (ℝ × W) × (ℝ × W) => p.1.1 * p.2.1 + ⟪p.1.2, p.2.2⟫ := by
      fun_prop
    exact (isClosed_eq h₁ continuous_const).inter
      ((isClosed_le h₂ continuous_const).inter (isClosed_eq h₃ continuous_const))
  · refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun p hp => ?_
    have h1 : |p.1.1| ≤ 1 :=
      abs_le_one_iff_mul_self_le_one.2 (by nlinarith [hp.1, sq_nonneg ‖p.1.2‖])
    have h2 : ‖p.1.2‖ ≤ 1 := by nlinarith [hp.1, sq_nonneg p.1.1, norm_nonneg p.1.2]
    have h3 : |p.2.1| ≤ 1 :=
      abs_le_one_iff_mul_self_le_one.2 (by nlinarith [hp.2.1, sq_nonneg ‖p.2.2‖])
    have h4 : ‖p.2.2‖ ≤ 1 := by nlinarith [hp.2.1, sq_nonneg p.2.1, norm_nonneg p.2.2]
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact max_le (max_le h1 h2) (max_le h3 h4)

instance : CompactSpace (TangentDisk n) :=
  isCompact_iff_compactSpace.1 isCompact_tangentDiskSet

/-- **The reflection of `E(τ_n)`** induced by `(a, x) ↦ (-a, x)`; it interchanges the fixed points
`±x₀`. -/
def reflect (p : TangentDisk n) : TangentDisk n :=
  mk (poleReflect p.val) (by
    refine ⟨?_, ?_, ?_⟩
    · change (-p.val.1.1) ^ 2 + _ = _; rw [neg_sq]; exact p.val_mem.1
    · change (-p.val.2.1) ^ 2 + _ ≤ _; rw [neg_sq]; exact p.val_mem.2.1
    · change -p.val.1.1 * -p.val.2.1 + _ = _; rw [neg_mul_neg]; exact p.val_mem.2.2)

@[simp] theorem val_reflect (p : TangentDisk n) : p.reflect.val = poleReflect p.val := rfl

@[simp] theorem height_reflect (p : TangentDisk n) : p.reflect.height = -p.height := rfl

@[simp] theorem base_reflect (p : TangentDisk n) : p.reflect.base = p.base := rfl

@[simp] theorem reflect_reflect (p : TangentDisk n) : p.reflect.reflect = p :=
  val_injective (poleReflect_poleReflect _)

theorem reflect_smul (A : orthogonalGroup (Fin n) ℝ) (p : TangentDisk n) :
    (A • p).reflect = A • p.reflect :=
  rfl

theorem continuous_reflect : Continuous (reflect : TangentDisk n → TangentDisk n) :=
  continuous_mk (continuous_poleReflect.comp continuous_val) _

/-- **The transport of the tangent vector to the fixed point `x₀`**, for `a ≠ -1`. -/
def coord (p : TangentDisk n) : EuclideanSpace ℝ (Fin n) := poleCoord p.val

theorem norm_coord {p : TangentDisk n} (h : p.height ≠ -1) :
    ‖p.coord‖ ^ 2 = p.val.2.1 ^ 2 + ‖p.val.2.2‖ ^ 2 :=
  norm_poleCoord p.val_mem.1 (fun h' => h (eq_neg_of_add_eq_zero_right h')) p.val_mem.2.2

theorem coord_smul (A : orthogonalGroup (Fin n) ℝ) (p : TangentDisk n) :
    (A • p).coord = A • p.coord := by
  change A • p.val.2.2 - (p.val.2.1 / (1 + p.val.1.1)) • A • p.val.1.2 = A • (_ - _)
  rw [smul_sub, smul_comm]

theorem continuousOn_coord : ContinuousOn (coord : TangentDisk n → _) {p | p.height ≠ -1} := by
  have hv := continuous_val (n := n)
  refine hv.snd.snd.continuousOn.sub (ContinuousOn.smul (hv.snd.fst.continuousOn.div
    (continuous_const.add hv.fst.fst).continuousOn ?_) hv.fst.snd.continuousOn)
  exact fun p (hp : p.height ≠ -1) h => hp (eq_neg_of_add_eq_zero_right h)

/-- **The clutching function of the tangent bundle** (Bredon, p. 51): the transports of a tangent
vector at `(a, x)`, `x ≠ 0`, to `-x₀` and `x₀` differ by `-θ_{x/|x|}`. -/
theorem coord_reflect (p : TangentDisk n) (hx : p.base ≠ 0) :
    p.reflect.coord = -sigmaTheta (‖p.base‖⁻¹ • p.base) p.coord :=
  poleCoord_poleReflect p.val_mem.1 hx p.val_mem.2.2

/-- A point of `E(τ_n)` over `(a, x)`, `a ≠ -1`, is determined by `a`, `x` and the transport of its
vector to `x₀`. -/
theorem ext_coord {p q : TangentDisk n} (h : p.height ≠ -1) (h₁ : p.height = q.height)
    (h₂ : p.base = q.base) (h₃ : p.coord = q.coord) : p = q := by
  have hu : p.val.1 = q.val.1 := Prod.ext h₁ h₂
  have ha : 1 + p.height ≠ 0 := fun h' => h (eq_neg_of_add_eq_zero_right h')
  refine val_injective (Prod.ext hu ?_)
  have ha' : 1 + q.height ≠ 0 := by rwa [← h₁]
  have hp : sphereTransport p.val.1.1 p.val.1.2 p.coord = p.val.2 :=
    sphereTransport_poleCoord p.val_mem.1 ha p.val_mem.2.2
  have hq : sphereTransport q.val.1.1 q.val.1.2 q.coord = q.val.2 :=
    sphereTransport_poleCoord q.val_mem.1 ha' q.val_mem.2.2
  rw [← hp, ← hq, hu, h₃]

/-- **The tangent vector at `(a, x)`, `a ≠ -1`, that is transported to `y`.** -/
def ofCoord (a : ℝ) (x y : EuclideanSpace ℝ (Fin n)) (h : a ^ 2 + ‖x‖ ^ 2 = 1) (ha : 1 + a ≠ 0)
    (hy : ‖y‖ ≤ 1) : TangentDisk n :=
  mk ((a, x), sphereTransport a x y) ⟨h, by
    rw [norm_sq_sphereTransport h ha]
    exact pow_le_one₀ (norm_nonneg _) hy, mul_add_inner_sphereTransport h ha y⟩

section OfCoord

variable (a : ℝ) (x y : EuclideanSpace ℝ (Fin n)) (h : a ^ 2 + ‖x‖ ^ 2 = 1) (ha : 1 + a ≠ 0)
  (hy : ‖y‖ ≤ 1)

@[simp] theorem height_ofCoord : (ofCoord a x y h ha hy).height = a := rfl

@[simp] theorem base_ofCoord : (ofCoord a x y h ha hy).base = x := rfl

@[simp] theorem coord_ofCoord : (ofCoord a x y h ha hy).coord = y :=
  poleCoord_sphereTransport a x y

end OfCoord

/-! ### The charts -/

/-- The height `√(1 - |(3/5) x|²)` of the point of `Sⁿ` over `(3/5) x`. -/
def chartHeight (x : EuclideanSpace ℝ (Fin n)) : ℝ := √(1 - ‖(3 / 5 : ℝ) • x‖ ^ 2)

theorem norm_three_fifths (x : EuclideanSpace ℝ (Fin n)) :
    ‖(3 / 5 : ℝ) • x‖ ^ 2 = 9 / 25 * ‖x‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_of_nonneg (by norm_num)]
  norm_num

theorem chartHeight_sq {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) :
    chartHeight x ^ 2 + ‖(3 / 5 : ℝ) • x‖ ^ 2 = 1 := by
  rw [chartHeight, Real.sq_sqrt, sub_add_cancel]
  rw [norm_three_fifths]
  nlinarith [norm_nonneg x]

theorem four_fifths_le_chartHeight {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) :
    4 / 5 ≤ chartHeight x := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [norm_three_fifths]
  nlinarith [norm_nonneg x]

theorem chartHeight_eq_iff {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) :
    chartHeight x = 4 / 5 ↔ ‖x‖ = 1 := by
  have h := chartHeight_sq hx
  rw [norm_three_fifths] at h
  have h₀ := four_fifths_le_chartHeight hx
  constructor
  · intro h'
    rw [h'] at h
    have h₁ : ‖x‖ ^ 2 = 1 := by linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h₁
  · intro h'
    rw [h'] at h
    nlinarith

/-- **The equivariant chart `φ : Dⁿ × Dⁿ → p⁻¹(Dⁿ)` of `E(τ_n)` at the fixed point `x₀`** (Bredon,
pp. 267–268): `φ(x, y)` is the parallel transport of the tangent vector `y` at `x₀` to the point of
`Sⁿ` over `(3/5) x`. The chart at `-x₀` is `(x, y) ↦ (φ(x, y)).reflect`. -/
def chart (p : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×
    closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) : TangentDisk n :=
  ofCoord (chartHeight p.1.1) ((3 / 5 : ℝ) • p.1.1) p.2.1
    (chartHeight_sq (mem_closedBall_zero_iff.1 p.1.2))
    (by linarith [four_fifths_le_chartHeight (mem_closedBall_zero_iff.1 p.1.2)])
    (mem_closedBall_zero_iff.1 p.2.2)

variable (p : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×
    closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- **The formula for the chart.** -/
theorem val_chart : (chart p).val = ((chartHeight p.1.1, (3 / 5 : ℝ) • p.1.1),
    (-⟪(3 / 5 : ℝ) • p.1.1, p.2.1⟫,
      p.2.1 - (⟪(3 / 5 : ℝ) • p.1.1, p.2.1⟫ / (1 + chartHeight p.1.1)) • (3 / 5 : ℝ) • p.1.1)) :=
  rfl

@[simp] theorem height_chart : (chart p).height = chartHeight p.1.1 := rfl

@[simp] theorem base_chart : (chart p).base = (3 / 5 : ℝ) • p.1.1 := rfl

@[simp] theorem coord_chart : (chart p).coord = p.2.1 := coord_ofCoord ..

theorem four_fifths_le_height_chart : 4 / 5 ≤ (chart p).height :=
  four_fifths_le_chartHeight (mem_closedBall_zero_iff.1 p.1.2)

theorem continuous_chart : Continuous (chart : _ → TangentDisk n) := by
  refine continuous_mk ?_ _
  have h₁ : Continuous fun p : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 => (3 / 5 : ℝ) • p.1.1 := by fun_prop
  have h₂ : Continuous fun p : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 => p.2.1 := by fun_prop
  have h₃ : Continuous fun p : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 => chartHeight p.1.1 :=
    Real.continuous_sqrt.comp (continuous_const.sub (h₁.norm.pow 2))
  refine (h₃.prodMk h₁).prodMk ((h₁.inner h₂).neg.prodMk (h₂.sub (Continuous.smul
    ((h₁.inner h₂).div (continuous_const.add h₃) fun p => ?_) h₁)))
  change 1 + chartHeight p.1.1 ≠ 0
  linarith [four_fifths_le_chartHeight (mem_closedBall_zero_iff.1 p.1.2)]

theorem chart_injective : Function.Injective (chart : _ → TangentDisk n) := fun p q h =>
  Prod.ext (Subtype.ext (smul_right_injective _ (by norm_num : (3 / 5 : ℝ) ≠ 0)
      ((base_chart p).symm.trans ((congrArg base h).trans (base_chart q)))))
    (Subtype.ext ((coord_chart p).symm.trans ((congrArg coord h).trans (coord_chart q))))

/-- **The image of the chart** is the part `p⁻¹({a ≥ 4/5})` of `E(τ_n)` over the invariant disk
`{(a, z) ∈ Sⁿ | a ≥ 4/5}` about `x₀`. -/
theorem mem_range_chart_iff {q : TangentDisk n} : q ∈ range chart ↔ 4 / 5 ≤ q.height := by
  constructor
  · rintro ⟨p, rfl⟩
    exact four_fifths_le_height_chart p
  · intro h
    have h₁ : q.height ≠ -1 := by linarith
    have hs := q.height_sq_add
    have h₂ : ‖(5 / 3 : ℝ) • q.base‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      nlinarith [norm_nonneg q.base]
    have h₃ : ‖q.coord‖ ≤ 1 := by
      have := norm_coord h₁
      have := q.norm_sq_le
      nlinarith [norm_nonneg q.coord]
    have h₄ : (3 / 5 : ℝ) • (5 / 3 : ℝ) • q.base = q.base := by
      rw [smul_smul]
      norm_num
    refine ⟨(⟨_, mem_closedBall_zero_iff.2 h₂⟩, ⟨_, mem_closedBall_zero_iff.2 h₃⟩), ?_⟩
    refine (ext_coord h₁ ?_ ?_ ?_).symm
    · rw [height_chart, chartHeight, h₄, ← hs, add_sub_cancel_right, Real.sqrt_sq (by linarith)]
    · rw [base_chart, h₄]
    · rw [coord_chart]

/-- The action of `O(n)` on `Dⁿ`. -/
def ballSmul (A : orthogonalGroup (Fin n) ℝ) (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨A • x.1, by
    rw [mem_closedBall_zero_iff, norm_orthogonalGroup_smul]
    exact mem_closedBall_zero_iff.1 x.2⟩

/-- **The chart is equivariant** for the diagonal action on `Dⁿ × Dⁿ` (Bredon, p. 268). -/
theorem chart_smul (A : orthogonalGroup (Fin n) ℝ) :
    chart (ballSmul A p.1, ballSmul A p.2) = A • chart p := by
  have h : (3 / 5 : ℝ) • A • p.1.1 = A • (3 / 5 : ℝ) • p.1.1 :=
    (orthogonalGroup_smul_real_smul A _ _).symm
  refine ext_coord ?_ ?_ ?_ ?_
  · have := four_fifths_le_height_chart (ballSmul A p.1, ballSmul A p.2)
    linarith
  · rw [height_smul, height_chart, height_chart]
    change chartHeight (A • p.1.1) = _
    rw [chartHeight, h, norm_orthogonalGroup_smul]
    rfl
  · rw [base_smul, base_chart, base_chart]
    exact h
  · rw [coord_smul, coord_chart, coord_chart]
    rfl

/-- **The sphere bundle `∂E(τ_n)`**: the points `(u, v)` with `|v| = 1`. -/
def IsUnit (p : TangentDisk n) : Prop := p.val.2.1 ^ 2 + ‖p.val.2.2‖ ^ 2 = 1

theorem isUnit_iff_norm_coord {p : TangentDisk n} (h : p.height ≠ -1) :
    p.IsUnit ↔ ‖p.coord‖ = 1 := by
  rw [IsUnit, ← norm_coord h, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

theorem isUnit_smul_iff (A : orthogonalGroup (Fin n) ℝ) (p : TangentDisk n) :
    (A • p).IsUnit ↔ p.IsUnit := by
  rw [IsUnit, IsUnit, val_smul, norm_orthogonalGroup_smul]

theorem isUnit_reflect_iff {p : TangentDisk n} : p.reflect.IsUnit ↔ p.IsUnit := by
  change (-p.val.2.1) ^ 2 + _ = _ ↔ _
  rw [neg_sq]
  rfl

theorem isUnit_chart_iff : (chart p).IsUnit ↔ ‖p.2.1‖ = 1 := by
  rw [isUnit_iff_norm_coord, coord_chart]
  linarith [four_fifths_le_height_chart p]

theorem isClosed_isUnit : IsClosed {p : TangentDisk n | p.IsUnit} :=
  isClosed_eq (((continuous_val.snd.fst).pow 2).add ((continuous_val.snd.snd).norm.pow 2))
    continuous_const

end TangentDisk

end TopComb
