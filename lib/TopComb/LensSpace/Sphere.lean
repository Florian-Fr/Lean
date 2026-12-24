module

public import TopComb.LensSpace.PowerMap
public import TopComb.GCW.WhiteheadSets
public import TauCeti.AlgebraicTopology.UniversalCover.LensSpace.Basic
public import Mathlib.Topology.Instances.ZMod

/-!
# Unit spheres of representations of cyclic groups

Let `ζ = exp(2πi/m)`. For units `ℓ₁, …, ℓₙ` of `ℤ/m` the group `ℤ/m` acts on `ℂⁿ`, `n = k + 1`, by
`a • (zᵢ) = (ζ^{ℓᵢ a} zᵢ)`. The unit sphere `S(ℓ₁, …, ℓₙ)` with this free action is the universal
covering of the lens space `TauCeti.LensSpace m ℓ` for `n ≥ 2` (T. tom Dieck, *Transformation
Groups*, p. 127). The group `ℤ/m` is written multiplicatively, `Multiplicative (ZMod m)`.

* `TopComb.LensSphere m ℓ`: the sphere with this action.
* `TopComb.LensSphere.eq_one_of_smul_eq`: the action is free.
* `TopComb.LensSphere.degree`: the degree of a map between two such spheres. Both are the unit
  sphere of `ℂⁿ` with the same orientation.
* `TopComb.LensSphere.powGMap`: the map `(zᵢ) ↦ (zᵢ⁽ᵗⁱ⁾)` is a `ℤ/m`-map `S(r) → S(s)` if
  `rᵢ tᵢ = sᵢ`; its degree is `t₁ ⋯ tₙ`.
* `TopComb.LensSphere.smul_homotopic_id`: the translations are homotopic to the identity.
-/

@[expose] public section

noncomputable section

open Metric Module TauCeti unitInterval

namespace TopComb

/-- The unit sphere `S(ℓ₁, …, ℓₙ)` of `ℂⁿ`, `n = k + 1`, with the action of `ℤ/m` in which `a`
multiplies the `i`-th coordinate by `ζ^{ℓᵢ a}`, `ζ = exp(2πi/m)`. -/
def LensSphere (m : ℕ) {k : ℕ} (_ℓ : Fin (k + 1) → (ZMod m)ˣ) : Type :=
  sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1

namespace LensSphere

variable {m k : ℕ} {ℓ r s : Fin (k + 1) → (ZMod m)ˣ}

instance : TopologicalSpace (LensSphere m ℓ) :=
  inferInstanceAs (TopologicalSpace (sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1))

instance : T2Space (LensSphere m ℓ) :=
  inferInstanceAs (T2Space (sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1))

instance : CompactSpace (LensSphere m ℓ) :=
  inferInstanceAs (CompactSpace (sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1))

variable (ℓ) in
/-- The underlying sphere. -/
def toSphere : LensSphere m ℓ ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1 :=
  Homeomorph.refl _

/-- The coordinates of a point. -/
def coord (x : LensSphere m ℓ) : EuclideanSpace ℂ (Fin (k + 1)) := (toSphere ℓ x).1

theorem continuous_coord : Continuous (coord (ℓ := ℓ)) :=
  continuous_subtype_val.comp (toSphere ℓ).continuous

theorem norm_coord (x : LensSphere m ℓ) : ‖x.coord‖ = 1 := norm_eq_of_mem_sphere _

theorem ext_coord {x y : LensSphere m ℓ} (h : ∀ i, x.coord i = y.coord i) : x = y :=
  (toSphere ℓ).injective (Subtype.ext (PiLp.ext h))

theorem sum_norm_coord_sq (x : LensSphere m ℓ) : ∑ i, ‖x.coord i‖ ^ 2 = 1 := by
  rw [← EuclideanSpace.norm_sq_eq, norm_coord, one_pow]

theorem exists_coord_ne_zero (x : LensSphere m ℓ) : ∃ i, x.coord i ≠ 0 := by
  by_contra! h
  have h1 := x.sum_norm_coord_sq
  simp [h] at h1

/-- The point with given coordinates. -/
def ofCoord (x : EuclideanSpace ℂ (Fin (k + 1))) (hx : ‖x‖ = 1) : LensSphere m ℓ :=
  (toSphere ℓ).symm ⟨x, mem_sphere_zero_iff_norm.2 hx⟩

@[simp]
theorem coord_ofCoord (x : EuclideanSpace ℂ (Fin (k + 1))) (hx : ‖x‖ = 1) :
    (ofCoord x hx : LensSphere m ℓ).coord = x := rfl

variable [NeZero m]

instance : MulAction (Multiplicative (ZMod m)) (LensSphere m ℓ) :=
  MulAction.compHom (sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) (lensRotation m ℓ)

theorem toSphere_smul (a : Multiplicative (ZMod m)) (x : LensSphere m ℓ) :
    toSphere ℓ (a • x) = lensRotation m ℓ a • toSphere ℓ x := rfl

/-- `a • (zᵢ) = (ζ^{ℓᵢ a} zᵢ)`. -/
@[simp]
theorem coord_smul (a : Multiplicative (ZMod m)) (x : LensSphere m ℓ) (i : Fin (k + 1)) :
    (a • x).coord i = ZMod.toCircle ((ℓ i : ZMod m) * a.toAdd) * x.coord i := by
  rw [coord, toSphere_smul, LinearIsometryEquiv.coe_smul_unitSphere, lensRotation_apply]
  rfl

instance : ContinuousConstSMul (Multiplicative (ZMod m)) (LensSphere m ℓ) where
  continuous_const_smul a := by
    refine (toSphere ℓ).isInducing.continuous_iff.2 (continuous_induced_rng.2 ?_)
    refine ((lensRotation m ℓ a).continuous.comp continuous_coord).congr fun x ↦ ?_
    exact (LinearIsometryEquiv.coe_smul_unitSphere _ _).symm

instance : ContinuousSMul (Multiplicative (ZMod m)) (LensSphere m ℓ) where
  continuous_smul := continuous_prod_of_discrete_left.2 fun a ↦ continuous_const_smul a

/-- The action of `ℤ/m` on `S(ℓ₁, …, ℓₙ)` is free. -/
theorem eq_one_of_smul_eq {a : Multiplicative (ZMod m)} {x : LensSphere m ℓ} (h : a • x = x) :
    a = 1 := by
  obtain ⟨i, hi⟩ := x.exists_coord_ne_zero
  have h1 := congrArg (fun y ↦ coord y i) h
  rw [coord_smul, mul_eq_right₀ hi, Circle.coe_eq_one,
    ZMod.injective_toCircle.eq_iff' (AddChar.map_zero_eq_one _), Units.mul_right_eq_zero,
    toAdd_eq_zero] at h1
  exact h1

theorem stabilizer_eq_bot (x : LensSphere m ℓ) :
    MulAction.stabilizer (Multiplicative (ZMod m)) x = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).2 fun _ ha ↦ eq_one_of_smul_eq ha

omit [NeZero m] in
/-- The degree of a map `S(r₁, …, rₙ) → S(s₁, …, sₙ)`. Both spaces are the unit sphere of `ℂⁿ`,
with the same orientation, and the degree does not depend on this orientation. -/
def degree (f : C(LensSphere m r, LensSphere m s)) : ℤ :=
  ContinuousMap.sphereDegree (E := EuclideanSpace ℂ (Fin (k + 1))) f

omit [NeZero m] in
theorem degree_id : degree (ContinuousMap.id (LensSphere m ℓ)) = 1 :=
  ContinuousMap.sphereDegree_id (E := EuclideanSpace ℂ (Fin (k + 1)))

omit [NeZero m] in
theorem degree_comp {t : Fin (k + 1) → (ZMod m)ˣ} (g : C(LensSphere m s, LensSphere m t))
    (f : C(LensSphere m r, LensSphere m s)) : degree (g.comp f) = degree g * degree f :=
  ContinuousMap.sphereDegree_comp (E := EuclideanSpace ℂ (Fin (k + 1))) g f

omit [NeZero m] in
theorem degree_eq_of_homotopic {f g : C(LensSphere m r, LensSphere m s)} (h : f.Homotopic g) :
    degree f = degree g :=
  ContinuousMap.Homotopic.sphereDegree_eq (E := EuclideanSpace ℂ (Fin (k + 1))) h

/-- The map `(zᵢ) ↦ (zᵢ⁽ᵗⁱ⁾)` from `S(r₁, …, rₙ)` to `S(s₁, …, sₙ)`, where `rᵢ tᵢ = sᵢ`. -/
def powGMap (r s : Fin (k + 1) → (ZMod m)ˣ) (t : Fin (k + 1) → ℤ)
    (h : ∀ i, (r i : ZMod m) * t i = s i) :
    GMap (Multiplicative (ZMod m)) (LensSphere m r) (LensSphere m s) :=
  ⟨spherePow t, fun a x ↦ ext_coord fun i ↦ by
    have h1 (y : LensSphere m r) : coord (ℓ := s) (spherePow t y) i = radialPow (t i) (y.coord i) :=
      rfl
    have h2 (y : LensSphere m s) : coord (a • y) i =
        ZMod.toCircle ((s i : ZMod m) * a.toAdd) * coord y i := coord_smul a y i
    have h3 : ((ZMod.toCircle ((r i : ZMod m) * a.toAdd) : Circle) : ℂ) ^ t i =
        ZMod.toCircle ((s i : ZMod m) * a.toAdd) := by
      rw [← Circle.coe_zpow, ← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, ← h i]
      congr 2
      ring
    refine (h1 _).trans (Eq.trans ?_ (h2 _).symm)
    refine Eq.trans ?_ (congrArg (_ * ·) (h1 x)).symm
    rw [coord_smul, radialPow_mul _ (Circle.norm_coe _), h3]⟩

@[simp]
theorem coord_powGMap (t : Fin (k + 1) → ℤ) (h : ∀ i, (r i : ZMod m) * t i = s i)
    (x : LensSphere m r) (i : Fin (k + 1)) :
    ((powGMap r s t h).1 x).coord i = radialPow (t i) (x.coord i) := rfl

theorem degree_powGMap (t : Fin (k + 1) → ℤ) (h : ∀ i, (r i : ZMod m) * t i = s i) :
    degree (powGMap r s t h).1 = ∏ i, t i :=
  sphereDegree_spherePow t

/-- A product of rotations of the coordinates is homotopic to the identity. -/
theorem rotation_homotopic_id (c : Fin (k + 1) → Circle)
    (f : C(sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1,
      sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1))
    (hf : ∀ x i, (f x).1 i = c i * x.1 i) : f.Homotopic (ContinuousMap.id _) := by
  choose θ hθ using fun i ↦ Circle.exp_surjective (c i)
  symm
  refine ⟨⟨⟨fun p ↦ ⟨WithLp.toLp 2 fun i ↦ Circle.exp (p.1 * θ i) * p.2.1 i, ?_⟩, ?_⟩, ?_, ?_⟩⟩
  · rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq]
    simp only [norm_mul, Circle.norm_coe, one_mul]
    rw [← EuclideanSpace.norm_sq_eq, norm_eq_of_mem_sphere]
  · refine continuous_induced_rng.2 ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_))
    fun_prop
  · intro x
    refine Subtype.ext (PiLp.ext fun i ↦ ?_)
    simp
  · intro x
    refine Subtype.ext (PiLp.ext fun i ↦ ?_)
    simp [hf, hθ]

/-- The translations of `S(ℓ₁, …, ℓₙ)` are homotopic to the identity. -/
theorem smul_homotopic_id (a : Multiplicative (ZMod m)) :
    ContinuousMap.Homotopic (⟨fun x ↦ a • x, continuous_const_smul a⟩ :
      C(LensSphere m ℓ, LensSphere m ℓ)) (ContinuousMap.id _) :=
  rotation_homotopic_id (fun i ↦ ZMod.toCircle ((ℓ i : ZMod m) * a.toAdd)) _
    fun x i ↦ coord_smul a x i

end LensSphere

end TopComb
