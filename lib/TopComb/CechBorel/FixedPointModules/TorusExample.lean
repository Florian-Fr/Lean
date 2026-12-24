module

public import TopComb.CechBorel.FixedPointModules.InvariantClasses
public import TopComb.CechBorel.FixedPointModules.PointRestriction
public import TopComb.KunnethProducts.Kunneth
public import TopComb.Cohomology.LieGroups.CircleSlant

/-!
# A torus with an action of a quaternion group that is trivial on cohomology

Let `G` be the generalized quaternion group of order `4n`, `n = 2 ^ (k + 1)`, with elements `a i`
and `xa i` for `i ∈ ℤ/2n`, and put `ζ i = exp(2πi/2n · i)`. The group `G` acts on `S¹ × S¹` by

* `a i · (u, v) = (ζ i u, ζ i v)`, `xa i · (u, v) = (-(ζ i v)⁻¹, (ζ i u)⁻¹)`

(`TopComb.FixedPointModules.CoverTorus`); the central element of order two acts by
`(u, v) ↦ (-u, -v)`. The map `(u, v) ↦ (u v, u v⁻¹)` is a principal double cover onto `S¹ × S¹` with
the action

* `a i · (p, q) = ((ζ i)² p, q)`, `xa i · (p, q) = (-((ζ i)² p)⁻¹, -q)`

(`TopComb.FixedPointModules.QuaternionTorus`). On this space `X` the centre `C` acts trivially, so
that `X^C = X`, and every element of `G` induces the identity of `H*(X; 𝔽₂)`
(`TopComb.FixedPointModules.cohomologyRingMap_quaternionTorus`). Nevertheless the extension of
scalars `H*_G(X; 𝔽₂) ⊗_{H*(BG; 𝔽₂)} (𝔽₂)_η` is not zero in degree `3 ∈ ℤ/4`, whereas `Hⁱ(X; 𝔽₂) = 0`
for `i ≥ 3` (`TopComb.FixedPointModules.isEmpty_gradedEquiv_torus`).

So the condition that the cohomology of `X^C` lifts to the Borel construction in T. tom Dieck,
*Transformation Groups* (de Gruyter 1987), III.(4.34), is not a consequence of a trivial action of
`G` on `H*(X^C; 𝔽₂)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology Set Topology Module

namespace TopComb.FixedPointModules

open Volovikov.Periodicity (Cg Fp)
open QuaternionAction QuaternionAction.Specialization QuaternionGroup BorelEuler HomotopySphere
open BorelCyclicDegrees (H)

/-! ### The circle -/

/-- A point of the circle whose square is one is `1` or `-1`. -/
theorem circle_eq_or_neg {x y : Circle} (h : x * x = y * y) : x = y ∨ x = -y := by
  have h₁ : (x : ℂ) * x = y * y := by exact_mod_cast congrArg (Subtype.val : Circle → ℂ) h
  rcases mul_self_eq_mul_self_iff.1 h₁ with h₂ | h₂
  · exact .inl (Circle.ext h₂)
  · exact .inr (Circle.ext h₂)

/-- Every point of the circle is a square. -/
theorem exists_mul_self_circle (x : Circle) : ∃ y : Circle, y * y = x := by
  obtain ⟨t, rfl⟩ := (⟨_, Circle.exp_arg x⟩ : ∃ t, Circle.exp t = x)
  exact ⟨Circle.exp (t / 2), by rw [← Circle.exp_add, add_halves]⟩

/-- The circle is a cohomology sphere of dimension one. -/
theorem isSphere_circle : IsSphere 2 Circle 1 :=
  isSphere_of_homotopyEquiv 2 Geometry.CircleSlant.circleHomeo.symm.toHomotopyEquiv
    (isSphere_sphere 2 1)

/-- The cohomology groups of the circle are finite dimensional. -/
theorem finite_cohomology_circle (n : ℕ) :
    Module.Finite (ZMod 2) (CohomologyGroup (ZMod 2) (TopCat.of Circle) n) := by
  obtain ⟨h₀, h₁, h₂⟩ := isSphere_circle
  rcases n with _ | _ | n
  · exact Module.finite_of_finrank_pos (one_pos.trans_eq h₀.symm)
  · exact Module.finite_of_finrank_pos (one_pos.trans_eq (h₁ one_pos).symm)
  · have : Subsingleton (CohomologyGroup (ZMod 2) (TopCat.of Circle) (n + 1 + 1)) :=
      h₂ (n + 2) (by omega) (by omega)
    infer_instance

/-- An injective endomorphism of a vector space of dimension one over the field with two elements
is the identity. -/
theorem linearMap_eq_id_of_finrank_eq_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (hV : finrank (ZMod 2) V = 1) (f : V →ₗ[ZMod 2] V) (hf : Function.Injective f) (x : V) :
    f x = x := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  · obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' x hx).1 hV (f x)
    rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c with rfl | rfl
    · rw [zero_smul] at hc
      exact absurd (hf (hc.symm.trans (map_zero f).symm)) hx
    · rw [← hc, one_smul]

/-- A homeomorphism of the circle induces the identity in cohomology modulo two. -/
theorem cohomologyMap_circle (h : Circle ≃ₜ Circle) (n : ℕ)
    (x : CohomologyGroup (ZMod 2) (TopCat.of Circle) n) :
    cohomologyMap (TopCat.ofHom (h : C(Circle, Circle))) n x = x := by
  obtain ⟨h₀, h₁, h₂⟩ := isSphere_circle
  have hinj : Function.Injective (cohomologyMap (K := ZMod 2)
      (TopCat.ofHom (h : C(Circle, Circle))) n) :=
    (modPullEquiv 2 h.toHomotopyEquiv n).injective
  rcases n with _ | _ | n
  · exact linearMap_eq_id_of_finrank_eq_one h₀ _ hinj x
  · exact linearMap_eq_id_of_finrank_eq_one (h₁ one_pos) _ hinj x
  · have : Subsingleton (CohomologyGroup (ZMod 2) (TopCat.of Circle) (n + 1 + 1)) :=
      h₂ (n + 2) (by omega) (by omega)
    exact Subsingleton.elim _ _

/-- A homeomorphism of the circle induces the identity of the cohomology ring modulo two. -/
theorem cohomologyRingMap_circle (h : Circle ≃ₜ Circle)
    (x : CohomologyRing (ZMod 2) (TopCat.of Circle)) :
    cohomologyRingMap (TopCat.ofHom (h : C(Circle, Circle))) x = x := by
  induction x using DirectSum.induction_on with
  | zero => exact map_zero _
  | of n y =>
    exact (cohomologyRingMap_of (K := ZMod 2) _ n y).trans
      (congrArg (cohomologyOf (K := ZMod 2) n) (cohomologyMap_circle h n y))
  | add x y hx hy => exact (map_add _ x y).trans (congrArg₂ (· + ·) hx hy)

/-- A product of two homeomorphisms of the circle induces the identity in cohomology modulo two. -/
theorem cohomologyRingMap_circle_prod (h h' : Circle ≃ₜ Circle)
    (f : C(Circle × Circle, Circle × Circle)) (hf : ∀ z, f z = (h z.1, h' z.2))
    (x : CohomologyRing (ZMod 2) (TopCat.of (Circle × Circle))) :
    cohomologyRingMap (TopCat.ofHom f) x = x := by
  let b := Basis.ofVectorSpace (ZMod 2) (CohomologyRing (ZMod 2) (TopCat.of Circle))
  obtain ⟨B, hB⟩ := exists_basis_cohomologyRing_prod (K := ZMod 2) finite_cohomology_circle b b
  have key : (cohomologyRingMap (K := ZMod 2) (TopCat.ofHom f)).toLinearMap = LinearMap.id := by
    refine B.ext fun ⟨i, j⟩ ↦ ?_
    change cohomologyRingMap (TopCat.ofHom f) (B (i, j)) = B (i, j)
    rw [hB, map_mul]
    have h₁ := cohomologyRingMap_square (K := ZMod 2) (a := TopCat.ofHom f)
      (q := TopCat.ofHom (ContinuousMap.fst : C(Circle × Circle, Circle)))
      (q' := TopCat.ofHom (ContinuousMap.fst : C(Circle × Circle, Circle)))
      (b := TopCat.ofHom (h : C(Circle, Circle)))
      (TopCat.hom_ext (ContinuousMap.ext fun z ↦ congrArg Prod.fst (hf z))) (b i)
    have h₂ := cohomologyRingMap_square (K := ZMod 2) (a := TopCat.ofHom f)
      (q := TopCat.ofHom (ContinuousMap.snd : C(Circle × Circle, Circle)))
      (q' := TopCat.ofHom (ContinuousMap.snd : C(Circle × Circle, Circle)))
      (b := TopCat.ofHom (h' : C(Circle, Circle)))
      (TopCat.hom_ext (ContinuousMap.ext fun z ↦ congrArg Prod.snd (hf z))) (b j)
    rw [h₁, h₂, cohomologyRingMap_circle, cohomologyRingMap_circle]
  exact LinearMap.congr_fun key x

/-! ### The two actions -/

variable (n : ℕ) [NeZero n]

/-- The point `exp(2πi/2n · i)` of the circle. -/
def rootPoint (i : ZMod (2 * n)) : Circle := ZMod.toCircle i

/-- The value at a sum is the product of the values. -/
theorem rootPoint_add (i j : ZMod (2 * n)) :
    rootPoint n (i + j) = rootPoint n i * rootPoint n j := AddChar.map_add_eq_mul _ i j

/-- The value at a difference. -/
theorem rootPoint_sub (i j : ZMod (2 * n)) :
    rootPoint n (i - j) = rootPoint n i * (rootPoint n j)⁻¹ :=
  (AddChar.map_sub_eq_div _ i j).trans (div_eq_mul_inv _ _)

/-- The value at zero is one. -/
theorem rootPoint_zero : rootPoint n 0 = 1 := AddChar.map_zero_eq_one _

/-- The points `ζ i` are distinct. -/
theorem rootPoint_injective : Function.Injective (rootPoint n) := ZMod.injective_toCircle

/-- An element of order two of `ℤ/2n` has the value `-1`. -/
theorem rootPoint_eq_neg_one {i : ZMod (2 * n)} (h : i + i = 0) (h₀ : i ≠ 0) :
    rootPoint n i = -1 := by
  refine (circle_eq_or_neg (y := 1) ?_).resolve_left fun h₁ ↦
    h₀ (rootPoint_injective n (h₁.trans (rootPoint_zero n).symm))
  rw [← rootPoint_add, h, rootPoint_zero, one_mul]

/-- The value at `n ∈ ℤ/2n` is `-1`. -/
theorem rootPoint_half : rootPoint n (n : ZMod (2 * n)) = -1 := by
  refine rootPoint_eq_neg_one n ?_ fun h ↦ ?_
  · rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  · have h₁ := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n))
      ((ZMod.natCast_eq_zero_iff n (2 * n)).1 h)
    have := Nat.pos_of_ne_zero (NeZero.ne n)
    omega

/-- The torus `S¹ × S¹` with the action for which the centre acts by `(u, v) ↦ (-u, -v)`. -/
def CoverTorus (_n : ℕ) : Type := Circle × Circle

/-- The torus `S¹ × S¹` with the induced action of the quotient by the centre. -/
def QuaternionTorus (_n : ℕ) : Type := Circle × Circle

instance : TopologicalSpace (CoverTorus n) := inferInstanceAs (TopologicalSpace (Circle × Circle))
instance : TopologicalSpace (QuaternionTorus n) :=
  inferInstanceAs (TopologicalSpace (Circle × Circle))
instance : T2Space (CoverTorus n) := inferInstanceAs (T2Space (Circle × Circle))
instance : T2Space (QuaternionTorus n) := inferInstanceAs (T2Space (Circle × Circle))
instance : CompactSpace (CoverTorus n) := inferInstanceAs (CompactSpace (Circle × Circle))
instance : CompactSpace (QuaternionTorus n) := inferInstanceAs (CompactSpace (Circle × Circle))
instance : SecondCountableTopology (QuaternionTorus n) :=
  inferInstanceAs (SecondCountableTopology (Circle × Circle))

/-- The action on the covering torus. -/
def coverTorusSMul : QuaternionGroup n → Circle × Circle → Circle × Circle
  | a i, z => (rootPoint n i * z.1, rootPoint n i * z.2)
  | xa i, z => (-(rootPoint n i * z.2)⁻¹, (rootPoint n i * z.1)⁻¹)

/-- The action on the torus. -/
def torusSMul : QuaternionGroup n → Circle × Circle → Circle × Circle
  | a i, z => (rootPoint n i * rootPoint n i * z.1, z.2)
  | xa i, z => (-(rootPoint n i * rootPoint n i * z.1)⁻¹, -z.2)

instance : MulAction (QuaternionGroup n) (CoverTorus n) where
  smul g z := coverTorusSMul n g z
  one_smul z := by
    change coverTorusSMul n (a 0) z = z
    simp only [coverTorusSMul, rootPoint_zero, one_mul]
    rfl
  mul_smul g h z := by
    change coverTorusSMul n (g * h) z = coverTorusSMul n g (coverTorusSMul n h z)
    rcases g with i | i <;> rcases h with j | j <;>
      simp [coverTorusSMul, a_mul_a, a_mul_xa, xa_mul_a, xa_mul_xa, rootPoint_add, rootPoint_sub,
        rootPoint_half, mul_comm, mul_left_comm]

instance : MulAction (QuaternionGroup n) (QuaternionTorus n) where
  smul g z := torusSMul n g z
  one_smul z := by
    change torusSMul n (a 0) z = z
    simp only [torusSMul, rootPoint_zero, one_mul]
    rfl
  mul_smul g h z := by
    change torusSMul n (g * h) z = torusSMul n g (torusSMul n h z)
    rcases g with i | i <;> rcases h with j | j <;>
      simp [torusSMul, a_mul_a, a_mul_xa, xa_mul_a, xa_mul_xa, rootPoint_add, rootPoint_sub,
        rootPoint_half, mul_assoc, mul_comm, mul_left_comm]

instance : ContinuousConstSMul (QuaternionGroup n) (CoverTorus n) := ⟨fun g ↦ by
  change Continuous (coverTorusSMul n g)
  rcases g with i | i <;> unfold coverTorusSMul <;> fun_prop⟩

instance : ContinuousConstSMul (QuaternionGroup n) (QuaternionTorus n) := ⟨fun g ↦ by
  change Continuous (torusSMul n g)
  rcases g with i | i <;> unfold torusSMul <;> fun_prop⟩

/-- The sign as a point of the circle. -/
def signPoint : ℤˣ →* Circle where
  toFun ε := if ε = 1 then 1 else -1
  map_one' := ite_eq_left rfl
  map_mul' ε ε' := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl <;>
      simp

/-- The point of the sign `-1`. -/
theorem signPoint_neg_one : signPoint (-1) = -1 := by
  change (if (-1 : ℤˣ) = 1 then (1 : Circle) else -1) = -1
  exact ite_eq_right (by decide)

instance : MulAction ℤˣ (CoverTorus n) where
  smul ε z := (signPoint ε * z.1, signPoint ε * z.2)
  one_smul z := Prod.ext (one_mul z.1) (one_mul z.2)
  mul_smul ε ε' z := Prod.ext
    ((congrArg (· * z.1) (map_mul signPoint ε ε')).trans (mul_assoc _ _ _))
    ((congrArg (· * z.2) (map_mul signPoint ε ε')).trans (mul_assoc _ _ _))

omit [NeZero n] in
/-- The involution of the covering torus. -/
theorem neg_one_smul_coverTorus (z : CoverTorus n) :
    (-1 : ℤˣ) • z = (show CoverTorus n from (-z.1, -z.2)) := by
  change (signPoint (-1) * z.1, signPoint (-1) * z.2) = _
  rw [signPoint_neg_one, neg_one_mul, neg_one_mul]

/-- The involution commutes with the action of the quaternion group. -/
theorem smul_comm_coverTorus (g : QuaternionGroup n) (ε : ℤˣ) (z : CoverTorus n) :
    g • ε • z = ε • g • z := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [one_smul, one_smul]
  · rw [neg_one_smul_coverTorus, neg_one_smul_coverTorus]
    change coverTorusSMul n g (-z.1, -z.2) =
      (-(coverTorusSMul n g z).1, -(coverTorusSMul n g z).2)
    rcases g with i | i <;> simp [coverTorusSMul]

/-- An element of order two acts on the covering torus as the involution. -/
theorem smul_eq_neg_of_orderOf {g : QuaternionGroup n} (h : orderOf g = 2) (z : CoverTorus n) :
    g • z = (-1 : ℤˣ) • z := by
  rcases g with i | i
  · have h₁ : a i * a i = (1 : QuaternionGroup n) := by
      rw [← sq]; exact orderOf_dvd_iff_pow_eq_one.1 h.dvd
    have h₂ : i + i = 0 := by
      rw [a_mul_a, one_def] at h₁
      exact QuaternionGroup.a.inj h₁
    have h₃ : i ≠ 0 := by
      rintro rfl
      rw [a_zero, orderOf_one] at h
      exact absurd h (by decide)
    rw [neg_one_smul_coverTorus]
    change (rootPoint n i * z.1, rootPoint n i * z.2) = _
    rw [rootPoint_eq_neg_one n h₂ h₃, neg_one_mul, neg_one_mul]
  · rw [orderOf_xa] at h
    exact absurd h (by decide)

/-- **The double cover** `(u, v) ↦ (u v, u v⁻¹)`. -/
def torusCover : EquivariantMap (QuaternionGroup n) (CoverTorus n) (QuaternionTorus n) where
  toFun z := (z.1 * z.2, z.1 * z.2⁻¹)
  continuous_toFun := by
    change Continuous fun z : Circle × Circle ↦ (z.1 * z.2, z.1 * z.2⁻¹)
    fun_prop
  map_smul' g z := by
    change ((coverTorusSMul n g z).1 * (coverTorusSMul n g z).2,
      (coverTorusSMul n g z).1 * (coverTorusSMul n g z).2⁻¹) =
        torusSMul n g (z.1 * z.2, z.1 * z.2⁻¹)
    rcases g with i | i <;>
      simp [coverTorusSMul, torusSMul, mul_assoc, mul_comm, mul_left_comm]

instance : ContinuousConstSMul ℤˣ (CoverTorus n) := ⟨fun ε ↦ by
  change Continuous fun z : Circle × Circle ↦ (signPoint ε * z.1, signPoint ε * z.2)
  fun_prop⟩

instance : IsCancelSMul ℤˣ (CoverTorus n) :=
  isCancelSMul_iff_eq_one_of_smul_eq.2 fun ε z h ↦ by
    have h₁ : signPoint ε * z.1 = z.1 := congrArg Prod.fst h
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rfl
    · rw [signPoint_neg_one, mul_eq_right] at h₁
      have h₃ := congrArg (fun z : Circle ↦ (z : ℂ).re) h₁
      norm_num at h₃

/-- The double cover is surjective. -/
theorem torusCover_surjective : Function.Surjective (torusCover n) := by
  rintro ⟨p, q⟩
  obtain ⟨u, hu⟩ := exists_mul_self_circle (p * q)
  refine ⟨(u, u⁻¹ * p), Prod.ext (mul_inv_cancel_left u p) ?_⟩
  change u * (u⁻¹ * p)⁻¹ = q
  rw [mul_inv_rev, inv_inv, mul_left_comm, hu, mul_comm p q, mul_comm, mul_assoc, mul_inv_cancel,
    mul_one]

/-- The map `(u, v) ↦ (u v, u v⁻¹)` is a principal double cover. -/
theorem isQuotientCoveringMap_torusCover : IsQuotientCoveringMap (torusCover n) ℤˣ := by
  have : LocallyCompactSpace (CoverTorus n) := inferInstance
  have hq : IsQuotientMap (torusCover n) :=
    (torusCover n).continuous.isClosedMap.isQuotientMap (torusCover n).continuous
      (torusCover_surjective n)
  refine hq.isQuotientCoveringMap_of_properlyDiscontinuousSMul fun {z z'} ↦ ⟨fun h ↦ ?_, ?_⟩
  · have h₁ : z.1 * z.2 = z'.1 * z'.2 := congrArg Prod.fst h
    have h₂ : z.1 * z.2⁻¹ = z'.1 * z'.2⁻¹ := congrArg Prod.snd h
    have h₃ : z.1 * z.1 = z'.1 * z'.1 := by
      calc z.1 * z.1 = (z.1 * z.2) * (z.1 * z.2⁻¹) := by
            rw [mul_mul_mul_comm, mul_inv_cancel, mul_one]
        _ = (z'.1 * z'.2) * (z'.1 * z'.2⁻¹) := by rw [h₁, h₂]
        _ = _ := by rw [mul_mul_mul_comm, mul_inv_cancel, mul_one]
    rcases circle_eq_or_neg h₃ with h₄ | h₄
    · exact ⟨1, (one_smul ℤˣ z').trans
        (Prod.ext h₄ (mul_left_cancel (h₁.trans (congrArg (· * z'.2) h₄.symm)))).symm⟩
    · refine ⟨-1, (neg_one_smul_coverTorus n z').trans
        (Prod.ext h₄ (mul_left_cancel (a := z.1) ?_)).symm⟩
      rw [h₁, h₄, neg_mul_neg]
  · rintro ⟨ε, rfl⟩
    refine Prod.ext ?_ ?_
    · change signPoint ε * z'.1 * (signPoint ε * z'.2) = z'.1 * z'.2
      rw [mul_mul_mul_comm, ← map_mul, Int.units_mul_self, map_one, one_mul]
    · change signPoint ε * z'.1 * (signPoint ε * z'.2)⁻¹ = z'.1 * z'.2⁻¹
      rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel, one_mul]

/-- **Every element of the group induces the identity of `H*(X; 𝔽₂)`** for the torus `X`. -/
theorem cohomologyRingMap_quaternionTorus (g : QuaternionGroup n)
    (x : CohomologyRing (ZMod 2) (TopCat.of (QuaternionTorus n))) :
    cohomologyRingMap (TopCat.ofHom (⟨fun z ↦ g • z, continuous_const_smul g⟩ :
      C(QuaternionTorus n, QuaternionTorus n))) x = x := by
  rcases g with i | i
  · exact cohomologyRingMap_circle_prod (Homeomorph.mulLeft (rootPoint n i * rootPoint n i))
      (Homeomorph.refl _) _ (fun _ ↦ rfl) x
  · exact cohomologyRingMap_circle_prod
      (((Homeomorph.mulLeft (rootPoint n i * rootPoint n i)).trans (Homeomorph.inv Circle)).trans
        (Homeomorph.neg Circle)) (Homeomorph.neg Circle) _ (fun _ ↦ rfl) x

/-! ### The extension of scalars -/

variable (k : ℕ)

/-- The quaternion group of order `2 ^ (k + 3)`. -/
abbrev TorusGroup : Type := QuaternionGroup (2 ^ (k + 1))

/-- The generator of the centre acts on the covering torus as the involution. -/
theorem central_smul_coverTorus (z : CoverTorus (2 ^ (k + 1))) :
    centralHom (MulEquiv.refl (TorusGroup k)) generator • z = (-1 : ℤˣ) • z := by
  refine smul_eq_neg_of_orderOf _ ?_ z
  rw [centralHom_generator]
  exact (centralElement_spec (MulEquiv.refl (TorusGroup k))).2

/-- **The centre acts trivially on the torus**: `X^C = X`. -/
theorem mem_fixedSpace_torus (z : QuaternionTorus (2 ^ (k + 1))) :
    z ∈ fixedSpace (MulEquiv.refl (TorusGroup k)) (QuaternionTorus (2 ^ (k + 1))) := by
  obtain ⟨z, rfl⟩ := torusCover_surjective _ z
  intro a
  change centralHom (MulEquiv.refl (TorusGroup k)) a • torusCover _ z = _
  rcases (show ∀ t : Cg 2, t = 1 ∨ t = generator by decide) a with rfl | rfl
  · rw [map_one, one_smul]
  · refine ((torusCover _).map_smul' _ z).symm.trans ?_
    refine (congrArg (torusCover _) (central_smul_coverTorus k z)).trans ?_
    exact (isQuotientCoveringMap_torusCover _).apply_eq_iff_mem_orbit.2 ⟨-1, rfl⟩

/-- The cohomology groups of the fixed space of the centre vanish in the degrees above two. -/
theorem subsingleton_cohomology_fixedSpace_torus {i : ℕ} (hi : 2 < i) :
    Subsingleton ((TopCat.of (fixedSpace (MulEquiv.refl (TorusGroup k))
      (QuaternionTorus (2 ^ (k + 1))))).singularCohomology (Fp 2) (ZMod 2) (Fp 2) i) := by
  let F := fixedSpace (MulEquiv.refl (TorusGroup k)) (QuaternionTorus (2 ^ (k + 1)))
  have : SecondCountableTopology F := TopologicalSpace.Subtype.secondCountableTopology _
  have : T2Space F := inferInstanceAs (T2Space {z // z ∈ F})
  have hF : IsOpen {z | z ∈ F} := by
    rw [show {z | z ∈ F} = univ from eq_univ_of_forall (mem_fixedSpace_torus k)]
    exact isOpen_univ
  have h (z : QuaternionTorus (2 ^ (k + 1))) : IsLocallyEuclideanAt z 2 := by
    have hc (x : Circle) : IsLocallyEuclideanAt x 1 := by
      have := isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin 1)) x
      rwa [finrank_euclideanSpace_fin] at this
    exact (hc z.1).prod (hc z.2)
  exact BorelDimension.subsingleton_singularCohomology_of_isLocallyEuclideanAt
    (fun z : F ↦ ⟨2, le_rfl, (h z.1).of_map hF.isOpenEmbedding_subtypeVal⟩) (ZMod 2) hi

/-- The part of degree three modulo four of the cohomology of the fixed space is zero. -/
theorem ordinaryGrade_fixedSpace_torus :
    ordinaryGrade (fixedSpace (MulEquiv.refl (TorusGroup k)) (QuaternionTorus (2 ^ (k + 1)))) 3 =
      0 := by
  refine DirectSum.linearMap_ext _ fun i ↦ LinearMap.ext fun x ↦ ?_
  refine (ordinaryGrade_apply _ 3 i x).trans ?_
  by_cases hi : 2 < i
  · have := subsingleton_cohomology_fixedSpace_torus k hi
    rw [show x = 0 from Subsingleton.elim (α := (TopCat.of (fixedSpace
      (MulEquiv.refl (TorusGroup k)) (QuaternionTorus (2 ^ (k + 1))))).singularCohomology
        (Fp 2) (ZMod 2) (Fp 2) i) _ _, map_zero, smul_zero, map_zero]
  · have h₀ : (i : ZMod 4) ≠ 3 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    rw [gradeCoeff, ite_eq_right h₀, zero_smul]
    rfl

/-- **The extension of scalars for the torus.** Every element of `G` induces the identity of
`H*(X^C; 𝔽₂)`, `X^C = X`, and for every `η` the part of degree three of the extension of scalars of
`H*_G(X; 𝔽₂)` is not isomorphic to the part of degree three of `H*(X^C; 𝔽₂)`: the first is not zero
and the second is zero. -/
theorem isEmpty_gradedEquiv_torus {s : DegreeFour (TorusGroup k)}
    (η : Evaluation (TorusGroup k) s) :
    IsEmpty (LinearMap.range (specializedGrade (TorusGroup k) η
        (QuaternionTorus (2 ^ (k + 1))) 3) ≃ₗ[ZMod 2]
      LinearMap.range (ordinaryGrade (fixedSpace (MulEquiv.refl (TorusGroup k))
        (QuaternionTorus (2 ^ (k + 1)))) 3)) := by
  refine ⟨fun E ↦ ?_⟩
  obtain ⟨w, hw⟩ := exists_pointRestriction_ne_zero (centralHom (MulEquiv.refl (TorusGroup k)))
    (smul_comm_coverTorus _) (central_smul_coverTorus k)
    (isQuotientCoveringMap_torusCover (2 ^ (k + 1)))
  let x : fixedSpace (MulEquiv.refl (TorusGroup k)) (QuaternionTorus (2 ^ (k + 1))) :=
    ⟨((1, 1) : Circle × Circle), mem_fixedSpace_torus k _⟩
  obtain ⟨z, hz, h₀⟩ := specializedGrade_ne_zero (MulEquiv.refl (TorusGroup k)) (x := x)
    (hw x.1 x.2) η 3
  obtain ⟨y, hy⟩ := (E ⟨z, hz⟩).2
  have h₁ : E ⟨z, hz⟩ = 0 := Subtype.ext (hy.symm.trans (by
    rw [ordinaryGrade_fixedSpace_torus]; rfl))
  exact h₀ (congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff E).1 h₁))

end TopComb.FixedPointModules
