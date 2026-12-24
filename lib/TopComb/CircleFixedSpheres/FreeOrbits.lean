module

public import TopComb.ClassifyingSpaces.OrbitDimension.SphereOrbits
public import TopComb.CircleFixedSpheres.PairGysin

/-!
# The Borel cohomology of the product with a unit sphere

Let the circle `G = S¹` act on `X`, let `A ⊆ X` be an invariant subset, and let `G` act on the unit
sphere `S(V)` of a finite dimensional complex normed space `V` by scalars. The coefficients are a
module `M` over a commutative ring.

* `TopComb.CircleFree.bijective_orbitProj`: if there is an equivariant map `Y → ES¹`, then
  `Hⁿ_G(Y, B; M) ≅ Hⁿ(Y/G, B/G; M)`, induced by the projection `Y_G → Y/G`;
* `TopComb.CircleFree.bijective_sphereOrbitProj`:
  `Hⁿ_G((X, A) × S(V); M) ≅ Hⁿ((X × S(V))/G, (A × S(V))/G; M)`;
* `TopComb.CircleFree.unitOrbits`: the homeomorphism `(X × S(ℂ))/G ≅ X`, `[x, z] ↦ z⁻¹ x`.

Compare T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.(4.5) and (4.6), p. 198.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set Topology MulAction

namespace TopComb.CircleFree

open OrbitPairs
open RelativeDouble (orbitSet pair mk_mem_orbitSet)
open PairLocalization (rel R)

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K)

section Free

variable {Y : Type} [TopologicalSpace Y] [MulAction Circle Y] (B : SubMulAction Circle Y)

/-- The projection `(Y_G, B_G) → (Y/G, B/G)` of the Borel construction. -/
abbrev orbitProj : CirclePeriodicity.borelPair B ⟶ pair (orbitSet B) :=
  orbitPairMap (C := CirclePeriodicity.total B) (B := B) ContinuousMap.snd (fun _ _ ↦ rfl)
    fun _ h ↦ h

/-- **The Borel cohomology of a space over** `ES¹`. If there is an equivariant map `Y → ES¹`, the
projection `Y_G → Y/G` induces an isomorphism `Hⁿ(Y/G, B/G; M) ≅ Hⁿ_G(Y, B; M)`. -/
theorem bijective_orbitProj [ContinuousConstSMul Circle Y] (l : C(Y, MilnorJoin Circle))
    (hl : ∀ (g : Circle) y, l (g • y) = g • l y) (n : ℕ) :
    Function.Bijective (rel M (orbitProj B) n) := by
  let s : C(Y, MilnorJoin Circle × Y) := l.prodMk (ContinuousMap.id Y)
  have hs (g : Circle) (y : Y) : s (g • y) = g • s y := Prod.ext (hl g y) rfl
  let l₀ : C(MilnorJoin Circle × Y, MilnorJoin Circle) := l.comp ContinuousMap.snd
  obtain ⟨W⟩ := MilnorJoin.equivariant_homotopy (K := Circle) (f := ContinuousMap.fst) (g := l₀)
    (fun _ _ ↦ rfl) fun g z ↦ hl g z.2
  refine Function.bijective_iff_has_inverse.2
    ⟨rel M (orbitPairMap (C := B) (B := CirclePeriodicity.total B) s hs fun _ h ↦ h) n,
      fun x ↦ ?_, fun x ↦ ?_⟩
  · refine (rel_comp M (C := B) (B := CirclePeriodicity.total B) (D := B) s hs (fun _ h ↦ h)
      ContinuousMap.snd (fun _ _ ↦ rfl) (fun _ h ↦ h) (ContinuousMap.id Y) (fun _ _ ↦ rfl)
      (fun _ h ↦ h) (fun _ ↦ rfl) n x).trans ?_
    exact rel_id M n x
  · refine (rel_comp M (C := CirclePeriodicity.total B) (B := B) (D := CirclePeriodicity.total B)
      ContinuousMap.snd (fun _ _ ↦ rfl) (fun _ h ↦ h) s hs (fun _ h ↦ h)
      (s.comp ContinuousMap.snd) (fun g z ↦ hs g z.2) (fun _ h ↦ h) (fun _ ↦ rfl) n x).trans ?_
    refine Eq.trans (rel_eq_of_homotopy M (f₀ := ContinuousMap.id _) (fun _ _ ↦ rfl) _
      (fun _ h ↦ h) (fun _ h ↦ h) ⟨⟨fun z ↦ (W (z.1, z.2), z.2.2),
        (W.continuous.comp continuous_id).prodMk (by fun_prop)⟩,
        fun z ↦ Prod.ext (W.map_zero_left z) rfl, fun z ↦ Prod.ext (W.map_one_left z) rfl⟩
      (fun t g z ↦ Prod.ext (W.prop' t g z) rfl) (fun _ _ h ↦ h) n x).symm ?_
    exact rel_id M n x

end Free

section Sphere

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] {X : Type} [TopologicalSpace X]
  [MulAction Circle X] (A : SubMulAction Circle X)

omit [TopologicalSpace X] in
/-- The diagonal action of the circle on `X × S(V)` is free. -/
theorem eq_one_of_smul_prod_eq {g : Circle} {y : X × Metric.sphere (0 : V) 1} (h : g • y = y) :
    g = 1 := by
  have hz : (g : ℂ) • y.2.1 = y.2.1 := congrArg (fun z ↦ z.2.1) h
  have h0 : y.2.1 ≠ 0 := fun h ↦ by
    have h' := mem_sphere_zero_iff_norm.1 y.2.2
    rw [h, norm_zero] at h'
    exact zero_ne_one h'
  refine Circle.ext (sub_eq_zero.1 ((smul_eq_zero.1 ?_).resolve_right h0))
  rw [sub_smul, hz, Circle.coe_one, one_smul, sub_self]

/-- The invariant subset `A × S(V)` of `X × S(V)`. -/
def prodSphere : SubMulAction Circle (X × Metric.sphere (0 : V) 1) where
  carrier := {y | y.1 ∈ A}
  smul_mem' g _ h := A.smul_mem g h

/-- **The product with a unit sphere** (T. tom Dieck, *Transformation Groups*, III.(4.5), for the
circle): the projection of the Borel construction induces an isomorphism
`Hⁿ((X × S(V))/G, (A × S(V))/G; M) ≅ Hⁿ_G(X × S(V), A × S(V); M)`. -/
theorem bijective_sphereOrbitProj [FiniteDimensional ℂ V] [ContinuousConstSMul Circle X] (n : ℕ) :
    Function.Bijective (rel M (orbitProj (prodSphere V A)) n) :=
  bijective_orbitProj M _ ((OrbitDimension.sphereMap V).comp ContinuousMap.snd) (fun g y ↦ by
    have := OrbitDimension.sphereMap_smul V g y.2
    exact this) n

variable [ContinuousSMul Circle X] (X)

/-- A point of the unit sphere of `ℂ` as an element of the circle. -/
def toCircle : C(Metric.sphere (0 : ℂ) 1, Circle) where
  toFun z := ⟨z.1, z.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

theorem toCircle_smul (g : Circle) (z : Metric.sphere (0 : ℂ) 1) :
    toCircle (g • z) = g * toCircle z := Circle.ext rfl

/-- **The orbit space of the product with the unit circle**: the homeomorphism
`(X × S(ℂ))/G ≅ X`, `[x, z] ↦ z⁻¹ x`. -/
def unitOrbits : orbitRel.Quotient Circle (X × Metric.sphere (0 : ℂ) 1) ≃ₜ X where
  toFun := Quotient.lift (fun y ↦ (toCircle y.2)⁻¹ • y.1) (by
    rintro _ y ⟨g, rfl⟩
    change (toCircle (g • y.2))⁻¹ • g • y.1 = _
    rw [toCircle_smul, mul_inv, smul_smul, mul_right_comm, inv_mul_cancel, one_mul])
  invFun x := Quotient.mk _ (x, ⟨1, mem_sphere_zero_iff_norm.2 norm_one⟩)
  left_inv y := by
    induction y using Quotient.inductionOn with | _ y
    refine Quotient.sound ⟨(toCircle y.2)⁻¹, Prod.ext rfl (Subtype.ext ?_)⟩
    change ((toCircle y.2)⁻¹ * toCircle y.2 : Circle).1 = 1
    rw [inv_mul_cancel]
    rfl
  right_inv x := by
    have h : toCircle ⟨1, mem_sphere_zero_iff_norm.2 norm_one⟩ = 1 := Circle.ext rfl
    change (toCircle ⟨1, mem_sphere_zero_iff_norm.2 norm_one⟩)⁻¹ • x = x
    rw [h, inv_one, one_smul]
  continuous_toFun := Continuous.quotient_lift (by fun_prop) _
  continuous_invFun := continuous_quotient_mk'.comp (by fun_prop)

@[simp]
theorem unitOrbits_mk (x : X) (z : Metric.sphere (0 : ℂ) 1) :
    unitOrbits X (Quotient.mk _ (x, z)) = (toCircle z)⁻¹ • x := rfl

variable {X}

/-- The orbits of `A × S(ℂ)` correspond to the points of `A`. -/
theorem unitOrbits_mem_iff (y : orbitRel.Quotient Circle (X × Metric.sphere (0 : ℂ) 1)) :
    y ∈ orbitSet (prodSphere ℂ A) ↔ unitOrbits X y ∈ A := by
  induction y using Quotient.inductionOn with | _ y
  exact (mk_mem_orbitSet _).trans (SubMulAction.smul_mem_iff' A _).symm

/-- The isomorphism of pairs `((X × S(ℂ))/G, (A × S(ℂ))/G) ≅ (X, A)`. -/
def unitOrbitsPair : pair (orbitSet (prodSphere ℂ A)) ≅ pair (A : Set X) :=
  TopPair.ofSubsetIso (unitOrbits X) fun y ↦ unitOrbits_mem_iff A y

/-- **The orbits of the product with the unit circle** (T. tom Dieck, *Transformation Groups*,
III.(4.6), for the circle): `Hⁿ(X, A; M) ≅ Hⁿ((X × S(ℂ))/G, (A × S(ℂ))/G; M)`. -/
theorem bijective_unitOrbitsPair (n : ℕ) :
    Function.Bijective (rel M (unitOrbitsPair A).hom n) :=
  CirclePairs.bijective_rel_of_isIso M _ n

end Sphere

end TopComb.CircleFree
