module

public import TopComb.KTheory.LensSpaceKernelCharacters
public import TopComb.TransformationGroups.EquivariantJoinMapsCircle
public import TopComb.TransformationGroups.EquivariantJoinMapsCohomology
public import TopComb.TransformationGroups.EquivariantJoinMapsTangent

@[expose] public section

/-!
# The tangent representations at two fixed points of a circle action or of a cyclic group

Let `χ : G → S¹` be a character of the compact Lie group `G`, and let `G` act on the unit sphere
`S(n)` of `ℂⁿ` by `g z = χ(g) z`. We consider two fixed points `x`, `y` of a smooth action of `G` on
a manifold `M`, and the real representations `Θ_x` and `Θ_y` on the tangent spaces.

* `TopComb.pointPullback_tangentRep_eq_zero_of_bijective`: if `χ` is an isomorphism onto the circle
  group, `M` is connected and `π_{2j}(M) = 0` for `1 ≤ j < n`, then `Θ_x - Θ_y` is in the kernel of
  `KO_G(pt) → KO_G(S(n))`;
* `TopComb.pointPullback_tangentRep_eq_zero_of_injective`: the same for a finite group `G`, an
  injective character `χ` and a simply connected manifold with `H^i(G; π_i(M)) = 0` for
  `2 ≤ i ≤ 2n - 1`;
* `TopComb.one_sub_pow_dvd_of_bijective`: for the circle group, `(1 - t)ⁿ` divides the difference of
  the complexifications in `R(G) = ℤ[t, t⁻¹]`.

The first two statements are Theorem VI.10.2 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (p. 355), for these groups with the sphere `S(n)` as the free `G`-space with
an orbit space of dimension at most `2n - 1`, and the third is Theorem VI.10.3 (p. 357) for the
circle group.
-/

noncomputable section

open Metric Set Topology unitInterval Function
open scoped Manifold ContDiff LaurentPolynomial

namespace TopComb

open KTheory EquivariantVectorBundle Algebra

/-! ### Joining maps for an action through a character -/

section Join

variable {G : Type} [Group G] [TopologicalSpace G] (χ : G →ₜ* Circle)

/-- A character of `G` as a homomorphism to the unit complex numbers. -/
def unitCharacter : G →* UnitC where
  toFun g := unitOfCircle (χ g)
  map_one' := Subtype.ext (by
    change (χ 1 : ℂ) = 1
    rw [map_one, Circle.coe_one])
  map_mul' g h := Subtype.ext (by
    change (χ (g * h) : ℂ) = χ g * χ h
    rw [map_mul, Circle.coe_mul])

theorem unitCharacter_apply (g : G) : unitCharacter χ g = unitOfCircle (χ g) := rfl

theorem continuous_unitCharacter : Continuous (unitCharacter χ) :=
  .subtype_mk (continuous_subtype_val.comp χ.continuous) _

theorem injective_unitCharacter {χ : G →ₜ* Circle} (hχ : Injective χ) :
    Injective (unitCharacter χ) := fun _ _ e =>
  hχ (Circle.ext (congrArg (fun c : UnitC => (c : ℂ)) e))

variable {M : Type*} [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M] {x y : M}

/-- **Joining two fixed points of a circle action** of a group `G` with an isomorphism `χ` to the
circle group: if `M` is path connected and `π_{2j}(M) = 0` for `1 ≤ j < n`, then `x` and `y` are
joined over the sphere `S(n)` (G. E. Bredon, *Introduction to Compact Transformation Groups*,
Theorem VI.10.2 (p. 355)). -/
theorem joinedOverSphere_of_bijective [CompactSpace G] [PathConnectedSpace M] (hχ : Bijective χ)
    (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) (n : ℕ)
    (hM : ∀ j, 1 ≤ j → j < n → Subsingleton (HomotopyGroup (Fin (2 * j)) M x)) :
    JoinedOverSphere (unitCharacter χ) (fun g z => g • z) n x y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := isEmpty_cSphere_zero
    exact ⟨⟨fun p => (this.false p.1).elim, continuous_of_const fun p => (this.false p.1).elim⟩,
      fun _ v => (this.false v).elim, fun v => (this.false v).elim, fun v => (this.false v).elim⟩
  have hb : Bijective (unitCharacter χ) := ⟨injective_unitCharacter hχ.1,
    surjective_unitOfCircle.comp hχ.2⟩
  let e := MulEquiv.ofBijective (unitCharacter χ) hb
  let e' := Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) (continuous_unitCharacter χ)
  have hw : Continuous (e.symm : UnitC →* G) := e'.symm.continuous
  obtain ⟨F, hF, h0, h1⟩ := joinedOverSphere_of_subsingleton (M := M) (n := n) hw (fun c => hx _)
    (fun c => hy _) (PathConnectedSpace.joined x y) hn fun j h1 h2 z => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
      have := hM _ h1 h2
      let e : HomotopyGroup (Fin (2 * j + 1 + 1)) M z ≃* HomotopyGroup (Fin (2 * j + 1 + 1)) M x :=
        TauCeti.homotopyGroupMulEquivOfPath (PathConnectedSpace.somePath z x)
      exact e.toEquiv.subsingleton
  refine ⟨F, fun g v t => (hF _ v t).trans ?_, h0, h1⟩
  exact congrArg (· • F (v, t)) (e.symm_apply_apply g)

end Join

/-! ### Theorem VI.10.2 -/

section Tangent

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG) [J.Boundaryless]
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G] [CompactSpace G]
  (χ : G →ₜ* Circle)
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul J IM ∞ G M] {x y : M}
  (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y)

/-- The virtual complex representation `Θ_x ⊗ ℂ - Θ_y ⊗ ℂ` of `G`. -/
def tangentDifference : KGroup.{0, 0, 0, 0} ℂ G PUnit :=
  GrothendieckAddGroup.of (complexRep (tangentRep J IM hx)).cls -
    GrothendieckAddGroup.of (complexRep (tangentRep J IM hy)).cls

section Sphere

variable {n : ℕ} [MulAction G (CSphere n)] [ContinuousSMul G (CSphere n)]
  (hact : ∀ (g : G) (z : CSphere n), g • z = unitOfCircle (χ g) • z)

include hact

/-- The tangent representations at two fixed points which are joined over the sphere `S(n)`: the
difference `Θ_x - Θ_y` is in the kernel of `KO_G(pt) → KO_G(S(n))`. -/
theorem pointPullback_tangentRep_eq_zero_of_joinedOverSphere [T2Space G]
    (h : JoinedOverSphere (unitCharacter χ) (fun g z => g • z) n x y) :
    pointPullback ℝ G (CSphere n) (GrothendieckAddGroup.of (tangentRep J IM hx).cls -
      GrothendieckAddGroup.of (tangentRep J IM hy).cls) = 0 := by
  obtain ⟨F, hF, h0, h1⟩ := h
  exact pointPullback_tangentRep_eq_zero J IM hx hy F
    (fun g z s => (congrArg (fun v => F (v, s)) (hact g z)).trans (hF g z s)) h0 h1

/-- The analogue of `TopComb.pointPullback_tangentRep_eq_zero_of_joinedOverSphere` for the
complexifications. -/
theorem pointPullback_tangentDifference_eq_zero_of_joinedOverSphere [T2Space G]
    (h : JoinedOverSphere (unitCharacter χ) (fun g z => g • z) n x y) :
    pointPullback ℂ G (CSphere n) (tangentDifference J IM hx hy) = 0 := by
  obtain ⟨F, hF, h0, h1⟩ := h
  exact pointPullback_complexRep_tangentRep_eq_zero J IM hx hy F
    (fun g z s => (congrArg (fun v => F (v, s)) (hact g z)).trans (hF g z s)) h0 h1

/-- **Theorem VI.10.2 for the circle group.** Let `G` be isomorphic to the circle group by `χ`, let
`x` and `y` be fixed points of a smooth action on a connected manifold `M`, and let `π_{2j}(M) = 0`
for `1 ≤ j < n`. Then `Θ_x - Θ_y` is in the kernel of `KO_G(pt) → KO_G(S(n))`, where `G` acts on the
unit sphere `S(n)` of `ℂⁿ` through `χ` (G. E. Bredon, *Introduction to Compact Transformation
Groups*, Theorem VI.10.2 (p. 355)). -/
theorem pointPullback_tangentRep_eq_zero_of_bijective [PathConnectedSpace M] (hχ : Bijective χ)
    (hM : ∀ j, 1 ≤ j → j < n → Subsingleton (HomotopyGroup (Fin (2 * j)) M x)) :
    pointPullback ℝ G (CSphere n) (GrothendieckAddGroup.of (tangentRep J IM hx).cls -
      GrothendieckAddGroup.of (tangentRep J IM hy).cls) = 0 :=
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul («I» := J) (I' := IM) ∞
  have : T2Space G := .of_injective_continuous hχ.1 χ.continuous
  pointPullback_tangentRep_eq_zero_of_joinedOverSphere J χ IM hx hy hact
    (joinedOverSphere_of_bijective χ hχ hx hy n hM)

/-- **Theorem VI.10.2 for a finite cyclic group.** Let `χ` be an injective character of the finite
group `G`, let `x` and `y` be fixed points of a smooth action on a simply connected manifold `M`,
and let `H^i(G; π_i(M)) = 0` for `2 ≤ i ≤ 2n - 1`. Then `Θ_x - Θ_y` is in the kernel of
`KO_G(pt) → KO_G(S(n))`, where `G` acts on the unit sphere `S(n)` of `ℂⁿ` through `χ` (G. E. Bredon,
*Introduction to Compact Transformation Groups*, Theorem VI.10.2 (p. 355)). -/
theorem pointPullback_tangentRep_eq_zero_of_injective [Finite G] [SimplyConnectedSpace M]
    [ContinuousConstSMul G M] (hχ : Injective χ)
    (hM : ∀ i, i + 2 ≤ 2 * n - 1 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) :
    pointPullback ℝ G (CSphere n) (GrothendieckAddGroup.of (tangentRep J IM hx).cls -
      GrothendieckAddGroup.of (tangentRep J IM hy).cls) = 0 := by
  have : T2Space G := .of_injective_continuous hχ χ.continuous
  refine pointPullback_tangentRep_eq_zero_of_joinedOverSphere J χ IM hx hy hact ?_
  rcases n with _ | n
  · have := isEmpty_cSphere_zero
    exact ⟨⟨fun p => (this.false p.1).elim, continuous_of_const fun p => (this.false p.1).elim⟩,
      fun _ v => (this.false v).elim, fun v => (this.false v).elim, fun v => (this.false v).elim⟩
  · exact joinedOverSphere_of_cohomology (injective_unitCharacter hχ) hx hy n
      fun i hi => hM i (by omega)

end Sphere

/-- **Theorem VI.10.3 for the circle group.** Let `G` be isomorphic to the circle group by `χ`, let
`x` and `y` be fixed points of a smooth action on a connected manifold `M`, and let `π_{2j}(M) = 0`
for `1 ≤ j < n`. Then `(1 - t)ⁿ` divides `Θ_x - Θ_y` in `R(G) = ℤ[t, t⁻¹]`, where `t` is the
representation `χ` (G. E. Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.10.3
(p. 357)). -/
theorem one_sub_pow_dvd_of_bijective [PathConnectedSpace M] [IsTopologicalGroup G]
    (hχ : Bijective χ) (n : ℕ)
    (hM : ∀ j, 1 ≤ j → j < n → Subsingleton (HomotopyGroup (Fin (2 * j)) M x)) :
    (1 - LaurentPolynomial.T 1) ^ n ∣
      (circleRepEquiv χ hχ).symm (tangentDifference J IM hx hy) := by
  rcases n with _ | n
  · rw [pow_zero]
    exact one_dvd _
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul («I» := J) (I' := IM) ∞
  have : T2Space G := .of_injective_continuous hχ.1 χ.continuous
  let _ : MulAction G (CSphere (n + 1)) := .compHom _ (unitCharacter χ)
  have : ContinuousSMul G (CSphere (n + 1)) :=
    ⟨((continuous_unitCharacter χ).comp continuous_fst).smul continuous_snd⟩
  rw [← pointPullback_circleRepEquiv_eq_zero_iff χ (k := n) (fun _ _ => rfl) J hχ,
    AddEquiv.apply_symm_apply]
  exact pointPullback_tangentDifference_eq_zero_of_joinedOverSphere J χ IM hx hy (fun _ _ => rfl)
    (joinedOverSphere_of_bijective χ hχ hx hy _ hM)

end Tangent

end TopComb
