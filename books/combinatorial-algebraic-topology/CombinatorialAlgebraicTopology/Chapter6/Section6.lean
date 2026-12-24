module

public import PaperLib.AlgebraicTopology.Sphere.HopfHomotopy
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.AlgebraicTopology.Sphere.Zero
public import TauCeti.AlgebraicTopology.FundamentalGroup.Product
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.HigherHomotopy
public import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange
public import TauCeti.Topology.Homotopy.HomotopyGroup.Product
public import TopComb.Homotopy.Freudenthal.Hopf

/-!
# Chapter 6, Section 6: homotopy groups

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 6.6, pp. 96–97.

The homotopy group `π_n(X, x₀)` is `HomotopyGroup.Pi n X x₀`, written `π_ n X x₀`: its elements are
the homotopy classes of maps from the cube `Iⁿ` to `X` that send the boundary to `x₀`. The group
structure is written multiplicatively. The north pole of the unit sphere `Sⁿ` is
`TauCeti.sphereNorthPole n`.
-/

@[expose] public section

open Metric Set Topology TauCeti
open scoped unitInterval Topology.Homotopy ContinuousMap

universe u v w

namespace CombinatorialAlgebraicTopology

variable {X : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- **Definition 6.19** (p. 96), the set `π_n(X, x₀)` for `n ≥ 1`: it is in bijection with the set
of the homotopy classes, relative to the north pole, of maps from `Sⁿ` to `X` that send the north
pole to `x₀`. The bijection sends the class of a map `f` on the sphere to the class of the composite
of `f` with the map from the cube to the sphere that collapses the boundary to the north pole. -/
theorem definition_6_19 (n : ℕ) [NeZero n] (x₀ : X) :
    ∃ e : Quotient (pointedHomotopySetoid (sphereNorthPole n) x₀) ≃ π_ n X x₀,
      ∀ f : {f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, X) // f (sphereNorthPole n) = x₀},
        ∃ p : Ω^ (Fin n) X x₀, e ⟦f⟧ = ⟦p⟧ ∧ ∀ y, p y = f.1 (cubeToSphere n y) := by
  refine ⟨(HomotopyGroup.sphereEquiv n X x₀).symm, fun f =>
    ⟨(GenLoop.sphereEquiv n X x₀).symm f, ?_, GenLoop.sphereEquiv_symm_apply_apply f⟩⟩
  refine (Equiv.symm_apply_eq _).2 ((HomotopyGroup.sphereEquiv_mk _).trans ?_).symm
  exact congrArg _ ((GenLoop.sphereEquiv n X x₀).apply_symm_apply f)

/-- **Definition 6.19** (p. 96), the set `π_0(X, x₀)`: it is the set of all path-connected
components of `X`, and it is in bijection with the homotopy classes, relative to the north pole, of
maps from `S⁰` to `X` that send the north pole to `x₀`. -/
theorem definition_6_19_zero (x₀ : X) :
    Nonempty (π_ 0 X x₀ ≃ ZerothHomotopy X) ∧
    Nonempty (Quotient (pointedHomotopySetoid (sphereNorthPole 0) x₀) ≃ ZerothHomotopy X) := by
  refine ⟨⟨HomotopyGroup.pi0EquivZerothHomotopy⟩, ?_⟩
  have hd : DiscreteTopology (sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) :=
    discreteTopology_sphere_of_finrank_eq_one (by simp) 0 1
  have hS : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1,
      y = sphereNorthPole 0 ∨ y = -sphereNorthPole 0 := by
    intro y
    have hy : (y : EuclideanSpace ℝ (Fin (0 + 1))) ∈ ({(sphereNorthPole 0 : EuclideanSpace ℝ _),
        -(sphereNorthPole 0 : EuclideanSpace ℝ _)} : Set (EuclideanSpace ℝ (Fin (0 + 1)))) :=
      sphere_eq_pair_of_finrank_eq_one (by simp) (sphereNorthPole 0).2 ▸ y.2
    exact hy.imp (fun h => Subtype.ext h) fun h => Subtype.ext h
  have hne : -sphereNorthPole 0 ≠ sphereNorthPole 0 := (ne_neg_of_mem_unit_sphere ℝ _).symm
  let φ : Quotient (pointedHomotopySetoid (sphereNorthPole 0) x₀) → ZerothHomotopy X :=
    Quotient.lift (fun f => ZerothHomotopy.mk (f.1 (-sphereNorthPole 0))) fun f g h =>
      (pointedHomotopySetoid_iff.1 h).elim fun H => Quotient.sound
        ⟨⟨⟨fun t => H (t, -sphereNorthPole 0), by fun_prop⟩, H.apply_zero _, H.apply_one _⟩⟩
  refine ⟨Equiv.ofBijective φ ⟨?_, ?_⟩⟩
  · rintro ⟨f⟩ ⟨g⟩ h
    obtain ⟨γ⟩ : Joined (f.1 (-sphereNorthPole 0)) (g.1 (-sphereNorthPole 0)) := Quotient.exact h
    refine Quotient.sound (pointedHomotopySetoid_iff.2 ⟨⟨⟨⟨fun p =>
        if p.2 = sphereNorthPole 0 then x₀ else γ p.1, ?_⟩,
      fun y => ?_, fun y => ?_⟩, fun t y hy => ?_⟩⟩)
    · refine continuous_prod_of_discrete_right.2 fun y => ?_
      by_cases hy : y = sphereNorthPole 0
      · simp only [hy, ite_true]
        exact continuous_const
      · simp only [hy, ite_false]
        exact γ.continuous
    · obtain rfl | rfl := hS y
      · exact (ite_eq_left rfl).trans f.2.symm
      · exact (ite_eq_right hne).trans γ.source
    · obtain rfl | rfl := hS y
      · exact (ite_eq_left rfl).trans g.2.symm
      · exact (ite_eq_right hne).trans γ.target
    · obtain rfl : y = sphereNorthPole 0 := hy
      exact (ite_eq_left rfl).trans f.2.symm
  · intro c
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
    refine ⟨⟦⟨⟨fun y => if y = sphereNorthPole 0 then x₀ else x, continuous_of_discreteTopology⟩,
      ite_eq_left rfl⟩⟧, ?_⟩
    exact congrArg ZerothHomotopy.mk (ite_eq_right hne)

/-- The element of `π_n(X, x₀)` that is given by a map from the cube to `X` that sends the boundary
to `x₀`. -/
def homotopyClass {n : ℕ} {x₀ : X} (φ : Ω^ (Fin n) X x₀) : π_ n X x₀ := ⟦φ⟧

/-- **Definition 6.19** (p. 96), the product for `n ≥ 1`. The product of the classes of `φ` and `ψ`
is the class of the map that is `ψ` on one half of the cube and `φ` on the other half, where the
cube is cut along any of its coordinates `i`. The common wall of the two halves goes to `x₀`; on the
sphere it is a sphere of one dimension less through the north pole that is shrunk to a point. The
product gives a group, the inverse is given by a reflection in one coordinate, and the constant map
is the identity element. -/
theorem definition_6_19_product (n : ℕ) [NeZero n] (x₀ : X) (φ ψ : Ω^ (Fin n) X x₀) (i : Fin n) :
    (∃ χ : Ω^ (Fin n) X x₀, homotopyClass φ * homotopyClass ψ = homotopyClass χ ∧
      ∀ t : I^(Fin n), χ t = if (t i : ℝ) ≤ 1 / 2
        then ψ (Function.update t i (Set.projIcc 0 1 zero_le_one (2 * t i)))
        else φ (Function.update t i (Set.projIcc 0 1 zero_le_one (2 * t i - 1)))) ∧
    (∃ χ : Ω^ (Fin n) X x₀, (homotopyClass φ)⁻¹ = homotopyClass χ ∧
      ∀ t : I^(Fin n), χ t = φ fun j => if j = i then unitInterval.symm (t i) else t j) ∧
    1 = homotopyClass (GenLoop.const : Ω^ (Fin n) X x₀) :=
  ⟨⟨GenLoop.transAt i ψ φ, HomotopyGroup.mul_spec, fun _ => rfl⟩,
    ⟨GenLoop.symmAt i φ, HomotopyGroup.inv_spec, fun _ => rfl⟩, HomotopyGroup.one_def⟩

/-- **The fundamental group** (p. 96): `π_1(X, x₀)` is the group of the homotopy classes of loops at
`x₀`, and for a path-connected space `X` the group `H_1(X; ℤ)` is the abelianization of the
fundamental group. -/
theorem section_6_6_fundamental_group (x₀ : X) :
    Nonempty (π_ 1 X x₀ ≃* FundamentalGroup X x₀) ∧
    ∀ (X : TopCat.{0}) [PathConnectedSpace X] (x : X),
      Nonempty (Additive (Group.Abelianization (FundamentalGroup X x)) ≃+
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ ℤ)).obj X) := by
  refine ⟨⟨⟨HomotopyGroup.pi1EquivFundamentalGroup, ?_⟩⟩, fun X _ x =>
    ⟨HurewiczOne.hurewiczHomologyAddEquiv x⟩⟩
  rintro ⟨p⟩ ⟨q⟩
  refine (congrArg _ (HomotopyGroup.mul_spec (i := default) (p := p) (q := q))).trans ?_
  exact congrArg FundamentalGroup.fromPath (congrArg Path.Homotopic.Quotient.mk
    (HomotopyGroup.genLoopEquivOfUnique_transAt (Fin 1) p q))

/-- **The change of the base point** (p. 96): the homotopy groups at two points `x` and `y` that are
connected by a path are isomorphic. -/
theorem section_6_6_base_point (n : ℕ) [NeZero n] {x y : X} (h : Joined x y) :
    Nonempty (π_ n X x ≃* π_ n X y) := by
  exact h.elim fun γ => ⟨homotopyGroupMulEquivOfPath γ⟩

/-- **Commutativity** (p. 96): the group `π_n(X, x₀)` is abelian for `n ≥ 2`. -/
theorem section_6_6_abelian (n : ℕ) (x₀ : X) (a b : π_ (n + 2) X x₀) : a * b = b * a := by
  exact mul_comm a b

/-- **Homotopy groups of a product**, (6.2) (p. 96): the projections induce an isomorphism from
`π_n(X × Y)` to `π_n(X) × π_n(Y)` for `n ≥ 1`, and a bijection for `n = 0`. -/
theorem display_6_2 (x₀ : X) (y₀ : Y) :
    (∀ (n : ℕ) [NeZero n], ∃ e : π_ n (X × Y) (x₀, y₀) ≃* π_ n X x₀ × π_ n Y y₀, ∀ a,
      e a = (HomotopyGroup.map ContinuousMap.fst rfl a,
        HomotopyGroup.map ContinuousMap.snd rfl a)) ∧
    ∃ e : π_ 0 (X × Y) (x₀, y₀) ≃ π_ 0 X x₀ × π_ 0 Y y₀, ∀ a,
      e a = (HomotopyGroup.map ContinuousMap.fst rfl a,
        HomotopyGroup.map ContinuousMap.snd rfl a) := by
  exact ⟨fun n _ => ⟨HomotopyGroup.prodMulEquiv x₀ y₀, fun a =>
      (HomotopyGroup.prodMulEquiv_apply x₀ y₀ a).trans (HomotopyGroup.prodEquiv_apply x₀ y₀ a)⟩,
    HomotopyGroup.prodEquiv x₀ y₀, HomotopyGroup.prodEquiv_apply x₀ y₀⟩

/-! ### Examples -/

/-- **Example 6.20 (1)** (p. 97): `π_1(S¹) = ℤ` and `π_n(S¹) = 0` for `n ≥ 2`. The class that
belongs to the integer `m` is the class of the loop that wraps `S¹` around itself `m` times, with
the direction given by the sign. -/
theorem example_6_20_1 :
    (∃ e : FundamentalGroup Circle 1 ≃* Multiplicative ℤ, ∀ (m : ℤ) (γ : Path (1 : Circle) 1),
      (∀ t : I, γ t = Circle.exp (2 * Real.pi * m * t)) →
        e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = Multiplicative.ofAdd m) ∧
    ∀ (n : ℕ), 2 ≤ n → ∀ z : Circle, Subsingleton (π_ n Circle z) := by
  refine ⟨⟨Circle.fundamentalGroupMulEquiv 1, fun m γ hγ => ?_⟩, fun n hn z => ?_⟩
  · rw [Circle.fundamentalGroupMulEquiv_fromPath]
    refine congrArg _ (Circle.degree_eq_of_sub_eq γ (θ := fun t => 2 * Real.pi * m * t)
      (by fun_prop) (fun t => (hγ t).symm) ?_)
    rw [Set.Icc.coe_one, Set.Icc.coe_zero]
    ring
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    infer_instance

/-- **Example 6.20 (2)** (p. 97): for the torus `T = S¹ × S¹` we have `π_1(T) = ℤ × ℤ`, and
`π_n(T) = 0` for `n ≥ 2`. -/
theorem example_6_20_2 (z : Circle × Circle) :
    Nonempty (FundamentalGroup (Circle × Circle) z ≃* Multiplicative ℤ × Multiplicative ℤ) ∧
    ∀ (n : ℕ), 2 ≤ n → Subsingleton (π_ n (Circle × Circle) z) := by
  refine ⟨⟨(FundamentalGroup.prodMulEquiv z.1 z.2).trans
    ((Circle.fundamentalGroupMulEquiv z.1).prodCongr (Circle.fundamentalGroupMulEquiv z.2))⟩,
    fun n hn => ?_⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  exact (HomotopyGroup.prodEquiv (N := Fin n) z.1 z.2).subsingleton

/-- **Example 6.20 (3)** (p. 97): for `n ≥ 2` we have `π_n(Sⁿ) = ℤ`, and `π_m(Sⁿ) = 0` for `m < n`;
and `π_3(S²) = ℤ`. The number `n` is written as `k + 2`. -/
theorem example_6_20_3 :
    (∀ (k : ℕ) (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1),
      Nonempty (Additive (π_ (k + 2) (sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1) x) ≃+ ℤ) ∧
      ∀ m < k + 2, Subsingleton (π_ m (sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1) x)) ∧
    ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Nonempty (Additive (π_ 3 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x) ≃+ ℤ) := by
  refine ⟨fun k x => ⟨⟨homotopyGroupSphereAddEquiv (EuclideanSpace.basisFun _ ℝ) x⟩, fun m hm =>
    subsingleton_homotopyGroup_sphere_of_lt (n := k + 2) (by simp) (by simpa using hm) _⟩,
    fun x => ?_⟩
  let y := sphereNorthPole 3
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := inferInstance
  obtain ⟨e⟩ := nonempty_homotopyGroupMulEquiv (N := Fin 3) (x := x)
    (y := euclideanHopfMap y)
  exact ⟨(MulEquiv.toAdditive (e.trans (sphere3ToSphere2PiMulEquiv 0 y).symm)).trans
    (homotopyGroupSphereAddEquiv (n := 1) (EuclideanSpace.basisFun _ ℝ) y)⟩

/-- **Example 6.20 (3)** (p. 97), the group `π_4(S²)`: it is generated by one element, whose square
is the identity. -/
theorem example_6_20_3_pi_four (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ g : π_ 4 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x, Subgroup.zpowers g = ⊤ ∧ g ^ 2 = 1 := by
  obtain ⟨g, hg, hg'⟩ := TopComb.Freudenthal.exists_zpowers_eq_top_sq_eq_one (n := 3) le_rfl
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := inferInstance
  obtain ⟨e⟩ := nonempty_homotopyGroupMulEquiv (N := Fin 4)
    (x := euclideanHopfMap (sphereNorthPole 3)) (y := x)
  let E := (sphere3ToSphere2PiMulEquiv 1 (sphereNorthPole 3)).trans e
  refine ⟨E g, ?_, ?_⟩
  · have := congrArg (Subgroup.map E.toMonoidHom) hg
    rwa [MonoidHom.map_zpowers, Subgroup.map_top_of_surjective _ E.surjective] at this
  · exact (map_pow E g 2).symm.trans ((congrArg E hg').trans (map_one E))

/-- **Proposition 6.21** (p. 97): the composition with a continuous map `f : X → Y` induces a map
`f_* : π_n(X, x) → π_n(Y, f(x))`, which is a homomorphism of groups for `n ≥ 1`, and
`(g ∘ f)_* = g_* ∘ f_*`; the identity of `X` induces the identity. -/
theorem proposition_6_21 (n : ℕ) (x : X) (f : C(X, Y)) (g : C(Y, Z)) :
    (∀ p : Ω^ (Fin n) X x, ∃ q : Ω^ (Fin n) Y (f x),
      HomotopyGroup.map f rfl (⟦p⟧ : π_ n X x) = ⟦q⟧ ∧ ∀ t, q t = f (p t)) ∧
    (∀ [NeZero n] (a b : π_ n X x), HomotopyGroup.map f (y := f x) rfl (a * b) =
      HomotopyGroup.map f rfl a * HomotopyGroup.map f rfl b) ∧
    (∀ a : π_ n X x, HomotopyGroup.map (g.comp f) (y := g (f x)) rfl a =
      HomotopyGroup.map g rfl (HomotopyGroup.map f (y := f x) rfl a)) ∧
    ∀ a : π_ n X x, HomotopyGroup.map (ContinuousMap.id X) rfl a = a := by
  refine ⟨fun p => ⟨_root_.GenLoop.map f rfl p, HomotopyGroup.map_mk f rfl p,
    fun t => GenLoop.map_apply f rfl p t⟩,
    fun a b => HomotopyGroup.map_mul f rfl a b,
    fun a => (HomotopyGroup.map_comp_apply g rfl f rfl a).symm,
    HomotopyGroup.map_id_apply⟩

end CombinatorialAlgebraicTopology
