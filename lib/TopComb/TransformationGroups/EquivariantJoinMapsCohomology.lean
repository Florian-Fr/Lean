module

public import TopComb.TransformationGroups.EquivariantJoinMapsCyclic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

@[expose] public section

/-!
# Joining two fixed points of an action of a cyclic group: the cohomological conditions

Let the finite group `G` act freely on the unit spheres of `ℂⁿ` through an injective homomorphism
`u : G → S¹`; then `G` is cyclic. Let `x` and `y` be fixed points of an action of `G` on a simply
connected space `M`.

* `TopComb.homotopyRep`: the group `π_{i+2}(M, x)` as a representation of `G` over `ℤ`.
* `TopComb.joinedOverDisk_of_cohomology`: if `H^i(G; π_i(M, x)) = 0` for `2 ≤ i ≤ 2n`, then `x` and
  `y` are joined over the disk `D(n)`.
* `TopComb.joinedOverSphere_of_cohomology`: if `H^i(G; π_i(M, x)) = 0` for `2 ≤ i ≤ 2n + 1`, then
  `x` and `y` are joined over the sphere `S(n + 1)`.

This is the topological part of G. E. Bredon, *Introduction to Compact Transformation Groups*,
Theorem VI.10.2 (p. 355), for `G = ℤ_p`. The group `π₁(M)` is trivial, so that there is no condition
for `i = 1`.
-/

noncomputable section

open Metric Set Topology unitInterval

namespace TopComb

variable {G M : Type} [Group G] [TopologicalSpace M] [MulAction G M] [ContinuousConstSMul G M]
  {x y : M}

/-- **The homotopy group `π_{i+2}(M, x)` of a `G`-space at a fixed point as a representation of
`G`** over `ℤ`. -/
def homotopyRep (hx : ∀ g : G, g • x = x) (i : ℕ) : Rep ℤ G :=
  Rep.of (X := Additive (HomotopyGroup (Fin (i + 2)) M x))
    { toFun g := (MonoidHom.toAdditive (smulHom (Fin (i + 2)) hx g)).toIntLinearMap
      map_one' := LinearMap.ext fun a => smulHom_one hx a.toMul
      map_mul' g h := LinearMap.ext fun a => smulHom_mul hx g h a.toMul }

theorem homotopyRep_ρ (hx : ∀ g : G, g • x = x) (i : ℕ) (g : G)
    (a : HomotopyGroup (Fin (i + 2)) M x) :
    (homotopyRep hx i).ρ g (Additive.ofMul a) = Additive.ofMul (smulHom _ hx g a) := rfl

/-- A finite group with an injective homomorphism to the circle has an element which is mapped to
`e^{2πi/p}`, where `p` is the order of the group; it generates the group. -/
theorem exists_arcPoint [Finite G] {u : G →* UnitC} (hu : Function.Injective u) :
    ∃ g₀ : G, u g₀ = arcPoint (Nat.card G) 1 ∧ ∀ g, g ∈ Subgroup.zpowers g₀ := by
  let f : G →* ℂ := ⟨⟨fun g => (u g : ℂ), by rw [map_one]; rfl⟩, fun g h => by
    change ((u (g * h) : UnitC) : ℂ) = _; rw [map_mul]; rfl⟩
  have hf : Function.Injective f := Subtype.val_injective.comp hu
  have : IsCyclic G := isCyclic_of_injective_ringHom f hf
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  set p := Nat.card G
  have hp : p ≠ 0 := Nat.card_pos.ne'
  have : NeZero p := ⟨hp⟩
  have h1 : IsPrimitiveRoot (f g) p := by
    have h2 : orderOf (f g) = p :=
      (orderOf_injective f hf g).trans (orderOf_eq_card_of_forall_mem_zpowers hg)
    exact h2 ▸ IsPrimitiveRoot.orderOf _
  have h2 : (arcPoint p 1 : ℂ) ^ p = 1 := by
    rw [coe_arcPoint_one]
    exact (Complex.isPrimitiveRoot_exp p hp).pow_eq_one
  obtain ⟨i, -, hi⟩ := h1.eq_pow_of_pow_eq_one h2
  have h3 : u (g ^ i) = arcPoint p 1 := Subtype.ext (by
      rw [map_pow, Metric.unitSphere.coe_pow]
      exact hi)
  refine ⟨g ^ i, h3, ?_⟩
  refine (Subgroup.eq_top_iff' _).1 (Subgroup.eq_top_of_card_eq _ ?_)
  rw [Nat.card_zpowers, ← orderOf_injective f hf]
  change orderOf ((u (g ^ i) : UnitC) : ℂ) = _
  rw [h3, coe_arcPoint_one]
  exact (Complex.isPrimitiveRoot_exp p hp).eq_orderOf.symm

theorem ofMul_cyclicProd {A : Type*} [CommGroup A] (φ : Monoid.End A) (a : A) (l : ℕ) :
    cyclicProd φ a l = ∏ i ∈ Finset.range l, (φ ^ i) a := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Finset.prod_range_succ, mul_comm, ← ih]; rfl

section Representation

variable {C : Type} [CommGroup C] [Fintype C] (A : Rep ℤ C) {g₀ : C}
  (hg : ∀ g, g ∈ Subgroup.zpowers g₀) {i : ℕ}

include hg

theorem exists_norm_eq_of_cohomology (h : Subsingleton (groupCohomology A i)) (h0 : i ≠ 0)
    (hi : Even i) (a : A) (ha : A.ρ g₀ a = a) : ∃ b : A, A.ρ.norm b = a := by
  have : NeZero i := ⟨h0⟩
  exact (Rep.FiniteCyclicGroup.groupCohomologyπEven_eq_zero_iff A g₀ hg i hi
    ⟨a, sub_eq_zero.2 ha⟩).1 (Subsingleton.elim _ _)

theorem exists_sub_eq_of_cohomology (h : Subsingleton (groupCohomology A i))
    (hi : Odd i) (a : A) (ha : A.ρ.norm a = 0) : ∃ b : A, A.ρ g₀ b - b = a :=
  (Rep.FiniteCyclicGroup.groupCohomologyπOdd_eq_zero_iff A g₀ hg i hi
    ⟨a, ha⟩).1 (Subsingleton.elim _ _)

end Representation

section Conditions

variable [Fintype G] (hx : ∀ g : G, g • x = x) (i : ℕ) {g₀ : G}
  (hg : ∀ g, g ∈ Subgroup.zpowers g₀)
  (h : Subsingleton (groupCohomology (homotopyRep hx i) (i + 2)))

theorem homotopyRep_norm (a : HomotopyGroup (Fin (i + 2)) M x) :
    (homotopyRep hx i).ρ.norm (Additive.ofMul a) = Additive.ofMul (∏ g, smulHom _ hx g a) := by
  have h : ∀ (A : Rep ℤ G) (b : A), A.ρ.norm b = ∑ g, A.ρ g b := fun A b => by
    rw [Representation.norm, LinearMap.sum_apply]
  exact h (homotopyRep hx i) _

include hg h

/-- The meaning of `H^{i+2}(G; π_{i+2}(M)) = 0` for even `i`. -/
theorem exists_eq_prod_of_cohomology (hi : Even i) (o : HomotopyGroup (Fin (i + 2)) M x)
    (ho : ∀ g, smulHom _ hx g o = o) : ∃ a, o = ∏ g, smulHom _ hx g a := by
  have : IsCyclic G := ⟨g₀, hg⟩
  let : CommGroup G := IsCyclic.commGroup
  obtain ⟨b, hb⟩ := exists_norm_eq_of_cohomology (homotopyRep hx i) hg h (by omega)
    (hi.add even_two) (Additive.ofMul o) (congrArg Additive.ofMul (ho g₀))
  exact ⟨Additive.toMul b, (congrArg Additive.toMul hb).symm.trans
    (congrArg Additive.toMul (homotopyRep_norm hx i (Additive.toMul b)))⟩

/-- The meaning of `H^{i+2}(G; π_{i+2}(M)) = 0` for odd `i`. -/
theorem exists_eq_mul_inv_of_cohomology (hi : Odd i) (o : HomotopyGroup (Fin (i + 2)) M x)
    (ho : cyclicProd (smulMonoidHom _ hx g₀) o (Nat.card G) = 1) :
    ∃ b, o = smulHom _ hx g₀ b * b⁻¹ := by
  classical
  have : IsCyclic G := ⟨g₀, hg⟩
  have h1 : ∏ g, smulHom _ hx g o = 1 := by
    rw [← ho, ofMul_cyclicProd, ← IsCyclic.image_range_card hg, Finset.prod_image]
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [← map_pow]
      rfl
    · intro a ha b hb hab
      rw [← orderOf_eq_card_of_forall_mem_zpowers hg] at ha hb
      exact pow_injOn_Iio_orderOf (Finset.mem_coe.1 ha |> Finset.mem_range.1)
        (Finset.mem_coe.1 hb |> Finset.mem_range.1) hab
  let : CommGroup G := IsCyclic.commGroup
  obtain ⟨b, hb⟩ := exists_sub_eq_of_cohomology (homotopyRep hx i) hg h
    (hi.add_even even_two) (Additive.ofMul o)
    ((homotopyRep_norm hx i o).trans (congrArg Additive.ofMul h1))
  exact ⟨Additive.toMul b, (congrArg Additive.toMul hb).symm.trans
    (div_eq_mul_inv (smulHom _ hx g₀ (Additive.toMul b)) (Additive.toMul b))⟩

end Conditions

/-! ### The inductive construction -/

variable [Finite G] {u : G →* UnitC}

/-- The two steps of the inductive construction. -/
theorem joined_of_cohomology [SimplyConnectedSpace M] (hu : Function.Injective u)
    (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) (n : ℕ) :
    ((∀ i, i + 2 ≤ 2 * n → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) →
      JoinedOverDisk u (fun g z => g • z) n x y) ∧
    ((∀ i, i + 2 ≤ 2 * n + 1 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) →
      JoinedOverSphere u (fun g z => g • z) (n + 1) x y) := by
  obtain ⟨g₀, hg₀, hg⟩ := exists_arcPoint hu
  have := Fintype.ofFinite G
  induction n with
  | zero =>
    have h := JoinedOverDisk.of_path u (fun g z => g • z) (PathConnectedSpace.somePath x y)
    refine ⟨fun _ => h, fun _ => h.joinedOverSphere_of_coboundary hu hg₀ hx hy fun o _ => ?_⟩
    have h2 : Subsingleton (HomotopyGroup (Fin (2 * 0 + 1)) M x) :=
      (HomotopyGroup.pi1EquivFundamentalGroup (X := M) (x := x)).subsingleton
    exact ⟨1, Subsingleton.elim _ _⟩
  | succ k ih =>
    have h : (∀ i, i + 2 ≤ 2 * (k + 1) →
        Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) →
        JoinedOverDisk u (fun g z => g • z) (k + 1) x y := fun h =>
      (ih.2 fun i hi => h i (by omega)).joinedOverDisk_of_norm hu hx hy
        (exists_eq_prod_of_cohomology hx (2 * k) hg (h (2 * k) (by omega)) (even_two_mul k))
    refine ⟨h, fun h' => ?_⟩
    exact (h fun i hi => h' i (by omega)).joinedOverSphere_of_coboundary hu hg₀ hx hy
      (exists_eq_mul_inv_of_cohomology hx (2 * k + 1) hg (h' (2 * k + 1) (by omega))
        (odd_two_mul_add_one k))

/-- **Joining two fixed points of an action of a cyclic group, even dimensions**: let `G` act freely
on the unit spheres of `ℂⁿ` through an injective homomorphism `u : G → S¹`, and let `x`, `y` be
fixed points of an action of `G` on the simply connected space `M`. If `H^i(G; π_i(M, x)) = 0` for
`2 ≤ i ≤ 2n`, then `x` and `y` are joined over `D(n)` (G. E. Bredon, *Introduction to Compact
Transformation Groups*, Theorem VI.10.2 (p. 355)). -/
theorem joinedOverDisk_of_cohomology [SimplyConnectedSpace M] (hu : Function.Injective u)
    (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) (n : ℕ)
    (hM : ∀ i, i + 2 ≤ 2 * n → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) :
    JoinedOverDisk u (fun g z => g • z) n x y := (joined_of_cohomology hu hx hy n).1 hM

/-- **Joining two fixed points of an action of a cyclic group, odd dimensions**: if
`H^i(G; π_i(M, x)) = 0` for `2 ≤ i ≤ 2n + 1`, then there is an equivariant map of the suspension of
the unit sphere of `ℂⁿ⁺¹` to `M` which sends the vertices to `x` and `y` (G. E. Bredon,
*Introduction to Compact Transformation Groups*, Theorem VI.10.2 (p. 355)). -/
theorem joinedOverSphere_of_cohomology [SimplyConnectedSpace M] (hu : Function.Injective u)
    (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) (n : ℕ)
    (hM : ∀ i, i + 2 ≤ 2 * n + 1 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) :
    JoinedOverSphere u (fun g z => g • z) (n + 1) x y := (joined_of_cohomology hu hx hy n).2 hM

end TopComb
