module

public import TopComb.EulerCharacteristicBundles.ProductSum
public import TopComb.EulerCharacteristic.FiniteComplexes
public import TopComb.EulerCharacteristic.OrbitPowers
public import Mathlib.RingTheory.Nilpotent.Defs

@[expose] public section

/-!
# The ring of compact `G`-ENRs

For a compact Lie group `G` the group `U'(G)` of classes of compact `G`-ENRs
(`TopComb.EulerClassGroup`) is a commutative ring with the multiplication induced by the cartesian
product of arbitrary compact `G`-ENRs:

* `EulerClassGroup.of_prod_congr_of`: the class of `X × Y` depends only on the classes of `X` and
  `Y`;
* the instance `CommRing (EulerClassGroup G)` with `of X * of Y = of (X × Y)`;
* `EulerClassGroup.mulHom_eq_mul`: the multiplication extends the one defined by finite
  `G`-complexes;
* `EulerClassGroup.isNilpotent_orbit`: the class of `G/H` is nilpotent if `NH/H` is infinite.
-/

noncomputable section

attribute [-instance] PUnit.instMulAction PUnit.instSMul_mathlib

open Set Topology CategoryTheory MulAction

universe u

namespace TopComb

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

namespace EulerClassGroup

/-- **Products with a compact `G`-ENR as a homomorphism to `ℤ`**: for a compact `G`-ENR `X` and a
subgroup `K`, the homomorphism `U'(G) → ℤ` with `u'(G/H) ↦ χ((X × G/H)^K/NK)`. -/
def prodEulerHom (X : CompactGENR G) (K : Subgroup G) : EulerClassGroup G →ₗ[ℤ] ℤ :=
  (basis G).constr ℤ fun o => fixedOrbitEulerChar K (X × G ⧸ o.1.out)

/-- For closed `K` the homomorphism `prodEulerHom X K` sends `u'(Y)` to `χ((X × Y)^K/NK)`, for
every compact `G`-ENR `Y`. -/
theorem prodEulerHom_of (X Y : CompactGENR G) {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    prodEulerHom X K (of Y) = fixedOrbitEulerChar K (X × Y) := by
  classical
  have := hG.out.isTopologicalGroup
  have := Y.isGENR.continuousSMul
  have := Y.isGENR.isENR.metrizableSpace
  set T := (Y.isGENR.finite_range_orbitTypeOf hG.out).toFinset with hT
  let p : OrbitType G → Prop := fun o => IsClosed ((Quotient.out o : Subgroup G) : Set G)
  let S : Finset (ClosedOrbitType G) := T.subtype p
  have hS : (Function.support fun o : ClosedOrbitType G => orbitTypeEulerChar Y o.1) ⊆ S := by
    intro o ho
    by_contra hoS
    refine ho (orbitTypeEulerChar_eq_zero Y fun x hx => lt_of_le_not_ge hx fun hle => hoS ?_)
    have hxc : IsClosed ((orbitTypeOf G x).out : Set G) :=
      isClosed_of_orbitType_eq (Quotient.out_eq _).symm (isClosed_stabilizer_of_continuousSMul x)
    have : (⟨orbitTypeOf G x, hxc⟩ : ClosedOrbitType G) = o := ClosedOrbitType.antisymm hle hx
    rw [← this]
    exact Finset.mem_subtype.2 ((Set.Finite.mem_toFinset _).2 ⟨x, rfl⟩)
  have hS' : (Function.support fun o : ClosedOrbitType G =>
      orbitTypeEulerChar Y o.1 • orbitClass o) ⊆ S := fun o ho => hS fun h => ho (by
    change orbitTypeEulerChar Y o.1 • orbitClass o = 0
    rw [show orbitTypeEulerChar Y o.1 = 0 from h, zero_smul])
  rw [(of_eq_finsum Y).2, finsum_eq_sum_of_support_subset (s := S) _ hS', map_sum,
    X.isGENR.fixedOrbitEulerChar_prod hG.out Y.isGENR hK]
  rw [← Finset.sum_subtype_of_mem (p := p)
    (fun o => orbitTypeEulerChar Y o * fixedOrbitEulerChar K (X × G ⧸ o.out)) fun o ho => ?_]
  · refine Finset.sum_congr rfl fun (o : ClosedOrbitType G) _ => ?_
    rw [map_smul, ← basis_apply, prodEulerHom, Module.Basis.constr_basis, smul_eq_mul]
  · obtain ⟨x, rfl⟩ := (Set.Finite.mem_toFinset _).1 ho
    exact isClosed_of_orbitType_eq (Quotient.out_eq _).symm
      (isClosed_stabilizer_of_continuousSMul x)

/-- **The product of compact `G`-ENRs is compatible with the equivalence relation**: the class of
`X × Y` in `U'(G)` depends only on the classes of `X` and `Y` (tom Dieck IV(1.13)). -/
theorem of_prod_congr_of {X X' Y Y' : CompactGENR G} (h : of X = of X') (h' : of Y = of Y') :
    of (X.prod hG.out Y) = of (X'.prod hG.out Y') := by
  have key : ∀ (Z : CompactGENR G) {A A' : CompactGENR G}, of A = of A' →
      of (Z.prod hG.out A) = of (Z.prod hG.out A') := fun Z A A' hA =>
    of_eq_of_iff.2 fun K hK => by
      have := congrArg (prodEulerHom Z K) hA
      rwa [prodEulerHom_of Z A hK, prodEulerHom_of Z A' hK] at this
  rw [key X h', of_prod_comm X, key Y' h, of_prod_comm Y']

/-- The multiplication of `U'(G)` induced by the cartesian product. -/
instance : Mul (EulerClassGroup G) :=
  ⟨Quotient.map₂ (fun X Y => X.prod hG.out Y) fun _ _ h _ _ h' =>
    Quotient.exact (of_prod_congr_of (Quotient.sound h) (Quotient.sound h'))⟩

/-- **`u'(X) u'(Y) = u'(X × Y)`** for all compact `G`-ENRs `X`, `Y`. -/
theorem of_mul_of (X Y : CompactGENR G) : of X * of Y = of (X.prod hG.out Y) := rfl

instance : One (EulerClassGroup G) := ⟨of point⟩

/-- The unit of `U'(G)` is the class of the one-point space. -/
theorem one_eq_of_point : (1 : EulerClassGroup G) = of point := rfl

/-- **`U'(G)` is a commutative ring** for every compact Lie group `G` (tom Dieck IV(1.13)): the
addition is induced by the disjoint union and the multiplication by the cartesian product of compact
`G`-ENRs. -/
instance : CommRing (EulerClassGroup G) :=
  have hcomm : ∀ x y : EulerClassGroup G, x * y = y * x := fun x y => by
    obtain ⟨X, rfl⟩ := of_surjective x
    obtain ⟨Y, rfl⟩ := of_surjective y
    exact of_prod_comm X Y
  have hone : ∀ x : EulerClassGroup G, 1 * x = x := fun x => by
    obtain ⟨X, rfl⟩ := of_surjective x
    exact of_point_prod X
  have hadd : ∀ x y z : EulerClassGroup G, (x + y) * z = x * z + y * z := fun x y z => by
    obtain ⟨X, rfl⟩ := of_surjective x
    obtain ⟨Y, rfl⟩ := of_surjective y
    obtain ⟨Z, rfl⟩ := of_surjective z
    exact of_eq_of_iff.2 fun K _ => fixedOrbitEulerChar_congr K
      (Homeomorph.sumProdDistrib (X := X) (Y := Y) (Z := Z)) fun g w => by
        obtain ⟨w | w, z⟩ := w <;> rfl
  have hzero : ∀ x : EulerClassGroup G, 0 * x = 0 := fun x => by
    have h := hadd 0 0 x
    rw [add_zero] at h
    exact left_eq_add.1 h
  { (inferInstance : AddCommGroup (EulerClassGroup G)) with
    mul := (· * ·)
    one := 1
    mul_assoc := fun x y z => by
      obtain ⟨X, rfl⟩ := of_surjective x
      obtain ⟨Y, rfl⟩ := of_surjective y
      obtain ⟨Z, rfl⟩ := of_surjective z
      exact of_eq_of_iff.2 fun K _ => fixedOrbitEulerChar_congr K
        (Homeomorph.prodAssoc X Y Z) fun _ _ => rfl
    one_mul := hone
    mul_one := fun x => (hcomm x 1).trans (hone x)
    left_distrib := fun x y z => by rw [hcomm x, hadd, hcomm y, hcomm z]
    right_distrib := hadd
    zero_mul := hzero
    mul_zero := fun x => (hcomm x 0).trans (hzero x)
    mul_comm := hcomm }

/-- The multiplication by a fixed element has the values `χ((X × Y)^K/NK)`. -/
theorem eulerHom_of_mul (X Y : CompactGENR G) {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    eulerHom hK (of X * of Y) = fixedOrbitEulerChar K (X × Y) := rfl

/-- **The multiplication of `U'(G)` extends the one defined by finite `G`-complexes.** -/
theorem mulHom_eq_mul [IsTopologicalGroup G] [T2Space G] [FiniteFixedOrbits G]
    (x y : EulerClassGroup G) : mulHom G x y = x * y := by
  obtain ⟨X, rfl⟩ := exists_finiteGComplex x
  obtain ⟨Y, rfl⟩ := exists_finiteGComplex y
  exact mulHom_ofComplex X Y

/-- **The class of the power `(G/H)ᵏ`** is the `k`-th power of the class of `G/H`. -/
theorem of_orbitPow {H : Subgroup G} (hH : IsClosed (H : Set G)) (k : ℕ) :
    of (CompactGENR.orbitPow hG.out H hH k) = of (CompactGENR.orbit hG.out H hH) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, one_eq_of_point]
    let e : (Fin 0 → G ⧸ H) ≃ₜ PUnit.{u + 1} :=
      { toFun := fun _ => PUnit.unit
        invFun := fun _ i => i.elim0
        left_inv := fun _ => funext fun i => i.elim0
        right_inv := fun _ => rfl
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const }
    exact of_eq_of_iff.2 fun K _ => fixedOrbitEulerChar_congr K
      (X := CompactGENR.orbitPow hG.out H hH 0) (Y := point) e fun _ _ => rfl
  | succ k ih =>
    rw [pow_succ', ← ih, of_mul_of]
    let e : (Fin (k + 1) → G ⧸ H) ≃ₜ (G ⧸ H) × (Fin k → G ⧸ H) :=
      { toFun := fun z => (z 0, fun i => z i.succ)
        invFun := fun z => Fin.cons z.1 z.2
        left_inv := fun z => Fin.cons_self_tail z
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_apply 0).prodMk
          (continuous_pi fun i => continuous_apply i.succ)
        continuous_invFun := continuous_pi fun i => Fin.cases continuous_fst
          (fun j => (continuous_apply j).comp continuous_snd) i }
    exact of_eq_of_iff.2 fun K _ => fixedOrbitEulerChar_congr K
      (X := CompactGENR.orbitPow hG.out H hH (k + 1))
      (Y := (CompactGENR.orbit hG.out H hH).prod hG.out (CompactGENR.orbitPow hG.out H hH k))
      e fun _ _ => rfl

/-- **Orbits with infinite automorphism group are nilpotent** (tom Dieck IV(1.14)): there is a
number `N`, depending only on the compact Lie group `G`, with `u'(G/H)ᵏ = 0` for `k > N` and all
closed subgroups `H` with `NH/H` infinite. -/
theorem exists_forall_orbit_pow_eq_zero :
    ∃ N : ℕ, ∀ (H : Subgroup G) (hH : IsClosed (H : Set G)), Infinite (NormalizerQuotient H) →
      ∀ k, N < k → of (CompactGENR.orbit hG.out H hH) ^ k = 0 := by
  obtain ⟨N, hN⟩ := exists_forall_of_orbitPow_eq_zero (G := G)
  exact ⟨N, fun H hH hinf k hk => by rw [← of_orbitPow hH k]; exact hN H hH hinf k hk⟩

/-- **The class of `G/H` is nilpotent** in the ring `U'(G)` if `NH/H` is infinite
(tom Dieck IV(1.14)). -/
theorem isNilpotent_orbit {H : Subgroup G} (hH : IsClosed (H : Set G))
    (hinf : Infinite (NormalizerQuotient H)) :
    IsNilpotent (of (CompactGENR.orbit hG.out H hH)) := by
  obtain ⟨N, hN⟩ := exists_forall_orbit_pow_eq_zero (G := G)
  exact ⟨N + 1, hN H hH hinf (N + 1) (Nat.lt_succ_self N)⟩

end EulerClassGroup

end TopComb
