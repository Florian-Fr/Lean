module

public import TopComb.EquivariantHomotopy.CohomotopyProducts.RealGradings

/-!
# Transition maps from units of the stable cohomotopy ring

Let `G` be a finite group and `h` a stable equivariant cohomology theory graded over an abelian
group `A`. The graded ring `ω` of stable cohomotopy, with the degrees in `R(G) × ℤ`, acts on the
groups of `h`. Let `K` be a subgroup of `A` and `u : K → ωˣ` a homomorphism such that `u(k)` is an
even homogeneous unit whose degree is mapped to `k` by the homomorphism `R(G) × ℤ → A` of the
theory. Then the products with the units `u(k)` are transition maps `h^a → h^b`, `b - a ∈ K`, which
are compatible with each other and with all suspension isomorphisms
(`TopComb.StableCohomologyTheory.unitTransitions`).

The units over the kernel of `R(G) × ℤ → RO(G)` give the theories graded over `RO(G)`; for a theory
in which the degrees of `R(G)` act trivially, such as equivariant K-theory, there are more
subgroups `K` with this property.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II §6, p. 145.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

open scoped DirectSum

universe u w

namespace TopComb.StableCohomologyTheory

open PointedGSpace CohomotopyRing

open scoped Classical

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} [C.IsClosedUnderIsomorphisms]
  (hC : IsTransferStable C) {A : Type*} [AddCommGroup A] (T : StableCohomologyTheory.{u, u, w} C A)
  {K : AddSubgroup A} (u : Multiplicative K →* (CohomotopyRing G)ˣ)

/-- The unit `u(a - b)`. -/
def unitOf {a b : A} (e : a - b ∈ K) : CohomotopyRing G := (u (.ofAdd ⟨a - b, e⟩) : (_)ˣ)

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- The unit for the difference `a - a` is `1`. -/
theorem unitOf_self {a : A} (e : a - a ∈ K) : unitOf u e = 1 := by
  have h : (.ofAdd ⟨a - a, e⟩ : Multiplicative K) = 1 :=
    congrArg Multiplicative.ofAdd (Subtype.ext (sub_self a))
  rw [unitOf, h, map_one, Units.val_one]

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- The unit for `a - c` is the product of the units for `a - b` and `b - c`. -/
theorem unitOf_mul {a b c : A} (e : a - b ∈ K) (e' : b - c ∈ K) (e'' : a - c ∈ K) :
    unitOf u e * unitOf u e' = unitOf u e'' := by
  have h : (.ofAdd ⟨a - c, e''⟩ : Multiplicative K) = .ofAdd ⟨a - b, e⟩ * .ofAdd ⟨b - c, e'⟩ :=
    congrArg Multiplicative.ofAdd (Subtype.ext (sub_add_sub_cancel a b c).symm)
  rw [unitOf, unitOf, unitOf, h, map_mul, Units.val_mul]

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- The unit depends only on the difference of the degrees. -/
theorem unitOf_congr {a b a' b' : A} (h : a - b = a' - b') (e : a - b ∈ K) (e' : a' - b' ∈ K) :
    unitOf u e = unitOf u e' :=
  congrArg (fun k ↦ ((u (.ofAdd k) : (CohomotopyRing G)ˣ) : CohomotopyRing G)) (Subtype.ext h)

/-- The product with the unit `u(a - b)` as a homomorphism `h^a(X) → h^b(X)`. -/
def unitHom {a b : A} (e : a - b ∈ K) (X : C.FullSubcategory) :
    (T.h a).obj (.op X) →+ (T.h b).obj (.op X) :=
  (DFinsupp.evalAddMonoidHom b).comp ((T.cohomotopyAction hC X (.op (unitOf u e))).comp
    (DirectSum.of (fun a ↦ (T.h a).obj (.op X)) a))

variable {T u} (hu : ∀ k : Multiplicative K, ∃ c, IsEvenUnit c (u k) ∧ T.degreeHom c = k.toAdd)

omit [TopologicalSpace G] [DiscreteTopology G] [C.IsClosedUnderIsomorphisms] in
include hu in
/-- The sign automorphism fixes the units `u(a - b)`. -/
theorem sign_unitOf {a b : A} (e : a - b ∈ K) : sign (unitOf u e) = unitOf u e := by
  obtain ⟨c, hc, -⟩ := hu (.ofAdd ⟨a - b, e⟩)
  exact hc.sign_eq

include hu in
/-- The operation of the unit for `a - b`, as a map between the groups in the degrees `a` and `b`.
-/
theorem unit_action_of {a b : A} (e : a - b ∈ K) (X : C.FullSubcategory)
    (x : (T.h a).obj (.op X)) :
    T.cohomotopyAction hC X (.op (unitOf u e)) (.of (fun a ↦ (T.h a).obj (.op X)) a x) =
      .of (fun a ↦ (T.h a).obj (.op X)) b (T.unitHom hC u e X x) := by
  obtain ⟨c, hc, hc'⟩ := hu (.ofAdd ⟨a - b, e⟩)
  obtain ⟨z, hz⟩ := hc.exists_eq
  obtain ⟨y, hy⟩ := T.smul_ofDegree hC c z X a x
  have h : a - T.degreeHom c = b := by rw [hc']; exact sub_sub_cancel a b
  refine eq_of_apply h (y := y) ?_
  rw [unitOf, hz]
  exact hy

/-- **The transition maps of a system of units**: the products with the units `u(k)`, `k ∈ K`, of
the stable cohomotopy ring. -/
def unitTransitions : T.Transitions K where
  θ {a b} e := {
    app := fun X ↦ AddCommGrpCat.ofHom (T.unitHom hC u (sub_mem_comm_iff.1 e) X.unop)
    naturality := fun X Y f ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ by
      refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj Y) b ?_
      refine (unit_action_of hC hu _ Y.unop _).symm.trans (Eq.trans ?_ (T.res_of f.unop b _))
      refine Eq.trans ?_ (congrArg (T.res f.unop) (unit_action_of hC hu _ X.unop x))
      refine Eq.trans ?_ (T.res_smul hC f.unop (.op (unitOf u _)) _).symm
      exact congrArg _ (T.res_of f.unop a x).symm) }
  θ_self {a} e := NatTrans.ext (funext fun X ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ by
    refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj X) a ?_
    refine (unit_action_of hC hu _ X.unop x).symm.trans ?_
    rw [unitOf_self]
    exact DFunLike.congr_fun (map_one (T.cohomotopyAction hC X.unop)) _))
  θ_trans {a b c} e e' e'' := NatTrans.ext (funext fun X ↦ AddCommGrpCat.hom_ext
    (AddMonoidHom.ext fun x ↦ by
      refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj X) c ?_
      refine (unit_action_of hC hu (sub_mem_comm_iff.1 e') X.unop _).symm.trans
        (Eq.trans ?_ (unit_action_of hC hu (sub_mem_comm_iff.1 e'') X.unop x))
      refine (congrArg _ (unit_action_of hC hu (sub_mem_comm_iff.1 e) X.unop x).symm).trans ?_
      rw [← unitOf_mul u (sub_mem_comm_iff.1 e) (sub_mem_comm_iff.1 e')]
      exact (DFunLike.congr_fun (map_mul (T.cohomotopyAction hC X.unop)
        (.op (unitOf u _)) (.op (unitOf u _))) _).symm))
  σ_comm {a b} e e' X hX := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ by
    refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj (.op (hC.lineObj X))) (b + T.ι 1) ?_
    refine (unit_action_of hC hu (sub_mem_comm_iff.1 e') (hC.lineObj X) _).symm.trans
      ?_
    refine Eq.trans ?_ (T.lineShift_of hC X b _)
    refine Eq.trans ?_ (congrArg _ (unit_action_of hC hu (sub_mem_comm_iff.1 e) X x))
    refine Eq.trans ?_ (T.lineShift_smul_sign hC X (unitOf u _) _).symm
    rw [sign_unitOf hu, T.lineShift_of hC, unitOf_congr u (add_sub_add_right_eq_sub _ _ _)]
    rfl)
  σRep_comm V {a b} e e' X hX := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ by
    refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj (.op (hC.suspension.obj V X)))
      (b + T.ρ V.repClass) ?_
    refine (unit_action_of hC hu (sub_mem_comm_iff.1 e')
      (hC.suspension.obj V X) _).symm.trans ?_
    refine Eq.trans ?_ (T.susp_of hC.suspension V X b _)
    refine Eq.trans ?_ (congrArg _ (unit_action_of hC hu (sub_mem_comm_iff.1 e) X x))
    refine Eq.trans ?_ (T.susp_smul hC V X (.op (unitOf u _)) _).symm
    rw [T.susp_of, unitOf_congr u (add_sub_add_right_eq_sub _ _ _)]
    rfl)

end TopComb.StableCohomologyTheory
