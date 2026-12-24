module

public import TopComb.EquivariantHomotopy.CohomotopyProducts.RealGradings
public import TopComb.EquivariantHomotopy.TheoryGradingsLie.EvenUnits
public import TopComb.EquivariantHomotopy.TheoryGradingsLie.Regrading

/-!
# Transition maps from even units

Let `𝒜` be a class of complex representations of a group `G` and let `h` be a stable equivariant
homology or cohomology theory over `𝒜` which is graded over `R(G) × ℤ`. Let `K` be a subgroup of
`R(G) × ℤ` with a homomorphism from `K` to the even homogeneous units of the ring of stable maps of
spheres (`CohomotopyRingOver.EvenUnitHom`). The products with these units are natural isomorphisms
`h_a ≅ h_{a+k}`, `k ∈ K`, which commute with all suspension isomorphisms. If `K` is the kernel of a
homomorphism `δ : R(G) × ℤ → L`, then `h` has the same groups as a theory graded over `L`; see
`StableHomologyTheoryOver.exists_comparison_iff`. T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, II §6, p. 145, names the example `L = RO(G)`.

* `CohomotopyRingOver.EvenUnitHom.ofFree`: the units for a free subgroup.
* `StableCohomologyTheoryOver.unitTransitions`, `StableHomologyTheoryOver.unitTransitions`: the
  transition maps `h_a ≅ h_b` for `b - a ∈ K`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

open scoped DirectSum

universe u v w

namespace TopComb

open PointedGSpace AdmissibleReps CohomotopyRingOver

variable {G : Type u} [Group G] {𝒜 : AdmissibleReps G}

/-! ### Homomorphisms to the even units -/

namespace CohomotopyRingOver

/-- **Homomorphisms to the even units**: a homomorphism from a subgroup `K` of the group of degrees
to the units of the ring of stable maps, whose value on `k` is an even homogeneous unit of the
degree `k`. -/
structure EvenUnitHom (K : AddSubgroup (𝒜.RepGroup × ℤ)) where
  /-- The homomorphism to the units. -/
  toHom : Multiplicative K →* (CohomotopyRingOver 𝒜)ˣ
  isEvenUnit : ∀ k, IsEvenUnit (k.toAdd : 𝒜.RepGroup × ℤ) (toHom k)

namespace EvenUnitHom

/-- For a free subgroup such a homomorphism exists as soon as each element of the subgroup is the
degree of an even unit. -/
def ofFree (K : AddSubgroup (𝒜.RepGroup × ℤ)) [Module.Free ℤ K]
    (hK : ∀ k ∈ K, ∃ u, IsEvenUnit k u) : EvenUnitHom K :=
  ⟨(exists_evenUnitHom K hK).choose, (exists_evenUnitHom K hK).choose_spec⟩

variable {K : AddSubgroup (𝒜.RepGroup × ℤ)} (Υ : EvenUnitHom K) {a b c a' b' : 𝒜.RepGroup × ℤ}

/-- The unit of the degree `b - a ∈ K`. -/
def unit (e : b - a ∈ K) : CohomotopyRingOver 𝒜 := Υ.toHom (.ofAdd ⟨b - a, e⟩)

/-- The units are invariant under the involution `sign`. -/
theorem sign_unit (e : b - a ∈ K) : sign (Υ.unit e) = Υ.unit e := (Υ.isEvenUnit _).sign_eq

/-- The unit of the degree zero. -/
theorem unit_self (e : a - a ∈ K) : Υ.unit e = 1 := by
  have h : (.ofAdd ⟨a - a, e⟩ : Multiplicative K) = 1 :=
    congrArg Multiplicative.ofAdd (Subtype.ext (sub_self a))
  rw [unit, h, map_one, Units.val_one]

/-- The products of the units. -/
theorem unit_mul (e : b - a ∈ K) (e' : c - b ∈ K) (e'' : c - a ∈ K) :
    Υ.unit e' * Υ.unit e = Υ.unit e'' := by
  have h : (.ofAdd ⟨c - a, e''⟩ : Multiplicative K) = .ofAdd ⟨c - b, e'⟩ * .ofAdd ⟨b - a, e⟩ :=
    congrArg Multiplicative.ofAdd (Subtype.ext (sub_add_sub_cancel c b a).symm)
  rw [unit, unit, unit, h, map_mul, Units.val_mul]

/-- The unit depends only on the difference of the degrees. -/
theorem unit_congr (h : b - a = b' - a') (e : b - a ∈ K) (e' : b' - a' ∈ K) :
    Υ.unit e = Υ.unit e' :=
  congrArg (fun k ↦ ((Υ.toHom (.ofAdd k) : (CohomotopyRingOver 𝒜)ˣ) : CohomotopyRingOver 𝒜))
    (Subtype.ext h)

/-- The units are homogeneous. -/
theorem exists_unit_eq (e : b - a ∈ K) : ∃ z, Υ.unit e = ofDegree (b - a) z :=
  (Υ.isEvenUnit (.ofAdd ⟨b - a, e⟩)).exists_eq

end EvenUnitHom

end CohomotopyRingOver

variable {C : ObjectProperty (PointedGSpace.{u} G)} [C.IsClosedUnderIsomorphisms]
  (hC : IsGradedActionStable 𝒜 C) {K : AddSubgroup (𝒜.RepGroup × ℤ)} (Υ : EvenUnitHom K)

open scoped Classical

/-! ### Cohomology -/

namespace StableCohomologyTheoryOver

variable (T : StableCohomologyTheoryOver.{u, u, w} 𝒜 C (𝒜.RepGroup × ℤ)) (hT : T.degreeHom = .id _)

/-- The product with the unit of the degree `a - b` as a homomorphism `h^a(X) → h^b(X)`. -/
def unitTransitionHom {a b : 𝒜.RepGroup × ℤ} (e : a - b ∈ K)
    (X : C.FullSubcategory) : (T.h a).obj (.op X) →+ (T.h b).obj (.op X) :=
  (DFinsupp.evalAddMonoidHom b).comp ((T.cohomotopyAction hC X (.op (Υ.unit e))).comp
    (DirectSum.of (fun a ↦ (T.h a).obj (.op X)) a))

include hT in
/-- The product with a unit in terms of the homomorphism `unitTransitionHom`. -/
theorem unit_action_of {a b : 𝒜.RepGroup × ℤ} (e : a - b ∈ K)
    (X : C.FullSubcategory) (x : (T.h a).obj (.op X)) :
    T.cohomotopyAction hC X (.op (Υ.unit e)) (.of (fun a ↦ (T.h a).obj (.op X)) a x) =
      .of (fun a ↦ (T.h a).obj (.op X)) b (T.unitTransitionHom hC Υ e X x) := by
  obtain ⟨z, hz⟩ := Υ.exists_unit_eq e
  obtain ⟨y, hy⟩ := T.smul_ofDegree hC (a - b) z X a x
  have h : a - T.degreeHom (a - b) = b := by rw [hT]; exact sub_sub_cancel a b
  refine eq_of_apply h (y := y) ?_
  rw [hz]
  exact hy

include hT in
/-- The transition homomorphisms are natural. -/
theorem unitTransitionHom_naturality {a b : 𝒜.RepGroup × ℤ} (e : a - b ∈ K)
    {X Y : C.FullSubcategory} (f : X ⟶ Y) (x : (T.h a).obj (.op Y)) :
    T.unitTransitionHom hC Υ e X ((T.h a).map f.op x) =
      (T.h b).map f.op (T.unitTransitionHom hC Υ e Y x) := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj (.op X)) b ?_
  rw [← T.unit_action_of hC Υ hT, ← T.res_of, ← T.res_of,
    ← T.unit_action_of hC Υ hT]
  exact (T.res_smul hC f (.op (Υ.unit e)) _).symm

include hT in
/-- The transition homomorphism for equal degrees is the identity. -/
theorem unitTransitionHom_self {a : 𝒜.RepGroup × ℤ} (e : a - a ∈ K)
    (X : C.FullSubcategory) (x : (T.h a).obj (.op X)) : T.unitTransitionHom hC Υ e X x = x := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj (.op X)) a ?_
  rw [← T.unit_action_of hC Υ hT, Υ.unit_self]
  exact DFunLike.congr_fun (map_one (T.cohomotopyAction hC X)) _

include hT in
/-- The transition homomorphisms are compatible with each other. -/
theorem unitTransitionHom_trans {a b c : 𝒜.RepGroup × ℤ} (e : a - b ∈ K)
    (e' : b - c ∈ K) (e'' : a - c ∈ K)
    (X : C.FullSubcategory) (x : (T.h a).obj (.op X)) :
    T.unitTransitionHom hC Υ e' X (T.unitTransitionHom hC Υ e X x) =
      T.unitTransitionHom hC Υ e'' X x := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj (.op X)) c ?_
  rw [← T.unit_action_of hC Υ hT, ← T.unit_action_of hC Υ hT, ← T.unit_action_of hC Υ hT,
    ← Υ.unit_mul e' e e'']
  exact (DFunLike.congr_fun (map_mul (T.cohomotopyAction hC X)
    (.op (Υ.unit e')) (.op (Υ.unit e))) _).symm

include hT in
/-- The transition homomorphisms commute with the suspension maps of the line. -/
theorem unitTransitionHom_σ {a b : 𝒜.RepGroup × ℤ} (e : a - b ∈ K)
    (e' : a + T.ι 1 - (b + T.ι 1) ∈ K) (X : C.FullSubcategory) (hX)
    (x : (T.h a).obj (.op X)) : T.unitTransitionHom hC Υ e' (hC.lineObj X) (T.σ a X hX x) =
      T.σ b X hX (T.unitTransitionHom hC Υ e X x) := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj (.op (hC.lineObj X))) (b + T.ι 1) ?_
  rw [← T.unit_action_of hC Υ hT]
  refine Eq.trans ?_ (T.lineShift_of hC X b _)
  rw [← T.unit_action_of hC Υ hT]
  refine Eq.trans ?_ (T.lineShift_smul_sign hC X (Υ.unit e) _).symm
  rw [Υ.sign_unit, T.lineShift_of hC,
    Υ.unit_congr (add_sub_add_right_eq_sub _ _ _) e' e]
  rfl

include hT in
/-- The transition homomorphisms commute with the suspension maps of the representations. -/
theorem unitTransitionHom_σRep {V : ComplexRep G} (hV : V ∈ 𝒜) {a b : 𝒜.RepGroup × ℤ}
    (e : a - b ∈ K)
    (e' : a + T.ρ (classOf hV) - (b + T.ρ (classOf hV)) ∈ K) (X : C.FullSubcategory)
    (hX) (x : (T.h a).obj (.op X)) :
    T.unitTransitionHom hC Υ e' (hC.suspension.repObj hV X) (T.σRep V hV a X hX x) =
      T.σRep V hV b X hX (T.unitTransitionHom hC Υ e X x) := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj (.op (hC.suspension.repObj hV X)))
    (b + T.ρ (classOf hV)) ?_
  rw [← T.unit_action_of hC Υ hT]
  refine Eq.trans ?_ (T.repShift_of hC hV X b _)
  rw [← T.unit_action_of hC Υ hT]
  refine Eq.trans ?_ (T.repShift_smul hC hV X (.op (Υ.unit e)) _).symm
  rw [T.repShift_of, Υ.unit_congr (add_sub_add_right_eq_sub _ _ _) e' e]
  rfl

/-- **The transition maps** `h^a → h^b` of a cohomology theory graded over `R(G) × ℤ`, for degrees
`a` and `b` with `b - a ∈ K`: the products with the even units of the degrees in `K`. -/
def unitTransitions : T.Transitions K where
  θ e := { app := fun X ↦ AddCommGrpCat.ofHom
             (T.unitTransitionHom hC Υ (sub_mem_comm_iff.1 e) X.unop)
           naturality := fun _ _ f ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext
             (T.unitTransitionHom_naturality hC Υ hT (sub_mem_comm_iff.1 e) f.unop)) }
  θ_self e := NatTrans.ext (funext fun X ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext
    (T.unitTransitionHom_self hC Υ hT (sub_mem_comm_iff.1 e) X.unop)))
  θ_trans e e' e'' := NatTrans.ext (funext fun X ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext
    (T.unitTransitionHom_trans hC Υ hT (sub_mem_comm_iff.1 e) (sub_mem_comm_iff.1 e')
      (sub_mem_comm_iff.1 e'') X.unop)))
  σ_comm e e' X hX := AddCommGrpCat.hom_ext (AddMonoidHom.ext
    (T.unitTransitionHom_σ hC Υ hT (sub_mem_comm_iff.1 e) (sub_mem_comm_iff.1 e') X hX))
  σRep_comm _ hV _ _ e e' X hX := AddCommGrpCat.hom_ext (AddMonoidHom.ext
    (T.unitTransitionHom_σRep hC Υ hT hV (sub_mem_comm_iff.1 e) (sub_mem_comm_iff.1 e') X hX))

omit [C.IsClosedUnderIsomorphisms] in
include hT in
/-- The homomorphism `R(G) → R(G) × ℤ` of a theory with the degrees `R(G) × ℤ`. -/
theorem ρ_eq {V : ComplexRep G} (hV : V ∈ 𝒜) : T.ρ (classOf hV) = (classOf hV, 0) := by
  have h := DFunLike.congr_fun hT (classOf hV, 0)
  refine Eq.trans ?_ h
  exact ((AddMonoidHom.coprod_apply _ _ _).trans (by rw [map_zero, add_zero])).symm

omit [C.IsClosedUnderIsomorphisms] in
include hT in
/-- The homomorphism `ℤ → R(G) × ℤ` of a theory with the degrees `R(G) × ℤ`. -/
theorem ι_eq (n : ℤ) : T.ι n = (0, n) := by
  have h := DFunLike.congr_fun hT (0, n)
  refine Eq.trans ?_ h
  exact ((AddMonoidHom.coprod_apply _ _ _).trans (by rw [map_zero, zero_add])).symm

end StableCohomologyTheoryOver

/-! ### Homology -/

namespace StableHomologyTheoryOver

variable (T : StableHomologyTheoryOver.{u, u, w} 𝒜 C (𝒜.RepGroup × ℤ)) (hT : T.degreeHom = .id _)

/-- The product with the unit of the degree `b - a` as a homomorphism `h_a(X) → h_b(X)`. -/
def unitTransitionHom {a b : 𝒜.RepGroup × ℤ} (e : b - a ∈ K)
    (X : C.FullSubcategory) : (T.h a).obj X →+ (T.h b).obj X :=
  (DFinsupp.evalAddMonoidHom b).comp ((T.cohomotopyAction hC X (Υ.unit e)).comp
    (DirectSum.of (fun a ↦ (T.h a).obj X) a))

include hT in
/-- The product with a unit in terms of the homomorphism `unitTransitionHom`. -/
theorem unit_action_of {a b : 𝒜.RepGroup × ℤ} (e : b - a ∈ K)
    (X : C.FullSubcategory) (x : (T.h a).obj X) :
    T.cohomotopyAction hC X (Υ.unit e) (.of (fun a ↦ (T.h a).obj X) a x) =
      .of (fun a ↦ (T.h a).obj X) b (T.unitTransitionHom hC Υ e X x) := by
  obtain ⟨z, hz⟩ := Υ.exists_unit_eq e
  obtain ⟨y, hy⟩ := T.smul_ofDegree hC (b - a) z X a x
  have h : a + T.degreeHom (b - a) = b := by rw [hT]; exact add_sub_cancel a b
  refine eq_of_apply h (y := y) ?_
  rw [hz]
  exact hy

include hT in
/-- The transition homomorphisms are natural. -/
theorem unitTransitionHom_naturality {a b : 𝒜.RepGroup × ℤ} (e : b - a ∈ K)
    {X Y : C.FullSubcategory} (f : X ⟶ Y) (x : (T.h a).obj X) :
    T.unitTransitionHom hC Υ e Y ((T.h a).map f x) =
      (T.h b).map f (T.unitTransitionHom hC Υ e X x) := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj Y) b ?_
  rw [← T.unit_action_of hC Υ hT, ← T.push_of, ← T.push_of, ← T.unit_action_of hC Υ hT]
  exact (T.push_smul hC f (Υ.unit e) _).symm

include hT in
/-- The transition homomorphism for equal degrees is the identity. -/
theorem unitTransitionHom_self {a : 𝒜.RepGroup × ℤ} (e : a - a ∈ K)
    (X : C.FullSubcategory) (x : (T.h a).obj X) : T.unitTransitionHom hC Υ e X x = x := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj X) a ?_
  rw [← T.unit_action_of hC Υ hT, Υ.unit_self]
  exact DFunLike.congr_fun (map_one (T.cohomotopyAction hC X)) _

include hT in
/-- The transition homomorphisms are compatible with each other. -/
theorem unitTransitionHom_trans {a b c : 𝒜.RepGroup × ℤ} (e : b - a ∈ K)
    (e' : c - b ∈ K) (e'' : c - a ∈ K)
    (X : C.FullSubcategory) (x : (T.h a).obj X) :
    T.unitTransitionHom hC Υ e' X (T.unitTransitionHom hC Υ e X x) =
      T.unitTransitionHom hC Υ e'' X x := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj X) c ?_
  rw [← T.unit_action_of hC Υ hT, ← T.unit_action_of hC Υ hT, ← T.unit_action_of hC Υ hT,
    ← Υ.unit_mul e e' e'']
  exact (DFunLike.congr_fun (map_mul (T.cohomotopyAction hC X)
    (Υ.unit e') (Υ.unit e)) _).symm

include hT in
/-- The transition homomorphisms commute with the suspension maps of the line. -/
theorem unitTransitionHom_σ {a b : 𝒜.RepGroup × ℤ} (e : b - a ∈ K)
    (e' : b + T.ι 1 - (a + T.ι 1) ∈ K) (X : C.FullSubcategory) (hX)
    (x : (T.h a).obj X) : T.unitTransitionHom hC Υ e' (hC.lineObj X) (T.σ a X hX x) =
      T.σ b X hX (T.unitTransitionHom hC Υ e X x) := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj (hC.lineObj X)) (b + T.ι 1) ?_
  rw [← T.unit_action_of hC Υ hT]
  refine Eq.trans ?_ (T.lineShift_of hC X b _)
  rw [← T.unit_action_of hC Υ hT]
  refine Eq.trans ?_ (T.lineShift_smul_sign hC X (Υ.unit e) _).symm
  rw [Υ.sign_unit, T.lineShift_of hC,
    Υ.unit_congr (add_sub_add_right_eq_sub _ _ _) e' e]
  rfl

include hT in
/-- The transition homomorphisms commute with the suspension maps of the representations. -/
theorem unitTransitionHom_σRep {V : ComplexRep G} (hV : V ∈ 𝒜) {a b : 𝒜.RepGroup × ℤ}
    (e : b - a ∈ K)
    (e' : b + T.ρ (classOf hV) - (a + T.ρ (classOf hV)) ∈ K) (X : C.FullSubcategory)
    (hX) (x : (T.h a).obj X) :
    T.unitTransitionHom hC Υ e' (hC.suspension.repObj hV X) (T.σRep V hV a X hX x) =
      T.σRep V hV b X hX (T.unitTransitionHom hC Υ e X x) := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj (hC.suspension.repObj hV X))
    (b + T.ρ (classOf hV)) ?_
  rw [← T.unit_action_of hC Υ hT]
  refine Eq.trans ?_ (T.repShift_of hC hV X b _)
  rw [← T.unit_action_of hC Υ hT]
  refine Eq.trans ?_ (T.repShift_smul hC hV X (Υ.unit e) _).symm
  rw [T.repShift_of, Υ.unit_congr (add_sub_add_right_eq_sub _ _ _) e' e]
  rfl

/-- **The transition maps** `h_a → h_b` of a homology theory graded over `R(G) × ℤ`, for degrees
`a` and `b` with `b - a ∈ K`: the products with the even units of the degrees in `K`. -/
def unitTransitions : T.Transitions K where
  θ e := { app := fun X ↦ AddCommGrpCat.ofHom (T.unitTransitionHom hC Υ e X)
           naturality := fun _ _ f ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext
             (T.unitTransitionHom_naturality hC Υ hT e f)) }
  θ_self e := NatTrans.ext (funext fun X ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext
    (T.unitTransitionHom_self hC Υ hT e X)))
  θ_trans e e' e'' := NatTrans.ext (funext fun X ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext
    (T.unitTransitionHom_trans hC Υ hT e e' e'' X)))
  σ_comm e e' X hX := AddCommGrpCat.hom_ext (AddMonoidHom.ext
    (T.unitTransitionHom_σ hC Υ hT e e' X hX))
  σRep_comm _ hV _ _ e e' X hX := AddCommGrpCat.hom_ext (AddMonoidHom.ext
    (T.unitTransitionHom_σRep hC Υ hT hV e e' X hX))

omit [C.IsClosedUnderIsomorphisms] in
include hT in
/-- The homomorphism `R(G) → R(G) × ℤ` of a theory with the degrees `R(G) × ℤ`. -/
theorem ρ_eq {V : ComplexRep G} (hV : V ∈ 𝒜) : T.ρ (classOf hV) = (classOf hV, 0) := by
  have h := DFunLike.congr_fun hT (classOf hV, 0)
  refine Eq.trans ?_ h
  exact ((AddMonoidHom.coprod_apply _ _ _).trans (by rw [map_zero, add_zero])).symm

omit [C.IsClosedUnderIsomorphisms] in
include hT in
/-- The homomorphism `ℤ → R(G) × ℤ` of a theory with the degrees `R(G) × ℤ`. -/
theorem ι_eq (n : ℤ) : T.ι n = (0, n) := by
  have h := DFunLike.congr_fun hT (0, n)
  refine Eq.trans ?_ h
  exact ((AddMonoidHom.coprod_apply _ _ _).trans (by rw [map_zero, zero_add])).symm

end StableHomologyTheoryOver

end TopComb
