module

public import TopComb.EquivariantHomotopy.CohomotopyProducts.RealUnits
public import TopComb.EquivariantHomotopy.CohomotopyProducts.Regrading

/-!
# Theories graded over `RO(G)`

Let `h` be a stable equivariant homology or cohomology theory graded over `R(G) × ℤ`, for a finite
group `G`. The kernel `K` of the homomorphism `R(G) × ℤ → RO(G)` acts on the groups of `h` by
natural isomorphisms `h_a ≅ h_{a+k}`, `k ∈ K`, which are the products with units of the stable
cohomotopy ring. They commute with all suspension isomorphisms. Hence `h` determines a theory graded
over `RO(G)` with the groups `h_{s(c)}(X)`, `c ∈ RO(G)`, for a map `s : RO(G) → R(G) × ℤ`; if `c`
is the image of `a ∈ R(G) × ℤ`, then the group is isomorphic to `h_a(X)`
(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II §6, p. 145).

* `StableCohomologyTheory.realTransitions`, `StableHomologyTheory.realTransitions`: the transition
  maps `h_a ≅ h_b` for degrees `a` and `b` with the same image in `RO(G)`.
* `realDegree`: the map `s : RO(G) → R(G) × ℤ`.
* `StableCohomologyTheory.realGrading`, `StableHomologyTheory.realGrading`: the theories graded over
  `RO(G)`.
* `StableCohomologyTheory.realGradingIso`, `StableHomologyTheory.realGradingIso`: the comparison
  with the given theory; it is compatible with the suspension maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

open scoped DirectSum

universe u v w

namespace TopComb

open PointedGSpace DegreePair

/-! ### Representatives of the degrees -/

section Degrees

/-- For a homomorphism `π : A → B` there is a map `s : B → A` which is compatible with the addition
of the elements of `A` modulo the kernel of `π`, and with `π(s(c)) = c` for `c` in the image. -/
theorem exists_degreeMap {A B : Type*} [AddCommGroup A] [AddCommGroup B] (π : A →+ B) :
    ∃ s : B → A, (∀ c a, s (c + π a) - (s c + a) ∈ π.ker) ∧ ∀ a, π (s (π a)) = π a := by
  let r : B → B := fun c ↦ (QuotientAddGroup.mk (s := π.range) c).out
  have h1 : ∀ c, c - r c ∈ π.range := fun c ↦ by
    have h2 : (QuotientAddGroup.mk (s := π.range) (r c)) = QuotientAddGroup.mk c :=
      Quotient.out_eq _
    have h3 := QuotientAddGroup.eq.1 h2
    rwa [neg_add_eq_sub] at h3
  have h2 : ∀ c, c - r c + r 0 ∈ π.range := fun c ↦ by
    have h3 := π.range.sub_mem (h1 c) (h1 0)
    rwa [zero_sub, sub_neg_eq_add] at h3
  have h3 : ∀ c a, r (c + π a) = r c := fun c a ↦ congrArg Quotient.out
    (QuotientAddGroup.eq.2 (by rw [neg_add_rev, neg_add_cancel_right]; exact neg_mem ⟨a, rfl⟩))
  refine ⟨fun c ↦ (h2 c).choose, fun c a ↦ ?_, fun a ↦ ?_⟩
  · rw [AddMonoidHom.mem_ker, map_sub, map_add, (h2 _).choose_spec, (h2 _).choose_spec, h3]
    abel
  · have h4 := h3 0 a
    rw [zero_add] at h4
    rw [(h2 _).choose_spec, h4, sub_add_cancel]

variable {G : Type u} [Group G] [Finite G]

/-- The representative in `R(G) × ℤ` of a degree in `RO(G)`. -/
def realDegree (c : repRing ℝ G) : repRing ℂ G × ℤ := (exists_degreeMap (gradingToReal G)).choose c

theorem realDegree_add (c : repRing ℝ G) (a : repRing ℂ G × ℤ) :
    realDegree (c + gradingToReal G a) - (realDegree c + a) ∈ (gradingToReal G).ker :=
  (exists_degreeMap (gradingToReal G)).choose_spec.1 c a

/-- For the degrees in the image of `R(G) × ℤ` the map `realDegree` is a section. -/
theorem gradingToReal_realDegree (a : repRing ℂ G × ℤ) :
    gradingToReal G (realDegree (gradingToReal G a)) = gradingToReal G a :=
  (exists_degreeMap (gradingToReal G)).choose_spec.2 a

theorem realDegree_sub_mem (a : repRing ℂ G × ℤ) :
    realDegree (gradingToReal G a) - a ∈ (gradingToReal G).ker := by
  rw [AddMonoidHom.mem_ker, map_sub, gradingToReal_realDegree, sub_self]

variable (G) in
/-- The homomorphism `ℤ → RO(G)`, which maps `1` to the trivial one-dimensional representation. -/
def realInt : ℤ →+ repRing ℝ G := zmultiplesHom _ (realClass (TrivialRep G 1))

theorem gradingToReal_fst (x : repRing ℂ G) : gradingToReal G (x, 0) = realification G x := by
  refine (AddMonoidHom.coprod_apply _ _ _).trans ?_
  rw [map_zero, add_zero]

theorem gradingToReal_snd (n : ℤ) : gradingToReal G (0, n) = realInt G n := by
  refine (AddMonoidHom.coprod_apply _ _ _).trans ?_
  rw [map_zero, zero_add]
  rfl

variable (G) in
/-- The homomorphism from the kernel of `R(G) × ℤ → RO(G)` to the units of the stable cohomotopy
ring. -/
def kernelUnit : Multiplicative (gradingToReal G).ker →* (CohomotopyRing G)ˣ :=
  CohomotopyRing.exists_unitHom.choose

theorem isEvenUnit_kernelUnit (k : Multiplicative (gradingToReal G).ker) :
    CohomotopyRing.IsEvenUnit (k.toAdd : repRing ℂ G × ℤ) (kernelUnit G k) :=
  CohomotopyRing.exists_unitHom.choose_spec k

/-- The unit of the degree `b - a`, for degrees with the same image in `RO(G)`. -/
def differenceUnit {a b : repRing ℂ G × ℤ} (e : b - a ∈ (gradingToReal G).ker) :
    CohomotopyRing G := kernelUnit G (.ofAdd ⟨b - a, e⟩)

theorem sign_differenceUnit {a b : repRing ℂ G × ℤ} (e : b - a ∈ (gradingToReal G).ker) :
    CohomotopyRing.sign (differenceUnit e) = differenceUnit e := (isEvenUnit_kernelUnit _).sign_eq

theorem differenceUnit_self {a : repRing ℂ G × ℤ} (e : a - a ∈ (gradingToReal G).ker) :
    differenceUnit e = 1 := by
  have h : (.ofAdd ⟨a - a, e⟩ : Multiplicative (gradingToReal G).ker) = 1 :=
    congrArg Multiplicative.ofAdd (Subtype.ext (sub_self a))
  rw [differenceUnit, h, map_one, Units.val_one]

theorem differenceUnit_mul {a b c : repRing ℂ G × ℤ} (e : b - a ∈ (gradingToReal G).ker)
    (e' : c - b ∈ (gradingToReal G).ker) (e'' : c - a ∈ (gradingToReal G).ker) :
    differenceUnit e' * differenceUnit e = differenceUnit e'' := by
  have h : (.ofAdd ⟨c - a, e''⟩ : Multiplicative (gradingToReal G).ker) =
      .ofAdd ⟨c - b, e'⟩ * .ofAdd ⟨b - a, e⟩ :=
    congrArg Multiplicative.ofAdd (Subtype.ext (sub_add_sub_cancel c b a).symm)
  rw [differenceUnit, differenceUnit, differenceUnit, h, map_mul, Units.val_mul]

theorem differenceUnit_congr {a b a' b' : repRing ℂ G × ℤ} (h : b - a = b' - a')
    (e : b - a ∈ (gradingToReal G).ker) (e' : b' - a' ∈ (gradingToReal G).ker) :
    differenceUnit e = differenceUnit e' :=
  congrArg (fun k ↦ ((kernelUnit G (.ofAdd k) : (CohomotopyRing G)ˣ) : CohomotopyRing G))
    (Subtype.ext h)

theorem exists_kernelUnit_eq (k : (gradingToReal G).ker) :
    ∃ z, ((kernelUnit G (.ofAdd k) : (CohomotopyRing G)ˣ) : CohomotopyRing G) =
      CohomotopyRing.ofDegree (k : repRing ℂ G × ℤ) z :=
  (isEvenUnit_kernelUnit (.ofAdd k)).exists_eq

theorem exists_differenceUnit_eq {a b : repRing ℂ G × ℤ} (e : b - a ∈ (gradingToReal G).ker) :
    ∃ z, differenceUnit e = CohomotopyRing.ofDegree (b - a) z := exists_kernelUnit_eq ⟨b - a, e⟩

/-- An element of a direct sum with a single component. -/
theorem eq_of_apply {ι : Type*} [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    {z : ⨁ i, M i} {i j : ι} (h : i = j) {y : M i} (hz : z = .of M i y) : z = .of M j (z j) := by
  subst h
  rw [hz, DirectSum.of_eq_same]

end Degrees

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} [C.IsClosedUnderIsomorphisms]
  (hC : IsTransferStable C)

open scoped Classical

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem ker_swap {a b : repRing ℂ G × ℤ} (e : b - a ∈ (gradingToReal G).ker) :
    a - b ∈ (gradingToReal G).ker := neg_sub b a ▸ neg_mem e

/-! ### Cohomology -/

namespace StableCohomologyTheory

variable (T : StableCohomologyTheory.{u, u, w} C (repRing ℂ G × ℤ)) (hT : T.degreeHom = .id _)

/-- The product with the unit of the degree `a - b` as a homomorphism `h^a(X) → h^b(X)`. -/
def transitionHom {a b : repRing ℂ G × ℤ} (e : a - b ∈ (gradingToReal G).ker)
    (X : C.FullSubcategory) : (T.h a).obj (.op X) →+ (T.h b).obj (.op X) :=
  (DFinsupp.evalAddMonoidHom b).comp ((T.cohomotopyAction hC X (.op (differenceUnit e))).comp
    (DirectSum.of (fun a ↦ (T.h a).obj (.op X)) a))

include hT in
theorem action_of {a b : repRing ℂ G × ℤ} (e : a - b ∈ (gradingToReal G).ker)
    (X : C.FullSubcategory) (x : (T.h a).obj (.op X)) :
    T.cohomotopyAction hC X (.op (differenceUnit e)) (.of (fun a ↦ (T.h a).obj (.op X)) a x) =
      .of (fun a ↦ (T.h a).obj (.op X)) b (T.transitionHom hC e X x) := by
  obtain ⟨z, hz⟩ := exists_differenceUnit_eq e
  obtain ⟨y, hy⟩ := T.smul_ofDegree hC (a - b) z X a x
  have h : a - T.degreeHom (a - b) = b := by rw [hT]; exact sub_sub_cancel a b
  refine eq_of_apply h (y := y) ?_
  rw [hz]
  exact hy

include hT in
theorem transitionHom_naturality {a b : repRing ℂ G × ℤ} (e : a - b ∈ (gradingToReal G).ker)
    {X Y : C.FullSubcategory} (f : X ⟶ Y) (x : (T.h a).obj (.op Y)) :
    T.transitionHom hC e X ((T.h a).map f.op x) =
      (T.h b).map f.op (T.transitionHom hC e Y x) := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj (.op X)) b ?_
  rw [← T.action_of hC hT, ← T.res_of, ← T.res_of,
    ← T.action_of hC hT]
  exact (T.res_smul hC f (.op (differenceUnit e)) _).symm

include hT in
theorem transitionHom_self {a : repRing ℂ G × ℤ} (e : a - a ∈ (gradingToReal G).ker)
    (X : C.FullSubcategory) (x : (T.h a).obj (.op X)) : T.transitionHom hC e X x = x := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj (.op X)) a ?_
  rw [← T.action_of hC hT, differenceUnit_self]
  exact DFunLike.congr_fun (map_one (T.cohomotopyAction hC X)) _

include hT in
theorem transitionHom_trans {a b c : repRing ℂ G × ℤ} (e : a - b ∈ (gradingToReal G).ker)
    (e' : b - c ∈ (gradingToReal G).ker) (e'' : a - c ∈ (gradingToReal G).ker)
    (X : C.FullSubcategory) (x : (T.h a).obj (.op X)) :
    T.transitionHom hC e' X (T.transitionHom hC e X x) = T.transitionHom hC e'' X x := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj (.op X)) c ?_
  rw [← T.action_of hC hT, ← T.action_of hC hT, ← T.action_of hC hT, ← differenceUnit_mul e' e e'']
  exact (DFunLike.congr_fun (map_mul (T.cohomotopyAction hC X)
    (.op (differenceUnit e')) (.op (differenceUnit e))) _).symm

include hT in
theorem transitionHom_σ {a b : repRing ℂ G × ℤ} (e : a - b ∈ (gradingToReal G).ker)
    (e' : a + T.ι 1 - (b + T.ι 1) ∈ (gradingToReal G).ker) (X : C.FullSubcategory) (hX)
    (x : (T.h a).obj (.op X)) : T.transitionHom hC e' (hC.lineObj X) (T.σ a X hX x) =
      T.σ b X hX (T.transitionHom hC e X x) := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj (.op (hC.lineObj X))) (b + T.ι 1) ?_
  rw [← T.action_of hC hT]
  refine Eq.trans ?_ (T.lineShift_of hC X b _)
  rw [← T.action_of hC hT]
  refine Eq.trans ?_ (T.lineShift_smul_sign hC X (differenceUnit e) _).symm
  rw [sign_differenceUnit, T.lineShift_of hC,
    differenceUnit_congr (add_sub_add_right_eq_sub _ _ _) e' e]
  rfl

include hT in
theorem transitionHom_σRep (V : ComplexRep G) {a b : repRing ℂ G × ℤ}
    (e : a - b ∈ (gradingToReal G).ker)
    (e' : a + T.ρ V.repClass - (b + T.ρ V.repClass) ∈ (gradingToReal G).ker) (X : C.FullSubcategory)
    (hX) (x : (T.h a).obj (.op X)) :
    T.transitionHom hC e' (hC.suspension.obj V X) (T.σRep V a X hX x) =
      T.σRep V b X hX (T.transitionHom hC e X x) := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj (.op (hC.suspension.obj V X)))
    (b + T.ρ V.repClass) ?_
  rw [← T.action_of hC hT]
  refine Eq.trans ?_ (T.susp_of hC.suspension V X b _)
  rw [← T.action_of hC hT]
  refine Eq.trans ?_ (T.susp_smul hC V X (.op (differenceUnit e)) _).symm
  rw [T.susp_of, differenceUnit_congr (add_sub_add_right_eq_sub _ _ _) e' e]
  rfl

/-- **The transition maps** `h^a → h^b` of a cohomology theory graded over `R(G) × ℤ`, for degrees
`a` and `b` with the same image in `RO(G)`: the products with units of the stable cohomotopy
ring. -/
def realTransitions : T.Transitions (gradingToReal G).ker where
  θ e := { app := fun X ↦ AddCommGrpCat.ofHom (T.transitionHom hC (ker_swap e) X.unop)
           naturality := fun _ _ f ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext
             (T.transitionHom_naturality hC hT (ker_swap e) f.unop)) }
  θ_self e := NatTrans.ext (funext fun X ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext
    (T.transitionHom_self hC hT (ker_swap e) X.unop)))
  θ_trans e e' e'' := NatTrans.ext (funext fun X ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext
    (T.transitionHom_trans hC hT (ker_swap e) (ker_swap e') (ker_swap e'') X.unop)))
  σ_comm e e' X hX := AddCommGrpCat.hom_ext (AddMonoidHom.ext
    (T.transitionHom_σ hC hT (ker_swap e) (ker_swap e') X hX))
  σRep_comm V _ _ e e' X hX := AddCommGrpCat.hom_ext (AddMonoidHom.ext
    (T.transitionHom_σRep hC hT V (ker_swap e) (ker_swap e') X hX))

omit [TopologicalSpace G] [DiscreteTopology G] [C.IsClosedUnderIsomorphisms] in
include hT in
theorem ρ_eq (V : ComplexRep G) : T.ρ V.repClass = (V.repClass, 0) := by
  have h := DFunLike.congr_fun hT (V.repClass, 0)
  refine Eq.trans ?_ h
  exact ((AddMonoidHom.coprod_apply _ _ _).trans (by rw [map_zero, add_zero])).symm

omit [TopologicalSpace G] [DiscreteTopology G] [C.IsClosedUnderIsomorphisms] in
include hT in
theorem ι_eq (n : ℤ) : T.ι n = (0, n) := by
  have h := DFunLike.congr_fun hT (0, n)
  refine Eq.trans ?_ h
  exact ((AddMonoidHom.coprod_apply _ _ _).trans (by rw [map_zero, zero_add])).symm

/-- **The theory graded over `RO(G)`** of a cohomology theory `h` graded over `R(G) × ℤ`: its groups
are the groups `h^{s(c)}(X)`, `c ∈ RO(G)`, for the map `s = realDegree`. -/
def realGrading : StableCohomologyTheory.{u, u, w} C (repRing ℝ G) :=
  regrade (T.realTransitions hC hT) (realification G) (realInt G) realDegree
    (fun c V ↦ by
      rw [T.ρ_eq hT, ← gradingToReal_fst]
      exact realDegree_add c _)
    fun c ↦ by
      rw [T.ι_eq hT, ← gradingToReal_snd]
      exact realDegree_add c _

/-- **The comparison** of the theory `h` with the theory graded over `RO(G)`: natural isomorphisms
`h^a ≅ h'^{π(a)}` for the homomorphism `π : R(G) × ℤ → RO(G)`. -/
def realGradingIso (a : repRing ℂ G × ℤ) :
    T.h a ≅ (T.realGrading hC hT).h (gradingToReal G a) :=
  (T.realTransitions hC hT).iso (realDegree_sub_mem a)

/-- The comparison is compatible with the suspension maps of the line. -/
theorem realGradingIso_σ (a : repRing ℂ G × ℤ) (X : C.FullSubcategory) (hX)
    (h : gradingToReal G (a + T.ι 1) = gradingToReal G a + realInt G 1) :
    T.σ a X hX ≫ (T.realGradingIso hC hT (a + T.ι 1)).hom.app _ ≫
        (eqToHom (congrArg (T.realGrading hC hT).h h)).app _ =
      (T.realGradingIso hC hT a).hom.app _ ≫ (T.realGrading hC hT).σ (gradingToReal G a) X hX :=
  regrade_σ_eqToHom (T.realTransitions hC hT) _ _ _ _ _ a _ _ (realDegree_sub_mem a)
    (realDegree_sub_mem _) h X hX

/-- The comparison is compatible with the suspension maps of the complex representations. -/
theorem realGradingIso_σRep (V : ComplexRep G) (a : repRing ℂ G × ℤ) (X : C.FullSubcategory) (hX)
    (h : gradingToReal G (a + T.ρ V.repClass) = gradingToReal G a + realification G V.repClass) :
    T.σRep V a X hX ≫ (T.realGradingIso hC hT (a + T.ρ V.repClass)).hom.app _ ≫
        (eqToHom (congrArg (T.realGrading hC hT).h h)).app _ =
      (T.realGradingIso hC hT a).hom.app _ ≫
        (T.realGrading hC hT).σRep V (gradingToReal G a) X hX :=
  regrade_σRep_eqToHom (T.realTransitions hC hT) _ _ _ _ _ V a _ _ (realDegree_sub_mem a)
    (realDegree_sub_mem _) h X hX

end StableCohomologyTheory

/-! ### Homology -/

namespace StableHomologyTheory

variable (T : StableHomologyTheory.{u, u, w} C (repRing ℂ G × ℤ)) (hT : T.degreeHom = .id _)

/-- The product with the unit of the degree `b - a` as a homomorphism `h_a(X) → h_b(X)`. -/
def transitionHom {a b : repRing ℂ G × ℤ} (e : b - a ∈ (gradingToReal G).ker)
    (X : C.FullSubcategory) : (T.h a).obj X →+ (T.h b).obj X :=
  (DFinsupp.evalAddMonoidHom b).comp ((T.cohomotopyAction hC X (differenceUnit e)).comp
    (DirectSum.of (fun a ↦ (T.h a).obj X) a))

include hT in
theorem action_of {a b : repRing ℂ G × ℤ} (e : b - a ∈ (gradingToReal G).ker)
    (X : C.FullSubcategory) (x : (T.h a).obj X) :
    T.cohomotopyAction hC X (differenceUnit e) (.of (fun a ↦ (T.h a).obj X) a x) =
      .of (fun a ↦ (T.h a).obj X) b (T.transitionHom hC e X x) := by
  obtain ⟨z, hz⟩ := exists_differenceUnit_eq e
  obtain ⟨y, hy⟩ := T.smul_ofDegree hC (b - a) z X a x
  have h : a + T.degreeHom (b - a) = b := by rw [hT]; exact add_sub_cancel a b
  refine eq_of_apply h (y := y) ?_
  rw [hz]
  exact hy

include hT in
theorem transitionHom_naturality {a b : repRing ℂ G × ℤ} (e : b - a ∈ (gradingToReal G).ker)
    {X Y : C.FullSubcategory} (f : X ⟶ Y) (x : (T.h a).obj X) :
    T.transitionHom hC e Y ((T.h a).map f x) =
      (T.h b).map f (T.transitionHom hC e X x) := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj Y) b ?_
  rw [← T.action_of hC hT, ← T.push_of, ← T.push_of, ← T.action_of hC hT]
  exact (T.push_smul hC f (differenceUnit e) _).symm

include hT in
theorem transitionHom_self {a : repRing ℂ G × ℤ} (e : a - a ∈ (gradingToReal G).ker)
    (X : C.FullSubcategory) (x : (T.h a).obj X) : T.transitionHom hC e X x = x := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj X) a ?_
  rw [← T.action_of hC hT, differenceUnit_self]
  exact DFunLike.congr_fun (map_one (T.cohomotopyAction hC X)) _

include hT in
theorem transitionHom_trans {a b c : repRing ℂ G × ℤ} (e : b - a ∈ (gradingToReal G).ker)
    (e' : c - b ∈ (gradingToReal G).ker) (e'' : c - a ∈ (gradingToReal G).ker)
    (X : C.FullSubcategory) (x : (T.h a).obj X) :
    T.transitionHom hC e' X (T.transitionHom hC e X x) = T.transitionHom hC e'' X x := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj X) c ?_
  rw [← T.action_of hC hT, ← T.action_of hC hT, ← T.action_of hC hT, ← differenceUnit_mul e e' e'']
  exact (DFunLike.congr_fun (map_mul (T.cohomotopyAction hC X)
    (differenceUnit e') (differenceUnit e)) _).symm

include hT in
theorem transitionHom_σ {a b : repRing ℂ G × ℤ} (e : b - a ∈ (gradingToReal G).ker)
    (e' : b + T.ι 1 - (a + T.ι 1) ∈ (gradingToReal G).ker) (X : C.FullSubcategory) (hX)
    (x : (T.h a).obj X) : T.transitionHom hC e' (hC.lineObj X) (T.σ a X hX x) =
      T.σ b X hX (T.transitionHom hC e X x) := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj (hC.lineObj X)) (b + T.ι 1) ?_
  rw [← T.action_of hC hT]
  refine Eq.trans ?_ (T.lineSusp_of hC.line X b _)
  rw [← T.action_of hC hT]
  refine Eq.trans ?_ (T.lineSusp_smul_sign hC X (differenceUnit e) _).symm
  rw [sign_differenceUnit, T.lineSusp_of hC.line,
    differenceUnit_congr (add_sub_add_right_eq_sub _ _ _) e' e]
  rfl

include hT in
theorem transitionHom_σRep (V : ComplexRep G) {a b : repRing ℂ G × ℤ}
    (e : b - a ∈ (gradingToReal G).ker)
    (e' : b + T.ρ V.repClass - (a + T.ρ V.repClass) ∈ (gradingToReal G).ker) (X : C.FullSubcategory)
    (hX) (x : (T.h a).obj X) :
    T.transitionHom hC e' (hC.suspension.obj V X) (T.σRep V a X hX x) =
      T.σRep V b X hX (T.transitionHom hC e X x) := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj (hC.suspension.obj V X))
    (b + T.ρ V.repClass) ?_
  rw [← T.action_of hC hT]
  refine Eq.trans ?_ (T.susp_of hC.suspension V X b _)
  rw [← T.action_of hC hT]
  refine Eq.trans ?_ (T.susp_smul hC V X (differenceUnit e) _).symm
  rw [T.susp_of, differenceUnit_congr (add_sub_add_right_eq_sub _ _ _) e' e]
  rfl

/-- **The transition maps** `h_a → h_b` of a homology theory graded over `R(G) × ℤ`, for degrees
`a` and `b` with the same image in `RO(G)`: the products with units of the stable cohomotopy
ring. -/
def realTransitions : T.Transitions (gradingToReal G).ker where
  θ e := { app := fun X ↦ AddCommGrpCat.ofHom (T.transitionHom hC e X)
           naturality := fun _ _ f ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext
             (T.transitionHom_naturality hC hT e f)) }
  θ_self e := NatTrans.ext (funext fun X ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext
    (T.transitionHom_self hC hT e X)))
  θ_trans e e' e'' := NatTrans.ext (funext fun X ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext
    (T.transitionHom_trans hC hT e e' e'' X)))
  σ_comm e e' X hX := AddCommGrpCat.hom_ext (AddMonoidHom.ext
    (T.transitionHom_σ hC hT e e' X hX))
  σRep_comm V _ _ e e' X hX := AddCommGrpCat.hom_ext (AddMonoidHom.ext
    (T.transitionHom_σRep hC hT V e e' X hX))

omit [TopologicalSpace G] [DiscreteTopology G] [C.IsClosedUnderIsomorphisms] in
include hT in
theorem ρ_eq (V : ComplexRep G) : T.ρ V.repClass = (V.repClass, 0) := by
  have h := DFunLike.congr_fun hT (V.repClass, 0)
  refine Eq.trans ?_ h
  exact ((AddMonoidHom.coprod_apply _ _ _).trans (by rw [map_zero, add_zero])).symm

omit [TopologicalSpace G] [DiscreteTopology G] [C.IsClosedUnderIsomorphisms] in
include hT in
theorem ι_eq (n : ℤ) : T.ι n = (0, n) := by
  have h := DFunLike.congr_fun hT (0, n)
  refine Eq.trans ?_ h
  exact ((AddMonoidHom.coprod_apply _ _ _).trans (by rw [map_zero, zero_add])).symm

/-- **The theory graded over `RO(G)`** of a homology theory `h` graded over `R(G) × ℤ`: its groups
are the groups `h_{s(c)}(X)`, `c ∈ RO(G)`, for the map `s = realDegree`. -/
def realGrading : StableHomologyTheory.{u, u, w} C (repRing ℝ G) :=
  regrade (T.realTransitions hC hT) (realification G) (realInt G) realDegree
    (fun c V ↦ by
      rw [T.ρ_eq hT, ← gradingToReal_fst]
      exact realDegree_add c _)
    fun c ↦ by
      rw [T.ι_eq hT, ← gradingToReal_snd]
      exact realDegree_add c _

/-- **The comparison** of the theory `h` with the theory graded over `RO(G)`: natural isomorphisms
`h_a ≅ h'_{π(a)}` for the homomorphism `π : R(G) × ℤ → RO(G)`. -/
def realGradingIso (a : repRing ℂ G × ℤ) :
    T.h a ≅ (T.realGrading hC hT).h (gradingToReal G a) :=
  (T.realTransitions hC hT).iso (realDegree_sub_mem a)

/-- The comparison is compatible with the suspension maps of the line. -/
theorem realGradingIso_σ (a : repRing ℂ G × ℤ) (X : C.FullSubcategory) (hX)
    (h : gradingToReal G (a + T.ι 1) = gradingToReal G a + realInt G 1) :
    T.σ a X hX ≫ (T.realGradingIso hC hT (a + T.ι 1)).hom.app _ ≫
        (eqToHom (congrArg (T.realGrading hC hT).h h)).app _ =
      (T.realGradingIso hC hT a).hom.app _ ≫ (T.realGrading hC hT).σ (gradingToReal G a) X hX :=
  regrade_σ_eqToHom (T.realTransitions hC hT) _ _ _ _ _ a _ _ (realDegree_sub_mem a)
    (realDegree_sub_mem _) h X hX

/-- The comparison is compatible with the suspension maps of the complex representations. -/
theorem realGradingIso_σRep (V : ComplexRep G) (a : repRing ℂ G × ℤ) (X : C.FullSubcategory) (hX)
    (h : gradingToReal G (a + T.ρ V.repClass) = gradingToReal G a + realification G V.repClass) :
    T.σRep V a X hX ≫ (T.realGradingIso hC hT (a + T.ρ V.repClass)).hom.app _ ≫
        (eqToHom (congrArg (T.realGrading hC hT).h h)).app _ =
      (T.realGradingIso hC hT a).hom.app _ ≫
        (T.realGrading hC hT).σRep V (gradingToReal G a) X hX :=
  regrade_σRep_eqToHom (T.realTransitions hC hT) _ _ _ _ _ V a _ _ (realDegree_sub_mem a)
    (realDegree_sub_mem _) h X hX

end StableHomologyTheory

end TopComb
