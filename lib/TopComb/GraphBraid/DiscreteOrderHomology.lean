module

public import TopComb.GraphBraid.TreeHomology

/-!
# The homology of disjoint unions of posets and of discrete posets

This module contains general facts on the homology of the order complexes of posets: the homology of
a disjoint union of finitely many posets is the direct sum, the homology of a finite poset is
finitely generated, and the homology of a poset in which different elements are not comparable is
concentrated in degree zero, where the classes of the elements form a basis.

## Main definitions

* `TopComb.orderHomologySigmaEquiv`: the homology of a disjoint union of posets.
* `TopComb.orderPointClass R p`: the class of an element `p` of a poset in the homology in degree
  zero.
* `TopComb.orderPointBasis`: the basis of the homology in degree zero of a finite discrete poset.

## Main results

* `TopComb.finite_orderHomology`: the homology of a finite poset with coefficients in a Noetherian
  ring is finitely generated.
* `TopComb.subsingleton_orderHomology_of_discrete`: the homology of a finite discrete poset vanishes
  in positive degrees.
* `TopComb.injective_orderHomologyMap_sub`: a criterion for the injectivity of the difference of two
  maps between discrete posets, in terms of a grading.
-/

@[expose] public section

noncomputable section

open Set Module TauCeti TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex
open AlgebraicTopology CategoryTheory

universe w

namespace TopComb

section General

variable (R : Type w) [CommRing R] (i : ℕ)

/-- **The homology of a finite poset** with coefficients in a Noetherian ring is finitely
generated. -/
instance finite_orderHomology [IsNoetherianRing R] (P : Type w) [PartialOrder P] [Finite P] :
    Module.Finite R (orderHomology R i P) :=
  finite_singularHomology_of_finiteCWType (orderComplex P).Realization (ModuleCat.of R R) i

variable {R i}

theorem orderHomologyMap_orderHomologyCongr {P Q S : Type w} [PartialOrder P] [PartialOrder Q]
    [PartialOrder S] (e : P ≃o Q) (g : Q →o S) (z : orderHomology R i P) :
    orderHomologyMap R i g (orderHomologyCongr e z) =
      orderHomologyMap R i (g.comp (e : P →o Q)) z :=
  (orderHomologyMap_comp g (e : P →o Q) z).symm

variable {ι : Type} [Fintype ι] (P : ι → Type w) [∀ d, PartialOrder (P d)]

/-- The inclusion of a part of a disjoint union of posets. -/
def sigmaMkHom (d : ι) : P d →o Σ d, P d := ⟨Sigma.mk d, fun _ _ h => .fiber _ _ _ h⟩

/-- A part of a disjoint union of posets as a fibre. -/
def sigmaFibreIso (d : ULift.{w} ι) :
    P d.down ≃o {x : Σ d, P d | ULift.up.{w} x.1 = d} where
  toFun p := ⟨⟨d.down, p⟩, rfl⟩
  invFun x := cast (congrArg (fun d => P (ULift.down d)) x.2) x.1.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨d, p⟩, rfl⟩
    rfl
  map_rel_iff' := Sigma.mk_le_mk_iff

/-- **The homology of a disjoint union of finitely many posets.** -/
def orderHomologySigmaEquiv :
    (∀ d, orderHomology R i (P d)) ≃ₗ[R] orderHomology R i (Σ d, P d) :=
  ((LinearEquiv.piCongrLeft R (fun d => orderHomology R i (P d)) Equiv.ulift.{w}).symm.trans
    (LinearEquiv.piCongrRight fun d => orderHomologyCongr (sigmaFibreIso P d))).trans
      (orderHomologyPiEquiv (f := fun x : Σ d, P d => ULift.up.{w} x.1)
        fun _ _ h => congrArg _ (by cases h; rfl))

theorem orderHomologySigmaEquiv_apply (z : ∀ d, orderHomology R i (P d)) :
    orderHomologySigmaEquiv P z = ∑ d, orderHomologyMap R i (sigmaMkHom P d) (z d) := by
  rw [orderHomologySigmaEquiv, LinearEquiv.trans_apply, orderHomologyPiEquiv_apply]
  refine Eq.trans ?_ (Equiv.ulift.{w}.sum_comp fun d =>
    orderHomologyMap R i (sigmaMkHom P d) (z d))
  refine Finset.sum_congr rfl fun d _ => ?_
  exact orderHomologyMap_orderHomologyCongr (sigmaFibreIso P d) _ (z d.down)

theorem finrank_orderHomology_sigma [Nontrivial R]
    [∀ d, Module.Free R (orderHomology R i (P d))]
    [∀ d, Module.Finite R (orderHomology R i (P d))] :
    finrank R (orderHomology R i (Σ d, P d)) = ∑ d, finrank R (orderHomology R i (P d)) := by
  rw [← (orderHomologySigmaEquiv P).finrank_eq, finrank_pi_fintype]

end General

/-! ### The class of an element -/

section Point

variable (R : Type w) [CommRing R]

/-- The homology in degree zero of the poset with one element. -/
def orderHomologyPUnitEquiv : R ≃ₗ[R] orderHomology R 0 PUnit.{w + 1} :=
  have : ContractibleSpace (orderComplex PUnit.{w + 1}).Realization :=
    Nerve.contractibleSpace_realization_orderComplex_of_forall_le default fun _ => le_rfl
  ((((ContractibleSpace.hequiv (orderComplex PUnit.{w + 1}).Realization
    PUnit.{w + 1}).some.singularHomologyIso (ModuleCat.of R R) 0).toLinearEquiv).trans
      (singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{w} R) (ModuleCat.of R R)
        (TopCat.of PUnit.{w + 1}) ≪≫ Limits.coproductUniqueIso
          (fun _ : PUnit.{w + 1} => ModuleCat.of R R)).toLinearEquiv).symm

variable {P Q : Type w} [PartialOrder P] [PartialOrder Q]

/-- The map from the poset with one element to an element of a poset. -/
def orderPoint (p : P) : PUnit.{w + 1} →o P := ⟨fun _ => p, fun _ _ _ => le_rfl⟩

/-- **The class of an element** of a poset in the homology in degree zero. -/
def orderPointClass (p : P) : orderHomology R 0 P :=
  orderHomologyMap R 0 (orderPoint p) (orderHomologyPUnitEquiv R 1)

variable {R}

theorem orderHomologyMap_orderPointClass (f : P →o Q) (p : P) :
    orderHomologyMap R 0 f (orderPointClass R p) = orderPointClass R (f p) :=
  (orderHomologyMap_comp f (orderPoint p) _).symm

theorem orderPointClass_eq_of_le {p q : P} (h : p ≤ q) :
    orderPointClass R p = orderPointClass R q :=
  congrArg (· (orderHomologyPUnitEquiv R 1))
    (orderHomologyMap_eq_of_le (R := R) (i := 0) (f := orderPoint p) (g := orderPoint q) fun _ => h)

/-! ### Discrete posets -/

variable (hP : ∀ p q : P, p ≤ q → p = q)

/-- An element as a fibre of the identity. -/
def pointFibreIso (d : P) : PUnit.{w + 1} ≃o {p : P | id p = d} where
  toFun _ := ⟨d, rfl⟩
  invFun _ := PUnit.unit
  left_inv _ := rfl
  right_inv := by
    rintro ⟨p, rfl⟩
    rfl
  map_rel_iff' := iff_of_true le_rfl le_rfl

/-- The homology in degree zero of a finite discrete poset. -/
def orderPointEquiv [Fintype P] : (P → R) ≃ₗ[R] orderHomology R 0 P :=
  (LinearEquiv.piCongrRight fun d =>
    (orderHomologyPUnitEquiv R).trans (orderHomologyCongr (pointFibreIso d))).trans
      (orderHomologyPiEquiv (f := id) hP)

theorem orderPointEquiv_apply [Fintype P] (z : P → R) :
    orderPointEquiv hP z = ∑ p, z p • orderPointClass R p := by
  refine (orderHomologyPiEquiv_apply (f := id) hP _).trans (Finset.sum_congr rfl fun p _ => ?_)
  refine (orderHomologyMap_orderHomologyCongr (pointFibreIso p) _
    (orderHomologyPUnitEquiv R (z p))).trans ?_
  rw [orderPointClass, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
  rfl

theorem orderPointEquiv_single [Fintype P] [DecidableEq P] (p : P) :
    orderPointEquiv hP (Pi.single p (1 : R)) = orderPointClass R p := by
  rw [orderPointEquiv_apply, Finset.sum_eq_single p]
  · rw [Pi.single_eq_same, one_smul]
  · exact fun q _ hq => by rw [Pi.single_eq_of_ne hq, zero_smul]
  · exact fun h => absurd (Finset.mem_univ p) h

variable [Finite P]

/-- **The homology in degree zero of a finite discrete poset** has the classes of the elements as a
basis. -/
def orderPointBasis : Basis P R (orderHomology R 0 P) :=
  have := Fintype.ofFinite P
  .ofEquivFun (orderPointEquiv hP).symm

@[simp] theorem orderPointBasis_apply (p : P) :
    orderPointBasis (R := R) hP p = orderPointClass R p := by
  classical
  let := Fintype.ofFinite P
  simp only [orderPointBasis, Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  exact orderPointEquiv_single (R := R) hP p

include hP in
theorem free_orderHomology_zero_of_discrete : Module.Free R (orderHomology R 0 P) :=
  .of_basis (orderPointBasis hP)

include hP in
theorem finrank_orderHomology_zero_of_discrete [Nontrivial R] :
    finrank R (orderHomology R 0 P) = Nat.card P :=
  finrank_eq_nat_card_basis (orderPointBasis hP)

include hP in
/-- The homology of a finite discrete poset vanishes in positive degrees. -/
theorem subsingleton_orderHomology_of_discrete {i : ℕ} (hi : i ≠ 0) :
    Subsingleton (orderHomology R i P) := by
  have := Fintype.ofFinite P
  rcases subsingleton_or_nontrivial R with h | h
  · exact Module.subsingleton R _
  · have : ∀ d, Subsingleton (orderHomology R i {p : P | id p = d}) := fun d => by
      have : Unique {p : P | id p = d} := ⟨⟨⟨d, rfl⟩⟩, fun p => Subtype.ext p.2⟩
      obtain ⟨h1, h2, h3⟩ := free_and_finrank_orderHomology_of_unique R i {p : P | id p = d}
      exact (finrank_eq_zero_iff_of_free R _).1 ((h3 h).trans (ite_eq_right hi))
    exact (orderHomologyPiEquiv (R := R) (i := i) (f := id) hP).symm.toEquiv.subsingleton

variable [Finite Q]

include hP in
/-- **The difference of two maps between discrete posets.** Let `X` and `Y` be graded by natural
numbers, let `a : Y → X` be an injective map that raises the degree by one, and let `b : Y → X` be a
map that preserves the degree. Then the difference of the induced maps in degree zero is
injective. -/
theorem injective_orderHomologyMap_sub (hQ : ∀ p q : Q, p ≤ q → p = q) (a b : Q →o P)
    (ha : Function.Injective a) (f : Q → ℕ) (g : P → ℕ) (hfa : ∀ y, g (a y) = f y + 1)
    (hfb : ∀ y, g (b y) = f y) :
    Function.Injective (orderHomologyMap R 0 a - orderHomologyMap R 0 b) := by
  classical
  have := Fintype.ofFinite Q
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  let B := orderPointBasis (R := R) hQ
  let C := orderPointBasis (R := R) hP
  have key : ∀ x, C.repr ((orderHomologyMap R 0 a - orderHomologyMap R 0 b) z) x =
      ∑ y, B.repr z y * ((if a y = x then 1 else 0) - if b y = x then 1 else 0) := fun x => by
    conv_lhs => rw [← B.sum_repr z, map_sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 : ∀ c : Q →o P, orderHomologyMap R 0 c (B y) = C (c y) := fun c => by
      rw [orderPointBasis_apply, orderHomologyMap_orderPointClass, orderPointBasis_apply]
    rw [map_smul, map_smul, LinearMap.sub_apply, h1, h1, map_sub, C.repr_self, C.repr_self,
      Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply,
      smul_eq_mul]
  by_contra hz0
  have h1 : (Finset.univ.filter fun y => B.repr z y ≠ 0).Nonempty := by
    by_contra h1
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h1
    exact hz0 (B.repr.map_eq_zero_iff.1 (Finsupp.ext fun y => not_not.1 (h1 (Finset.mem_univ y))))
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image _ f h1
  have h2 := key (a y)
  rw [hz, map_zero, Finsupp.zero_apply, Finset.sum_eq_single y] at h2
  · rw [ite_eq_left rfl, ite_eq_right fun h => by
      have := (hfb y).symm.trans ((congrArg g h).trans (hfa y))
      omega, sub_zero, mul_one] at h2
    exact (Finset.mem_filter.1 hy).2 h2.symm
  · intro y' _ hy'
    rw [ite_eq_right fun h => hy' (ha h)]
    by_cases h : b y' = a y
    · have h3 := (hfb y').symm.trans ((congrArg g h).trans (hfa y))
      have h4 : B.repr z y' = 0 := by
        by_contra h4
        have := hmax y' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h4⟩)
        omega
      rw [h4, zero_mul]
    · rw [ite_eq_right h, sub_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ y) h

end Point

end TopComb
