module

public import TopComb.EulerCharacteristic.NegativeSpace

@[expose] public section

/-!
# The group of Euler characteristic classes of compact `G`-ENRs

T. tom Dieck, *Transformation Groups*, Chapter IV, p. 230. Let `G` be a compact Lie group. Two
compact `G`-ENRs `X`, `Y` are equivalent if `χ(X^K/NK) = χ(Y^K/NK)` for all closed subgroups `K` of
`G`. The set `EulerClassGroup G` of equivalence classes (`U'(G)` in the book) is an abelian group
under disjoint union.

* `EulerClassGroup.of X`: the class `u'(X)`; `EulerClassGroup.eulerHom K`: the homomorphism
  `u'(X) ↦ χ(X^K/NK)`.
* `EulerClassGroup.basis`: `U'(G)` is free abelian on the classes of the orbits `G/H`, where `H`
  runs through the conjugacy classes of closed subgroups.
* `EulerClassGroup.of_eq_finsum`: `u'(X) = ∑_(H) χ_c(X_(H)/G) u'(G/H)`.
-/

noncomputable section

open Set Topology CategoryTheory MulAction

universe u

namespace TopComb

open Cech

/-- A **compact `G`-ENR**: a compact space with an action of `G` that is an equivariant Euclidean
neighborhood retract. -/
structure CompactGENR (G : Type u) [Group G] [TopologicalSpace G] where
  /-- The underlying type. -/
  carrier : Type u
  [str : TopologicalSpace carrier]
  [act : MulAction G carrier]
  [compact : CompactSpace carrier]
  isGENR : IsGENR G carrier

namespace CompactGENR

attribute [instance] CompactGENR.str CompactGENR.act CompactGENR.compact

variable {G : Type u} [Group G] [TopologicalSpace G]

instance : CoeSort (CompactGENR G) (Type u) := ⟨CompactGENR.carrier⟩

variable [CompactSpace G]

/-- The empty `G`-ENR. -/
def empty : CompactGENR G :=
  let _ : MulAction G PEmpty.{u + 1} :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  ⟨PEmpty.{u + 1}, Or.inl inferInstance⟩

/-- The disjoint union of two compact `G`-ENRs. -/
def sum (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (X Y : CompactGENR G) : CompactGENR G :=
  ⟨X ⊕ Y, X.isGENR.sum hG Y.isGENR⟩

/-- The product of two compact `G`-ENRs, with the diagonal action. -/
def prod (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (X Y : CompactGENR G) : CompactGENR G :=
  ⟨X × Y, X.isGENR.prod hG Y.isGENR⟩

/-- A compact Euclidean neighborhood retract with the trivial action. -/
def trivial (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (A : Type u) [TopologicalSpace A]
    [CompactSpace A] (hA : IsENR A) : CompactGENR G :=
  let _ : MulAction G A :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  ⟨A, isGENR_of_trivial hG hA fun _ _ => rfl⟩

/-- The product `X × A` with the wedge `A` of two circles with trivial action. -/
def neg (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (X : CompactGENR G) : CompactGENR G :=
  have := isENR_negComplex.{u}.2
  X.prod hG (trivial hG negComplex.{u}.space isENR_negComplex.1)

/-- The orbit `G/H` of a closed subgroup `H`. -/
def orbit (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (H : Subgroup G)
    (hH : IsClosed (H : Set G)) : CompactGENR G :=
  have := hG.isTopologicalGroup
  have : IsClosed (H : Set G) := hH
  ⟨G ⧸ H, isGENR_of_isPretransitive hG⟩

/-- A finite `G`-complex as a compact `G`-ENR. -/
def ofFiniteGComplex (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (Y : FiniteGComplex G) :
    CompactGENR G :=
  have := hG.isTopologicalGroup
  have := Y.finite
  have := (Y.complex.compactSpace_metrizableSpace_of_finite hG).1
  ⟨Y.space, Y.isGENR hG⟩

end CompactGENR

section Group

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- **The equivalence relation on compact `G`-ENRs**: `X ∼ Y` if and only if
`χ(X^K/NK) = χ(Y^K/NK)` for all closed subgroups `K` of `G`. -/
@[implicit_reducible]
def eulerClassSetoid : Setoid (CompactGENR G) where
  r X Y := ∀ K : Subgroup G, IsClosed (K : Set G) →
    fixedOrbitEulerChar K X = fixedOrbitEulerChar K Y
  iseqv := ⟨fun _ _ _ => rfl, fun h K hK => (h K hK).symm, fun h h' K hK =>
    (h K hK).trans (h' K hK)⟩

/-- **The set `U'(G)`** of equivalence classes of compact `G`-ENRs. -/
def EulerClassGroup : Type (u + 1) := Quotient (eulerClassSetoid G)

namespace EulerClassGroup

variable {G}

/-- The class `u'(X)` of a compact `G`-ENR. -/
def of (X : CompactGENR G) : EulerClassGroup G := Quotient.mk (eulerClassSetoid G) X

/-- `u'(X) = u'(Y)` if and only if `χ(X^K/NK) = χ(Y^K/NK)` for all closed subgroups `K`. -/
theorem of_eq_of_iff {X Y : CompactGENR G} : of X = of Y ↔ ∀ K : Subgroup G,
    IsClosed (K : Set G) → fixedOrbitEulerChar K X = fixedOrbitEulerChar K Y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem of_surjective : Function.Surjective (of : CompactGENR G → EulerClassGroup G) :=
  Quotient.exists_rep

/-- The function `u'(X) ↦ χ(X^K/NK)`. -/
def eulerValue {K : Subgroup G} (hK : IsClosed (K : Set G)) (x : EulerClassGroup G) : ℤ :=
  Quotient.lift (fun X : CompactGENR G => fixedOrbitEulerChar K X)
    (fun X Y (h : (eulerClassSetoid G).r X Y) => h K hK) x

@[simp] theorem eulerValue_of {K : Subgroup G} (hK : IsClosed (K : Set G)) (X : CompactGENR G) :
    eulerValue hK (of X) = fixedOrbitEulerChar K X := rfl

/-- The numbers `χ(X^K/NK)` detect the elements of `U'(G)`. -/
@[ext] theorem ext {x y : EulerClassGroup G}
    (h : ∀ (K : Subgroup G) (hK : IsClosed (K : Set G)), eulerValue hK x = eulerValue hK y) :
    x = y := by
  obtain ⟨X, rfl⟩ := of_surjective x
  obtain ⟨Y, rfl⟩ := of_surjective y
  exact of_eq_of_iff.2 h

variable [CompactSpace G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- The class of a disjoint union depends only on the classes. -/
theorem sum_congr {X X' Y Y' : CompactGENR G} (h : of X = of X') (h' : of Y = of Y') :
    of (X.sum hG.out Y) = of (X'.sum hG.out Y') := by
  rw [of_eq_of_iff] at h h' ⊢
  intro K hK
  exact (fixedOrbitEulerChar_sum hG.out X.isGENR Y.isGENR hK).trans
    ((congrArg₂ _ (h K hK) (h' K hK)).trans
      (fixedOrbitEulerChar_sum hG.out X'.isGENR Y'.isGENR hK).symm)

theorem fixedOrbitEulerChar_neg (X : CompactGENR G) {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    fixedOrbitEulerChar K (X.neg hG.out) = -fixedOrbitEulerChar K X :=
  let _ : MulAction G negComplex.{u}.space :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  fixedOrbitEulerChar_prod_negComplex hG.out X.isGENR (fun _ _ => rfl) hK

instance : Zero (EulerClassGroup G) := ⟨of CompactGENR.empty⟩

instance : Add (EulerClassGroup G) :=
  ⟨Quotient.map₂ (fun X Y => X.sum hG.out Y) fun _ _ h _ _ h' =>
    Quotient.exact (sum_congr (Quotient.sound h) (Quotient.sound h'))⟩

instance : Neg (EulerClassGroup G) :=
  ⟨Quotient.map (fun X => X.neg hG.out) fun X X' h K hK =>
    (fixedOrbitEulerChar_neg X hK).trans
      ((congrArg Neg.neg (h K hK)).trans (fixedOrbitEulerChar_neg X' hK).symm)⟩

/-- **Addition in `U'(G)` is given by disjoint unions.** -/
theorem of_add_of (X Y : CompactGENR G) : of X + of Y = of (X.sum hG.out Y) := rfl

/-- The additive inverse is given by the product with the wedge of two circles. -/
theorem neg_of (X : CompactGENR G) : -of X = of (X.neg hG.out) := rfl

omit [CompactSpace G] hG in
@[simp] theorem eulerValue_zero {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    eulerValue hK 0 = 0 :=
  have : IsEmpty (CompactGENR.empty : CompactGENR G) := inferInstanceAs (IsEmpty PEmpty)
  fixedOrbitEulerChar_of_isEmpty K

@[simp] theorem eulerValue_add {K : Subgroup G} (hK : IsClosed (K : Set G))
    (x y : EulerClassGroup G) : eulerValue hK (x + y) = eulerValue hK x + eulerValue hK y := by
  obtain ⟨X, rfl⟩ := of_surjective x
  obtain ⟨Y, rfl⟩ := of_surjective y
  exact fixedOrbitEulerChar_sum hG.out X.isGENR Y.isGENR hK

@[simp] theorem eulerValue_neg {K : Subgroup G} (hK : IsClosed (K : Set G))
    (x : EulerClassGroup G) : eulerValue hK (-x) = -eulerValue hK x := by
  obtain ⟨X, rfl⟩ := of_surjective x
  exact fixedOrbitEulerChar_neg X hK

/-- **`U'(G)` is an abelian group** under disjoint union (tom Dieck, Chapter IV, p. 230). -/
instance : AddCommGroup (EulerClassGroup G) where
  add_assoc x y z := by
    ext K hK
    simp only [eulerValue_add, add_assoc]
  zero_add x := by
    ext K hK
    simp only [eulerValue_add, eulerValue_zero, zero_add]
  add_zero x := by
    ext K hK
    simp only [eulerValue_add, eulerValue_zero, add_zero]
  add_comm x y := by
    ext K hK
    simp only [eulerValue_add, add_comm]
  neg_add_cancel x := by
    ext K hK
    simp only [eulerValue_add, eulerValue_zero, eulerValue_neg, neg_add_cancel]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The homomorphism `U'(G) → ℤ`, `u'(X) ↦ χ(X^K/NK)`. -/
def eulerHom {K : Subgroup G} (hK : IsClosed (K : Set G)) : EulerClassGroup G →+ ℤ where
  toFun := eulerValue hK
  map_zero' := eulerValue_zero hK
  map_add' := eulerValue_add hK

@[simp] theorem eulerHom_of {K : Subgroup G} (hK : IsClosed (K : Set G)) (X : CompactGENR G) :
    eulerHom hK (of X) = fixedOrbitEulerChar K X := rfl

/-- The homomorphisms `u'(X) ↦ χ(X^K/NK)` detect the elements of `U'(G)`. -/
theorem ext_eulerHom {x y : EulerClassGroup G}
    (h : ∀ (K : Subgroup G) (hK : IsClosed (K : Set G)), eulerHom hK x = eulerHom hK y) :
    x = y := ext h

/-- The class `u'(G/H)` for a conjugacy class `(H)` of closed subgroups. -/
def orbitClass (o : ClosedOrbitType G) : EulerClassGroup G :=
  of (CompactGENR.orbit hG.out o.1.out o.2)

theorem fixedOrbitEulerChar_orbit {H K : Subgroup G} (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) : fixedOrbitEulerChar K (CompactGENR.orbit hG.out H hH) =
      fixedOrbitNumber K (OrbitType.mk H) := by
  have := hG.out.isTopologicalGroup
  obtain ⟨h₁, h₂⟩ := finite_t2Space_fixedOrbitSpace_quotient hG.out hH hK
  exact (eulerChar_of_finite (FixedOrbitSpace K (G ⧸ H))).2.trans
    (congrArg _ (card_fixedOrbitSpace_quotient H K))

/-- `u'(G/H)` depends only on the conjugacy class of `H`. -/
theorem of_orbit {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    of (CompactGENR.orbit hG.out H hH) =
      have := hG.out.isTopologicalGroup
      orbitClass (.mk H hH) := by
  have := hG.out.isTopologicalGroup
  refine of_eq_of_iff.2 fun K hK => ?_
  rw [fixedOrbitEulerChar_orbit hH hK, fixedOrbitEulerChar_orbit (ClosedOrbitType.mk H hH).2 hK,
    show OrbitType.mk (ClosedOrbitType.mk H hH).1.out = OrbitType.mk H from Quotient.out_eq _]

theorem eulerHom_orbitClass {K : Subgroup G} (hK : IsClosed (K : Set G)) (o : ClosedOrbitType G) :
    eulerHom hK (orbitClass o) = fixedOrbitNumber K o.1 := by
  rw [orbitClass, eulerHom_of, fixedOrbitEulerChar_orbit o.2 hK,
    show OrbitType.mk o.1.out = o.1 from Quotient.out_eq _]

/-- **The expansion of `u'(X)`** (tom Dieck IV(1.12)(ii)): for a compact `G`-ENR `X`,
`u'(X) = ∑_(H) χ_c(X_(H)/G) u'(G/H)` with `χ_c(X_(H)/G) = χ(GX^H/G, GX^{>H}/G)`. The sum over the
conjugacy classes of closed subgroups has only finitely many terms different from zero. -/
theorem of_eq_finsum (X : CompactGENR G) :
    (Function.support fun o : ClosedOrbitType G => orbitTypeEulerChar X o.1).Finite ∧
      of X = ∑ᶠ o : ClosedOrbitType G, orbitTypeEulerChar X o.1 • orbitClass o := by
  classical
  have := hG.out.isTopologicalGroup
  have := X.isGENR.continuousSMul
  have := X.isGENR.isENR.metrizableSpace
  set T := (X.isGENR.finite_range_orbitTypeOf hG.out).toFinset with hT
  let p : OrbitType G → Prop := fun o => IsClosed ((Quotient.out o : Subgroup G) : Set G)
  let S : Finset (ClosedOrbitType G) := T.subtype p
  have hS : (Function.support fun o : ClosedOrbitType G => orbitTypeEulerChar X o.1) ⊆ S := by
    intro o ho
    by_contra hoS
    refine ho (orbitTypeEulerChar_eq_zero X fun x hx => lt_of_le_not_ge hx fun hle => hoS ?_)
    have hxc : IsClosed ((orbitTypeOf G x).out : Set G) :=
      isClosed_of_orbitType_eq (Quotient.out_eq _).symm (isClosed_stabilizer_of_continuousSMul x)
    have : (⟨orbitTypeOf G x, hxc⟩ : ClosedOrbitType G) = o := ClosedOrbitType.antisymm hle hx
    rw [← this]
    exact Finset.mem_subtype.2 ((Set.Finite.mem_toFinset _).2 ⟨x, rfl⟩)
  have hS' : (Function.support fun o : ClosedOrbitType G =>
      orbitTypeEulerChar X o.1 • orbitClass o) ⊆ S := fun o ho => hS fun h => ho (by
    change orbitTypeEulerChar X o.1 • orbitClass o = 0
    rw [show orbitTypeEulerChar X o.1 = 0 from h, zero_smul])
  refine ⟨S.finite_toSet.subset hS, ext_eulerHom fun K hK => ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := S) _ hS',
    map_sum, eulerHom_of, fixedOrbitEulerChar, X.isGENR.eulerChar_fixedOrbitSpace hG.out hK]
  rw [← Finset.sum_subtype_of_mem (p := p)
    (fun o => orbitTypeEulerChar X o * fixedOrbitNumber K o) fun o ho => ?_]
  · refine Finset.sum_congr rfl fun (o : ClosedOrbitType G) _ => ?_
    exact ((map_zsmul _ _ _).trans (congrArg (orbitTypeEulerChar X o.1 * ·)
      (eulerHom_orbitClass hK o))).symm
  · obtain ⟨x, rfl⟩ := (Set.Finite.mem_toFinset _).1 ho
    exact isClosed_of_orbitType_eq (Quotient.out_eq _).symm
      (isClosed_stabilizer_of_continuousSMul x)

variable (G) in
/-- The classes `u'(G/H)` are linearly independent. -/
theorem linearIndependent_orbitClass :
    LinearIndependent ℤ (orbitClass : ClosedOrbitType G → EulerClassGroup G) := by
  have := hG.out.isTopologicalGroup
  rw [linearIndependent_iff]
  intro c hc
  refine eq_zero_of_sum_fixedOrbitNumber c fun p => ?_
  have h := congrArg (eulerHom p.2) hc
  rw [map_zero, Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at h
  rw [← h, Finsupp.sum]
  exact Finset.sum_congr rfl fun o _ => by rw [map_zsmul, eulerHom_orbitClass, smul_eq_mul]

variable (G) in
/-- The classes `u'(G/H)` generate `U'(G)`. -/
theorem span_orbitClass :
    Submodule.span ℤ (range (orbitClass : ClosedOrbitType G → EulerClassGroup G)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨X, rfl⟩ := of_surjective x
  rw [(of_eq_finsum X).2]
  exact finsum_induction (· ∈ Submodule.span ℤ
    (range (orbitClass : ClosedOrbitType G → EulerClassGroup G))) (Submodule.zero_mem _)
    (fun _ _ => Submodule.add_mem _) fun o =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self o))

variable (G) in
/-- **`U'(G)` is the free abelian group with basis `u'(G/H)`**, where `H` runs through the conjugacy
classes of closed subgroups of `G` (tom Dieck IV(1.12)(i)). -/
def basis : Module.Basis (ClosedOrbitType G) ℤ (EulerClassGroup G) :=
  .mk (linearIndependent_orbitClass G) (span_orbitClass G).ge

@[simp] theorem basis_apply (o : ClosedOrbitType G) : basis G o = orbitClass o := by
  rw [basis, Module.Basis.mk_apply]

end EulerClassGroup

end Group

end TopComb
