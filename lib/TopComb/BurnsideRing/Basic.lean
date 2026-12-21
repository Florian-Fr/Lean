module

public import TopComb.BurnsideRing.GSet
public import Mathlib.Algebra.Module.PUnit
public import Mathlib.Algebra.Ring.InjSurj
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.Order.Preorder.Finite

/-!
# The Burnside ring of a finite group

For a finite group `G`, the Burnside ring `A(G)` (T. tom Dieck, *Transformation Groups*,
de Gruyter 1987, I(2.18) and IV §2) is the Grothendieck ring of the semiring of isomorphism
classes of finite `G`-sets under disjoint union and cartesian product.

**Model.** `BurnsideRing G` is the free abelian group `OrbitType G →₀ ℤ` on the conjugacy classes
`(H)` of subgroups (vendored PaperLib `OrbitType`), the coordinate of `(H)` being the coefficient
of the basis element `[G/H]` (`orbitClass`). A finite `G`-set `S` has the class
`classOf S = Σ_ω [G/G_ω]`, the sum over its orbits. The ring structure is pulled back along the
mark homomorphism (`ghostHom`), which is injective (`ghostHom_injective`, I(2.18) Prop. 2). The
statements that identify this model with the Grothendieck ring are:

* `classOf_sum`, `classOf_prod`, `classOf_unique`: disjoint union, product and the point;
* `classOf_eq_classOf_iff`: `[S] = [T]` if and only if `S` and `T` are `G`-isomorphic;
* `eq_classOf_sub_classOf`: every element is a difference `[S] - [T]`.

**Marks.** `mark H : BurnsideRing G →+* ℤ` (written `φ_H` in the book) sends `[S]` to the number
`|S^H|` of `H`-fixed points (`mark_classOf`); it depends only on the conjugacy class of `H`
(`mark_eq_of_isConjugate`). `ghostHom : BurnsideRing G →+* (OrbitType G → ℤ)` collects them.

**Basis.** `basis : Basis (OrbitType G) ℤ (BurnsideRing G)`, `basis o = [G/H]` for `o = (H)`
(IV(2.2) for finite `G`), and the class of a `G`-set in this basis
(`coeff_classOf_apply`): the coefficient of `[G/H]` is the number of orbits of type `(H)`.
The marks of basis elements are triangular: `φ_H[G/K] ≠ 0` if and only if `(H) ≤ (K)`
(`markBasis_ne_zero_iff`), with diagonal `φ_H[G/H] = |WH|` (`markBasis_mk_self`).
-/

@[expose] public section

noncomputable section

open MulAction
open scoped Pointwise

namespace TopComb

/-- The **Burnside ring** of a group `G`, modelled on the free abelian group on the orbit types
`(H)` (conjugacy classes of subgroups); the coordinate of `(H)` is the coefficient of `[G/H]`.
For finite `G` it is the Grothendieck ring of finite `G`-sets (see the module docstring). -/
def BurnsideRing (G : Type*) [Group G] : Type _ :=
  OrbitType G →₀ ℤ

namespace BurnsideRing

variable {G : Type*} [Group G]

instance : Zero (BurnsideRing G) := inferInstanceAs (Zero (OrbitType G →₀ ℤ))
instance : Add (BurnsideRing G) := inferInstanceAs (Add (OrbitType G →₀ ℤ))
instance : Neg (BurnsideRing G) := inferInstanceAs (Neg (OrbitType G →₀ ℤ))
instance : Sub (BurnsideRing G) := inferInstanceAs (Sub (OrbitType G →₀ ℤ))
instance : SMul ℕ (BurnsideRing G) := inferInstanceAs (SMul ℕ (OrbitType G →₀ ℤ))
instance : SMul ℤ (BurnsideRing G) := inferInstanceAs (SMul ℤ (OrbitType G →₀ ℤ))

/-- The coordinates of an element: the coefficients of the basis elements `[G/H]`. -/
def coeff (x : BurnsideRing G) : OrbitType G →₀ ℤ := x

/-- The element with the given coordinates. -/
def ofCoeff (f : OrbitType G →₀ ℤ) : BurnsideRing G := f

@[simp] lemma coeff_ofCoeff (f : OrbitType G →₀ ℤ) : coeff (ofCoeff f : BurnsideRing G) = f := rfl
@[simp] lemma ofCoeff_coeff (x : BurnsideRing G) : ofCoeff (coeff x) = x := rfl
@[simp] lemma coeff_zero : coeff (0 : BurnsideRing G) = 0 := rfl
@[simp] lemma coeff_add (x y : BurnsideRing G) : coeff (x + y) = coeff x + coeff y := rfl
@[simp] lemma coeff_neg (x : BurnsideRing G) : coeff (-x) = -coeff x := rfl
@[simp] lemma coeff_sub (x y : BurnsideRing G) : coeff (x - y) = coeff x - coeff y := rfl
@[simp] lemma coeff_nsmul (n : ℕ) (x : BurnsideRing G) : coeff (n • x) = n • coeff x := rfl
@[simp] lemma coeff_zsmul (n : ℤ) (x : BurnsideRing G) : coeff (n • x) = n • coeff x := rfl

lemma coeff_injective : Function.Injective (coeff : BurnsideRing G → OrbitType G →₀ ℤ) :=
  fun _ _ h => h

/-- The basis element `[G/H]` attached to the orbit type `o = (H)`. -/
def orbitClass (o : OrbitType G) : BurnsideRing G :=
  ofCoeff (Finsupp.single o 1)

@[simp] lemma coeff_orbitClass (o : OrbitType G) : coeff (orbitClass o) = Finsupp.single o 1 :=
  rfl

/-! ### Marks -/

/-- The mark `φ_H[G/K] = |(G/K)^H|` of the basis element `[G/K]`, `o = (K)`. -/
noncomputable def markBasis (H : Subgroup G) (o : OrbitType G) : ℤ :=
  Nat.card (fixedPointsSet H (G ⧸ o.out))

lemma markBasis_mk (H K : Subgroup G) :
    markBasis H (OrbitType.mk K) = Nat.card (fixedPointsSet H (G ⧸ K)) := by
  have h : Subgroup.IsConjugate (OrbitType.mk K).out K :=
    OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk K))
  rw [markBasis, (quotientEquivOfIsConjugate h).card_fixedPointsSet H]

lemma markBasis_eq_of_isConjugate {H K : Subgroup G} (h : Subgroup.IsConjugate H K)
    (o : OrbitType G) : markBasis H o = markBasis K o := by
  rw [markBasis, markBasis, card_fixedPointsSet_eq_of_isConjugate _ h]

/-- The function on coordinates underlying the mark `φ_H`. -/
noncomputable def markCoeff (H : Subgroup G) : (OrbitType G →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun o => AddMonoidHom.mulRight (markBasis H o)

lemma markCoeff_apply (H : Subgroup G) (f : OrbitType G →₀ ℤ) :
    markCoeff H f = f.sum fun o n => n * markBasis H o := by
  rw [markCoeff, Finsupp.liftAddHom_apply]
  rfl

/-- The **mark** `φ_H : A(G) → ℤ`, `[S] ↦ |S^H|`, as a function (see `mark` for the ring
homomorphism). -/
noncomputable def markFun (H : Subgroup G) (x : BurnsideRing G) : ℤ :=
  markCoeff H (coeff x)

/-- The **ghost map** (mark homomorphism) `A(G) → ∏_{(H)} ℤ` as a function. -/
noncomputable def ghostFun (x : BurnsideRing G) : OrbitType G → ℤ :=
  fun o => markFun o.out x

lemma markFun_eq_of_isConjugate {H K : Subgroup G} (h : Subgroup.IsConjugate H K)
    (x : BurnsideRing G) : markFun H x = markFun K x := by
  rw [markFun, markFun, markCoeff_apply, markCoeff_apply]
  exact Finsupp.sum_congr fun o _ => by rw [markBasis_eq_of_isConjugate h]

lemma ghostFun_mk (H : Subgroup G) (x : BurnsideRing G) :
    ghostFun x (OrbitType.mk H) = markFun H x :=
  markFun_eq_of_isConjugate
    (OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk H))) x

lemma markFun_zero (H : Subgroup G) : markFun H (0 : BurnsideRing G) = 0 :=
  map_zero (markCoeff H)

lemma markFun_add (H : Subgroup G) (x y : BurnsideRing G) :
    markFun H (x + y) = markFun H x + markFun H y :=
  map_add (markCoeff H) (coeff x) (coeff y)

lemma markFun_neg (H : Subgroup G) (x : BurnsideRing G) : markFun H (-x) = -markFun H x :=
  map_neg (markCoeff H) (coeff x)

lemma markFun_sub (H : Subgroup G) (x y : BurnsideRing G) :
    markFun H (x - y) = markFun H x - markFun H y :=
  map_sub (markCoeff H) (coeff x) (coeff y)

lemma markFun_nsmul (H : Subgroup G) (n : ℕ) (x : BurnsideRing G) :
    markFun H (n • x) = n • markFun H x :=
  map_nsmul (markCoeff H) n (coeff x)

lemma markFun_zsmul (H : Subgroup G) (n : ℤ) (x : BurnsideRing G) :
    markFun H (n • x) = n • markFun H x :=
  map_zsmul (markCoeff H) n (coeff x)

lemma markFun_orbitClass (H : Subgroup G) (o : OrbitType G) :
    markFun H (orbitClass o) = markBasis H o := by
  rw [markFun, coeff_orbitClass, markCoeff, Finsupp.liftAddHom_apply_single]
  simp

/-! ### Classes of finite `G`-sets -/

/-- The class `[S]` of a finite `G`-set: the sum of `[G/G_x]` over the orbits, `x` the chosen
point of the orbit. -/
def classOf (S : Type*) [MulAction G S] [Finite S] : BurnsideRing G :=
  haveI := Fintype.ofFinite (orbitRel.Quotient G S)
  ofCoeff (∑ ω : orbitRel.Quotient G S, Finsupp.single (OrbitType.mk (stabilizer G ω.out)) 1)

lemma coeff_classOf (S : Type*) [MulAction G S] [Finite S]
    [Fintype (orbitRel.Quotient G S)] :
    coeff (classOf S : BurnsideRing G) =
      ∑ ω : orbitRel.Quotient G S, Finsupp.single (OrbitType.mk (stabilizer G ω.out)) 1 := by
  rw [classOf, coeff_ofCoeff]
  exact @Fintype.sum_equiv _ _ _ (Fintype.ofFinite _) _ _ (Equiv.refl _) _ _ fun _ => rfl

variable [Finite G]

/-- **The mark of a class**: `φ_H[S] = |S^H|`. -/
theorem markFun_classOf (H : Subgroup G) (S : Type*) [MulAction G S] [Finite S] :
    markFun H (classOf S) = Nat.card (fixedPointsSet H S) := by
  classical
  have := Fintype.ofFinite (orbitRel.Quotient G S)
  rw [markFun, coeff_classOf, map_sum, ← (orbitDecomposition G S).card_fixedPointsSet H,
    card_fixedPointsSet_sigma, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [markCoeff, Finsupp.liftAddHom_apply_single, markBasis_mk]
  simp

/-! ### Triangularity of the marks -/

/-- **Triangularity**: `φ_H[G/K] ≠ 0` if and only if `(H) ≤ (K)`. -/
theorem markBasis_ne_zero_iff (H : Subgroup G) (o : OrbitType G) :
    markBasis H o ≠ 0 ↔ OrbitType.mk H ≤ o := by
  rw [markBasis, Nat.cast_ne_zero, Nat.card_ne_zero, nonempty_fixedPointsSet_quotient_iff,
    OrbitType.mk_out]
  exact ⟨fun h => h.1, fun h => ⟨h, inferInstance⟩⟩

/-- The diagonal of the table of marks: `φ_H[G/H] = |WH|`. -/
theorem markBasis_mk_self (H : Subgroup G) :
    markBasis H (OrbitType.mk H) = Nat.card H.WeylGroup := by
  rw [markBasis_mk, card_fixedPointsSet_quotient_self]

lemma markBasis_out_self (o : OrbitType G) : markBasis o.out o = o.weylCard := by
  induction o using OrbitType.ind with | h H => ?_
  rw [markBasis_eq_of_isConjugate
    (OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk H))), markBasis_mk_self,
    OrbitType.weylCard_mk]

lemma weylCard_cast_ne_zero (o : OrbitType G) : (o.weylCard : ℤ) ≠ 0 := by
  exact_mod_cast (OrbitType.weylCard_pos o).ne'

/-- If no orbit type of the support of `x` other than `o` lies above `o`, then the mark of `x` at
`o` is its coefficient at `o` times `|WH|`, `o = (H)`. -/
theorem markFun_out_eq_coeff_mul (x : BurnsideRing G) (o : OrbitType G)
    (h : ∀ o' ∈ (coeff x).support, o ≤ o' → o' = o) :
    markFun o.out x = coeff x o * o.weylCard := by
  rw [markFun, markCoeff_apply, Finsupp.sum, Finset.sum_eq_single o, markBasis_out_self]
  · intro o' ho' hne
    by_contra hz
    have hb : markBasis o.out o' ≠ 0 := right_ne_zero_of_mul hz
    rw [markBasis_ne_zero_iff, OrbitType.mk_out] at hb
    exact hne (h o' ho' hb)
  · intro ho
    rw [Finsupp.notMem_support_iff.mp ho, zero_mul]

/-- **I(2.18) Prop. 2** (as a statement about functions): the marks detect elements. -/
theorem ghostFun_injective : Function.Injective (ghostFun : BurnsideRing G → OrbitType G → ℤ) := by
  intro x y hxy
  have hz : ∀ o : OrbitType G, markFun o.out (x - y) = 0 := fun o => by
    rw [markFun_sub]
    exact sub_eq_zero.mpr (congrFun hxy o)
  have hc : coeff (x - y) = 0 := by
    by_contra hne
    obtain ⟨o, ho⟩ := Finset.exists_maximal (Finsupp.support_nonempty_iff.mpr hne)
    have h := markFun_out_eq_coeff_mul (x - y) o fun o' ho' hle => (ho.2 ho' hle).antisymm hle
    rw [hz o] at h
    exact mul_ne_zero (Finsupp.mem_support_iff.mp ho.1) (weylCard_cast_ne_zero o) h.symm
  apply coeff_injective
  rw [coeff_sub, sub_eq_zero] at hc
  exact hc

/-! ### The ring structure -/

/-- The product `[G/H]·[G/K] = [G/H × G/K]` of basis elements. -/
def mulBasis (o o' : OrbitType G) : BurnsideRing G :=
  classOf ((G ⧸ o.out) × (G ⧸ o'.out))

/-- The biadditive product on coordinates. -/
def mulCoeff : (OrbitType G →₀ ℤ) →+ (OrbitType G →₀ ℤ) →+ (OrbitType G →₀ ℤ) :=
  Finsupp.liftAddHom fun o => zmultiplesHom _
    (Finsupp.liftAddHom fun o' => zmultiplesHom _ (coeff (mulBasis o o')))

instance : Mul (BurnsideRing G) := ⟨fun x y => ofCoeff (mulCoeff (coeff x) (coeff y))⟩
instance : One (BurnsideRing G) := ⟨classOf Unit⟩
instance : Pow (BurnsideRing G) ℕ := ⟨fun x n => npowRec n x⟩
instance : NatCast (BurnsideRing G) := ⟨fun n => n • (1 : BurnsideRing G)⟩
instance : IntCast (BurnsideRing G) := ⟨fun n => n • (1 : BurnsideRing G)⟩

omit [Finite G] in
lemma markCoeff_single (H : Subgroup G) (o : OrbitType G) (n : ℤ) :
    markCoeff H (Finsupp.single o n) = n * markBasis H o := by
  rw [markCoeff, Finsupp.liftAddHom_apply_single]
  rfl

lemma markCoeff_mulCoeff (H : Subgroup G) (f g : OrbitType G →₀ ℤ) :
    markCoeff H (mulCoeff f g) = markCoeff H f * markCoeff H g := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => rw [map_add, AddMonoidHom.add_apply, map_add, h₁, h₂, map_add, add_mul]
  | single o n =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, mul_add]
    | single o' m =>
      have hm : markCoeff H (coeff (mulBasis o o')) = markBasis H o * markBasis H o' := by
        change markFun H (classOf ((G ⧸ o.out) × (G ⧸ o'.out))) = _
        rw [markFun_classOf, card_fixedPointsSet_prod, markBasis, markBasis]
        push_cast
        rfl
      simp only [mulCoeff, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply,
        AddMonoidHom.smul_apply, map_zsmul, hm, markCoeff_single, smul_eq_mul]
      ring

lemma markFun_mul (H : Subgroup G) (x y : BurnsideRing G) :
    markFun H (x * y) = markFun H x * markFun H y :=
  markCoeff_mulCoeff H (coeff x) (coeff y)

lemma markFun_one (H : Subgroup G) : markFun H (1 : BurnsideRing G) = 1 := by
  change markFun H (classOf Unit) = 1
  rw [markFun_classOf, card_fixedPointsSet_unique, Nat.cast_one]

lemma ghostFun_npow (x : BurnsideRing G) (n : ℕ) : ghostFun (x ^ n) = ghostFun x ^ n := by
  induction n with
  | zero => funext o; rw [pow_zero, Pi.one_apply]; exact markFun_one o.out
  | succ n ih =>
    funext o
    change markFun o.out (npowRec n x * x) = _
    rw [markFun_mul, pow_succ]
    exact congrArg (· * markFun o.out x) (congrFun ih o)

instance : CommRing (BurnsideRing G) :=
  Function.Injective.commRing ghostFun ghostFun_injective
    (funext fun o => markFun_zero o.out) (funext fun o => markFun_one o.out)
    (fun x y => funext fun o => markFun_add o.out x y)
    (fun x y => funext fun o => markFun_mul o.out x y)
    (fun x => funext fun o => markFun_neg o.out x)
    (fun x y => funext fun o => markFun_sub o.out x y)
    (fun n x => funext fun o => markFun_nsmul o.out n x)
    (fun n x => funext fun o => markFun_zsmul o.out n x)
    ghostFun_npow
    (fun n => funext fun o => by
      change markFun o.out (n • (1 : BurnsideRing G)) = (n : ℤ)
      rw [markFun_nsmul, markFun_one, nsmul_one])
    (fun n => funext fun o => by
      change markFun o.out (n • (1 : BurnsideRing G)) = n
      rw [markFun_zsmul, markFun_one, zsmul_one]
      simp)

/-- The **mark homomorphism** `φ_H : A(G) → ℤ`, `[S] ↦ |S^H|` (IV(2.1), I(2.18)). -/
def mark (H : Subgroup G) : BurnsideRing G →+* ℤ where
  toFun := markFun H
  map_one' := markFun_one H
  map_mul' := markFun_mul H
  map_zero' := markFun_zero H
  map_add' := markFun_add H

/-- The **ghost map** `φ : A(G) → C(G) = ∏_{(H)} ℤ`, `x ↦ ((H) ↦ φ_H(x))`. -/
def ghostHom : BurnsideRing G →+* (OrbitType G → ℤ) where
  toFun := ghostFun
  map_one' := funext fun o => markFun_one o.out
  map_mul' x y := funext fun o => markFun_mul o.out x y
  map_zero' := funext fun o => markFun_zero o.out
  map_add' x y := funext fun o => markFun_add o.out x y

lemma mark_apply (H : Subgroup G) (x : BurnsideRing G) : mark H x = markFun H x := rfl

lemma ghostHom_apply (x : BurnsideRing G) (o : OrbitType G) : ghostHom x o = mark o.out x := rfl

@[simp] lemma ghostHom_apply_mk (x : BurnsideRing G) (H : Subgroup G) :
    ghostHom x (OrbitType.mk H) = mark H x :=
  ghostFun_mk H x

/-- `φ_H` depends only on the conjugacy class of `H`. -/
theorem mark_eq_of_isConjugate {H K : Subgroup G} (h : Subgroup.IsConjugate H K) :
    mark H = mark K :=
  RingHom.ext fun x => markFun_eq_of_isConjugate h x

/-- **I(2.18) Prop. 2**, IV(4.6) for finite `G`: the mark homomorphism is injective. -/
theorem ghostHom_injective : Function.Injective (ghostHom : BurnsideRing G →+* _) :=
  ghostFun_injective

/-- Two elements with the same marks are equal. -/
theorem ext_mark {x y : BurnsideRing G} (h : ∀ H : Subgroup G, mark H x = mark H y) : x = y :=
  ghostHom_injective (funext fun o => h o.out)

/-- **The mark of a class**: `φ_H[S] = |S^H|`. -/
@[simp] theorem mark_classOf (H : Subgroup G) (S : Type*) [MulAction G S] [Finite S] :
    mark H (classOf S) = Nat.card (fixedPointsSet H S) :=
  markFun_classOf H S

@[simp] theorem mark_orbitClass (H : Subgroup G) (o : OrbitType G) :
    mark H (orbitClass o) = markBasis H o :=
  markFun_orbitClass H o

/-! ### Classes of finite `G`-sets -/

omit [Finite G] in
theorem classOf_unit : classOf Unit = (1 : BurnsideRing G) := rfl

/-- A one-point `G`-set has class `1`. -/
@[simp] theorem classOf_unique (S : Type*) [MulAction G S] [Unique S] :
    classOf S = (1 : BurnsideRing G) :=
  ext_mark fun K => by
    rw [mark_classOf, map_one, card_fixedPointsSet_unique, Nat.cast_one]

/-- The class of a homogeneous space is the basis element: `[G/H] = orbitClass (H)`. -/
theorem classOf_quotient (H : Subgroup G) : classOf (G ⧸ H) = orbitClass (OrbitType.mk H) :=
  ext_mark fun K => by rw [mark_classOf, mark_orbitClass, markBasis_mk]

/-- `G`-isomorphic `G`-sets have the same class. -/
theorem classOf_congr {S T : Type*} [MulAction G S] [MulAction G T] [Finite S] [Finite T]
    (e : GSetEquiv G S T) : classOf S = (classOf T : BurnsideRing G) :=
  ext_mark fun K => by rw [mark_classOf, mark_classOf, e.card_fixedPointsSet]

/-- Disjoint union is addition: `[S ⊔ T] = [S] + [T]`. -/
theorem classOf_sum (S T : Type*) [MulAction G S] [MulAction G T] [Finite S] [Finite T] :
    classOf (S ⊕ T) = (classOf S + classOf T : BurnsideRing G) :=
  ext_mark fun K => by rw [map_add, mark_classOf, mark_classOf, mark_classOf,
    card_fixedPointsSet_sum, Nat.cast_add]

/-- Cartesian product is multiplication: `[S × T] = [S][T]`. -/
theorem classOf_prod (S T : Type*) [MulAction G S] [MulAction G T] [Finite S] [Finite T] :
    classOf (S × T) = (classOf S * classOf T : BurnsideRing G) :=
  ext_mark fun K => by rw [map_mul, mark_classOf, mark_classOf, mark_classOf,
    card_fixedPointsSet_prod, Nat.cast_mul]

/-- The empty `G`-set has class `0`. -/
@[simp] theorem classOf_empty (S : Type*) [MulAction G S] [IsEmpty S] :
    classOf S = (0 : BurnsideRing G) :=
  ext_mark fun K => by
    rw [mark_classOf, map_zero, Nat.card_of_isEmpty, Nat.cast_zero]

/-- Disjoint unions over a finite index set. -/
theorem classOf_sigma {ι : Type*} [Fintype ι] (X : ι → Type*) [∀ i, MulAction G (X i)]
    [∀ i, Finite (X i)] : classOf (Σ i, X i) = ∑ i, (classOf (X i) : BurnsideRing G) :=
  ext_mark fun K => by
    rw [map_sum, mark_classOf, card_fixedPointsSet_sigma, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => (mark_classOf K (X i)).symm

/-- The class of a `G`-set is the sum of the classes `[G/G_x]` of its orbits. -/
theorem classOf_eq_sum_orbitClass (S : Type*) [MulAction G S] [Finite S]
    [Fintype (orbitRel.Quotient G S)] :
    classOf S = ∑ ω : orbitRel.Quotient G S,
      (orbitClass (OrbitType.mk (stabilizer G ω.out)) : BurnsideRing G) := by
  rw [classOf_congr (orbitDecomposition G S).symm, classOf_sigma]
  exact Finset.sum_congr rfl fun ω _ => classOf_quotient _

/-- The coordinates as an additive isomorphism `A(G) ≅ ⊕_{(H)} ℤ`. -/
def coeffEquiv : BurnsideRing G ≃+ (OrbitType G →₀ ℤ) where
  toFun := coeff
  invFun := ofCoeff
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- **IV(2.2)** for finite `G`, I(2.18): `A(G)` is free abelian with basis the `[G/H]`, `(H)` the
conjugacy classes of subgroups. -/
def basis : Module.Basis (OrbitType G) ℤ (BurnsideRing G) :=
  Finsupp.basisSingleOne.map coeffEquiv.symm.toIntLinearEquiv

@[simp] theorem basis_apply (o : OrbitType G) : basis o = (orbitClass o : BurnsideRing G) := by
  simp [basis, Finsupp.coe_basisSingleOne]
  rfl

lemma basis_apply_mk (H : Subgroup G) : basis (OrbitType.mk H) = (classOf (G ⧸ H) :
    BurnsideRing G) := by
  rw [basis_apply, classOf_quotient]

/-- The coordinates of an element are its coefficients in the basis `[G/H]`. -/
theorem basis_repr (x : BurnsideRing G) : basis.repr x = coeff x := by
  simp [basis]
  rfl

/-- Every element is the combination of the `[G/H]` with its coefficients. -/
theorem sum_coeff_smul_orbitClass [Fintype (OrbitType G)] (x : BurnsideRing G) :
    ∑ o, coeff x o • (orbitClass o : BurnsideRing G) = x := by
  conv_rhs => rw [← basis.sum_repr x]
  simp [basis_repr]

omit [Finite G] in
/-- The coefficient of `[G/H]` in `[S]` is the number of orbits of `S` of type `(H)`. -/
theorem coeff_classOf_apply (S : Type*) [MulAction G S] [Finite S] (o : OrbitType G) :
    coeff (classOf S : BurnsideRing G) o =
      Nat.card {ω : orbitRel.Quotient G S // OrbitType.mk (stabilizer G ω.out) = o} := by
  classical
  have := Fintype.ofFinite (orbitRel.Quotient G S)
  rw [coeff_classOf, Finset.sum_apply', Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [Finsupp.single_apply]

/-- **IV(2.5)** for finite `G` (Schwänzl): the structure constants of the multiplication table of
the basis `[G/H]` are non-negative. -/
theorem coeff_orbitClass_mul_orbitClass_nonneg (o o' L : OrbitType G) :
    0 ≤ coeff (orbitClass o * orbitClass o' : BurnsideRing G) L := by
  have h : (orbitClass o * orbitClass o' : BurnsideRing G) =
      classOf ((G ⧸ o.out) × (G ⧸ o'.out)) := by
    rw [classOf_prod, classOf_quotient, classOf_quotient, OrbitType.mk_out, OrbitType.mk_out]
  rw [h, coeff_classOf_apply]
  exact Nat.cast_nonneg _

omit [Finite G] in
/-- Equal coefficients give a type-preserving bijection of the orbit sets. -/
lemma exists_orbitEquiv {S T : Type*} [MulAction G S] [MulAction G T] [Finite S] [Finite T]
    (h : classOf S = (classOf T : BurnsideRing G)) :
    ∃ E : orbitRel.Quotient G S ≃ orbitRel.Quotient G T, ∀ ω,
      OrbitType.mk (stabilizer G (E ω).out) = OrbitType.mk (stabilizer G ω.out) := by
  let tS : orbitRel.Quotient G S → OrbitType G := fun ω => OrbitType.mk (stabilizer G ω.out)
  let tT : orbitRel.Quotient G T → OrbitType G := fun ω => OrbitType.mk (stabilizer G ω.out)
  have hcard : ∀ o, Nat.card {ω // tS ω = o} = Nat.card {ω // tT ω = o} := fun o => by
    have h' := congrArg (fun x => coeff x o) h
    simp only [coeff_classOf_apply] at h'
    exact_mod_cast h'
  have e : ∀ o, {ω // tS ω = o} ≃ {ω // tT ω = o} := fun o => (Finite.card_eq.mp (hcard o)).some
  refine ⟨(Equiv.sigmaFiberEquiv tS).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv tT)), fun ω => ?_⟩
  exact (e (tS ω) ⟨ω, rfl⟩).2

/-- **Isomorphism classes**: two finite `G`-sets have the same class in `A(G)` if and only if they
are `G`-isomorphic. -/
theorem classOf_eq_classOf_iff {S T : Type*} [MulAction G S] [MulAction G T] [Finite S]
    [Finite T] : classOf S = (classOf T : BurnsideRing G) ↔ Nonempty (GSetEquiv G S T) := by
  refine ⟨fun h => ?_, fun ⟨e⟩ => classOf_congr e⟩
  obtain ⟨E, hE⟩ := exists_orbitEquiv h
  have hconj : ∀ ω, Subgroup.IsConjugate (stabilizer G ω.out) (stabilizer G (E ω).out) :=
    fun ω => OrbitType.mk_eq_mk_iff.mp (hE ω).symm
  have e₁ : GSetEquiv G (Σ ω : orbitRel.Quotient G S, G ⧸ stabilizer G ω.out)
      (Σ ω : orbitRel.Quotient G S, G ⧸ stabilizer G (E ω).out) :=
    GSetEquiv.sigmaCongrRight fun ω => quotientEquivOfIsConjugate (hconj ω)
  have e₂ : GSetEquiv G (Σ ω : orbitRel.Quotient G S, G ⧸ stabilizer G (E ω).out)
      (Σ ω : orbitRel.Quotient G T, G ⧸ stabilizer G ω.out) :=
    GSetEquiv.sigmaCongrLeft (X := fun ω' : orbitRel.Quotient G T => G ⧸ stabilizer G ω'.out) E
  exact ⟨(orbitDecomposition G S).symm.trans ((e₁.trans e₂).trans (orbitDecomposition G T))⟩

/-- The `G`-set `⊔_{(H)} f(H) · G/H` realizing a vector of multiplicities. -/
abbrev realization (f : OrbitType G → ℕ) : Type _ :=
  Σ p : (Σ o : OrbitType G, Fin (f o)), G ⧸ p.1.out

theorem classOf_realization [Fintype (OrbitType G)] (f : OrbitType G → ℕ) :
    classOf (realization f) = ∑ o, (f o : ℤ) • (orbitClass o : BurnsideRing G) := by
  unfold realization
  rw [classOf_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp [classOf_quotient, OrbitType.mk_out]

/-- **Differences of classes**: every element of `A(G)` is `[S] - [T]` for finite `G`-sets `S`,
`T` (with `S`, `T` built from the positive and negative parts of the coordinates). -/
theorem eq_classOf_sub_classOf (x : BurnsideRing G) :
    x = classOf (realization fun o => (coeff x o).toNat) -
      classOf (realization fun o => (-coeff x o).toNat) := by
  have := Fintype.ofFinite (OrbitType G)
  rw [classOf_realization, classOf_realization, ← Finset.sum_sub_distrib]
  conv_lhs => rw [← sum_coeff_smul_orbitClass x]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← sub_smul, Int.toNat_sub_toNat_neg]

/-! ### Additive maps out of `A(G)` -/

/-- The additive map out of `A(G)` with prescribed values on the basis elements `[G/H]`. -/
def lift {M : Type*} [AddCommGroup M] (f : OrbitType G → M) : BurnsideRing G →+ M :=
  (Finsupp.liftAddHom fun o => zmultiplesHom M (f o)).comp coeffEquiv.toAddMonoidHom

@[simp] theorem lift_orbitClass {M : Type*} [AddCommGroup M] (f : OrbitType G → M)
    (o : OrbitType G) : lift f (orbitClass o) = f o := by
  rw [lift, AddMonoidHom.comp_apply]
  change Finsupp.liftAddHom _ (Finsupp.single o 1) = _
  rw [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]

/-- Additive maps out of `A(G)` agree if they agree on the basis elements `[G/H]`. -/
theorem addHom_ext {M : Type*} [AddCommGroup M] {f g : BurnsideRing G →+ M}
    (h : ∀ o, f (orbitClass o) = g (orbitClass o)) : f = g :=
  AddMonoidHom.ext fun x => by
    have := Fintype.ofFinite (OrbitType G)
    rw [← sum_coeff_smul_orbitClass x, map_sum, map_sum]
    exact Finset.sum_congr rfl fun o _ => by rw [map_zsmul, map_zsmul, h]

/-- An additive map `A(G) → A(G')` along which every mark of `A(G')` is a mark of `A(G)` is a
ring homomorphism. -/
def ringHomOfMarks {G' : Type*} [Group G'] [Finite G'] (f : BurnsideRing G →+ BurnsideRing G')
    (s : Subgroup G' → Subgroup G) (hf : ∀ K x, mark K (f x) = mark (s K) x) :
    BurnsideRing G →+* BurnsideRing G' where
  toFun := f
  map_zero' := map_zero f
  map_add' := map_add f
  map_one' := ext_mark fun K => by rw [hf, map_one, map_one]
  map_mul' x y := ext_mark fun K => by rw [hf, map_mul, map_mul, hf, hf]

end BurnsideRing

end TopComb

end
