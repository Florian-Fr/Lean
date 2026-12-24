module

public import TopComb.KTheory.EquivariantProducts.PeriodicSum
public import TopComb.KTheory.EquivariantPeriodicity.IntegralDegrees
public import Mathlib.Algebra.Ring.NegOnePow

/-!
# Products of the reduced equivariant K-groups in all integral degrees

Let `G` be a finite group. For a pointed compact Hausdorff `G`-space `Y` and `m ∈ ℤ` the group
`K̃_G^m(Y)` is represented by `K̃_G(S^{|m|} ∧ Y)`; in positive degrees this is the definition by
periodicity. This file constructs the products
`K̃_G^m(X) × K̃_G^n(Y) → K̃_G^{m+n}(X ∧ Y)`, `m, n ∈ ℤ` (`TopComb.integralMul`): the product
in the degree `-|m| - |n|`, followed by the canonical isomorphism with the group of degree `m + n`,
a composite of periodicity isomorphisms. The products

* are `R(G)`-bilinear by construction and agree with the products in the degrees `≤ 0`
  (`TopComb.integralMul_natCast`);
* are natural (`TopComb.reducedKMap_integralMul`), associative (`TopComb.integralMul_assoc`) and
  graded commutative with the sign `(-1)^{mn}` (`TopComb.integralMul_comm`);
* commute with the periodicity isomorphisms in each factor
  (`TopComb.integralPointedBott_integralMul_left`, `_right`) and with the Thom isomorphisms
  (`TopComb.complexDegreeThom_integralMul_left`, `_right`), without signs;
* satisfy `δ(x · a) = x · δ(a)` and `δ(a · x) = (-1)ⁿ δ(a) · x`, `x` of degree `n`, for the
  connecting homomorphisms `δ` (`TopComb.integralPointedBoundary_integralMul_right`, `_left`).

Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV.10, p. 291, and G. Segal,
*Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §3.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Set

universe u v

namespace TopComb

open BurnsideRing PointedGSpace EquivariantStable EquivariantThom

variable {G : Type u} [Group G] [Finite G]

/-! ### Parity -/

theorem natAbs_add_mod_two {m n k : ℤ} (h : m + n = k) :
    (m.natAbs + n.natAbs) % 2 = k.natAbs % 2 := by omega

theorem natAbs_add_two_mod_two (m : ℤ) : (m + 2).natAbs % 2 = m.natAbs % 2 := by omega

theorem neg_one_pow_natAbs (m : ℤ) : ((-1) ^ m.natAbs : ℤ) = (m.negOnePow : ℤ) := by
  rcases Int.even_or_odd m with h | h
  · rw [Int.negOnePow_even m h, (Int.natAbs_even.2 h).neg_one_pow]
    rfl
  · rw [Int.negOnePow_odd m h, (Int.natAbs_odd.2 h).neg_one_pow]
    rfl

theorem neg_one_pow_natAbs_mul (m n : ℤ) :
    ((-1) ^ (m.natAbs * n.natAbs) : ℤ) = ((m * n).negOnePow : ℤ) := by
  rw [← Int.natAbs_mul, neg_one_pow_natAbs]

/-! ### Periodicity, Thom isomorphisms and connecting homomorphisms in integral degrees -/

section Operations

variable {Y : PointedGSpace.{v} G} (hY : IsCompactT2 Y)

/-- **The periodicity isomorphism** `K̃_G^{m+2}(Y) ≅ K̃_G^m(Y)`, `m ∈ ℤ`. -/
def integralPointedBott (m : ℤ) :
    suspensionK (m + 2).natAbs Y ≃ₗ[repRing ℂ G] suspensionK m.natAbs Y :=
  bottShift hY (natAbs_add_two_mod_two m)

theorem periodicIncl_integralPointedBott (m : ℤ) (y : suspensionK (m + 2).natAbs Y) :
    periodicIncl hY m.natAbs (integralPointedBott hY m y) = periodicIncl hY (m + 2).natAbs y :=
  periodicIncl_bottShift hY _ y

/-- For pairs, the periodicity isomorphisms in integral degrees are those of
`TopComb.integralKBott`. -/
theorem integralKBott_eq_integralPointedBott [TopologicalSpace G] (P : GTopPair G)
    [CompactSpace P.carrier] [T2Space P.carrier] (hP : IsClosed (P.sub : Set P.carrier)) :
    ∀ (m : ℤ) (y : integralK (m + 2) P),
      integralKBott P hP m y = integralPointedBott (isCompactT2_quotSpace P hP) m y
  | .ofNat k => fun y ↦ by
    refine ((bottShift_eq_iff _ _ _ _).2 ?_).symm
    obtain ⟨y, rfl⟩ := (degreeKBott k P hP).surjective y
    refine (periodicIncl_pointedBott (isCompactT2_quotSpace P hP) k y).trans ?_
    exact congrArg (periodicIncl _ k) ((degreeKBott k P hP).symm_apply_apply y).symm
  | .negSucc 0 => fun y ↦ (bottShift_self (n := 1) _ y).symm
  | .negSucc 1 => fun y ↦ (bottShift_add_two _ 0 y).symm
  | .negSucc (n + 2) => fun y ↦ (bottShift_add_two _ (n + 1) y).symm

/-- The Thom isomorphism of the periodic sums. -/
def periodicThom (V : ComplexRep G) :
    PeriodicK Y →ₗ[repRing ℂ G] PeriodicK ((suspension V).obj Y) :=
  LinearMap.prodMap (complexDegreeThom V 0 hY).toLinearMap (complexDegreeThom V 1 hY).toLinearMap

/-- The homomorphisms `ι_n` commute with the Thom isomorphisms. -/
theorem periodicThom_periodicIncl (V : ComplexRep G) : ∀ (n : ℕ) (y : suspensionK n Y),
    periodicThom hY V (periodicIncl hY n y) =
      periodicIncl (isCompactT2_complexSuspension V hY) n (complexDegreeThom V n hY y)
  | 0, y => Prod.ext rfl (map_zero (complexDegreeThom V 1 hY))
  | 1, y => Prod.ext (map_zero (complexDegreeThom V 0 hY)) rfl
  | n + 2, y => by
    obtain ⟨y, rfl⟩ := (pointedBott n hY).surjective y
    rw [periodicIncl_pointedBott, periodicThom_periodicIncl V n, ← pointedBott_complexDegreeThom,
      periodicIncl_pointedBott]

variable {A Q : PointedGSpace.{v} G} {j : A ⟶ Y} {c : Y ⟶ Q} (hA : IsCompactT2 A)
  (hQ : IsCompactT2 Q) (hj : IsClosedEmbedding (map j).1)
  (hc : IsCollapse (map c).1 (range (map j).1) Q.pt)

/-- **The connecting homomorphism** `K̃_G^m(A) → K̃_G^{m+1}(Q)`, `m ∈ ℤ`, of a closed embedding
`A → Y` with quotient `Q`. -/
def integralPointedBoundary : ∀ m : ℤ,
    suspensionK m.natAbs A →ₗ[repRing ℂ G] suspensionK (m + 1).natAbs Q
  | .ofNat k => pointedBoundary (k + 1) hA hY hQ hj hc ∘ₗ (pointedBott k hA).toLinearMap
  | .negSucc 0 => pointedBoundary 0 hA hY hQ hj hc
  | .negSucc (n + 1) => pointedBoundary (n + 1) hA hY hQ hj hc

/-- `ι(δ z) = Δ(ι z)`. -/
theorem periodicIncl_integralPointedBoundary : ∀ (m : ℤ) (z : suspensionK m.natAbs A),
    periodicIncl hQ (m + 1).natAbs (integralPointedBoundary hY hA hQ hj hc m z) =
      periodicBoundary hA hY hQ hj hc (periodicIncl hA m.natAbs z)
  | .ofNat k => fun z ↦ (periodicBoundary_periodicIncl_bott hA hY hQ hj hc k z).symm
  | .negSucc 0 => fun z ↦ (periodicBoundary_periodicIncl hA hY hQ hj hc 0 z).symm
  | .negSucc (n + 1) => fun z ↦ (periodicBoundary_periodicIncl hA hY hQ hj hc (n + 1) z).symm

/-- For pairs, the connecting homomorphisms are those of `TopComb.integralKBoundary`. -/
theorem integralKBoundary_eq_integralPointedBoundary [TopologicalSpace G] (P : GTopPair G)
    [CompactSpace P.carrier] [T2Space P.carrier] (hP : IsClosed (P.sub : Set P.carrier))
    (hS : IsCompactT2 (GTopPair.ofSpace P.sub : GTopPair G).quotSpace) :
    ∀ m : ℤ, integralKBoundary P hP m = integralPointedBoundary
      (isCompactT2_quotSpace_ofSpace P.carrier) hS (isCompactT2_quotSpace P hP)
        (isClosedEmbedding_fromSub P hP) (isCollapse_toPair P hP) m
  | .ofNat _ => rfl
  | .negSucc 0 => rfl
  | .negSucc (_ + 1) => rfl

end Operations

/-! ### The products -/

section Products

variable {m n k : ℤ} (h : m + n = k) {X Y : PointedGSpace.{u} G} (hX : IsCompactT2 X)
  (hY : IsCompactT2 Y)

/-- **The product** `K̃_G^m(X) × K̃_G^n(Y) → K̃_G^{m+n}(X ∧ Y)`, `m, n ∈ ℤ`. -/
def integralMul : suspensionK m.natAbs X →ₗ[repRing ℂ G] suspensionK n.natAbs Y →ₗ[repRing ℂ G]
    suspensionK k.natAbs (X.smash Y) :=
  (degreeMul rfl hX hY).compr₂ (bottShift (hX.smash hY) (natAbs_add_mod_two h)).toLinearMap

/-- The product is characterized by `ι(x · y) = ι(x) · ι(y)`. -/
theorem periodicIncl_integralMul (x : suspensionK m.natAbs X) (y : suspensionK n.natAbs Y) :
    periodicIncl (hX.smash hY) k.natAbs (integralMul h hX hY x y) =
      periodicMul hX hY (periodicIncl hX m.natAbs x) (periodicIncl hY n.natAbs y) :=
  (periodicIncl_bottShift _ (natAbs_add_mod_two h) _).trans
    (periodicMul_periodicIncl hX hY rfl x y).symm

/-- In the degrees `≤ 0` the product is the product of `TopComb.degreeMul`. -/
theorem integralMul_natCast {a b c : ℕ} (h : -(a : ℤ) + -(b : ℤ) = -(c : ℤ))
    (h' : (-(a : ℤ)).natAbs + (-(b : ℤ)).natAbs = (-(c : ℤ)).natAbs) :
    integralMul h hX hY = degreeMul h' hX hY := by
  refine LinearMap.ext₂ fun x y ↦ periodicIncl_injective (hX.smash hY) _ ?_
  rw [periodicIncl_integralMul, periodicMul_periodicIncl hX hY h']

/-- **The products are natural.** -/
theorem reducedKMap_integralMul {X' Y' : PointedGSpace.{u} G} (hX' : IsCompactT2 X')
    (hY' : IsCompactT2 Y') (f : X ⟶ X') (g : Y ⟶ Y') (x : suspensionK m.natAbs X')
    (y : suspensionK n.natAbs Y') :
    suspensionKMap k.natAbs (smashHom f g) (integralMul h hX' hY' x y) =
      integralMul h hX hY (suspensionKMap m.natAbs f x) (suspensionKMap n.natAbs g y) := by
  refine periodicIncl_injective (hX.smash hY) _ ?_
  rw [← periodicKMap_periodicIncl _ (hX'.smash hY'), periodicIncl_integralMul,
    periodicKMap_periodicMul hX hY, periodicIncl_integralMul, periodicKMap_periodicIncl hX,
    periodicKMap_periodicIncl hY]

/-- **The products are associative.** -/
theorem integralMul_assoc {Z : PointedGSpace.{u} G} (hZ : IsCompactT2 Z) {p a b q : ℤ}
    (h₁ : m + n = a) (h₂ : a + p = q) (h₃ : n + p = b) (h₄ : m + b = q)
    (x : suspensionK m.natAbs X) (y : suspensionK n.natAbs Y) (z : suspensionK p.natAbs Z) :
    haveI := hX.compactSpace; haveI := hX.t2Space
    suspensionKMap q.natAbs (assocHom X Y Z)
        (integralMul h₂ (hX.smash hY) hZ (integralMul h₁ hX hY x y) z) =
      integralMul h₄ hX (hY.smash hZ) x (integralMul h₃ hY hZ y z) := by
  have := hX.compactSpace
  have := hX.t2Space
  refine periodicIncl_injective (hX.smash (hY.smash hZ)) _ ?_
  rw [← periodicKMap_periodicIncl _ ((hX.smash hY).smash hZ), periodicIncl_integralMul,
    periodicIncl_integralMul, periodicMul_assoc, periodicIncl_integralMul,
    periodicIncl_integralMul]

/-- **The products are graded commutative**: under the exchange `X ∧ Y → Y ∧ X` the product `y · x`
of `y ∈ K̃_G^n(Y)` and `x ∈ K̃_G^m(X)` corresponds to `(-1)^{mn} x · y`. -/
theorem integralMul_comm (h' : n + m = k) (x : suspensionK m.natAbs X)
    (y : suspensionK n.natAbs Y) :
    suspensionKMap k.natAbs (swapHom X Y) (integralMul h' hY hX y x) =
      ((m * n).negOnePow : ℤ) • integralMul h hX hY x y := by
  refine periodicIncl_injective (hX.smash hY) _ ?_
  rw [← periodicKMap_periodicIncl _ (hY.smash hX), periodicIncl_integralMul, periodicMul_comm,
    map_zsmul, periodicIncl_integralMul, neg_one_pow_natAbs_mul]

/-- **Periodicity in the first factor**: `β(x) · y = β(x · y)`. -/
theorem integralPointedBott_integralMul_left (h' : m + 2 + n = k + 2)
    (x : suspensionK (m + 2).natAbs X) (y : suspensionK n.natAbs Y) :
    integralMul h hX hY (integralPointedBott hX m x) y =
      integralPointedBott (hX.smash hY) k (integralMul h' hX hY x y) := by
  refine periodicIncl_injective (hX.smash hY) _ ?_
  rw [periodicIncl_integralMul, periodicIncl_integralPointedBott, periodicIncl_integralPointedBott,
    periodicIncl_integralMul]

/-- **Periodicity in the second factor**: `x · β(y) = β(x · y)`. -/
theorem integralPointedBott_integralMul_right (h' : m + (n + 2) = k + 2)
    (x : suspensionK m.natAbs X) (y : suspensionK (n + 2).natAbs Y) :
    integralMul h hX hY x (integralPointedBott hY n y) =
      integralPointedBott (hX.smash hY) k (integralMul h' hX hY x y) := by
  refine periodicIncl_injective (hX.smash hY) _ ?_
  rw [periodicIncl_integralMul, periodicIncl_integralPointedBott, periodicIncl_integralPointedBott,
    periodicIncl_integralMul]

/-- **The Thom isomorphism in the first factor**: `Φ_V(x) · y` corresponds to `Φ_V(x · y)` under
`S^V ∧ (X ∧ Y) ≅ (S^V ∧ X) ∧ Y`. -/
theorem complexDegreeThom_integralMul_left (V : ComplexRep G) (x : suspensionK m.natAbs X)
    (y : suspensionK n.natAbs Y) :
    suspensionKMap k.natAbs (thomAssoc V X Y) (integralMul h (isCompactT2_complexSuspension V hX)
        hY (complexDegreeThom V m.natAbs hX x) y) =
      complexDegreeThom V k.natAbs (hX.smash hY) (integralMul h hX hY x y) := by
  have hV := isCompactT2_complexSuspension V hX
  have hV' := isCompactT2_complexSuspension V (hX.smash hY)
  refine periodicIncl_injective hV' _ ?_
  rw [← periodicThom_periodicIncl, ← periodicKMap_periodicIncl hV' (hV.smash hY),
    periodicIncl_integralMul, periodicIncl_integralMul, periodicMul_periodicIncl hV hY rfl,
    periodicMul_periodicIncl hX hY rfl, periodicThom_periodicIncl, periodicKMap_periodicIncl hV',
    suspensionKMap, complexDegreeThom_degreeMul_left rfl hX hY]

/-- **The Thom isomorphism in the second factor**: `x · Φ_V(y)` corresponds to `Φ_V(x · y)` under
`S^V ∧ (X ∧ Y) ≅ X ∧ (S^V ∧ Y)`. -/
theorem complexDegreeThom_integralMul_right (V : ComplexRep G) (x : suspensionK m.natAbs X)
    (y : suspensionK n.natAbs Y) :
    suspensionKMap k.natAbs (thomExchange V X Y) (integralMul h hX
        (isCompactT2_complexSuspension V hY) x (complexDegreeThom V n.natAbs hY y)) =
      complexDegreeThom V k.natAbs (hX.smash hY) (integralMul h hX hY x y) := by
  have hV := isCompactT2_complexSuspension V hY
  have hV' := isCompactT2_complexSuspension V (hX.smash hY)
  refine periodicIncl_injective hV' _ ?_
  rw [← periodicThom_periodicIncl, ← periodicKMap_periodicIncl hV' (hX.smash hV),
    periodicIncl_integralMul, periodicIncl_integralMul, periodicMul_periodicIncl hX hV rfl,
    periodicMul_periodicIncl hX hY rfl, periodicThom_periodicIncl, periodicKMap_periodicIncl hV',
    suspensionKMap, complexDegreeThom_degreeMul_right rfl hX hY]

variable {A Q : PointedGSpace.{u} G} {j : A ⟶ Y} {c : Y ⟶ Q} (hA : IsCompactT2 A)
  (hQ : IsCompactT2 Q) (hj : IsClosedEmbedding (map j).1)
  (hc : IsCollapse (map c).1 (range (map j).1) Q.pt)

/-- **The connecting homomorphism and products, second factor**: `δ(x · a) = x · δ(a)`. -/
theorem integralPointedBoundary_integralMul_right (h' : m + (n + 1) = k + 1)
    (x : suspensionK m.natAbs X) (a : suspensionK n.natAbs A) :
    integralPointedBoundary (hX.smash hY) (hX.smash hA) (hX.smash hQ)
        (isClosedEmbedding_smash X hX hA hY hj) (isCollapse_smash X hX hY hQ hc) k
        (integralMul h hX hA x a) =
      integralMul h' hX hQ x (integralPointedBoundary hY hA hQ hj hc n a) := by
  refine periodicIncl_injective (hX.smash hQ) _ ?_
  rw [periodicIncl_integralPointedBoundary, periodicIncl_integralMul,
    periodicBoundary_periodicMul_right hX hY hA hQ hj hc, periodicIncl_integralMul,
    periodicIncl_integralPointedBoundary]

/-- **The connecting homomorphism and products, first factor**: `δ(a · x) = (-1)ⁿ δ(a) · x` for
`x ∈ K̃_G^n(X)`. -/
theorem integralPointedBoundary_integralMul_left (h' : m + 1 + n = k + 1)
    (a : suspensionK m.natAbs A) (x : suspensionK n.natAbs X) :
    integralPointedBoundary (hY.smash hX) (hA.smash hX) (hQ.smash hX)
        (isClosedEmbedding_smash_right X hX hA hY hj) (isCollapse_smash_right X hX hY hQ hc) k
        (integralMul h hA hX a x) =
      (n.negOnePow : ℤ) •
        integralMul h' hQ hX (integralPointedBoundary hY hA hQ hj hc m a) x := by
  refine periodicIncl_injective (hQ.smash hX) _ ?_
  rw [periodicIncl_integralPointedBoundary, periodicIncl_integralMul,
    periodicBoundary_periodicMul_left hX hY hA hQ hj hc, map_zsmul, periodicIncl_integralMul,
    periodicIncl_integralPointedBoundary, neg_one_pow_natAbs]

end Products

end TopComb
