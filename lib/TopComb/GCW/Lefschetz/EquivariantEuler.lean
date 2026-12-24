module

public import TopComb.GCW.Lefschetz.Translations
public import TopComb.AdditiveInvariant.GComplex.SmashRing

/-!
# The equivariant Euler characteristic of a finite `G`-complex

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV.2, pp. 241–242, for finite groups. Let
`G` be a finite group, `X` a finite `G`-complex and `k` a field of characteristic zero.

* `FiniteGComplex.homologyRep X k n` is the representation of `G` on `Hₙ(X; k)` by the maps
  `Hₙ(l_g)`.
* `FiniteGComplex.equivariantEulerChar X k = ∑ₙ (-1)ⁿ [Hₙ(X; k)]`, an element of the representation
  ring `R(G; k)`. Its character at `g` is `L(l_g)` (`character_equivariantEulerChar`).
* `equivariantEulerChar_eq_linearization`: it is the image, under the permutation representation
  homomorphism `A(G) → R(G; k)`, of the element of `A(G)` with marks `χ(X^H)`. In particular it
  depends only on the Euler characteristics `χ(X^H)` (`equivariantEulerChar_congr`), so that
  `X ↦ χ_G(X)` is a homomorphism on `A(G)`: tom Dieck's (2.7).
-/

@[expose] public section

noncomputable section

open CategoryTheory MulAction TauCeti

namespace TopComb

universe u

namespace FiniteGComplex

attribute [local instance] FiniteGComplex.t2Space

variable {G : Type u} [Group G] [TopologicalSpace G] (X : FiniteGComplex G) (k : Type u) [Field k]

/-- The representation of `G` on `Hₙ(X; k)` by the maps induced by the left translations. -/
def homologyRep (n : ℕ) :
    Representation k G (((singularChains k).obj (TopCat.of X.space)).homology n) where
  toFun g := ContinuousMap.singularHomologyMap k n (X.translation g)
  map_one' := LinearMap.ext fun x => by
    rw [X.translation_one]
    exact ContinuousMap.singularHomologyMap_id x
  map_mul' g h := LinearMap.ext fun x => by
    rw [X.translation_mul]
    exact ContinuousMap.singularHomologyMap_comp _ _ x

variable [DiscreteTopology G] [Finite G]

/-- The space of a finite `G`-complex, `G` finite, has the homotopy type of a finite CW complex. -/
theorem finiteCWType : FiniteCWType X.space := by
  let _ := X.complex.toCWComplex
  have := X.complex.finite_toCWComplex
  exact ⟨X.space, _, inferInstance, _, X.complex.toCWComplex, inferInstance,
    ⟨(Homeomorph.Set.univ X.space).symm.toHomotopyEquiv⟩⟩

instance finite_homology (n : ℕ) :
    Module.Finite k (((singularChains k).obj (TopCat.of X.space)).homology n) :=
  have := X.finiteCWType
  inferInstance

/-- `Hₙ(X; k)` with the action of `G`, as a finite-dimensional representation. -/
def homologyFDRep (n : ℕ) : FDRep k G := FDRep.of (X.homologyRep k n)

/-- `Hₙ(X; k) = 0` for almost all `n`. -/
theorem exists_isZero_homology : ∃ N, ∀ n, N ≤ n →
    Subsingleton (((singularChains k).obj (TopCat.of X.space)).homology n) := by
  have := X.finiteCWType
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (eventually_isZero_singularHomology_of_finiteCWType X.space (ModuleCat.of k k))
  exact ⟨N, fun n hn => ModuleCat.isZero_iff_subsingleton.1 (hN n hn)⟩

/-- **The equivariant Euler characteristic** `χ_G(X) = ∑ₙ (-1)ⁿ [Hₙ(X; k)]` in the representation
ring; the sum is finite, since `Hₙ(X; k) = 0` for almost all `n`. -/
def equivariantEulerChar : repRing k G :=
  ∑ n ∈ Finset.range (X.exists_isZero_homology k).choose,
    (-1 : ℤ) ^ n • SplitK0.of (X.homologyFDRep k n)

/-- The character of `χ_G(X)` at `g` is the Lefschetz number `L(l_g)`. -/
theorem character_equivariantEulerChar (g : G) :
    repRingCharacter k G (X.equivariantEulerChar k) g = (X.translation g).lefschetzNumber k := by
  have h := (X.exists_isZero_homology k).choose_spec
  rw [ContinuousMap.lefschetzNumber_eq_sum (s := Finset.range (X.exists_isZero_homology k).choose)
    (fun n hn => h n (by simpa using hn)), equivariantEulerChar, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_zsmul, Pi.smul_apply, repRingCharacter_of, zsmul_eq_mul]
  push_cast
  rfl

variable [CharZero k]

/-- **`χ_G(X)` is the image of the class of `X` in the Burnside ring** under the permutation
representation homomorphism `A(G) → R(G; k)`: for any `x ∈ A(G)` with `φ_H(x) = χ(X^H)` for all `H`,
`χ_G(X)` is the image of `x`. -/
theorem equivariantEulerChar_eq_linearization (x : BurnsideRing G)
    (hx : ∀ (H : Subgroup G) [FiniteCWType (fixedSubMulAction H X.space)],
      BurnsideRing.mark H x = eulerChar (fixedSubMulAction H X.space)) :
    X.equivariantEulerChar k = BurnsideRing.linearization k G x := by
  refine repRingCharacter_injective (funext fun g => ?_)
  have := (X.finiteCWType_fixed_and_eulerChar (Subgroup.zpowers g)).choose
  rw [character_equivariantEulerChar, lefschetzNumber_translation,
    BurnsideRing.character_linearization, hx]

/-- The element `∑ (-1)ⁿ [G/H]` of `A(G)`, the sum over the cells `G/H × Dⁿ` of `X`, has the marks
`χ(X^H)`, and its image in `R(G; k)` is `χ_G(X)`. -/
theorem equivariantEulerChar_eq_linearization_cellSum :
    X.equivariantEulerChar k =
      BurnsideRing.linearization k G (X.cellSum BurnsideRing.orbitClass) :=
  X.equivariantEulerChar_eq_linearization k _ fun H _ => (X.eulerChar_fixed H).symm

/-- The class of the orbit `G/H`, as a `G`-complex with one cell, is `[G/H]`. -/
theorem cellSum_orbitClass_orbit (H : Subgroup G) :
    (FiniteGComplex.orbit H (isClosed_discrete _)).cellSum BurnsideRing.orbitClass =
      (BurnsideRing.orbitClass (OrbitType.mk H) : BurnsideRing G) := by
  rw [← FiniteGComplex.cellSum_plus, ← UniversalAdditiveGroup.burnsideEquiv_of,
    UniversalAdditiveGroup.burnsideEquiv_orbit, BurnsideRing.classOf_quotient]

/-- `χ_G(X)` depends only on the Euler characteristics `χ(X^H)`. -/
theorem equivariantEulerChar_congr (Y : FiniteGComplex G)
    (h : ∀ (H : Subgroup G) [FiniteCWType (fixedSubMulAction H X.space)]
      [FiniteCWType (fixedSubMulAction H Y.space)],
      eulerChar (fixedSubMulAction H X.space) = eulerChar (fixedSubMulAction H Y.space)) :
    X.equivariantEulerChar k = Y.equivariantEulerChar k := by
  rw [Y.equivariantEulerChar_eq_linearization_cellSum]
  refine X.equivariantEulerChar_eq_linearization k _ fun H _ => ?_
  have := (Y.finiteCWType_fixed_and_eulerChar H).choose
  rw [← Y.eulerChar_fixed, h]

end FiniteGComplex

end TopComb
