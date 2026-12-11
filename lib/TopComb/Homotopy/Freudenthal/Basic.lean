module

public import TopComb.Homotopy.Freudenthal.Meridian

@[expose] public section

/-!
# The Freudenthal suspension theorem for spheres

For `n ≥ 2`, the suspension homomorphism of spheres `E : πᵢ(Sⁿ) → πᵢ₊₁(Sⁿ⁺¹)`
(`TauCeti.sphereSuspensionHom n m`, `i = m + 1`) is

* surjective for `i ≤ 2n − 1` (`TopComb.Freudenthal.sphereSuspensionHom_surjective`), and
* injective for `i ≤ 2n − 2` (`TopComb.Freudenthal.sphereSuspensionHom_injective`).

The same holds for the iterated suspension `Eᵈ : π_{m+1}(Sᵏ) → π_{m+d+1}(Sᵏ⁺ᵈ)`
(`TopComb.Freudenthal.sphereSuspensionIter`), with the range of its first step
(`TopComb.Freudenthal.sphereSuspensionIter_surjective`, `…_injective`). This is the form used in
[Sk17, Prop. 3.3] (surjectivity of `Σᵈ`) and in the `r = 2` base cases [Sk17, Thms 1.2, 3.1] (both
directions, at the edge of the range).

**Proof.** `E` is the loop shift composed with the map induced by the meridian
(`TopComb.Freudenthal.sphereSuspensionHom_eq`), and the meridian is `(2n − 1)`-connected
(`TopComb.Freudenthal.sphereMeridian_isNConnected`).

## References

* H. Freudenthal, *Über die Klassen der Sphärenabbildungen I*, Compositio Math. 5 (1938).
* A. Hatcher, *Algebraic Topology*, Corollary 4.24.
* [Sk17] A. Skopenkov, arXiv:1704.00143v5, Prop. 3.3.
-/

open Metric TauCeti
open scoped unitInterval Topology Topology.Homotopy

noncomputable section

namespace TopComb.Freudenthal

section Basepoint

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {N : Type*}

/-- Surjectivity of an induced map does not depend on how the basepoint equation is written. -/
theorem surjective_map_of_rfl {f : C(X, Y)} {x : X} {y : Y} (hf : f x = y)
    (h : Function.Surjective (HomotopyGroup.map (N := N) f (rfl : f x = f x))) :
    Function.Surjective (HomotopyGroup.map (N := N) f hf) := by
  subst hf; exact h

/-- Injectivity of an induced map does not depend on how the basepoint equation is written. -/
theorem injective_map_of_rfl {f : C(X, Y)} {x : X} {y : Y} (hf : f x = y)
    (h : Function.Injective (HomotopyGroup.map (N := N) f (rfl : f x = f x))) :
    Function.Injective (HomotopyGroup.map (N := N) f hf) := by
  subst hf; exact h

end Basepoint

/-- `E` as a composite of functions. -/
theorem sphereSuspensionHom_eq_comp (n : ℕ) [NeZero n] (m : ℕ) :
    ⇑(sphereSuspensionHom n m) = HomotopyGroup.pathLoopSpaceMulEquiv m ∘
      HomotopyGroup.map (sphereMeridian n) (sphereMeridian_northPole n) :=
  funext (sphereSuspensionHom_eq n m)

/-- **Freudenthal suspension theorem for spheres, surjectivity**: for `n ≥ 2`,
`E : π_{m+1}(Sⁿ) → π_{m+2}(Sⁿ⁺¹)` is onto when `m + 1 ≤ 2n − 1`. -/
theorem sphereSuspensionHom_surjective {n m : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hm : m + 1 ≤ 2 * n - 1) : Function.Surjective (sphereSuspensionHom n m) := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 2 := ⟨n - 2, by omega⟩
  rw [sphereSuspensionHom_eq_comp]
  exact (HomotopyGroup.pathLoopSpaceMulEquiv m).surjective.comp
    (surjective_map_of_rfl _ ((sphereMeridian_isNConnected q).map_surjective (Fin (m + 1))
      (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega) _))

/-- **Freudenthal suspension theorem for spheres, injectivity**: for `n ≥ 2`,
`E : π_{m+1}(Sⁿ) → π_{m+2}(Sⁿ⁺¹)` is injective when `m + 1 ≤ 2n − 2`. -/
theorem sphereSuspensionHom_injective {n m : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hm : m + 1 ≤ 2 * n - 2) : Function.Injective (sphereSuspensionHom n m) := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 2 := ⟨n - 2, by omega⟩
  rw [sphereSuspensionHom_eq_comp]
  exact (HomotopyGroup.pathLoopSpaceMulEquiv m).injective.comp
    (injective_map_of_rfl _ ((sphereMeridian_isNConnected q).map_injective (Fin (m + 1))
      (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega) _))

/-- The iterated suspension `Eᵈ : π_{m+1}(Sᵏ) → π_{m+d+1}(Sᵏ⁺ᵈ)`. -/
def sphereSuspensionIter (k m : ℕ) [NeZero k] : (d : ℕ) →
    π_ (m + 1) (Sph k) (sphereNorthPole k) →* π_ (m + d + 1) (Sph (k + d)) (sphereNorthPole (k + d))
  | 0 => MonoidHom.id _
  | d + 1 =>
    haveI : NeZero (k + d) := ⟨by have := NeZero.ne k; omega⟩
    (sphereSuspensionHom (k + d) (m + d)).comp (sphereSuspensionIter k m d)

/-- `E⁰` is the identity. -/
theorem sphereSuspensionIter_zero (k m : ℕ) [NeZero k] :
    sphereSuspensionIter k m 0 = MonoidHom.id _ := rfl

/-- `Eᵈ⁺¹ = E ∘ Eᵈ`. -/
theorem sphereSuspensionIter_succ (k m : ℕ) [NeZero k] (d : ℕ) [NeZero (k + d)] :
    sphereSuspensionIter k m (d + 1) =
      (sphereSuspensionHom (k + d) (m + d)).comp (sphereSuspensionIter k m d) := rfl

/-- **Iterated Freudenthal, surjectivity**: `Eᵈ` is onto for `m + 1 ≤ 2k − 1`. -/
theorem sphereSuspensionIter_surjective {k m : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hm : m + 1 ≤ 2 * k - 1) (d : ℕ) : Function.Surjective (sphereSuspensionIter k m d) := by
  induction d with
  | zero => exact Function.surjective_id
  | succ d ih =>
    have : NeZero (k + d) := ⟨by omega⟩
    rw [sphereSuspensionIter_succ, MonoidHom.coe_comp]
    exact (sphereSuspensionHom_surjective (by omega) (by omega)).comp ih

/-- **Iterated Freudenthal, injectivity**: `Eᵈ` is injective for `m + 1 ≤ 2k − 2`. -/
theorem sphereSuspensionIter_injective {k m : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hm : m + 1 ≤ 2 * k - 2) (d : ℕ) : Function.Injective (sphereSuspensionIter k m d) := by
  induction d with
  | zero => exact Function.injective_id
  | succ d ih =>
    have : NeZero (k + d) := ⟨by omega⟩
    rw [sphereSuspensionIter_succ, MonoidHom.coe_comp]
    exact (sphereSuspensionHom_injective (by omega) (by omega)).comp ih

end TopComb.Freudenthal
