module

public import TopComb.Cech.NerveMaps.SphereProductDegrees
public import TopComb.KTheory.HopfInvariantOne.Main
public import TopComb.Cech.NerveMaps.SphereModels

/-!
# Degrees of classes with a nonzero square

* `TopComb.NerveMaps.isConeSquareZero`: if `q > 0` is even and not `2`, `4` or `8`, no map
  `S^{2q-1} → S^q` has odd Hopf invariant;
* `TopComb.NerveMaps.mem_of_hasSquare`: if `q ≥ 1`, `x² ≠ 0` for some `x ∈ Ȟ^q(F; ℤ/2)` and
  `Ȟⁱ(F; ℤ/2) = 0` for `q < i < 2q`, then `q ∈ {1, 2, 4, 8}`, for every space `F`. These are the
  values of `q` in the classification of the involutions on `Sⁿ × Sᵐ` (Bredon, *Introduction to
  Compact Transformation Groups*, Theorem VII.8.1, p. 410).
-/

@[expose] public section

noncomputable section

open Metric Module MulAction TopComb.Cech TopComb.CechBorel

namespace TopComb.NerveMaps

universe u

/-- **No odd Hopf invariant.** If `q > 0` is even and not `2`, `4` or `8`, no map
`S^{2q-1} → S^q` has odd Hopf invariant. -/
theorem isConeSquareZero {q : ℕ} (hq : Even q) (h₀ : q ≠ 0) (h₂ : q ≠ 2) (h₄ : q ≠ 4)
    (h₈ : q ≠ 8) : IsConeSquareZero q := fun b =>
  let ⟨C, t, i, hi, h⟩ := KTheory.exists_cone_cup_self_eq_zero b hq h₀ h₂ h₄ h₈ rfl
    (finrank_euclideanSpace_fin.trans (two_mul q).symm) finrank_euclideanSpace_fin
  ⟨C, t, i, hi.injective, h⟩

/-- **The degrees of classes with a nonzero square.** Let `F` be a space, `q ≥ 1` and
`Ȟⁱ(F; ℤ/2) = 0` for `q < i < 2q`. If `x² ≠ 0` for some `x ∈ Ȟ^q(F; ℤ/2)`, then `q` is `1`, `2`,
`4` or `8`. -/
theorem mem_of_hasSquare (F : Type u) [TopologicalSpace F] (q : ℕ) (h1 : 1 ≤ q)
    (hF : HasSquare F q) : q ∈ ({1, 2, 4, 8} : Set ℕ) :=
  eq_of_ringCup_self_ne_zero h1 (fun h h2 h4 h8 => isConeSquareZero h (by omega) h2 h4 h8)
    (fun h _ _ _ => nonempty_sphereModel (by obtain ⟨k, hk⟩ := h; omega)) hF

end TopComb.NerveMaps
