module

public import TopComb.Cech.BorelFormulaElementary.Spheres

/-!
# Chapter III, Section 10: Borel's formula for elementary abelian `p`-groups

Bredon, *Introduction to Compact Transformation Groups*, the remark after Theorem 10.12 (p. 165):
if `G = (ℤ_p)ᵏ` acts on a mod `p` cohomology `n`-sphere `X`, then

`n − r(G) = ∑_H (r(H) − r(G))`,

where `H` ranges over the subgroups of index `p` and `X^H` is a mod `p` cohomology `r(H)`-sphere.

* `remark_III_10_12_elementary`: `G = (ℤ_p)ᵏ`, written `Fin k → Multiplicative (ZMod p)`;
* `remark_III_10_12_elementary_of_pow_eq_one`: `G` a finite commutative group with `g ^ p = 1` for
  all `g`;
* `remark_III_10_12_elementary_disk`: the formula for a mod `p` cohomology `n`-disk `(X, A)`.

Conventions as for Theorem III.7.11: `X` is a paracompact Hausdorff finitistic space
(`TopComb.Cech.Finitistic`) and the cohomology is Čech cohomology with coefficients `𝔽_p`. The
integers `r(H)` form a function `r : Subgroup G → ℤ` such that `X^H` is empty and `r(H) = -1`, or
`X^H` is a mod `p` Čech cohomology `r(H)`-sphere. The set of the subgroups of index `p` is a
`Finset` with this membership condition; for `k = 0` it is empty, and `X^G = X`.
-/

@[expose] public section

noncomputable section

open MulAction TopComb TopComb.Cech
open scoped Pointwise

namespace CompactTransformationGroups

universe u

variable {p : ℕ} [Fact p.Prime] {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]

/-- **Borel's formula for elementary abelian `p`-groups** (the remark after Theorem III.10.12,
p. 165), for a finite commutative group `G` with `g ^ p = 1` for all `g`: if `X` is a mod `p` Čech
cohomology `n`-sphere, there are integers `r(H)` such that `X^H` is empty and `r(H) = -1`, or `X^H`
is a mod `p` Čech cohomology `r(H)`-sphere, for every subgroup `H`; `r(H) ≤ n`, the differences
`n − r(H)` are even if `p` is odd, and `n − r(G) = ∑_H (r(H) − r(G))`, the sum over the subgroups
`H` of index `p`. -/
theorem remark_III_10_12_elementary_of_pow_eq_one {G : Type} [CommGroup G] [Finite G]
    [MulAction G X] [ContinuousConstSMul G X] (hexp : ∀ g : G, g ^ p = 1) (hX : Finitistic X)
    {n : ℕ} (hS : IsModCohomologySphere p X n) :
    ∃ r : Subgroup G → ℤ,
      (∀ H : Subgroup G, (IsEmpty (fixedPoints H X) ∧ r H = -1) ∨
        ∃ m : ℕ, r H = m ∧ IsModCohomologySphere p (fixedPoints H X) m) ∧
      (∀ H, r H ≤ n) ∧ (p ≠ 2 → ∀ H, Even ((n : ℤ) - r H)) ∧
      ∀ 𝓗 : Finset (Subgroup G), (∀ H, H ∈ 𝓗 ↔ H.index = p) →
        (n : ℤ) - r ⊤ = ∑ H ∈ 𝓗, (r H - r ⊤) :=
  let ⟨r, hr, hn, he⟩ := exists_isFixedSphereDimension hX hS hexp
  ⟨r, hr, fun H => (hn H).2, he, fun 𝓗 h𝓗 => borel_formula_sphere hX hS hexp hr 𝓗 h𝓗⟩

/-- **Borel's formula for `(ℤ_p)ᵏ`** (the remark after Theorem III.10.12, p. 165): if `(ℤ_p)ᵏ`
acts on a paracompact Hausdorff finitistic space `X` which is a mod `p` Čech cohomology `n`-sphere,
there are integers `r(H)` such that `X^H` is empty and `r(H) = -1`, or `X^H` is a mod `p` Čech
cohomology `r(H)`-sphere, for every subgroup `H`; `r(H) ≤ n`, the differences `n − r(H)` are even if
`p` is odd, and `n − r(G) = ∑_H (r(H) − r(G))`, the sum over the subgroups `H` of index `p`. -/
theorem remark_III_10_12_elementary {k : ℕ} [MulAction (Fin k → Multiplicative (ZMod p)) X]
    [ContinuousConstSMul (Fin k → Multiplicative (ZMod p)) X] (hX : Finitistic X)
    {n : ℕ} (hS : IsModCohomologySphere p X n) :
    ∃ r : Subgroup (Fin k → Multiplicative (ZMod p)) → ℤ,
      (∀ H : Subgroup (Fin k → Multiplicative (ZMod p)),
        (IsEmpty (fixedPoints H X) ∧ r H = -1) ∨
          ∃ m : ℕ, r H = m ∧ IsModCohomologySphere p (fixedPoints H X) m) ∧
      (∀ H, r H ≤ n) ∧ (p ≠ 2 → ∀ H, Even ((n : ℤ) - r H)) ∧
      ∀ 𝓗 : Finset (Subgroup (Fin k → Multiplicative (ZMod p))), (∀ H, H ∈ 𝓗 ↔ H.index = p) →
        (n : ℤ) - r ⊤ = ∑ H ∈ 𝓗, (r H - r ⊤) :=
  remark_III_10_12_elementary_of_pow_eq_one (fun g => funext fun i => by
    rw [Pi.pow_apply, Pi.one_apply, ← toAdd_eq_zero, toAdd_pow, nsmul_eq_mul, CharP.cast_eq_zero,
      zero_mul]) hX hS

/-- **Borel's formula for elementary abelian `p`-groups acting on disks** (the remark after Theorem
III.10.12, p. 165, for a pair): if `A` is closed and invariant and `(X, A)` is a mod `p` Čech
cohomology `n`-disk, then `(X^H, A ∩ X^H)` is a mod `p` Čech cohomology `r(H)`-disk for every
subgroup `H`, with `r(H) ≤ n` and `n − r(H)` even if `p` is odd, and
`n − r(G) = ∑_H (r(H) − r(G))`, the sum over the subgroups `H` of index `p`. -/
theorem remark_III_10_12_elementary_disk {G : Type} [CommGroup G] [Finite G] [MulAction G X]
    [ContinuousConstSMul G X] (hexp : ∀ g : G, g ^ p = 1) (hX : Finitistic X) {A : Set X}
    (hA : IsClosed A) (hA' : ∀ g : G, g • A ⊆ A) {n : ℕ} (hD : IsModCohomologyDisk p X A n) :
    ∃ r : Subgroup G → ℕ,
      (∀ H : Subgroup G, IsModCohomologyDisk p (fixedPoints H X) (Subtype.val ⁻¹' A) (r H) ∧
        r H ≤ n ∧ (p ≠ 2 → Even (n - r H))) ∧
      ∀ 𝓗 : Finset (Subgroup G), (∀ H, H ∈ 𝓗 ↔ H.index = p) →
        (n : ℤ) - r ⊤ = ∑ H ∈ 𝓗, ((r H : ℤ) - r ⊤) :=
  exists_borel_formula_disk hX hA hA' hD hexp

end CompactTransformationGroups
