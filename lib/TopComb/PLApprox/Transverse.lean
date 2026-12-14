module

public import TopComb.PLApprox.GP

@[expose] public section

/-!
# The Core Lemma: transversality of open simplices on generic points

`TransverseStatement d` is the Core Lemma. It is **proved** as `dense_transverseAt`
(`Results/CoreLemma.lean`, from `CoreLemma.coreLemma_dense`), via the Dilworth-truncation half of
Brakensiek–Gopi–Makam (STOC 2023, Thm 1.16). With
`plApprox_of_transverse : TransverseStatement d → PLApproxStatement r d` (`PLApprox/StrongM.lean`)
it proves the `m`-fold clause of `IsStrongGP`, hence `exists_isGP_isStrongGP_approx`.

Statement. For generic points `p : ι → ℝ^d` (a dense set of `p`, for each finite `U ⊆ ι`), every
family of pairwise distinct sets `L_j ⊆ U` (indexed by any finite type `κ`) with `#L_j ≤ d` whose
open simplices `conv°(p(L_j))` share a point has transverse affine hulls:
`codim ⋂ⱼ aff p(L_j) = ∑ⱼ codim aff p(L_j)`.

It is stated with the lifted points `p̂ u = (p u, 1) ∈ ℝ^{d+1}` and their linear spans
`Vⱼ = span p̂(L_j)` (so `aff p(L_j) = Vⱼ ∩ {last coordinate = 1}`). A common point of the open
simplices is a common point `v` of the open cones `{∑_{L_j} a_u p̂_u : a > 0}`.
Transversality reads `dim ⋂ⱼ Vⱼ + (#κ - 1)(d + 1) ≤ ∑ⱼ #L_j` (the reverse inequality always
holds for generic `p`).

Positivity is necessary: four tetrahedra in `ℝ⁴` sharing an edge have non-transverse affine
hulls, but their open simplices are disjoint. The classical sources (Rourke–Sanderson Ch. 5,
Zeeman Ch. VI, Hudson) state only the pairwise case; the general case, including the mixed case
where every vertex lies in some but not all of the `L_j`, is covered by the Brakensiek–Gopi–Makam
argument.
-/

noncomputable section

open Finset Module

namespace TopComb

namespace PLApprox

variable {d : ℕ}

/-- The families of `U` at `p` meet transversally whenever their open simplices share a point. -/
def TransverseAt {ι : Type} (U : Finset ι) (p : ι → Fin d → ℝ) : Prop :=
  ∀ (κ : Type) [Fintype κ] (L : κ → Finset ι), (∀ j, L j ⊆ U) → Function.Injective L →
    (∀ j, #(L j) ≤ d) →
    (∃ v : Fin (d + 1) → ℝ, ∀ j, ∃ a : ι → ℝ, (∀ u ∈ L j, 0 < a u) ∧
      ∑ u ∈ L j, a u • liftw (p u) 1 = v) →
    (finrank ℝ ↥(⨅ j, Submodule.span ℝ ((fun u => liftw (p u) 1) '' (L j : Set ι))) : ℤ) +
        ((Fintype.card κ : ℤ) - 1) * (d + 1) ≤ ∑ j, (#(L j) : ℤ)

end PLApprox

/-- **The Core Lemma.** For every finite set `U` of indices, the points `p : ι → ℝ^d` at which
all families of distinct simplices on `U` with at most `d` vertices meet transversally whenever
their open simplices share a point are dense. Proved: `dense_transverseAt`
(`Results/CoreLemma.lean`). -/
def TransverseStatement (d : ℕ) : Prop :=
  ∀ (ι : Type) (U : Finset ι), Dense {p : ι → Fin d → ℝ | PLApprox.TransverseAt U p}

@[deprecated (since := "2026-12-13")] alias TransverseInput := TransverseStatement

end TopComb

end
