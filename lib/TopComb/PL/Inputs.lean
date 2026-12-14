module

public import TopComb.PL.Coboundary
public import TopComb.PL.Intersection
public import TopComb.PL.StrongGP

@[expose] public section

/-!
# The codimension-2 inputs from the literature

| Name | Source | Used in |
|---|---|---|
| `PLApproxStatement r d` | general position for PL maps (Rourke–Sanderson, Ch. 5; Zeeman) | 7.1 (⇒), 7.1 (⇐) |
| `ObstructionStatement r d` | tom Dieck, *Transformation Groups*, II.3.10, with MW14 Lem. 41(b) | 7.1 (⇐) |

Both inputs are proved: `exists_isGP_isStrongGP_approx` (`Results/CoreLemma.lean`) and
`isEqCoboundary_phi_of_exists_srMap` (`Obstruction/Input.lean`). So the final results
(`Results/Final.lean`) do not take them as hypotheses; the only input those still take is
`MWPosInput` (`Prescribable/Inputs.lean`).

The inputs are stated with the general-position notion `IsGP` of `PL/Intersection.lean`,
which lists the consequences of general position that [paper, §§5–7] use for intersection numbers.
`PLApproxStatement` also gives strong general position `IsStrongGP` (`PL/StrongGP.lean`): the
multiple-point sets have the expected dimension, as in the paper's notion of general position.
-/

noncomputable section

open Finset Topology

namespace TopComb

/-- **General-position approximation** (standard PL topology: Rourke–Sanderson,
*Introduction to PL topology*, Ch. 5; Zeeman's notes; [paper, proof of Thm. 7.1]).

Let `r ≥ 2` and `dᵢ ≤ d`. Every continuous `f : |K| → ℝ^d` is uniformly approximated by
general-position PL maps in the sense of `IsGP K dd`.

The standard argument: take a fine subdivision of `K` and move the images of its vertices
slightly into general position. The resulting simplexwise-affine map is PL and within `ε` of
`f`. Its `r`-fold coincidences on cells of `Π_r^{d₁,…,d_r}(K)` of dimension `< (r-1)d` are
empty, and those of dimension `(r-1)d` are isolated transverse points interior to top simplices
of the subdivision.
The bound `dᵢ ≤ d` makes each factor `σᵢ` (of dimension `≤ d`) embed generically, so
transversality is possible. Generic vertex images also put all multiple-point sets in the expected
dimension (`IsStrongGP`): for simplices `ρ₁, …, ρ_m` of the subdivision, the pairwise distinct
`m`-tuples `zⱼ ∈ ρⱼ` with a common image form a polyhedron of dimension
`≤ ∑ dim ρⱼ - (m - 1) d`; a face of `K` is a finite union of such simplices.

**Proved**: `exists_isGP_isStrongGP_approx` (`Results/CoreLemma.lean`), by `plApprox_of_transverse`
(`PLApprox/StrongM.lean`) from the Core Lemma `dense_transverseAt`, whose proof follows the upper
bound of Brakensiek–Gopi–Makam [arXiv:2206.05256, Thm. 1.16]. Without the Core Lemma,
`plApprox_isGP` and `plApprox_isGP_strongGP2` prove it up to the `m`-fold clauses (`m ≥ 3`) of
`IsStrongGP`. -/
def PLApproxStatement (r d : ℕ) : Prop :=
  ∀ dd : Fin r → ℕ, 2 ≤ r → (∀ i, dd i ≤ d) →
    ∀ (N : ℕ) (K : Cx N) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ), ContinuousOn f K.space →
      ∀ ε : ℝ, 0 < ε → ∃ g : (Fin (N + 1) → ℝ) → Fin d → ℝ,
        IsGP K dd g ∧ IsStrongGP K g ∧ ∀ x ∈ K.space, ‖g x - f x‖ < ε

@[deprecated (since := "2026-12-13")] alias PLApproxInput := PLApproxStatement

/-- **Equivariant obstruction theory** (tom Dieck, *Transformation Groups*, Thm. II.3.10), with the
identification of the obstruction cocycle by intersection numbers [MW14, Lem. 41(b)];
[paper, proof of Thm. 7.1, (⇐)].

Let `r, d ≥ 2`, `dᵢ ≤ d` and `∑ dᵢ = (r-1)d`. If there is an `𝔖_r`-map
`Π_r^{d₁,…,d_r}(K) → S(W_r^{⊕d})`, then for every general-position PL map `f : |K| → ℝ^d`,
`[φ_f] = 0 ∈ H^{(r-1)d}_{𝔖_r}(Π_r^{d₁,…,d_r}(K); ±ℤ)`, i.e. `φ_f = δ c` for an equivariant
`((r-1)d - 1)`-cochain `c`.

The standard argument: `Π = Π_r^{d₁,…,d_r}(K)` is a free `𝔖_r`-CW complex of dimension `(r-1)d`, and
`S(W_r^{⊕d})` is a `((r-1)d - 2)`-connected sphere of dimension `(r-1)d - 1`. The test map
`(x₁, …, x_r) ↦ proj_{W}(f x₁, …, f x_r)` misses `0` on the `((r-1)d - 1)`-skeleton (the
lower-dimensional clause of `IsGP`). Its obstruction cocycle evaluates on a top cell `μ` to the
local degree at the zeros in `μ`. By transversality these are the signs `localSign` up to one
global sign fixed by orientation conventions (see `PL/Intersection.lean`). It vanishes in
equivariant cohomology iff the map extends over `Π`, which it does up to homotopy as soon as some
`𝔖_r`-map `Π → S(W_r^{⊕d})` exists.

**Proved**: `isEqCoboundary_phi_of_exists_srMap` (`Obstruction/Input.lean`). -/
def ObstructionStatement (r d : ℕ) : Prop :=
  ∀ dd : Fin r → ℕ, 2 ≤ r → 2 ≤ d → (∀ i, dd i ≤ d) → ∑ i, dd i = (r - 1) * d →
    ∀ (N : ℕ) (K : Cx N),
      (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) →
      ∀ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsGP K dd f →
        IsEqCoboundary K dd d ((r - 1) * d - 1) (phi K dd f)

@[deprecated (since := "2026-12-13")] alias ObstructionInput := ObstructionStatement

end TopComb

end
