module

public import TopComb.Basic.Defs

@[expose] public section

/-!
# Theorem 1.3 of arXiv:2612.02152: the definitions a reader must check

This file and `TopComb/Basic/Defs.lean` of the library `lib/` are the trusted surface of the
formalization. Together they contain every definition that occurs in the statement of the main
theorem (`theorem_1_3` in `AdmissiblePrescribable/Main.lean`) and in the two literature inputs
`OzaydinStatement` and `AKSStatement`, and nothing else. The library file has the general
definitions (the action `tupAct`, `𝔖_r`-maps `IsSrMap`, `W`, `SW`, `supp`, the simplex, the deleted
product `X`, the deleted join `J`, `Cone`, `Join`, `k1`, `Realization` and the two inputs); this
file has the objects of Theorem 1.3 (the poset `Q`, the order complex `Y`, the model `Hocolim` of
`hocolim(G)`, its action `hAct` and its dimension `cellDim`). Section numbers refer to the
blueprint, `docs/blueprint.md`.

Both inputs are proved (`not_exists_srMap_of_isPrimePow`,
`AKS.exists_srMap_offDiag_of_not_isPrimePow`); `Final.theorem_1_3` in `Results/Final.lean` is
Theorem 1.3 without them.

All spaces are subsets of finite-dimensional real vector spaces (functions on finite types) with
the subspace topology. An `𝔖_r`-map between such subsets is a function on the ambient space that
is continuous on the domain, maps the domain into the target, and is equivariant on the domain
(`IsSrMap`). This is equivalent to a continuous equivariant map between the subspaces.

Conventions:
* `Fin (N + 1)` is the vertex set `{0, …, N}` of the simplex `Δ_N`;
* `𝔖_r = Equiv.Perm (Fin r)` acts on `r`-tuples by `(π • x) i = x (π⁻¹ i)` (`tupAct`);
* the poset `Q` of [paper, Def. 3.3] is encoded literally, with values shifted to start at `0`:
  `φ : Fin r → Fin (r + 1)` with `φ i = j` meaning the paper's `φ(i) = j + 1`.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable
open TopComb

/-! ## §3.2 The poset `Q` of [paper, Def. 3.2–3.3] -/

/-- `φ₀` of [paper, Def. 3.3], shifted to start at `0`: `phi0 dd i` is the number of distinct
values of `dd` that are smaller than `dd i`. -/
def phi0 {r : ℕ} (dd : Fin r → ℕ) (i : Fin r) : Fin (r + 1) :=
  ⟨((univ.image dd).filter (· < dd i)).card,
    Nat.lt_succ_of_le ((card_filter_le _ _).trans (card_image_le.trans (by simp)))⟩

/-- The order of [paper, Def. 3.2]: `φ ⪯ ψ` iff `ψ i ≤ φ i` for all `i`. -/
def Pre {r : ℕ} (φ ψ : Fin r → Fin (r + 1)) : Prop :=
  ∀ i, ψ i ≤ φ i

/-- `P = {φ | ∃ σ, σ • φ₀ ⪯ φ}`. -/
def P {r : ℕ} (dd : Fin r → ℕ) : Set (Fin r → Fin (r + 1)) :=
  {φ | ∃ σ : Equiv.Perm (Fin r), Pre (tupAct σ (phi0 dd)) φ}

/-- `Q = {φ ∈ P | im φ ⊆ {1, 2}}` (values `0, 1` after the shift). -/
def Q {r : ℕ} (dd : Fin r → ℕ) : Set (Fin r → Fin (r + 1)) :=
  {φ | φ ∈ P dd ∧ ∀ i, (φ i : ℕ) ≤ 1}

/-- The maximum `1̂ ≡ 1` of `Q` (the constant `0` after the shift). -/
def top {r : ℕ} : Fin r → Fin (r + 1) :=
  fun _ => 0

/-- `Q_{≺1̂} = Q ∖ {1̂}`. -/
def Qlt {r : ℕ} (dd : Fin r → ℕ) : Set (Fin r → Fin (r + 1)) :=
  {φ | φ ∈ Q dd ∧ φ ≠ top}

/-- The order complex `Y = |Δ(Q_{≺1̂})|`, as probability vectors on `Fin r → Fin (r + 1)` that are
supported on a chain of `Q_{≺1̂}`. -/
def Y {r : ℕ} (dd : Fin r → ℕ) : Set ((Fin r → Fin (r + 1)) → ℝ) :=
  {y | (∀ φ, 0 ≤ y φ) ∧ (∀ φ, y φ ≠ 0 → φ ∈ Qlt dd) ∧ ∑ φ, y φ = 1 ∧
    ∀ φ ψ, y φ ≠ 0 → y ψ ≠ 0 → Pre φ ψ ∨ Pre ψ φ}

/-- The action on `ℝ^{Q}`: `(σ • y) φ = y (σ⁻¹ • φ)`. -/
def qAct {r : ℕ} (π : Equiv.Perm (Fin r)) (y : (Fin r → Fin (r + 1)) → ℝ) :
    (Fin r → Fin (r + 1)) → ℝ :=
  fun φ => y (tupAct π.symm φ)

/-! ## §3.4 The model of `hocolim(G)` and its dimension -/

/-- `ω₁(A) = (1/r) ∑ A`, which is `1` on `X_{N,k}`. -/
def omega1 {r N : ℕ} (A : Fin r → Fin (N + 1) → ℝ) : ℝ :=
  (∑ i, ∑ v, A i v) / r

/-- `ω₂(B) = ∑ B`, which is `1` on `Y`. -/
def omega2 {r : ℕ} (B : (Fin r → Fin (r + 1)) → ℝ) : ℝ :=
  ∑ φ, B φ

/-- The model `𝓗 = G(1̂) * |Δ(Q_{≺1̂})| = X_{N,k₁} * Y` of `hocolim(G)` (Blueprint D1, §3.4). -/
def Hocolim (r N : ℕ) (dd : Fin r → ℕ) :
    Set ((Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ)) :=
  Join omega1 omega2 (X r N (k1 dd)) (Y dd)

/-- The diagonal action on the ambient space of `Hocolim`. -/
def hAct {r N : ℕ} (π : Equiv.Perm (Fin r))
    (p : (Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ)) :
    (Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ) :=
  (tupAct π p.1, qAct π p.2)

open Classical in
/-- Dimension of the cell structure of `X_{N,k}`: the maximum of `∑ᵢ (|σᵢ| - 1)` over product
cells `σ₁ × ⋯ × σ_r` with pairwise disjoint nonempty `σᵢ`, `|σᵢ| ≤ k + 1`; `-1` if there is none. -/
def dimX (r N k : ℕ) : ℤ :=
  let cells := (univ : Finset (Fin r → Finset (Fin (N + 1)))).filter fun σ =>
    (∀ i, (σ i).Nonempty ∧ (σ i).card ≤ k + 1) ∧ ∀ i j, i ≠ j → Disjoint (σ i) (σ j)
  if h : cells.Nonempty then cells.sup' h (fun σ => ∑ i, (((σ i).card : ℤ) - 1)) else -1

open Classical in
/-- Dimension of the order complex `Δ(Q_{≺1̂})`: the maximum of `|τ| - 1` over nonempty chains
`τ`; `-1` if there is none. -/
def dimY {r : ℕ} (dd : Fin r → ℕ) : ℤ :=
  let chains := (univ : Finset (Finset (Fin r → Fin (r + 1)))).filter fun τ =>
    τ.Nonempty ∧ (∀ φ ∈ τ, φ ∈ Qlt dd) ∧ ∀ φ ∈ τ, ∀ ψ ∈ τ, Pre φ ψ ∨ Pre ψ φ
  if h : chains.Nonempty then chains.sup' h (fun τ => (τ.card : ℤ) - 1) else -1

/-- `dim 𝓗`: the dimension of the join cell structure, `dim X + dim Y + 1` (Blueprint D5). -/
def cellDim (r N : ℕ) (dd : Fin r → ℕ) : ℤ :=
  dimX r N (k1 dd) + dimY dd + 1

end AdmissiblePrescribable

end
