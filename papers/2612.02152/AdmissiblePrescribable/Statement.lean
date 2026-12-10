module

public import Mathlib

@[expose] public section

/-!
# Theorem 1.3 of arXiv:2612.02152: the definitions a reader must check

This file is the trusted surface of the formalization. It contains every definition that occurs
in the statement of the main theorem (`theorem_1_3` in `AdmissiblePrescribable/Main.lean`) and in
the two literature inputs `OzaydinInput` and `AKSInput`, and nothing else. Section numbers refer
to the blueprint, `docs/blueprint.md`.

Both inputs are proved (`ozaydinInput`, `AKS.aksInput`); `Final.theorem_1_3` in
`Results/Final.lean` is Theorem 1.3 without them.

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

/-! ## §1.2 The action and equivariant maps -/

/-- `𝔖_r` acts on `r`-tuples by `(π • x) i = x (π⁻¹ i)` (Blueprint 1.2). -/
def tupAct {r : ℕ} {α : Type*} (π : Equiv.Perm (Fin r)) (x : Fin r → α) : Fin r → α :=
  fun i => x (π.symm i)

/-- `f` is an `𝔖_r`-map from `X ⊆ E` to `Y ⊆ F` for the actions `actE`, `actF`: it is continuous
on `X`, maps `X` into `Y`, and `f (π • x) = π • f x` for `x ∈ X`. -/
def IsSrMap {r : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (actE : Equiv.Perm (Fin r) → E → E) (actF : Equiv.Perm (Fin r) → F → F)
    (X : Set E) (Y : Set F) (f : E → F) : Prop :=
  ContinuousOn f X ∧ Set.MapsTo f X Y ∧ ∀ π, ∀ x ∈ X, f (actE π x) = actF π (f x)

/-! ## §1.3–1.4 The representation `W_r^{⊕d}` and its unit sphere -/

/-- `W_r^{⊕d}`: the `r`-tuples of vectors in `ℝ^d` with sum zero. -/
def W (r d : ℕ) : Set (Fin r → Fin d → ℝ) :=
  {y | ∑ i, y i = 0}

/-- The unit sphere `S(W_r^{⊕d})` for the Euclidean norm on `(ℝ^d)^r`. -/
def SW (r d : ℕ) : Set (Fin r → Fin d → ℝ) :=
  {y | y ∈ W r d ∧ ∑ i, ∑ j, y i j ^ 2 = 1}

/-! ## §3.1 Supports, deleted products, deleted joins -/

/-- The support `{v | x v ≠ 0}` of a real vector indexed by a finite type. -/
def supp {U : Type*} [Fintype U] (x : U → ℝ) : Finset U :=
  univ.filter (fun v => x v ≠ 0)

/-- The simplex `Δ_N = {x ≥ 0 | ∑ x = 1} ⊆ ℝ^{N+1}`. -/
def Simplex (N : ℕ) : Set (Fin (N + 1) → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1}

/-- The deleted product `X_{N,k} = (sk_k Δ_N)^{×r}_Δ`: `r`-tuples of points of `Δ_N`, each
supported on at most `k + 1` vertices, with pairwise disjoint supports. -/
def X (r N k : ℕ) : Set (Fin r → Fin (N + 1) → ℝ) :=
  {x | (∀ i, x i ∈ Simplex N ∧ (supp (x i)).card ≤ k + 1) ∧
    ∀ i j, i ≠ j → Disjoint (supp (x i)) (supp (x j))}

/-- The `r`-fold deleted join `J_N = (Δ_N)^{*r}_Δ`: the point `t₁x₁ + ⋯ + t_r x_r` is recorded as
`z i = tᵢ xᵢ`. So `z ≥ 0`, the entries sum to `1`, and the `z i` have pairwise disjoint
supports. -/
def J (r N : ℕ) : Set (Fin r → Fin (N + 1) → ℝ) :=
  {z | (∀ i v, 0 ≤ z i v) ∧ ∑ i, ∑ v, z i v = 1 ∧
    ∀ i j, i ≠ j → Disjoint (supp (z i)) (supp (z j))}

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

/-! ## §3.3 Joins -/

/-- The cone `{0} ∪ {c • x | c > 0, x ∈ X}`. -/
def Cone {E : Type*} [AddCommGroup E] [Module ℝ E] (X : Set E) : Set E :=
  {0} ∪ {a | ∃ c : ℝ, 0 < c ∧ ∃ x ∈ X, a = c • x}

/-- The join `X * Y = {(A, B) ∈ Cone X × Cone Y | ω₁ A + ω₂ B = 1}`, where `ω₁ ≡ 1` on `X` and
`ω₂ ≡ 1` on `Y` (Blueprint §3.3). -/
def Join {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    (ω₁ : E₁ → ℝ) (ω₂ : E₂ → ℝ) (X : Set E₁) (Y : Set E₂) : Set (E₁ × E₂) :=
  {p | p.1 ∈ Cone X ∧ p.2 ∈ Cone Y ∧ ω₁ p.1 + ω₂ p.2 = 1}

/-! ## §3.4 The model of `hocolim(G)` and its dimension -/

/-- `k₁ = d₁`, the smallest entry of the dimension tuple. -/
def k1 {r : ℕ} (dd : Fin r → ℕ) : ℕ :=
  ⨅ i, dd i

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

/-! ## The two literature inputs (Blueprint §7.0, §8.0) -/

/-- **(OZ_{r,D})** Özaydin [paper ref. 32, Thm. 4.2]; Volovikov. If `r` is a prime power, there is
no `𝔖_r`-map `(Δ_{(r-1)(D+1)})^{*r}_Δ → S(W_r^{⊕(D+1)})`.

Proved: `ozaydinInput` (`Results/Volovikov.lean`). -/
def OzaydinInput (r D : ℕ) : Prop :=
  IsPrimePow r → ¬ ∃ f : (Fin r → Fin ((r - 1) * (D + 1) + 1) → ℝ) → (Fin r → Fin (D + 1) → ℝ),
    IsSrMap tupAct tupAct (J r ((r - 1) * (D + 1))) (SW r (D + 1)) f

/-- The geometric realization of a collection `K` of faces on a finite vertex set `U`:
probability vectors on `U` whose support is a face. -/
def Realization {U : Type*} [Fintype U] (K : Set (Finset U)) : Set (U → ℝ) :=
  {p | (∀ u, 0 ≤ p u) ∧ ∑ u, p u = 1 ∧ supp p ∈ K}

/-- **(AKS_r)** Avvakumov–Karasev–Skopenkov, arXiv:1908.08731, Thm. 2.2. If `r ≥ 2` is not a
prime power, then every finite simplicial complex with a free `𝔖_r`-action admits an `𝔖_r`-map to
`(ℝ²)^r` minus the diagonal. The complex is a set `K` of nonempty faces closed under nonempty
subsets and under the action; freeness means that only `π = 1` maps a face onto itself.

The hypothesis `2 ≤ r` is needed: `1` is not a prime power, a point is a free `𝔖_1`-complex, and
`(ℝ²)^1` minus the diagonal is empty, so without it `AKSInput 1` would be false.

Proved: `AKS.aksInput` (`AKS/General.lean`). -/
def AKSInput (r : ℕ) : Prop :=
  2 ≤ r → ¬ IsPrimePow r → ∀ (U : Type) [Fintype U] [MulAction (Equiv.Perm (Fin r)) U]
    (K : Set (Finset U)),
    (∀ c ∈ K, c.Nonempty) →
    (∀ c ∈ K, ∀ c' : Finset U, c' ⊆ c → c'.Nonempty → c' ∈ K) →
    (∀ (π : Equiv.Perm (Fin r)), ∀ c ∈ K, c.map ⟨(π • ·), MulAction.injective π⟩ ∈ K) →
    (∀ (π : Equiv.Perm (Fin r)), ∀ c ∈ K, c.map ⟨(π • ·), MulAction.injective π⟩ = c → π = 1) →
    ∃ f : (U → ℝ) → (Fin r → Fin 2 → ℝ),
      IsSrMap (fun π p u => p (π⁻¹ • u)) tupAct (Realization K) {y | ¬ ∀ i j, y i = y j} f

end AdmissiblePrescribable

end
