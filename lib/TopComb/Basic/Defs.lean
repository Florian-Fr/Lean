module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

/-!
# Basic definitions: the action on tuples, equivariant maps, supports, simplices, joins

The definitions on which the library's equivariant topology is built, and the statements of two
literature inputs. They were the general part of the trusted surface `Statement.lean` of the
formalization of arXiv:2612.02152 (`papers/2612.02152`); its Theorem 1.3 objects (the poset `Q`,
the order complex `Y`, the model `Hocolim` of `hocolim(G)`, its action and its dimension) stay in
that file. Section numbers refer to the blueprint of that formalization,
`papers/2612.02152/docs/blueprint.md`.

All spaces are subsets of finite-dimensional real vector spaces (functions on finite types) with
the subspace topology. An `𝔖_r`-map between such subsets is a function on the ambient space that
is continuous on the domain, maps the domain into the target, and is equivariant on the domain
(`IsSrMap`). This is equivalent to a continuous equivariant map between the subspaces.

Conventions:
* `Fin (N + 1)` is the vertex set `{0, …, N}` of the simplex `Δ_N`;
* `𝔖_r = Equiv.Perm (Fin r)` acts on `r`-tuples by `(π • x) i = x (π⁻¹ i)` (`tupAct`).

Both inputs are proved: `not_exists_srMap_of_isPrimePow` (`Volovikov/Ozaydin.lean`) and
`AKS.exists_srMap_offDiag_of_not_isPrimePow` (`AKS/General.lean`).
-/

noncomputable section

open Finset

namespace TopComb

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

/-! ## §3.3 Joins -/

/-- The cone `{0} ∪ {c • x | c > 0, x ∈ X}`. -/
def Cone {E : Type*} [AddCommGroup E] [Module ℝ E] (X : Set E) : Set E :=
  {0} ∪ {a | ∃ c : ℝ, 0 < c ∧ ∃ x ∈ X, a = c • x}

/-- The join `X * Y = {(A, B) ∈ Cone X × Cone Y | ω₁ A + ω₂ B = 1}`, where `ω₁ ≡ 1` on `X` and
`ω₂ ≡ 1` on `Y` (Blueprint §3.3). -/
def Join {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    (ω₁ : E₁ → ℝ) (ω₂ : E₂ → ℝ) (X : Set E₁) (Y : Set E₂) : Set (E₁ × E₂) :=
  {p | p.1 ∈ Cone X ∧ p.2 ∈ Cone Y ∧ ω₁ p.1 + ω₂ p.2 = 1}

/-! ## The smallest entry of a dimension tuple

Used for the deleted product `X_{N,k₁}` in the paper's model of `hocolim(G)`. -/

/-- `k₁ = d₁`, the smallest entry of the dimension tuple. -/
def k1 {r : ℕ} (dd : Fin r → ℕ) : ℕ :=
  ⨅ i, dd i

/-! ## The two literature inputs (Blueprint §7.0, §8.0) -/

/-- **(OZ_{r,D})** Özaydin [paper ref. 32, Thm. 4.2]; Volovikov. If `r` is a prime power, there is
no `𝔖_r`-map `(Δ_{(r-1)(D+1)})^{*r}_Δ → S(W_r^{⊕(D+1)})`.

Proved: `not_exists_srMap_of_isPrimePow` (`Volovikov/Ozaydin.lean`). -/
def OzaydinStatement (r D : ℕ) : Prop :=
  IsPrimePow r → ¬ ∃ f : (Fin r → Fin ((r - 1) * (D + 1) + 1) → ℝ) → (Fin r → Fin (D + 1) → ℝ),
    IsSrMap tupAct tupAct (J r ((r - 1) * (D + 1))) (SW r (D + 1)) f

@[deprecated (since := "2026-12-13")] alias OzaydinInput := OzaydinStatement

/-- The geometric realization of a collection `K` of faces on a finite vertex set `U`:
probability vectors on `U` whose support is a face. -/
def Realization {U : Type*} [Fintype U] (K : Set (Finset U)) : Set (U → ℝ) :=
  {p | (∀ u, 0 ≤ p u) ∧ ∑ u, p u = 1 ∧ supp p ∈ K}

/-- **(AKS_r)** Avvakumov–Karasev–Skopenkov, arXiv:1908.08731, Thm. 2.2. If `r ≥ 2` is not a
prime power, then every finite simplicial complex with a free `𝔖_r`-action admits an `𝔖_r`-map to
`(ℝ²)^r` minus the diagonal. The complex is a set `K` of nonempty faces closed under nonempty
subsets and under the action; freeness means that only `π = 1` maps a face onto itself.

The hypothesis `2 ≤ r` is needed: `1` is not a prime power, a point is a free `𝔖_1`-complex, and
`(ℝ²)^1` minus the diagonal is empty, so without it `AKSStatement 1` would be false.

Proved: `AKS.exists_srMap_offDiag_of_not_isPrimePow` (`AKS/General.lean`). -/
def AKSStatement (r : ℕ) : Prop :=
  2 ≤ r → ¬ IsPrimePow r → ∀ (U : Type) [Fintype U] [MulAction (Equiv.Perm (Fin r)) U]
    (K : Set (Finset U)),
    (∀ c ∈ K, c.Nonempty) →
    (∀ c ∈ K, ∀ c' : Finset U, c' ⊆ c → c'.Nonempty → c' ∈ K) →
    (∀ (π : Equiv.Perm (Fin r)), ∀ c ∈ K, c.map ⟨(π • ·), MulAction.injective π⟩ ∈ K) →
    (∀ (π : Equiv.Perm (Fin r)), ∀ c ∈ K, c.map ⟨(π • ·), MulAction.injective π⟩ = c → π = 1) →
    ∃ f : (U → ℝ) → (Fin r → Fin 2 → ℝ),
      IsSrMap (fun π p u => p (π⁻¹ • u)) tupAct (Realization K) {y | ¬ ∀ i j, y i = y j} f

@[deprecated (since := "2026-12-13")] alias AKSInput := AKSStatement

end TopComb

end
