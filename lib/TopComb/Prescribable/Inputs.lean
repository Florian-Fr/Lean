module

public import TopComb.Prescribable.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.Instances.Real.Lemmas
public import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead

@[expose] public section

/-!
# Inputs from the literature

Results that the paper cites and does not prove are stated as `Prop`s and enter theorems as
explicit hypotheses, never as `axiom`s. This file collects those used by the Section 4, 8 and 9
results; `OzaydinStatement` and `AKSStatement` (used by Theorem 1.3) live in `Statement.lean`, and
the codimension-2 inputs `PLApproxStatement` and `ObstructionStatement` in `PL/Inputs.lean`.

| Name | Source | Used in |
|---|---|---|
| `MWPosInput r d` | Skopenkov 2017 Thm 4.1 (`E₀ = ∅`, `E₁ = Π`), case `∑ dᵢ > (r-1)d` (= paper Thm 4.3, ⇐, in that case) | `MWInput` (`mwInput_of_parts`), hence 4.2, 4.3, 1.2(ii.a), 1.4(a), 1.6(a), 8.4 (codim 3) |
| `PerlesSigronStatement n` | Perles–Sigron 2014 (strong general position exists); proved (`exists_strongGenPos`) | 4.1 |
| `PorStatement r d` | Pór 2018 Thm 1.6 (= paper Thm 9.1, first sentence); proved (`exists_dense_occurs_of_colorful`) | 9.2 = 1.8 |
| `OzaydinCyclicStatement r d` | Özaydin 1987 Thm 4.2, cyclic form, as quoted in [paper, §9.1]; Euler class (see docstring); proved (`exists_cyclic_equivariant_map_of_not_prime`) | 9.8 |
| `VolovikovStatement r D` | Volovikov 1996 (fixed-point-free `(ℤ/p)^α`-spheres); proved (`Volovikov.not_equivariant_of_isNConnected`) | 8.4 |

For each input the docstring records how the Lean shape relates to the cited statement.

All of these inputs are proved, and so are those of `Statement.lean` and `PL/Inputs.lean`
(`not_exists_srMap_of_isPrimePow`, `AKS.exists_srMap_offDiag_of_not_isPrimePow`,
`exists_isGP_isStrongGP_approx`, `isEqCoboundary_phi_of_exists_srMap`). `MWPosInput` is proved by
`TopComb.mwPosInput` (`MW/Main/LMLFinal.lean`, the MWPos program), so the final results
(`Results/Final.lean`, `MWPos/LMLFinal.lean`) are unconditional; the forms of Theorems 4.3, 1.6 (a),
1.4 (a), 1.2 (ii.a) and of `Final.mwInput` that take `MWPosInput` as a hypothesis are kept as
`*_of_mwPosInput`.

`MWInput r d`, the whole "if" direction of [paper, Thm. 4.3], is defined here too, but it is a
theorem from `MWPosInput`: `mwInput_of_parts` proves it from `MWPosInput`, the codimension-2
inputs and `GlobalDisjunctionStmt3` (see its docstring), `Final.mwInput_of_mwPosInput` from
`MWPosInput` alone, and `Final.mwInput` unconditionally.
-/

noncomputable section

open Finset

namespace TopComb

variable {r : ℕ}

/-! ## Maps of complexes without `r`-fold coincidences -/

/-- `f : |K| → ℝ^d` maps no `r` pairwise disjoint faces `σ₁, …, σ_r` of `K` with
`dim σᵢ ≤ dᵢ` to sets with a common point: `f(σ₁) ∩ ⋯ ∩ f(σ_r) = ∅`. -/
def NoCoincidence {N d : ℕ} (K : Cx N) (dd : Fin r → ℕ) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) :
    Prop :=
  ∀ σ : Fin r → Finset (Fin (N + 1)), DisjFaces dd σ → (∀ i, σ i ∈ K.faces) → ¬ ImagesMeet f σ

/-! ## Mabillard–Wagner: sufficiency of the deleted product criterion in codimension ≥ 3 -/

/-- **(MW_{r,d})** [paper, Thm. 4.3, "if" direction], as a statement. Let `r ≥ 2`, `d ≥ 2` and
`2 ≤ dᵢ ≤ (rd - 3)/(r + 1)`. For every finite simplicial complex `K` (here: a subcomplex of some
`Δ_N`, see `Cx`), an `𝔖_r`-map `Π_r^{d₁,…,d_r}(K) → S(W_r^{⊕d})` yields a continuous
`f : |K| → ℝ^d` with `f(σ₁) ∩ ⋯ ∩ f(σ_r) = ∅` for all pairwise disjoint faces `σᵢ` of `K` with
`dim σᵢ ≤ dᵢ`.

The bound `dᵢ ≤ (rd - 3)/(r + 1)` is written `(r + 1) dᵢ + 3 ≤ r d`. The converse ("only if")
direction of Theorem 4.3 is proved, not assumed (`exists_srMap_of_noCoincidence`).

The paper takes this from Mabillard–Wagner and Skopenkov. Here it is **not an input**:
`mwInput_of_parts` (`Results/MWSplit.lean`) proves it from `MWPosInput` (the case
`∑ dᵢ > (r - 1)d`), the codimension-2 inputs `PLApproxStatement`, `ObstructionStatement` and
`DifferenceCochainStatement`, and `GlobalDisjunctionStmt3`, the paper's own Theorem 6.1 for
`dᵢ ≤ d - 3`. All of these are proved (`MWPosInput` by `TopComb.mwPosInput`), so `Final.mwInput`
(`MWPos/LMLFinal.lean`) proves `MWInput` unconditionally. Results stated with
`(mw : MWInput r d)` take it as a hypothesis, which `Final.mwInput` discharges. -/
def MWInput (r d : ℕ) : Prop :=
  ∀ dd : Fin r → ℕ, 2 ≤ r → 2 ≤ d → (∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) →
    ∀ (N : ℕ) (K : Cx N),
      (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) →
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f

/-- **(MW⁺_{r,d})** Skopenkov, *Eliminating higher-multiplicity intersections in the metastable
dimension range* [arXiv:1704.00143v5, Thm. 4.1], with `E₀ = ∅` and `E₁ = Π_r^{d₁,…,d_r}(K)`, applied
to the `k`-complex `sk_k(K)`, `k = max dᵢ`, in the case `∑ dᵢ > (r - 1)d`: `MWInput` for the
dimension vectors whose generic `r`-fold intersections `f(σ₁) ∩ ⋯ ∩ f(σ_r)` have positive
dimension `∑ dᵢ - (r - 1)d`. This is the only Mabillard–Wagner citation. It is proved by
`TopComb.mwPosInput` (`MW/Main/LMLFinal.lean`, the MWPos program, from LML(k) for every `k`).

Skopenkov's Theorem 4.1 asks that `E₁` be a `𝔖_r`-invariant union of products `σ₁ × ⋯ × σ_r` of
pairwise disjoint simplices, which `Π_r^{d₁,…,d_r}(K)` is, and that `rd ≥ (r + 1)k + 3`. The map it
gives on `sk_k(K)` extends over `K` because the target is `ℝ^d`. Skopenkov's Theorem 1.4 and
Mabillard–Wagner [*Eliminating higher-multiplicity intersections, II*, arXiv:1601.00876, Thm. 2]
are about the whole deleted product `K^{×r}_Δ`, so they are not this statement; Skopenkov derives
his Theorem 1.4 from Theorem 4.1 with `E₁ = K^{×r}_Δ`.

The other cases of `MWInput` do not need Mabillard–Wagner: for
`∑ dᵢ < (r - 1)d` a general-position map has no `r`-fold coincidences, and for
`∑ dᵢ = (r - 1)d` the statement is a case of the paper's own Theorem 1.6 (b), in codimension
`≥ 3`. `mwInput_of_parts` (`Results/MWSplit.lean`) assembles `MWInput` from this input, the
codimension-2 inputs and `GlobalDisjunctionStmt3`. -/
def MWPosInput (r d : ℕ) : Prop :=
  ∀ dd : Fin r → ℕ, 2 ≤ r → 2 ≤ d → (∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) →
    (r - 1) * d < ∑ i, dd i →
    ∀ (N : ℕ) (K : Cx N),
      (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) →
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f

/-- `MWPosInput` is weaker than `MWInput`. -/
theorem MWInput.mwPosInput {d : ℕ} (mw : MWInput r d) : MWPosInput r d :=
  fun dd hr hd hdd _ N K hg => mw dd hr hd hdd N K hg

/-! ## Perles–Sigron: strong general position -/

open scoped Classical in
/-- The codimension of an affine subspace `A` of `ℝ^n`, with the convention of Perles–Sigron that
the empty subspace has codimension `n + 1`. -/
def acodim (n : ℕ) (A : AffineSubspace ℝ (Fin n → ℝ)) : ℕ :=
  if A = ⊥ then n + 1 else n - Module.finrank ℝ A.direction

/-- **Strong general position** (Perles–Sigron [arXiv:1409.2899]; [paper, proof of Thm. 4.1]):
for any pairwise disjoint index sets `S₁, …, S_k`, the affine hulls of the point sets `p(Sᵢ)`
intersect in codimension `min(∑ᵢ codim aff p(Sᵢ), n + 1)`. -/
def StrongGenPos {n m : ℕ} (p : Fin m → Fin n → ℝ) : Prop :=
  ∀ (k : ℕ) (S : Fin k → Finset (Fin m)), (∀ i j, i ≠ j → Disjoint (S i) (S j)) →
    acodim n (⨅ i, affineSpan ℝ (p '' (S i : Set (Fin m)))) =
      min (∑ i, acodim n (affineSpan ℝ (p '' (S i : Set (Fin m))))) (n + 1)

/-- **(PS_n)** Perles–Sigron [arXiv:1409.2899]: for every `m` there are `m` points in `ℝ^n` in
strong general position (generic point sets are). Used in [paper, Thm. 4.1] with `n = d - 1`.

This input is **proved**: `exists_strongGenPos` in `Results/StrongGP.lean`. -/
def PerlesSigronStatement (n : ℕ) : Prop :=
  ∀ m : ℕ, ∃ p : Fin m → Fin n → ℝ, StrongGenPos p

@[deprecated (since := "2026-12-13")] alias PerlesSigronInput := PerlesSigronStatement

/-! ## Pór: colorful Tverberg partitions occur -/

theorem window_lt {d k j : ℕ} (hk : k < d + 1) (hj : j < r) :
    (r - 1) * k + j < (r - 1) * (d + 1) + 1 := by
  have h1 : (r - 1) * k ≤ (r - 1) * d := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ]
  omega

/-- A partition of the positions `0, 1, …, (r-1)(d+1)` into `r` classes `c⁻¹(j)` is **colorful**
([paper, §9]): for each `k ≤ d` the window `Y_k = {(r-1)k, …, (r-1)k + (r-1)}` of `r` consecutive
positions meets every class exactly once. (The paper indexes positions from `1` and windows
from `1`.) -/
def Colorful (r d : ℕ) (c : Fin ((r - 1) * (d + 1) + 1) → Fin r) : Prop :=
  ∀ k : Fin (d + 1), Function.Bijective fun j : Fin r =>
    c ⟨(r - 1) * k + j, window_lt k.2 j.2⟩

/-- The partition with classes `c⁻¹(j)` **occurs** as a Tverberg partition in the sequence
`x₀, …, x_{M-1}` ([paper, §9]): some subsequence `x ∘ e` (with `e` strictly increasing) has the
property that the convex hulls of its classes share a point. -/
def Occurs {n M d : ℕ} (c : Fin n → Fin r) (x : Fin M → Fin d → ℝ) : Prop :=
  ∃ e : Fin n ↪o Fin M, ∃ y : Fin d → ℝ, ∀ j : Fin r,
    y ∈ convexHull ℝ ((x ∘ e) '' {k | c k = j})

/-- **(Pór_{r,d})** Pór [Thm. 1.6 of "Universality of vector sequences and universality of
Tverberg partitions", arXiv:1805.07197] = [paper, Thm. 9.1, first sentence]: every colorful
partition occurs as a Tverberg partition in every sufficiently long sequence of generic points
of `ℝ^d`.

Generic sequences of a fixed length are the complement of the zero set of finitely many nonzero
polynomials, hence dense. So Pór's theorem implies the form used here: for each colorful `c`
there is a length `M` such that the sequences in which `c` occurs are dense. The paper's
"standard limiting argument" from dense to all sequences is formalized (`isClosed_occurs`).

This input is **proved**: `exists_dense_occurs_of_colorful` in `TopComb/Por/Main.lean`. -/
def PorStatement (r d : ℕ) : Prop :=
  ∀ c : Fin ((r - 1) * (d + 1) + 1) → Fin r, Colorful r d c →
    ∃ M : ℕ, Dense {x : Fin M → Fin d → ℝ | Occurs c x}

@[deprecated (since := "2026-12-13")] alias PorInput := PorStatement

/-! ## Özaydin: cyclic equivariant maps for composite `r` -/

/-- **(OZ^cyc_{r,d})** Özaydin [Equivariant maps for the symmetric group, 1987, Thm. 4.2], as
quoted in [paper, §9.1]: for composite `r ≥ 4`, `d ≥ 3` and `n ≤ (r-1)d` there is a
`ℤ/r`-equivariant map `(Δ_n)^{*r}_Δ ≅ [r]^{*(n+1)} → S(W_r^{⊕d})`.

`ℤ/r` is the subgroup of `𝔖_r` generated by the `r`-cycle `finRotate r`, acting by `tupAct`;
equivariance for the generator gives equivariance for the whole group.

**Source.** Özaydin's argument for composite `r` uses a Sylow subgroup of `ℤ/r` that is not
transitive on `[r]`. For a prime power `r = p^k`, `k ≥ 2`, the Sylow `p`-subgroup is `ℤ/r` itself,
which acts regularly, so that argument does not cover these `r`. The statement holds for every
composite `r` by an Euler class argument (cf. Sarkaria's Euler class criterion):
* `ℤ/r` acts freely on `J_n`, which has dimension `n ≤ (r-1)d = dim (W_r^{⊕d})`. So the Euler class
  of `W_r^{⊕d}` (with orientation-twisted integer coefficients) is the only obstruction to a
  `ℤ/r`-map `J_n → S(W_r^{⊕d})`, and it suffices that it vanish in the cohomology of `Bℤ/r`.
* `W_r^{⊕2} ≅ W_r ⊗ ℂ` is complex with weights `1, …, r-1`, so `e(W_r^{⊕2}) = (r-1)! u^{r-1}`, where
  `u` generates `H²(Bℤ/r; ℤ) ≅ ℤ/r`. This is zero for every composite `r ≠ 4`.
* For `r = 4`, `e(W_4^{⊕2}) = 2u³`, while `e(W_4)` lies in `H³(Bℤ/4; ℤ_sgn) ≅ ℤ/2`. So
  `e(W_4^{⊕3}) = 2u³ · e(W_4) = 0`.
* By multiplicativity, `e(W_r^{⊕d}) = 0` for every composite `r` and every `d ≥ 3`.

This input is **proved** by an explicit map (`exists_cyclic_equivariant_map_of_not_prime` in
`TopComb/Cyclic/Map.lean`): a join of linear maps on the
character summands of `W_r^{⊕d}`, except on a summand `T` with vanishing Euler class, where a
polynomial map is used (`u² - v²`, `u v̄` for `r` even; `u^p - v^p`, `ū v` for `r` odd). -/
def OzaydinCyclicStatement (r d : ℕ) : Prop :=
  4 ≤ r → ¬ r.Prime → 3 ≤ d → ∀ n ≤ (r - 1) * d,
    ∃ g : (Fin r → Fin (n + 1) → ℝ) → Fin r → Fin d → ℝ,
      ContinuousOn g (J r n) ∧ Set.MapsTo g (J r n) (SW r d) ∧
      ∀ z ∈ J r n, g (tupAct (finRotate r) z) = tupAct (finRotate r) (g z)

@[deprecated (since := "2026-12-13")] alias OzaydinCyclicInput := OzaydinCyclicStatement

/-! ## Volovikov: `(ℤ/p)^α`-maps into fixed-point-free spheres -/

/-- **(Vol_{r,D})** Volovikov [On a topological generalization of the Tverberg theorem, Math.
Notes 59 (1996)], as used in [paper, proof of Thm. 8.4]: let `p` be a prime and `H ≤ 𝔖_r` an
elementary abelian `p`-group (its elements commute and satisfy `h^p = 1`) without fixed points on
`S(W_r^{⊕D})`. If `X` is an `m`-connected space with a continuous `H`-action, where
`m = (r-1)D - 1 = dim S(W_r^{⊕D})`, there is no continuous `H`-map `X → S(W_r^{⊕D})`.

Volovikov's theorem is stated for `G = (ℤ/p)^α`, a fixed-point-free `G`-space `Y` that is a
finite-dimensional `𝔽_p`-cohomology `m`-sphere, and a `G`-space `X` with `H̃^i(X; 𝔽_p) = 0` for
`i ≤ m`, in Čech cohomology. Here `Y = S(W_r^{⊕D})`, and a finite group whose elements commute and
satisfy `h^p = 1` is `≅ (ℤ/p)^α`.

`X` here is an arbitrary topological space, so the source does not apply to `X` directly: its
cohomology hypothesis is in Čech cohomology, and Hurewicz alone does not give it. The statement
holds anyway by a reduction to a finite complex:
* The join `E = H^{*(m+2)}` of `m + 2` copies of the finite set `H` is a finite free `H`-complex of
  dimension `m + 1`, and it is `m`-connected.
* Since `X` is `m`-connected, there is an `H`-map `E → X`. It is built cell by cell, one free
  orbit of cells at a time.
* Composing it with `g` gives an `H`-map `E → S(W_r^{⊕D})`. Volovikov's theorem excludes this
  map, because Čech and singular cohomology agree on the finite complex `E`.

The applications (`theorem_8_4` and its variants) use finite complexes: the chessboard complex
and its geometric realization. For `r` prime the input is proved from Dold's theorem
(`volovikovInput_prime`). For every `r` it is proved in `Volovikov/`
(`Volovikov.not_equivariant_of_isNConnected`) by the Fadell–Husseini Euler-class argument in
singular cohomology of the Borel construction; that proof works for arbitrary `X`, so the reduction
above is not needed. -/
def VolovikovStatement (r D : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ H : Subgroup (Equiv.Perm (Fin r)),
    (∀ g ∈ H, ∀ h ∈ H, g * h = h * g) → (∀ h ∈ H, h ^ p = 1) →
    (∀ y ∈ SW r D, ∃ h ∈ H, tupAct h y ≠ y) →
    ∀ (X : Type) [TopologicalSpace X] [MulAction H X] [ContinuousConstSMul H X],
      TopologicalSpace.IsNConnected ((r - 1) * D - 1) X →
      ∀ g : X → Fin r → Fin D → ℝ, Continuous g → (∀ x, g x ∈ SW r D) →
        ¬ ∀ (h : H) (x : X), g (h • x) = tupAct (h : Equiv.Perm (Fin r)) (g x)

@[deprecated (since := "2026-12-13")] alias VolovikovInput := VolovikovStatement

end TopComb

end
