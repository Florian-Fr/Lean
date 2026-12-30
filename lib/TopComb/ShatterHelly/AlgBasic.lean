module

public import TopComb.AlgebraicHelly.ShatterHomologyRanks
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Diagrams of subcomplexes and the input of the counting argument

The algebra behind the bound on the number of intersecting `(d + 1)`-tuples works over an
arbitrary field and with ordinary signs. Its objects are diagrams of subcomplexes of one ambient
chain complex, indexed by the finite sets of labels (`SubchainDiagram`): a larger index set has a
smaller subcomplex, and all structure maps are inclusions. This file defines

* `cechSign` and `CechExact`, the vanishing of the homology of the signed total Čech complexes
  of a diagram in total degrees at least `d`,
* `RankLE`, which says that the map induced on homology by the inclusion of one diagram in
  another has rank at most `b`,
* `weightedSum`, the sum `B_q(k)` in which a set of size `s` has weight `(k-1).choose (s-1)`,
* `HellyData`, the collection of everything that the counting argument uses.
-/

@[expose] public section

open Finset

namespace TopComb.ShatterHelly

open TopComb.AlgebraicHelly TopComb.AlgebraicHelly.SubchainDiagram

universe u v

variable {K : Type u} [Field K] {n : ℕ}
variable {E : ℕ → Type v} [∀ q, AddCommGroup (E q)] [∀ q, Module K (E q)]
variable {bd : ∀ q, E (q + 1) →ₗ[K] E q}

/-- A contravariant diagram of subcomplexes of the ambient chain complex `(E, bd)`, indexed by
the sets of labels from `Fin n`. The value at the empty set plays no role. -/
abbrev Diagram (n : ℕ) (bd : ∀ q, E (q + 1) →ₗ[K] E q) :=
  SubchainDiagram (ι := Finset (Fin n)) bd

/-- The sign with which the summand of `insert i W` maps to the summand of `W` in the Čech
complex: the parity of the number of elements of `W` below `i`. -/
def cechSign (K : Type u) [Field K] (i : Fin n) (W : Finset (Fin n)) : K :=
  (-1) ^ (W.filter (· < i)).card

/-- The signed total Čech complexes of the diagram have no homology in total degrees at least
`d`. For a nonempty set `T`, the total complex in degree `m` consists of the families of chains
`c W q` of degree `q` in the subcomplex at `W`, for nonempty `W ⊆ T` with `q + |W| = m + 1`. Its
differential sends `c` to the family with the value
`(-1)^|W| ∂ (c W (q + 1)) + ∑ i ∈ T \ W, ± c (insert i W) q` at `W` and `q`. For the singular
chains in the intersections of open sets `U i`, the homology in degree `m` is that of the union of
the sets `U i` with `i ∈ T`. -/
def CechExact (C : Diagram n bd) (d : ℕ) : Prop :=
  ∀ T : Finset (Fin n), T.Nonempty → ∀ m : ℕ, d ≤ m → ∀ c : Finset (Fin n) → ∀ q, E q,
    (∀ W ⊆ T, W.Nonempty → ∀ q, q + W.card = m + 1 → c W q ∈ C.V W q) →
    (∀ W ⊆ T, W.Nonempty → ∀ q, q + W.card = m →
      (-1 : K) ^ W.card • bd q (c W (q + 1)) +
        ∑ i ∈ T \ W, cechSign K i W • c (insert i W) q = 0) →
    ∃ b : Finset (Fin n) → ∀ q, E q,
      (∀ W ⊆ T, W.Nonempty → ∀ q, q + W.card = m + 2 → b W q ∈ C.V W q) ∧
      ∀ W ⊆ T, W.Nonempty → ∀ q, q + W.card = m + 1 →
        (-1 : K) ^ W.card • bd q (b W (q + 1)) +
          ∑ i ∈ T \ W, cechSign K i W • b (insert i W) q = c W q

/-- The map `H_q(P_S) → H_q(Q_S)` that is induced by an inclusion of diagrams has rank at most
`b`: there are `b` linear functionals on the cycles of `P_S` such that every cycle on which all
of them vanish is a boundary in `Q_S`. -/
def RankLE (P Q : Diagram n bd) (S : Finset (Fin n)) (q b : ℕ) : Prop :=
  ∃ θ : ↥(P.cycleSpace S q) →ₗ[K] (Fin b → K),
    ∀ x, θ x = 0 → (x : E q) ∈ Q.boundarySpace S q

/-- The weighted sum `B_q(k) = ∑_{s=1}^k (k-1).choose (s-1) ∑_{|S|=s} b S q`. -/
def weightedSum (b : Finset (Fin n) → ℕ → ℕ) (q k : ℕ) : ℕ :=
  ∑ s ∈ Icc 1 k, (k - 1).choose (s - 1) * ∑ S ∈ powersetCard s univ, b S q

/-- The input of the counting argument, for the family `𝒯` of the intersecting sets of labels,
the largest size `t` of such a set, the dimension `d` and the Betti numbers `b S q`.

`C` is the diagram of the singular chains in the intersections of the open sets, and
`D 0 ≤ D 1 ≤ ⋯ ≤ D d ≤ C` are the finite chain diagrams inside the given sets. -/
structure HellyData (bd : ∀ q, E (q + 1) →ₗ[K] E q) (d t : ℕ)
    (b : Finset (Fin n) → ℕ → ℕ) (𝒯 : Finset (Finset (Fin n))) where
  /-- The diagram of the open sets. -/
  C : Diagram n bd
  /-- The finite diagrams inside the given sets. -/
  D : ℕ → Diagram n bd
  bd_bd : ∀ q x, bd q (bd (q + 1) x) = 0
  mono : ∀ j < d, ∀ S : Finset (Fin n), S.Nonempty → ∀ q, (D j).V S q ≤ (D (j + 1)).V S q
  le_C : ∀ S : Finset (Fin n), S.Nonempty → ∀ q, (D d).V S q ≤ C.V S q
  /-- The ranks of the maps between consecutive stages. -/
  rank : ∀ q < d, ∀ S : Finset (Fin n), S.Nonempty → S.card + q ≤ d →
    RankLE (D q) (D (q + 1)) S q (b S q)
  /-- The open sets have no homology in degrees `d` and above. -/
  exact_C : ∀ S : Finset (Fin n), S.Nonempty → ∀ q, d ≤ q →
    C.cycleSpace S q ≤ C.boundarySpace S q
  /-- More than `t` of the open sets have no common point. -/
  zero_C : ∀ S : Finset (Fin n), t < S.card → ∀ q, C.V S q = ⊥
  cech : CechExact C d
  /-- The chosen points, as chains of degree zero. -/
  z : Finset (Fin n) → E 0
  z_mem : ∀ S ∈ 𝒯, z S ∈ (D 0).V S 0
  /-- The sum of the coefficients of a chain of degree zero. -/
  aug : E 0 →ₗ[K] K
  aug_bd : ∀ x, aug (bd 0 x) = 0
  aug_z : ∀ S ∈ 𝒯, aug (z S) = 1

end TopComb.ShatterHelly
