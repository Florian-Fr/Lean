/-!
# The graph enumeration of Appendix A: the certificate checker

Manuscript, Appendix A, §"Reduction to graphs". The manuscript lists, with `nauty`, the graphs
on `q ∈ {8, 9}` vertices with `2q - 2` edges, minimum degree three, at most two common
neighbours per pair and a planar bipartite double cover. Here the enumeration is replaced by a
certificate tree that the kernel checks (`decide +kernel`).

A graph on the vertices `0, …, q-1` is a bit sequence indexed by the pairs `i < j`, listed
row by row (`pidx`, `pairList`). The search decides the bits in this order. Every node of the
tree is either a branching on the next bit or a pruned node with a reason:
* `ed`: the number of edges cannot be `2q - 2`;
* `dg v U`: all neighbours of `v` lie in the list `U` of at most two vertices;
* `cd u v w₁ w₂ w₃`: `u` and `v` have three common neighbours;
* `lx σ`: the relabelling `σ` makes the bit sequence lexicographically larger, as already
  decided by the known bits (orderly generation: only lexicographically largest labellings are
  searched);
* `lf c`: a complete graph with a leaf certificate: a `K_{3,3}` minor of the double cover, or
  an embedding of one of the seven graphs of Appendix A;
* `cut`: a subtree checked in another module.

This module only contains the computable definitions; the soundness proofs are in
`RipsTightSound` and `RipsTightMinor`.
-/

namespace SphericalRips.TightEnum

/-- The position of the pair `{i, j}` of vertices in the row-by-row order of the pairs
`(0,1), (0,2), …, (0,q-1), (1,2), …` of vertices below `q`. -/
def pidx (q i j : Nat) : Nat :=
  if i < j then i * q - i * (i + 1) / 2 + (j - i - 1)
  else j * q - j * (j + 1) / 2 + (i - j - 1)

/-- The number of pairs of vertices below `q`. -/
def nP (q : Nat) : Nat := q * (q - 1) / 2

/-- The number `2q - 2` of edges. -/
def nE (q : Nat) : Nat := 2 * q - 2

/-- The pairs `(i, j)`, `i < j < q`, in row-by-row order. -/
def pairList (q : Nat) : List (Nat × Nat) :=
  (List.range q).flatMap fun i => (List.range' (i + 1) (q - (i + 1))).map fun j => (i, j)

/-- Adjacency of the graph given by the bit sequence `b`. -/
def adjF (q : Nat) (b : Nat → Bool) (i j : Nat) : Bool :=
  !(i == j) && b (pidx q i j)

/-- Lookup in a list of numbers (a relabelling). -/
def lk (σ : List Nat) (i : Nat) : Nat := σ.getD i 0

/-- A list of numbers without repetitions (Boolean test). -/
def nodupB : List Nat → Bool
  | [] => true
  | x :: l => !(l.contains x) && nodupB l

/-- `σ` is a relabelling of the vertices `0, …, q-1`: a list of `q` distinct numbers below
`q`. -/
def permB (q : Nat) (σ : List Nat) : Bool :=
  (σ.length == q) && σ.all (fun x => decide (x < q)) && nodupB σ

/-- The lexicographic comparison of the bit sequence with its relabelling by `σ`, on the bits
already known (the first `m`, given by `p`): `true` if the first known difference has the bit of
the relabelled sequence set and the bit of the sequence itself not set. -/
def walk (q : Nat) (σ : List Nat) (m p : Nat) : List (Nat × Nat) → Nat → Bool
  | [], _ => false
  | (i, j) :: l, k =>
    if k < m then
      if pidx q (lk σ i) (lk σ j) < m then
        if p.testBit k = p.testBit (pidx q (lk σ i) (lk σ j)) then walk q σ m p l (k + 1)
        else p.testBit (pidx q (lk σ i) (lk σ j))
      else false
    else false

/-! ## Leaf certificates -/

/-- Adjacency in the bipartite double cover, on the vertices `0, …, 2q-1`: `v < q` is the
vertex `v` of the first copy, `q ≤ v < 2q` the vertex `v - q` of the second. -/
def covAdj (q : Nat) (b : Nat → Bool) (u v : Nat) : Bool :=
  (decide (u < q) && decide (q ≤ v) && decide (v < 2 * q) && adjF q b u (v - q)) ||
    (decide (v < q) && decide (q ≤ u) && decide (u < 2 * q) && adjF q b v (u - q))

/-- Every element of the list after the first is adjacent to an earlier one (`pre` holds the
earlier elements). -/
def connB (q : Nat) (b : Nat → Bool) : List Nat → List Nat → Bool
  | _, [] => true
  | pre, v :: l => pre.any (fun u => covAdj q b u v) && connB q b (pre ++ [v]) l

/-- A branch set: a nonempty list whose elements are joined to earlier ones. -/
def branchB (q : Nat) (b : Nat → Bool) : List Nat → Bool
  | [] => false
  | v :: l => connB q b [v] l

/-- Some vertex of `A` is adjacent to some vertex of `B`. -/
def crossB (q : Nat) (b : Nat → Bool) (A B : List Nat) : Bool :=
  A.any fun u => B.any fun v => covAdj q b u v

/-- A `K_{3,3}` minor of the double cover, given by six branch sets. -/
def k33B (q : Nat) (b : Nat → Bool) (bs : List (List Nat)) : Bool :=
  (bs.length == 6) && bs.all (fun B => B.all (fun v => decide (v < 2 * q)) && branchB q b B) &&
    nodupB bs.flatten &&
    [0, 1, 2].all fun i => [3, 4, 5].all fun j => crossB q b (bs.getD i []) (bs.getD j [])

/-- The seven graphs of Appendix A (`GCp`f{`, `GCrbds`, `GEhvAw`, `H?`vAqz`, `H?q`v`]`,
`HCp`fa]`, `HCrb`qi`): vertex numbers and edge lists. -/
def sevenL : List (Nat × List (Nat × Nat)) :=
  [(8, [(0, 3), (0, 4), (0, 7), (1, 4), (1, 5), (1, 7), (2, 5), (2, 6), (2, 7), (3, 6), (3, 7),
      (4, 7), (5, 7), (6, 7)]),
    (8, [(0, 3), (0, 4), (0, 5), (0, 7), (1, 4), (1, 5), (1, 6), (2, 5), (2, 6), (2, 7), (3, 6),
      (3, 7), (4, 7), (6, 7)]),
    (8, [(0, 3), (0, 4), (0, 6), (1, 3), (1, 5), (1, 6), (1, 7), (2, 4), (2, 5), (2, 6), (3, 5),
      (3, 7), (4, 7), (5, 7)]),
    (9, [(0, 4), (0, 6), (0, 8), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 8), (3, 5), (3, 7),
      (3, 8), (4, 7), (4, 8), (6, 8), (7, 8)]),
    (9, [(0, 4), (0, 5), (0, 7), (1, 4), (1, 7), (1, 8), (2, 5), (2, 6), (2, 7), (3, 6), (3, 7),
      (3, 8), (4, 6), (4, 8), (5, 8), (6, 8)]),
    (9, [(0, 3), (0, 4), (0, 7), (0, 8), (1, 4), (1, 5), (1, 7), (2, 5), (2, 6), (2, 7), (3, 6),
      (3, 7), (3, 8), (4, 8), (5, 8), (6, 8)]),
    (9, [(0, 3), (0, 4), (0, 5), (0, 8), (1, 4), (1, 5), (1, 6), (2, 5), (2, 6), (2, 7), (2, 8),
      (3, 6), (3, 7), (4, 7), (4, 8), (6, 8)])]

/-- An embedding `τ` of the seven-graph number `n` into the graph `b`. -/
def sevenB (q : Nat) (b : Nat → Bool) (n : Nat) (τ : List Nat) : Bool :=
  decide (n < 7) && ((sevenL.getD n (0, [])).1 == q) && permB q τ &&
    (sevenL.getD n (0, [])).2.all fun e => adjF q b (lk τ e.1) (lk τ e.2)

/-- Leaf certificates. -/
inductive LC where
  | k33 (bs : List (List Nat))
  | sv (n : Nat) (τ : List Nat)

def leafB (q : Nat) (b : Nat → Bool) : LC → Bool
  | .k33 bs => k33B q b bs
  | .sv n τ => sevenB q b n τ

/-! ## The certificate tree -/

/-- Certificate trees of the search. -/
inductive Tr where
  | br (t₁ t₀ : Tr)
  | ed
  | dg (v : Nat) (U : List Nat)
  | cd (u v w₁ w₂ w₃ : Nat)
  | lx (σ : List Nat)
  | lf (c : LC)
  | cut

/-- The degree test: all neighbours of `v` lie in `U` (at most two vertices). -/
def dgB (q m p v : Nat) (U : List Nat) : Bool :=
  decide (v < q) && decide (U.length ≤ 2) &&
    (List.range q).all fun u => (u == v) || U.contains u ||
      (decide (pidx q v u < m) && !p.testBit (pidx q v u))

/-- The known edge `{u, v}`. -/
def kn (q m p u v : Nat) : Bool := !(u == v) && decide (pidx q u v < m) && p.testBit (pidx q u v)

/-- The common-neighbour test: `w₁, w₂, w₃` are distinct common neighbours of `u ≠ v`. -/
def cdB (q m p u v w₁ w₂ w₃ : Nat) : Bool :=
  decide (u < q) && decide (v < q) && decide (w₁ < q) && decide (w₂ < q) && decide (w₃ < q) &&
    !(u == v) && !(w₁ == w₂) && !(w₁ == w₃) && !(w₂ == w₃) &&
    kn q m p u w₁ && kn q m p v w₁ && kn q m p u w₂ && kn q m p v w₂ && kn q m p u w₃ &&
      kn q m p v w₃

/-- The checker. At a node, `m` bits are known, given by `p < 2^m`, and `e` of them are set;
`cuts` lists the nodes checked elsewhere. -/
def chk (q : Nat) (cuts : List (Nat × Nat)) : Tr → Nat → Nat → Nat → Bool
  | .br t₁ t₀, m, p, e =>
    decide (m < nP q) && chk q cuts t₁ (m + 1) (p + 2 ^ m) (e + 1) && chk q cuts t₀ (m + 1) p e
  | .ed, m, _, e => decide (nE q < e) || decide (e + (nP q - m) < nE q)
  | .dg v U, m, p, _ => dgB q m p v U
  | .cd u v w₁ w₂ w₃, m, p, _ => cdB q m p u v w₁ w₂ w₃
  | .lx σ, m, p, _ => permB q σ && walk q σ m p (pairList q) 0
  | .lf c, m, p, _ => (m == nP q) && leafB q p.testBit c
  | .cut, m, p, _ => cuts.contains (m, p)

end SphericalRips.TightEnum
