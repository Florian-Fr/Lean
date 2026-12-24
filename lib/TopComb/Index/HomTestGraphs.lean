module

public import TopComb.Index.HomSpace
public import TopComb.Index.HomologyTests
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

@[expose] public section

/-!
# Stiefel–Whitney test graphs

A graph `T` with an involution `γ` that flips an edge gives, for every graph `G` without loops, the
free ℤ/2-space `Hom(T, G)` (`HomComplex.HomInv γ G.Adj`). Its Stiefel–Whitney height `ht` bounds the
chromatic number of `G` from below.

* `isEmpty_relHom_of_heightGE`, `lt_chromaticNumber_of_heightGE`: if `w₁^k(Hom(T, G)) ≠ 0` and
  `w₁^k(Hom(T, K_m)) = 0`, then `χ(G) > m`.
* `IsStiefelWhitneyTestGraphAt γ n`, `IsStiefelWhitneyTestGraph γ`: `ht Hom(T, K_n) = n - χ(T)`, for
  one `n` and for all `n ≥ χ(T)`.
* `IsStiefelWhitneyTestGraph.ht_add_le_chromaticNumber`: for a test graph,
  `ht Hom(T, G) + χ(T) ≤ χ(G)` for every finite `G`.
* `IsHomotopyTestGraph T`: `χ(T) + conn Hom(T, G) < χ(G)` for every finite `G` with `Hom(T, G)`
  nonempty; Stiefel–Whitney test graphs have this property.
* `IsStiefelWhitneyTestGraph.sandwich`: a graph between two test graphs of the same chromatic number
  is a test graph.
* `isStiefelWhitneyTestGraph_top`, `isStiefelWhitneyTestGraph_of_bipartite`: complete graphs and
  connected bipartite graphs, with every involution that flips an edge.
* `IsStiefelWhitneyTestGraph.add_le_chromaticNumber_of_isZero`: the homology test.

The height and the connectivity of the empty space are `⊥` and `-2`, so the first bound also holds
for `Hom(T, G) = ∅`, while the definition of homotopy test graphs has to exclude this case.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Sections 19.1 and 19.3.3,
  pp. 327–329 and 340–341.
-/

noncomputable section

namespace TopComb.HomComplex

open CategoryTheory.Limits

variable {V V' V'' W : Type} [Fintype W]

/-! ### Powers of `w₁` as obstructions to homomorphisms -/

/-- If `w₁^k(Hom(r, s)) ≠ 0` and `w₁^k(Hom(r, s')) = 0`, then there is no homomorphism `s → s'`. -/
theorem isEmpty_relHom_of_heightGE {W' : Type} [Fintype W'] {r : V → V → Prop} {s : W → W → Prop}
    {s' : W' → W' → Prop} [Std.Irrefl s'] (γ : RelInvolution r) [γ.FlipsEdge] {k : ℕ}
    (h : Z2.HeightGE (HomInv γ s) k) (h' : ¬ Z2.HeightGE (HomInv γ s') k) : IsEmpty (s →r s') := by
  classical
  exact ⟨fun f => h' (h.map (HomInv.mapEquivariant f))⟩

/-- If `w₁^k(Hom(r, G)) ≠ 0` and `w₁^k(Hom(r, K_m)) = 0`, then `χ(G) ≥ m + 1`. -/
theorem lt_chromaticNumber_of_heightGE {r : V → V → Prop} (γ : RelInvolution r) [γ.FlipsEdge]
    {G : SimpleGraph W} {k m : ℕ} (h : Z2.HeightGE (HomInv γ G.Adj) k)
    (h' : ¬ Z2.HeightGE (HomInv γ (SimpleGraph.completeGraph (Fin m)).Adj) k) :
    ((m + 1 : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
  refine SimpleGraph.le_chromaticNumber_iff_colorable.mpr fun n hn => ?_
  by_contra! hlt
  exact (isEmpty_relHom_of_heightGE γ h h').false (hn.mono (Nat.le_of_lt_succ hlt)).some

/-! ### Test graphs -/

section Defs

variable {T : SimpleGraph V} (γ : RelInvolution T.Adj)

/-- The pair `(T, γ)` is a Stiefel–Whitney `n`-test graph: `ht Hom(T, K_n) = n - χ(T)`. The equation
is written as a sum, so that it says in particular that `Hom(T, K_n)` is nonempty and that `χ(T)` is
finite. -/
def IsStiefelWhitneyTestGraphAt (n : ℕ) : Prop :=
  Z2.ht (HomInv γ (SimpleGraph.completeGraph (Fin n)).Adj) + (T.chromaticNumber : WithBot ℕ∞) = n

/-- The pair `(T, γ)` is a Stiefel–Whitney test graph: `χ(T)` is finite and `(T, γ)` is a
Stiefel–Whitney `n`-test graph for every `n ≥ χ(T)`. -/
def IsStiefelWhitneyTestGraph : Prop :=
  T.chromaticNumber ≠ ⊤ ∧ ∀ n : ℕ, T.chromaticNumber ≤ n → IsStiefelWhitneyTestGraphAt γ n

variable {γ}

/-- For `χ(T) = c`, the graph `T` is an `n`-test graph if and only if `c ≤ n` and
`ht Hom(T, K_n) = n - c`. -/
theorem isStiefelWhitneyTestGraphAt_iff {c n : ℕ} (hc : T.chromaticNumber = c) :
    IsStiefelWhitneyTestGraphAt γ n ↔ c ≤ n ∧
      Z2.ht (HomInv γ (SimpleGraph.completeGraph (Fin n)).Adj) = ((n - c : ℕ) : WithBot ℕ∞) := by
  rw [IsStiefelWhitneyTestGraphAt, hc]
  induction Z2.ht (HomInv γ (SimpleGraph.completeGraph (Fin n)).Adj) with
  | bot =>
    simp only [WithBot.bot_add]
    exact ⟨fun h => absurd h.symm (Z2.natCast_ne_bot n),
      fun h => absurd h.2.symm (Z2.natCast_ne_bot _)⟩
  | coe a =>
    induction a with
    | top =>
      refine ⟨fun h => absurd h.symm ?_, fun h => absurd h.2.symm (Z2.natCast_ne_top _)⟩
      exact Z2.natCast_ne_top n
    | coe a =>
      have h1 : ((a : ℕ∞) : WithBot ℕ∞) + ((c : ℕ∞) : WithBot ℕ∞) = (n : WithBot ℕ∞) ↔
          a + c = n := by norm_cast
      have h2 : ((a : ℕ∞) : WithBot ℕ∞) = ((n - c : ℕ) : WithBot ℕ∞) ↔ a = n - c :=
        WithBot.coe_inj.trans Nat.cast_inj
      exact h1.trans (Iff.trans (by omega) (and_congr_right fun _ => h2.symm))

/-- For `χ(T) = c`, the graph `T` is a test graph if and only if `ht Hom(T, K_{c+d}) = d` for all
`d ≥ 0`. -/
theorem isStiefelWhitneyTestGraph_iff {c : ℕ} (hc : T.chromaticNumber = c) :
    IsStiefelWhitneyTestGraph γ ↔ ∀ d : ℕ,
      Z2.ht (HomInv γ (SimpleGraph.completeGraph (Fin (c + d))).Adj) = d := by
  simp only [IsStiefelWhitneyTestGraph, isStiefelWhitneyTestGraphAt_iff hc]
  rw [hc]
  constructor
  · intro h d
    have := (h.2 (c + d) (by exact_mod_cast Nat.le_add_right c d)).2
    rwa [Nat.add_sub_cancel_left] at this
  · refine fun h => ⟨ENat.natCast_ne_top c, fun n hn => ?_⟩
    have hcn : c ≤ n := by exact_mod_cast hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hcn
    exact ⟨hcn, by rw [h d, Nat.add_sub_cancel_left]⟩

/-- If `Hom(T, G)` is nonempty, then `χ(T) ≤ χ(G)`. -/
theorem chromaticNumber_le_of_nonempty (T : SimpleGraph V) (G : SimpleGraph W)
    (h : Nonempty (HomSp T.Adj G.Adj)) : T.chromaticNumber ≤ G.chromaticNumber :=
  SimpleGraph.chromaticNumber_mono_of_hom (HomSp.nonempty_iff.mp h).some

/-- **The bound of a Stiefel–Whitney test graph**: `ht Hom(T, G) + χ(T) ≤ χ(G)` for every finite
graph `G`. If `Hom(T, G)` is empty, the left side is `⊥`. -/
theorem IsStiefelWhitneyTestGraph.ht_add_le_chromaticNumber [γ.FlipsEdge]
    (h : IsStiefelWhitneyTestGraph γ) (G : SimpleGraph W) :
    Z2.ht (HomInv γ G.Adj) + (T.chromaticNumber : WithBot ℕ∞) ≤ G.chromaticNumber := by
  rcases isEmpty_or_nonempty (HomInv γ G.Adj) with he | he
  · rw [Z2.ht_eq_bot_iff.mpr he, WithBot.bot_add]
    exact bot_le
  have hc : G.Colorable (Fintype.card W) := G.colorable_of_fintype
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
    (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨_, hc⟩)
  have hT := h.2 n (hn ▸ chromaticNumber_le_of_nonempty T G he)
  have hcol : G.Colorable n := SimpleGraph.chromaticNumber_le_iff_colorable.mp hn.symm.le
  rw [← hn]
  calc _ ≤ Z2.ht (HomInv γ (SimpleGraph.completeGraph (Fin n)).Adj) +
        (T.chromaticNumber : WithBot ℕ∞) := by
        gcongr
        exact HomInv.ht_le_of_relHom hcol.some
    _ = n := hT

/-- The bound of a test graph for the powers of `w₁`: if `ht Hom(T, G) ≥ k`, then
`k + χ(T) ≤ χ(G)`. -/
theorem IsStiefelWhitneyTestGraph.add_le_chromaticNumber [γ.FlipsEdge]
    (h : IsStiefelWhitneyTestGraph γ) {G : SimpleGraph W} {k : ℕ}
    (hk : Z2.HeightGE (HomInv γ G.Adj) k) : k + T.chromaticNumber ≤ G.chromaticNumber := by
  have h1 : (k : WithBot ℕ∞) + (T.chromaticNumber : WithBot ℕ∞) ≤ G.chromaticNumber :=
    (add_le_add_left hk.le_ht _).trans (h.ht_add_le_chromaticNumber G)
  exact WithBot.coe_le_coe.mp h1

/-- **The homology test**: for a Stiefel–Whitney test graph `T`, if `Hom(T, G)` is nonempty and its
reduced mod-2 homology vanishes in all degrees below `n`, then `χ(G) ≥ n + χ(T)`. -/
theorem IsStiefelWhitneyTestGraph.add_le_chromaticNumber_of_isZero [γ.FlipsEdge]
    (h : IsStiefelWhitneyTestGraph γ) {G : SimpleGraph W} (hne : Nonempty (HomSp T.Adj G.Adj))
    {n : ℕ} (hz : ∀ i < n, IsZero ((TauCeti.reducedSingularHomologyFunctor Height.R i).obj
      (TopCat.of (HomSp T.Adj G.Adj)))) : n + T.chromaticNumber ≤ G.chromaticNumber :=
  have : Nonempty (HomInv γ G.Adj) := hne
  h.add_le_chromaticNumber (Z2.heightGE_of_isZero_reducedHomology (X := HomInv γ G.Adj) hz)

end Defs

/-! ### Homotopy test graphs -/

/-- The graph `T` is a homotopy test graph: `χ(T) + conn Hom(T, G) < χ(G)` for every finite graph
`G` for which `Hom(T, G)` is nonempty. -/
def IsHomotopyTestGraph (T : SimpleGraph V) : Prop :=
  ∀ (W : Type) [Fintype W] (G : SimpleGraph W), Nonempty (HomSp T.Adj G.Adj) →
    ENat.map ((↑) : ℕ → ℤ) T.chromaticNumber + conn (HomSp T.Adj G.Adj) <
      ENat.map ((↑) : ℕ → ℤ) G.chromaticNumber

/-- **A Stiefel–Whitney test graph is a homotopy test graph**, since `ht X ≥ conn X + 1`. -/
theorem IsStiefelWhitneyTestGraph.isHomotopyTestGraph {T : SimpleGraph V} {γ : RelInvolution T.Adj}
    [γ.FlipsEdge] (h : IsStiefelWhitneyTestGraph γ) : IsHomotopyTestGraph T := by
  intro W _ G hne
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp h.1
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
    (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨_, G.colorable_of_fintype⟩)
  have key (d : ℕ) (hd : ConnGE (HomSp T.Adj G.Adj) ((d : ℤ) - 1)) : d + c ≤ n := by
    have := h.add_le_chromaticNumber (ConnGE.heightGE (X := HomInv γ G.Adj) hd)
    rw [← hc, ← hn] at this
    exact_mod_cast this
  rw [← hc, ← hn]
  simp only [ENat.map_natCast]
  induction hk : conn (HomSp T.Adj G.Adj) with
  | top =>
    have := key (n + 1) (conn_eq_top_iff.mp hk _)
    omega
  | coe k =>
    have h1 : ConnGE (HomSp T.Adj G.Adj) k := le_conn_iff.mp hk.ge
    have h2 : -1 ≤ k := by
      have := (le_conn_iff (X := HomSp T.Adj G.Adj)).mpr (connGE_neg_one_iff.mpr hne)
      rw [hk] at this
      exact WithTop.coe_le_coe.mp this
    have := key (k + 1).toNat (by rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel_right])
    have h3 : (c : ℤ) + k < n := by omega
    exact_mod_cast h3

/-! ### Graphs between two test graphs -/

/-- **A graph between two test graphs is a test graph**: if `A → T → B` are equivariant
homomorphisms, `A` and `B` are Stiefel–Whitney test graphs and `χ(A) = χ(T) = χ(B)`, then `T` is a
Stiefel–Whitney test graph. -/
theorem IsStiefelWhitneyTestGraph.sandwich {A : SimpleGraph V'} {T : SimpleGraph V}
    {B : SimpleGraph V''} {γA : RelInvolution A.Adj} {γT : RelInvolution T.Adj}
    {γB : RelInvolution B.Adj} [γA.FlipsEdge] (hA : IsStiefelWhitneyTestGraph γA)
    (hB : IsStiefelWhitneyTestGraph γB) (hTA : T.chromaticNumber = A.chromaticNumber)
    (hTB : T.chromaticNumber = B.chromaticNumber) (φ : A →g T) (hφ : ∀ v, φ (γA v) = γT (φ v))
    (ψ : T →g B) (hψ : ∀ v, ψ (γT v) = γB (ψ v)) : IsStiefelWhitneyTestGraph γT := by
  have : γT.FlipsEdge := .of_relHom (γ := γA) φ hφ
  have : γB.FlipsEdge := .of_relHom (γ := γT) ψ hψ
  refine ⟨hTA ▸ hA.1, fun n hn => le_antisymm ?_ ?_⟩
  · refine le_trans ?_ (hA.2 n (hTA ▸ hn)).le
    rw [hTA]
    gcongr
    exact HomInv.ht_le_of_relHom_left φ hφ
  · refine (hB.2 n (hTB ▸ hn)).ge.trans ?_
    rw [hTB]
    gcongr
    exact HomInv.ht_le_of_relHom_left ψ hψ

/-! ### Complete graphs and bipartite graphs -/

/-- **Complete graphs are Stiefel–Whitney test graphs**, with every involution that flips an
edge. -/
theorem isStiefelWhitneyTestGraph_top (m : ℕ)
    (γ : RelInvolution (⊤ : SimpleGraph (Fin (m + 2))).Adj) [γ.FlipsEdge] :
    IsStiefelWhitneyTestGraph γ := by
  have hc : (⊤ : SimpleGraph (Fin (m + 2))).chromaticNumber = (m + 2 : ℕ) := by
    rw [SimpleGraph.chromaticNumber_top, Fintype.card_fin]
  refine (isStiefelWhitneyTestGraph_iff hc).mpr fun d => ?_
  rw [show m + 2 + d = m + d + 2 by omega]
  exact HomInv.ht_top_completeGraph γ d

/-- An edge `{a, b}` of `T` as a homomorphism `K₂ → T` with `0 ↦ a` and `1 ↦ b`. -/
def edgeHom {T : SimpleGraph V} {a b : V} (h : T.Adj a b) :
    (⊤ : SimpleGraph (Fin (0 + 2))) →g T where
  toFun i := if i = 0 then a else b
  map_rel' := by
    intro i j hij
    have hij' : i ≠ j := hij
    have h2 : ∀ i j : Fin 2, i ≠ j → (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0) := by decide
    rcases h2 i j hij' with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · simpa only [hi, hj, ite_true, ite_false] using h
    · simpa only [hi, hj, ite_true, ite_false] using T.adj_symm h

/-- The first endpoint of `edgeHom`. -/
@[simp] theorem edgeHom_zero {T : SimpleGraph V} {a b : V} (h : T.Adj a b) :
    edgeHom h (0 : Fin 2) = a := rfl

/-- The second endpoint of `edgeHom`. -/
@[simp] theorem edgeHom_one {T : SimpleGraph V} {a b : V} (h : T.Adj a b) :
    edgeHom h (1 : Fin 2) = b := rfl

/-- For an involution `γ` of a connected graph that flips an edge, every colouring with two colours
satisfies `c(γ v) ≠ c(v)` at every vertex. -/
theorem coloring_ne_of_flipsEdge {T : SimpleGraph V} {γ : RelInvolution T.Adj} [γ.FlipsEdge]
    (hT : T.Connected) (c : T.Coloring (Fin 2)) (v : V) : c (γ v) ≠ c v := by
  obtain ⟨u, hu⟩ := RelInvolution.FlipsEdge.exists_rel (γ := γ)
  obtain ⟨p⟩ := hT.preconnected u v
  have h2 : ∀ a b a' b' : Fin 2, a ≠ b → a ≠ a' → b ≠ b' → a' ≠ b' := by decide
  have step {a b : V} (p : T.Walk a b) : c (γ a) ≠ c a → c (γ b) ≠ c b := by
    induction p with
    | nil => exact id
    | cons hab _ ih => exact fun h => ih (h2 _ _ _ _ h (c.valid (γ.map_rel hab)) (c.valid hab))
  exact step p (c.valid hu).symm

/-- **A connected bipartite graph with an involution that flips an edge is a Stiefel–Whitney test
graph**: the flipped edge and a colouring with two colours give equivariant homomorphisms
`K₂ → T → K₂`. -/
theorem isStiefelWhitneyTestGraph_of_bipartite {T : SimpleGraph V} (γ : RelInvolution T.Adj)
    [γ.FlipsEdge] (hT : T.Connected) (h2 : T.Colorable 2) : IsStiefelWhitneyTestGraph γ := by
  obtain ⟨v, hv⟩ := RelInvolution.FlipsEdge.exists_rel (γ := γ)
  obtain ⟨c⟩ := h2
  have hK : (⊤ : SimpleGraph (Fin (0 + 2))).chromaticNumber = 2 := by
    rw [SimpleGraph.chromaticNumber_top, Fintype.card_fin]
    rfl
  have hχ : T.chromaticNumber = (⊤ : SimpleGraph (Fin (0 + 2))).chromaticNumber := by
    rw [hK]
    exact le_antisymm (SimpleGraph.chromaticNumber_le_iff_colorable.mpr ⟨c⟩)
      (SimpleGraph.two_le_chromaticNumber_of_adj hv)
  have hsw := isStiefelWhitneyTestGraph_top 0 (swapInvolution 0)
  let ψ : T →g (⊤ : SimpleGraph (Fin (0 + 2))) := c
  refine hsw.sandwich hsw hχ hχ (edgeHom hv) (fun i => ?_) ψ fun u => ?_
  · have h2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases h2 i with rfl | rfl
    · change edgeHom hv (Equiv.swap (0 : Fin 2) 1 0) = _
      rw [Equiv.swap_apply_left, edgeHom_zero, edgeHom_one]
    · change edgeHom hv (Equiv.swap (0 : Fin 2) 1 1) = _
      rw [Equiv.swap_apply_right, edgeHom_zero, edgeHom_one, γ.apply_apply]
  · have h2 : ∀ a b : Fin 2, a ≠ b → a = Equiv.swap 0 1 b := by decide
    exact h2 _ _ (coloring_ne_of_flipsEdge hT c u)

end TopComb.HomComplex
