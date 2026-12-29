module

public import TopComb.Index.HomTestGraphs
public import TopComb.SimplicialTopology.SphereExtensions
public import Mathlib.Combinatorics.SimpleGraph.Copy

@[expose] public section

/-!
# Homotopy test graphs and retracts

A graph `S` is a retract of a graph `T` if there are homomorphisms `i : S → T` and `r : T → S` with
`r ∘ i = id`. Then `Hom(S, G)` is a retract of `Hom(T, G)` for every graph `G`, so that the
connectivity of `Hom(T, G)` is at most that of `Hom(S, G)`.

* `IsHomotopyTestGraph.of_retract`: if a retract of `T` is a homotopy test graph, then so is `T`.
* `isHomotopyTestGraph_of_isContained`: a graph `T` with `χ(T) = n ≥ 2` that contains `K_n` is a
  homotopy test graph.
* `isHomotopyTestGraph_of_chromaticNumber_eq_two`: a graph with chromatic number `2` is a homotopy
  test graph.
* `IsHomotopyTestGraph.exists_adj`: a homotopy test graph has an edge. So for a graph `T` with
  `χ(T) = n` that contains `K_n`, the condition `n ≥ 2` is also necessary
  (`isHomotopyTestGraph_iff_two_le`).

The module also contains statements about Stiefel–Whitney test graphs.

* `IsStiefelWhitneyTestGraph.of_between`: a graph between two test graphs of the same chromatic
  number is a test graph.
* `SatisfiesHeightBound γ`: the inequality `ht Hom(T, G) + χ(T) ≤ χ(G)` for every finite graph `G`,
  another definition of test graphs; Stiefel–Whitney test graphs have this property.
* `Z2.heightGE_one_of_joined`: if a point `x` of a free ℤ/2-space `X` is joined by a path to `-x`,
  then `w₁(X) ≠ 0`.

The graphs `T` and `G` have no loops, and `G` is finite. If `G` is a single vertex with a loop, then
`Hom(T, G)` is a point for every `T`, so that its connectivity is infinite
(`conn_homSp_eq_top_of_subsingleton`).

## References

* T. Matsushita, *Answers to some problems about graph coloring test graphs*, European J. Combin. 45
  (2015), 59–64, arXiv:1303.1277.
* D. N. Kozlov, *Chromatic numbers, morphism complexes, and Stiefel–Whitney characteristic classes*,
  Geometric Combinatorics, IAS/Park City Math. Ser. 13, Amer. Math. Soc., 2007, 249–315.
* A. Dochtermann, C. Schultz, *Topology of Hom complexes and test graphs for bounding chromatic
  number*, Israel J. Math. 187 (2012), 371–417.
-/

noncomputable section

open SimpleGraph

namespace TopComb.HomComplex

variable {V V' W : Type} [Fintype W]

/-! ### Retracts -/

/-- If `S` is a retract of `T`, then `conn Hom(T, G) ≤ conn Hom(S, G)`. -/
theorem conn_homSp_le_of_retract {r : V → V → Prop} {r' : V' → V' → Prop} (s : W → W → Prop)
    (i : r' →r r) (ρ : r →r r') (h : ∀ v, ρ (i v) = v) :
    conn (HomSp r s) ≤ conn (HomSp r' s) := by
  have key (k : ℤ) (hk : ConnGE (HomSp r s) k) : ConnGE (HomSp r' s) k := by
    refine SimplicialTopology.connGE_of_retract (HomSp.comap ρ) (HomSp.comap i) (fun x => ?_) hk
    exact HomSp.ext (funext fun v => congrArg x.pt (h v))
  induction hc : conn (HomSp r s) with
  | top => exact (conn_eq_top_iff.mpr fun k => key k (conn_eq_top_iff.mp hc k)).ge
  | coe k => exact le_conn_iff.mpr (key k (le_conn_iff.mp hc.ge))

/-- **Retracts and homotopy test graphs**: if a retract `S` of `T` is a homotopy test graph, then
`T` is a homotopy test graph (Lemma 6 of arXiv:1303.1277). -/
theorem IsHomotopyTestGraph.of_retract {S : SimpleGraph V'} {T : SimpleGraph V}
    (hS : IsHomotopyTestGraph S) (i : S →g T) (ρ : T →g S) (h : ∀ v, ρ (i v) = v) :
    IsHomotopyTestGraph T := by
  intro W _ G hne
  have hχ : T.chromaticNumber = S.chromaticNumber :=
    le_antisymm (chromaticNumber_mono_of_hom ρ) (chromaticNumber_mono_of_hom i)
  rw [hχ]
  exact lt_of_le_of_lt (by gcongr; exact conn_homSp_le_of_retract G.Adj i ρ h)
    (hS W G (hne.map (HomSp.comap i)))

/-- The complete graph `K_n` with `n ≥ 2` is a homotopy test graph. -/
theorem isHomotopyTestGraph_top {n : ℕ} (hn : 2 ≤ n) :
    IsHomotopyTestGraph (⊤ : SimpleGraph (Fin n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (isStiefelWhitneyTestGraph_top m (swapInvolution m)).isHomotopyTestGraph

/-- **Theorem 7 of arXiv:1303.1277**: a graph `T` with `χ(T) = n ≥ 2` that contains a subgraph
isomorphic to `K_n` is a homotopy test graph. For `n ≤ 1` the graph `T` has no edges and is not a
homotopy test graph (`isHomotopyTestGraph_iff_two_le`). -/
theorem isHomotopyTestGraph_of_isContained {T : SimpleGraph V} {n : ℕ} (hn : 2 ≤ n)
    (hχ : T.chromaticNumber = n) (hK : (⊤ : SimpleGraph (Fin n)) ⊑ T) : IsHomotopyTestGraph T := by
  obtain ⟨i⟩ := hK
  obtain ⟨c⟩ : T.Colorable n := chromaticNumber_le_iff_colorable.mp hχ.le
  have hinj : Function.Injective fun v => c (i.toHom v) := by
    intro a b hab
    by_contra hne
    exact c.valid (i.toHom.map_rel hne) hab
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  let ρ : T →g (⊤ : SimpleGraph (Fin n)) :=
    ⟨fun v => σ.symm (c v), fun h he => c.valid h (σ.symm.injective he)⟩
  exact (isHomotopyTestGraph_top hn).of_retract i.toHom ρ fun v => σ.symm_apply_apply v

/-- **Theorem 3 of arXiv:1303.1277**: a graph whose chromatic number is `2` is a homotopy test
graph. The graph need not be connected. -/
theorem isHomotopyTestGraph_of_chromaticNumber_eq_two {T : SimpleGraph V}
    (h : T.chromaticNumber = 2) : IsHomotopyTestGraph T := by
  have hE : ∃ a b, T.Adj a b := by
    by_contra! hE
    have h1 : T.Colorable 1 := ⟨⟨fun _ => 0, fun {a b} hab => absurd hab (hE a b)⟩⟩
    have h2 := chromaticNumber_le_iff_colorable.mpr h1
    rw [h] at h2
    exact absurd h2 (by decide)
  obtain ⟨a, b, hab⟩ := hE
  refine isHomotopyTestGraph_of_isContained le_rfl h ⟨⟨edgeHom hab, ?_⟩⟩
  intro i j hij
  by_contra hne
  exact ((edgeHom hab).map_rel hne).ne hij

/-! ### Graphs without edges -/

/-- If `W` has at most one element and `Hom(r, s)` is nonempty, then `Hom(r, s)` is a point and its
connectivity is infinite. This applies to a graph on one vertex, with or without a loop. -/
theorem conn_homSp_eq_top_of_subsingleton [Subsingleton W] {r : V → V → Prop} {s : W → W → Prop}
    (h : Nonempty (HomSp r s)) : conn (HomSp r s) = ⊤ := by
  have hs : Subsingleton (HomSp r s) := by
    refine ⟨fun x y => HomSp.ext (funext fun v => funext fun w => ?_)⟩
    have hx := x.sum_pt v
    have hy := y.sum_pt v
    rw [Fintype.sum_subsingleton _ w] at hx hy
    rw [hx, hy]
  have : Unique (HomSp r s) := ⟨⟨h.some⟩, fun _ => Subsingleton.elim _ _⟩
  exact conn_eq_top_iff.mpr fun _ m _ => TopologicalSpace.IsConnBelow.of_contractibleSpace _

/-- A homotopy test graph has an edge: for a graph `T` without edges and the graph `G` with one
vertex, `Hom(T, G)` is a point. -/
theorem IsHomotopyTestGraph.exists_adj {T : SimpleGraph V} (hT : IsHomotopyTestGraph T) :
    ∃ a b, T.Adj a b := by
  by_contra! hE
  have hne : Nonempty (HomSp T.Adj (⊥ : SimpleGraph (Fin 1)).Adj) :=
    HomSp.nonempty_iff.mpr ⟨⟨fun _ => 0, fun {a b} hab => absurd hab (hE a b)⟩⟩
  have h := hT (Fin 1) ⊥ hne
  rw [conn_homSp_eq_top_of_subsingleton hne, add_top] at h
  exact not_top_lt h

/-- For a graph `T` with `χ(T) = n` that contains `K_n`, the graph `T` is a homotopy test graph if
and only if `n ≥ 2` (Theorem 7 of arXiv:1303.1277 with the degenerate cases `n = 0` and `n = 1`). -/
theorem isHomotopyTestGraph_iff_two_le {T : SimpleGraph V} {n : ℕ} (hχ : T.chromaticNumber = n)
    (hK : (⊤ : SimpleGraph (Fin n)) ⊑ T) : IsHomotopyTestGraph T ↔ 2 ≤ n := by
  refine ⟨fun h => ?_, fun hn => isHomotopyTestGraph_of_isContained hn hχ hK⟩
  obtain ⟨a, b, hab⟩ := h.exists_adj
  exact_mod_cast hχ ▸ two_le_chromaticNumber_of_adj hab

/-! ### Stiefel–Whitney test graphs -/

/-- **Proposition 8 of arXiv:1303.1277** (Kozlov): if `A → T → B` are equivariant homomorphisms,
`A` and `B` are Stiefel–Whitney test graphs and `χ(A) = χ(B)`, then `T` is a Stiefel–Whitney test
graph. The equality `χ(T) = χ(A)` follows from the homomorphisms. -/
theorem IsStiefelWhitneyTestGraph.of_between {V'' : Type} {A : SimpleGraph V'}
    {T : SimpleGraph V} {B : SimpleGraph V''} {γA : RelInvolution A.Adj} {γT : RelInvolution T.Adj}
    {γB : RelInvolution B.Adj} [γA.FlipsEdge] (hA : IsStiefelWhitneyTestGraph γA)
    (hB : IsStiefelWhitneyTestGraph γB) (hAB : A.chromaticNumber = B.chromaticNumber)
    (φ : A →g T) (hφ : ∀ v, φ (γA v) = γT (φ v)) (ψ : T →g B) (hψ : ∀ v, ψ (γT v) = γB (ψ v)) :
    IsStiefelWhitneyTestGraph γT :=
  have hTA : T.chromaticNumber = A.chromaticNumber := le_antisymm
    ((chromaticNumber_mono_of_hom ψ).trans hAB.ge) (chromaticNumber_mono_of_hom φ)
  hA.sandwich hB hTA (hTA.trans hAB) φ hφ ψ hψ

/-- The inequality `ht Hom(T, G) + χ(T) ≤ χ(G)` for every finite graph `G`. This is the definition
of a Stiefel–Whitney test graph in A. Dochtermann, C. Schultz, *Topology of Hom complexes and test
graphs for bounding chromatic number*. -/
def SatisfiesHeightBound {T : SimpleGraph V} (γ : RelInvolution T.Adj) : Prop :=
  ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
    Z2.ht (HomInv γ G.Adj) + (T.chromaticNumber : WithBot ℕ∞) ≤ G.chromaticNumber

/-- A Stiefel–Whitney test graph satisfies the bound for the chromatic number. -/
theorem IsStiefelWhitneyTestGraph.satisfiesHeightBound {T : SimpleGraph V} {γ : RelInvolution T.Adj}
    [γ.FlipsEdge] (h : IsStiefelWhitneyTestGraph γ) : SatisfiesHeightBound γ :=
  fun _ _ G => h.ht_add_le_chromaticNumber G

end TopComb.HomComplex

namespace TopComb

/-- If a point `x` of a free ℤ/2-space is joined by a path to `-x`, then the height is at least `1`:
the first Stiefel–Whitney class does not vanish. -/
theorem Z2.heightGE_one_of_joined {X : Type} [TopologicalSpace X] [MulAction ℤˣ X] [T2Space X]
    [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X] {x : X} (h : Joined x ((-1 : ℤˣ) • x)) :
    Z2.HeightGE X 1 := by
  have hX := Z2.isQuotientCoveringMap_orbitMap (X := X)
  refine ⟨hX, ⟨x⟩, fun j hj => ?_⟩
  obtain rfl : j = 0 := by omega
  exact Height.DoubleCover.w₁_ne_zero_of_joined hX h

end TopComb
