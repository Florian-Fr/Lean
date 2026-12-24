module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TopComb.Hom.Functor
public import TopComb.Hom.MorphismMaps
public import TopComb.Index.HomOddCycle

/-!
# Combinatorial Algebraic Topology, Section 18.3: Functoriality of Hom(−,−)

The graphs of the book are undirected and may have loops: they are `TopComb.LoopGraph`s, with the
homomorphisms `LoopGraph.Hom` and the isomorphisms `LoopGraph.Iso`. For two graphs `T` and `G`,

* `HomCell T.Adj G.Adj` is the poset of cells `ℱ(Hom(T, G))`;
* `HomSp T.Adj G.Adj` is the space `Hom(T, G)` in the description by points of Section 9.2.3, for
  finite `G`;
* `(orderComplex (HomCell T.Adj G.Adj)).Realization` is the realization of the barycentric
  subdivision `Bd Hom(T, G) = Δ(ℱ(Hom(T, G)))`.

For finite graphs the two spaces are homeomorphic (`section_18_3_realization`).

A homomorphism `φ : G → K` induces `HomCell.map φ` on cells and `HomSp.map φ`, the map `φ^T`, on
spaces. A homomorphism `ψ : T → G` induces `HomCell.comap ψ` and `HomSp.comap ψ`, the map `ψ_K`.
A map of Hom complexes is *polyhedral* (`HomSp.IsPolyhedral`) if it sends every closed cell onto a
closed cell and is linear on it; it is *cellular* (`HomSp.IsCellular`) if it preserves the skeleta.

An involution `γ` of `T` is a `RelInvolution T.Adj`, and `HomInv γ G.Adj` is the space `Hom(T, G)`
with the action of `ℤ₂` by `γ_G`.
-/

@[expose] public section

noncomputable section

open Finset TopComb TopComb.ProductComplex TopComb.HomComplex AbstractSimplicialComplex
open TauCeti.AbstractSimplicialComplex CategoryTheory

namespace CombinatorialAlgebraicTopology

/-! ### The two descriptions of the space -/

section Realization

variable {V W : Type} [Finite V] [Fintype W] [DecidableEq W]

/-- **The two descriptions of the space `Hom(T, G)`**, for finite graphs (used throughout Section
18.3, pp. 315–319). There is a homeomorphism from the realization of the order complex of the poset
of cells to the space of families of convex combinations. It sends the vertex `η` to the barycenter
of the cell `η`, it sends the subdivision of a closed cell onto that closed cell, and it commutes
with the actions of `Aut(T) × Aut(G)`. -/
theorem section_18_3_realization (T : LoopGraph V) (G : LoopGraph W)
    [DecidableEq (HomCell T.Adj G.Adj)] :
    ∃ e : (orderComplex (HomCell T.Adj G.Adj)).Realization ≃ₜ HomSp T.Adj G.Adj,
      (∀ (η : HomCell T.Adj G.Adj) v w, (e (AbstractSimplicialComplex.vertex _ η)).pt v w =
        if w ∈ (η.1 v).1 then (#(η.1 v).1 : ℝ)⁻¹ else 0) ∧
      (∀ (η : HomCell T.Adj G.Adj) z, e z ∈ HomSp.closedCell η.1 ↔ ∀ θ ∈ z.1.support, θ ≤ η) ∧
      ∀ (g : T.Iso T × G.Iso G) z,
        e ((orderComplexMap (HomCell.aut T.Adj G.Adj g :
          HomCell T.Adj G.Adj →o _)).realizationMap z) = g • e z := by
  refine ⟨HomSp.realizationHomeomorph _ _, fun η v w => ?_,
    fun η z => HomSp.ofRealization_mem_closedCell_iff, HomSp.ofRealization_smul⟩
  rw [HomSp.realizationHomeomorph_apply, HomSp.pt_ofRealization_vertex]
  split_ifs with h
  · exact NonemptyFinset.uniform_of_mem h
  · exact NonemptyFinset.uniform_of_notMem h

end Realization

/-! ### Section 18.3.1: Functoriality on the right -/

section Right

variable {V W W' W'' : Type} [Fintype W] [Fintype W'] [Fintype W'']

/-- **The map `φ^T`** (p. 315). For a homomorphism `φ : G → K` the map of posets
`f(η) = 2^φ ∘ η` and the map of spaces `φ^T : Hom(T, G) → Hom(T, K)`, which pushes convex
combinations forward along `φ`. The latter sends the closed cell of `η` onto the closed cell of
`f(η)`, it is a polyhedral map, and it is cellular if `T` is finite. -/
theorem section_18_3_1 [DecidableEq W'] (T : LoopGraph V) {G : LoopGraph W} {K : LoopGraph W'}
    (φ : G.Hom K) :
    (∀ (η : HomCell T.Adj G.Adj) v, ((HomCell.map φ η).1 v).1 = (η.1 v).1.image φ) ∧
    (∀ (x : HomSp T.Adj G.Adj) v w, (HomSp.map φ x).pt v w = ∑ u with φ u = w, x.pt v u) ∧
    (∀ η : HomCell T.Adj G.Adj, HomSp.map (r := T.Adj) φ '' HomSp.closedCell η.1 =
      HomSp.closedCell (HomCell.map φ η).1) ∧
    HomSp.IsPolyhedral (HomSp.map (r := T.Adj) φ) ∧
    ∀ [Fintype V], HomSp.IsCellular (HomSp.map (r := T.Adj) φ) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, HomSp.image_map_closedCell φ, HomSp.isPolyhedral_map φ,
    HomSp.isCellular_map φ⟩

/-- **The map `φ^T` and the barycentric subdivision** (p. 315). Under the homeomorphism of
`section_18_3_realization` the map `φ^T` is homotopic to the simplicial map `Δ(f)`, and equal to it
if `φ` is injective. -/
theorem section_18_3_1_realization [DecidableEq W'] (T : LoopGraph V) {G : LoopGraph W}
    {K : LoopGraph W'} [DecidableEq (HomCell T.Adj K.Adj)] (φ : G.Hom K) :
    ((HomSp.ofRealization T.Adj K.Adj).comp
      (orderComplexMap (HomCell.map φ)).realizationMap).Homotopic
        ((HomSp.map φ).comp (HomSp.ofRealization T.Adj G.Adj)) ∧
    (Function.Injective φ → (HomSp.ofRealization T.Adj K.Adj).comp
      (orderComplexMap (HomCell.map φ)).realizationMap =
        (HomSp.map φ).comp (HomSp.ofRealization T.Adj G.Adj)) :=
  ⟨HomSp.ofRealization_map_homotopic φ,
    fun h => ContinuousMap.ext (HomSp.ofRealization_map φ h)⟩

/-- **Example 18.4** (p. 316). Let `φ : K₃ → K₄` be the inclusion. The map
`φ^{K₂} : Hom(K₂, K₃) → Hom(K₂, K₄)` is an embedding of the hexagon `Bip(K₃)`. Its image is the
curve of the points `(x₀, x₁)` of `Bip(K₄)` in which the vertex `4` has the same weight in `x₀` and
`x₁` (both weights are then `0`). The complement consists of two nonempty open sets, which are
exchanged by the involution of `K₂`; in this sense the image is a meridian. -/
theorem example_18_4 : ∃ φ : (LoopGraph.complete 3).Hom (.complete 4), ⇑φ = Fin.castSucc ∧
    Topology.IsClosedEmbedding (HomSp.map (r := (LoopGraph.complete 2).Adj) φ) ∧
    Set.range (HomSp.map (r := (LoopGraph.complete 2).Adj) φ) = {x | x.pt 0 3 = x.pt 1 3} ∧
    ∃ U : Set (HomSp (LoopGraph.complete 2).Adj (LoopGraph.complete 4).Adj),
      IsOpen U ∧ U.Nonempty ∧
      IsOpen (HomSp.comap (swapInvolution 0).toRelHom ⁻¹' U) ∧
      Disjoint U (HomSp.comap (swapInvolution 0).toRelHom ⁻¹' U) ∧
      U ∪ HomSp.comap (swapInvolution 0).toRelHom ⁻¹' U =
        (Set.range (HomSp.map (r := (LoopGraph.complete 2).Adj) φ))ᶜ := by
  let φ : (LoopGraph.complete 3).Adj ↪r (LoopGraph.complete 4).Adj :=
    ⟨⟨Fin.castSucc, Fin.castSucc_injective 3⟩, fun {a b} => (Fin.castSucc_injective 3).ne_iff⟩
  have hrange : Set.range (HomSp.map (r := (LoopGraph.complete 2).Adj) φ.toRelHom) =
      {x | x.pt 0 3 = x.pt 1 3} := by
    rw [HomSp.range_map]
    ext x
    have h3 : (3 : Fin 4) ∉ Set.range φ := by
      rintro ⟨i, hi : i.castSucc = 3⟩
      exact (Fin.castSucc_lt_last i).ne hi
    refine ⟨fun h => (h 0 3 h3).trans (h 1 3 h3).symm, fun (h : x.pt 0 3 = x.pt 1 3) v w hw => ?_⟩
    have hw3 : w = 3 := by
      by_contra hne
      exact hw ⟨w.castPred hne, show (w.castPred hne).castSucc = w from Fin.castSucc_castPred w hne⟩
    subst hw3
    have h0 : x.pt 0 3 = 0 := by
      by_contra h0
      exact x.rel (show (LoopGraph.complete 2).Adj 0 1 from Fin.zero_ne_one) h0 (h ▸ h0) rfl
    match v with
    | 0 => exact h0
    | 1 => exact h ▸ h0
  have hc (v : Fin 2) : Continuous
      fun x : HomSp (LoopGraph.complete 2).Adj (LoopGraph.complete 4).Adj => x.pt v 3 :=
    (continuous_apply 3).comp (HomSp.continuous_pt_apply v)
  have hswap (x : HomSp (LoopGraph.complete 2).Adj (LoopGraph.complete 4).Adj) :
      x ∈ HomSp.comap (swapInvolution 0).toRelHom ⁻¹' {x | x.pt 0 3 < x.pt 1 3} ↔
        x.pt 1 3 < x.pt 0 3 := Iff.rfl
  have hU : IsOpen {x : HomSp (LoopGraph.complete 2).Adj (LoopGraph.complete 4).Adj |
      x.pt 0 3 < x.pt 1 3} := isOpen_lt (hc 0) (hc 1)
  refine ⟨φ.toRelHom, rfl, HomSp.isClosedEmbedding_map φ.injective, hrange,
    {x | x.pt 0 3 < x.pt 1 3}, hU, ?_, hU.preimage (HomSp.comap _).continuous, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := HomSp.cell_surjective (HomCell.ofHom
      (⟨![0, 3], fun {a b} => (show ∀ a b : Fin 2, a ≠ b → (![0, 3] : Fin 2 → Fin 4) a ≠
        (![0, 3] : Fin 2 → Fin 4) b by decide) a b⟩ : (LoopGraph.complete 2).Hom (.complete 4)))
    have h (v : Fin 2) (w : Fin 4) : x.pt v w ≠ 0 ↔ w = (![0, 3] : Fin 2 → Fin 4) v := by
      rw [← HomSp.mem_cell, hx]
      exact mem_singleton
    refine ⟨x, ?_⟩
    change x.pt 0 3 < x.pt 1 3
    rw [not_not.1 (mt (h 0 3).1 (by decide))]
    exact lt_of_le_of_ne (x.pt_nonneg 1 3) ((h 1 3).2 rfl).symm
  · exact Set.disjoint_left.2 fun x (h : x.pt 0 3 < x.pt 1 3) h' => lt_asymm h ((hswap x).1 h')
  · rw [hrange]
    ext x
    exact (or_congr Iff.rfl (hswap x)).trans (lt_or_lt_iff_ne (a := x.pt 0 3) (b := x.pt 1 3))

/-- **Proposition 18.5** (p. 316). `Hom(T, −)` is a covariant functor: `(id_G)^T = id` and
`(ψ ∘ φ)^T = ψ^T ∘ φ^T`, for the posets of cells and for the spaces. -/
theorem proposition_18_5 [DecidableEq W] [DecidableEq W'] [DecidableEq W''] (T : LoopGraph V)
    {G : LoopGraph W} {K : LoopGraph W'} {L : LoopGraph W''} (φ : G.Hom K) (ψ : K.Hom L) :
    (∀ η : HomCell T.Adj G.Adj, HomCell.map (RelHom.id G.Adj) η = η) ∧
    (∀ η : HomCell T.Adj G.Adj, HomCell.map (ψ.comp φ) η = HomCell.map ψ (HomCell.map φ η)) ∧
    HomSp.map (r := T.Adj) (RelHom.id G.Adj) = ContinuousMap.id _ ∧
    HomSp.map (r := T.Adj) (ψ.comp φ) = (HomSp.map ψ).comp (HomSp.map φ) :=
  ⟨fun _ => Subtype.ext <| funext fun _ => Subtype.ext image_id,
    fun _ => Subtype.ext <| funext fun _ => Subtype.ext (image_image (f := φ) (g := ψ)).symm,
    HomSp.map_id, HomSp.map_comp ψ φ⟩

open scoped Classical in
/-- **Proposition 18.5** (p. 316), in the language of categories: for a graph `T` there are functors
from the category of graphs to that of posets and from the category of finite graphs to that of
topological spaces, given by `G ↦ ℱ(Hom(T, G))` and `G ↦ Hom(T, G)` on objects and by the maps
induced by homomorphisms. -/
theorem proposition_18_5_functor (T : LoopGraph V) :
    (∃ F : LoopGraphCat.{0} ⥤ PartOrd.{0}, ∃ h : ∀ G, F.obj G = .of (HomCell T.Adj G.graph.Adj),
      ∀ {G K : LoopGraphCat.{0}} (φ : G ⟶ K), F.map φ =
        eqToHom (h G) ≫ PartOrd.ofHom (HomCell.map (LoopGraphCat.hom φ)) ≫ eqToHom (h K).symm) ∧
    ∃ F : FinLoopGraphCat ⥤ TopCat.{0}, ∃ h : ∀ G, F.obj G = .of (HomSp T.Adj G.obj.graph.Adj),
      ∀ {G K : FinLoopGraphCat} (φ : G ⟶ K), F.map φ =
        eqToHom (h G) ≫ TopCat.ofHom (HomSp.map (LoopGraphCat.hom φ.hom)) ≫
          eqToHom (h K).symm :=
  ⟨⟨HomCell.bifunctor.obj (.op (.of V T)), fun _ => rfl, fun _ => rfl⟩,
    HomSp.bifunctor.obj (.op (.of V T)), fun _ => rfl, fun _ => rfl⟩

end Right

/-! ### Section 18.3.2: The action of `Aut(G)` on `Hom(T, G)` -/

section AutRight

variable {V W : Type} [Fintype W] [DecidableEq W]

/-- **Proposition 18.6** (p. 316). `φ ↦ φ^T` is a homomorphism of groups from `Aut(G)` to the group
of automorphisms of `Hom(T, G)`: to the group of automorphisms of the poset of cells, and to the
group of homeomorphisms of the space. The automorphisms act by polyhedral maps, and by cellular
maps if `T` is finite. -/
theorem proposition_18_6 (T : LoopGraph V) (G : LoopGraph W) :
    (∃ ρ : G.Iso G →* (HomCell T.Adj G.Adj ≃o HomCell T.Adj G.Adj),
      ∀ φ η, ρ φ η = HomCell.map φ.toRelEmbedding.toRelHom η) ∧
    ∃ ρ : G.Iso G →* (HomSp T.Adj G.Adj ≃ₜ HomSp T.Adj G.Adj),
      (∀ φ x, ρ φ x = HomSp.map φ.toRelEmbedding.toRelHom x) ∧
      ∀ φ, HomSp.IsPolyhedral (ρ φ) ∧ ∀ [Fintype V], HomSp.IsCellular (ρ φ) :=
  ⟨⟨HomCell.autRight _ _, HomCell.autRight_apply⟩, HomSp.autRight _ _, HomSp.autRight_apply,
    fun φ => ⟨HomSp.isPolyhedral_map φ.toRelEmbedding.toRelHom,
      HomSp.isCellular_map φ.toRelEmbedding.toRelHom⟩⟩

/-- The automorphisms of the complete graph `K_n` are the permutations of its vertices. -/
def completeIso (n : ℕ) : Equiv.Perm (Fin n) ≃* (LoopGraph.complete n).Iso (.complete n) where
  toFun σ := ⟨σ, fun {_ _} => σ.injective.ne_iff⟩
  invFun φ := φ.toEquiv
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem completeIso_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    completeIso n σ i = σ i := rfl

/-- **Example 18.7 (1)** (p. 316). The automorphism group of `K₃` is the symmetric group `S₃`. Let
`{i, j, k}` be the set of vertices. The transposition of `i` and `j` acts on the hexagon
`Bip(K₃) = Hom(K₂, K₃)` as an involution, and its fixed points are the barycenters of the two sides
`({i, j}, {k})` and `({k}, {i, j})`. These sides are opposite: they are disjoint, and the involution
of `K₂` exchanges them. -/
theorem example_18_7_1 :
    Nonempty ((LoopGraph.complete 3).Iso (.complete 3) ≃* Equiv.Perm (Fin 3)) ∧
    ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      ∃ η η' : HomCell (LoopGraph.complete 2).Adj (LoopGraph.complete 3).Adj,
        ((η.1 0).1 = {i, j} ∧ (η.1 1).1 = {k}) ∧ ((η'.1 0).1 = {k} ∧ (η'.1 1).1 = {i, j}) ∧
        dim η.1 = 1 ∧ dim η'.1 = 1 ∧ HomCell.comap (swapInvolution 0).toRelHom η = η' ∧
        Disjoint (HomSp.closedCell η.1 : Set (HomSp (LoopGraph.complete 2).Adj
          (LoopGraph.complete 3).Adj)) (HomSp.closedCell η'.1) ∧
        (∀ x, HomSp.autRight _ _ (completeIso 3 (Equiv.swap i j))
          (HomSp.autRight (LoopGraph.complete 2).Adj _ (completeIso 3 (Equiv.swap i j)) x) = x) ∧
        {x | HomSp.autRight (LoopGraph.complete 2).Adj _ (completeIso 3 (Equiv.swap i j)) x = x} =
          {HomSp.ofRealization _ _ (AbstractSimplicialComplex.vertex _ η),
            HomSp.ofRealization _ _ (AbstractSimplicialComplex.vertex _ η')} := by
  refine ⟨⟨(completeIso 3).symm⟩, fun i j k hij hik hjk => ?_⟩
  let A : NonemptyFinset (Fin 3) := ⟨{i, j}, insert_nonempty _ _⟩
  let B : NonemptyFinset (Fin 3) := ⟨{k}, singleton_nonempty _⟩
  have hAB : ∀ u ∈ A.1, ∀ w ∈ B.1, u ≠ w := by
    intro u hu w hw
    rw [mem_singleton.1 hw]
    rcases mem_insert.1 hu with rfl | hu
    exacts [hik, mem_singleton.1 hu ▸ hjk]
  let η : HomCell (LoopGraph.complete 2).Adj (LoopGraph.complete 3).Adj := ⟨![A, B], by
    intro a b hab u hu w hw
    match a, b with
    | 0, 0 => exact (hab rfl).elim
    | 0, 1 => exact hAB u hu w hw
    | 1, 0 => exact (hAB w hw u hu).symm
    | 1, 1 => exact (hab rfl).elim⟩
  let η' : HomCell (LoopGraph.complete 2).Adj (LoopGraph.complete 3).Adj := ⟨![B, A], by
    intro a b hab u hu w hw
    match a, b with
    | 0, 0 => exact (hab rfl).elim
    | 0, 1 => exact (hAB w hw u hu).symm
    | 1, 0 => exact hAB u hu w hw
    | 1, 1 => exact (hab rfl).elim⟩
  have hA : #A.1 = 2 := card_pair hij
  have huniv : (univ : Finset (Fin 3)) = {i, j, k} := by
    revert i j k
    decide
  have hpt (x : HomSp (LoopGraph.complete 2).Adj (LoopGraph.complete 3).Adj) (v : Fin 2)
      (c : Fin 3) : (HomSp.autRight (LoopGraph.complete 2).Adj _ (completeIso 3 (Equiv.swap i j))
        x).pt v (Equiv.swap i j c) = x.pt v c :=
    HomSp.pt_map_apply (completeIso 3 (Equiv.swap i j)).injective x v c
  have hinv (x) : HomSp.autRight _ _ (completeIso 3 (Equiv.swap i j))
      (HomSp.autRight (LoopGraph.complete 2).Adj _ (completeIso 3 (Equiv.swap i j)) x) = x := by
    refine HomSp.ext <| funext fun v => funext fun c => ?_
    rw [← hpt x v c, ← hpt _ v (Equiv.swap i j c), Equiv.swap_apply_self]
  -- a point is fixed if and only if the weights of `i` and `j` agree
  have hfix (x : HomSp (LoopGraph.complete 2).Adj (LoopGraph.complete 3).Adj) :
      HomSp.autRight _ _ (completeIso 3 (Equiv.swap i j)) x = x ↔ ∀ v, x.pt v i = x.pt v j := by
    refine ⟨fun h v => ?_, fun h => HomSp.ext <| funext fun v => funext fun c => ?_⟩
    · have := hpt x v j
      rwa [h, Equiv.swap_apply_right] at this
    · have hc : x.pt v (Equiv.swap i j c) = x.pt v c := by
        by_cases hi : c = i
        · rw [hi, Equiv.swap_apply_left, h]
        by_cases hj : c = j
        · rw [hj, Equiv.swap_apply_right, h]
        · rw [Equiv.swap_apply_of_ne_of_ne hi hj]
      rw [← hc, ← hpt x v (Equiv.swap i j c), Equiv.swap_apply_self]
  have hext {x y : HomSp (LoopGraph.complete 2).Adj (LoopGraph.complete 3).Adj}
      (h : ∀ v, x.pt v i = y.pt v i ∧ x.pt v j = y.pt v j ∧ x.pt v k = y.pt v k) : x = y := by
    refine HomSp.ext <| funext fun v => funext fun c => ?_
    have hc := mem_univ c
    rw [huniv, mem_insert, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    exacts [(h v).1, (h v).2.1, (h v).2.2]
  have hsum (x : HomSp (LoopGraph.complete 2).Adj (LoopGraph.complete 3).Adj) (v : Fin 2) :
      x.pt v i + (x.pt v j + x.pt v k) = 1 := by
    rw [← x.sum_pt v, huniv, sum_insert (by simp [hij, hik]), sum_pair hjk]
  have hrel (x : HomSp (LoopGraph.complete 2).Adj (LoopGraph.complete 3).Adj) (c : Fin 3)
      (h : x.pt 0 c ≠ 0) : x.pt 1 c = 0 := by
    by_contra h'
    exact x.rel (show (LoopGraph.complete 2).Adj 0 1 from Fin.zero_ne_one) h h' rfl
  -- the weights of the two barycenters
  have uAi : NonemptyFinset.uniform A i = 2⁻¹ := by
    rw [NonemptyFinset.uniform_of_mem (mem_insert_self _ _), hA, Nat.cast_ofNat]
  have uAj : NonemptyFinset.uniform A j = 2⁻¹ := by
    rw [NonemptyFinset.uniform_of_mem (mem_insert_of_mem (mem_singleton_self _)), hA,
      Nat.cast_ofNat]
  have uAk : NonemptyFinset.uniform A k = 0 :=
    NonemptyFinset.uniform_of_notMem fun h => hAB k h k (mem_singleton_self _) rfl
  have uBi : NonemptyFinset.uniform B i = 0 :=
    NonemptyFinset.uniform_of_notMem fun h => hik (mem_singleton.1 h)
  have uBj : NonemptyFinset.uniform B j = 0 :=
    NonemptyFinset.uniform_of_notMem fun h => hjk (mem_singleton.1 h)
  have uBk : NonemptyFinset.uniform B k = 1 := by
    rw [NonemptyFinset.uniform_of_mem (mem_singleton_self _), card_singleton, Nat.cast_one, inv_one]
  have hη (v : Fin 2) (c : Fin 3) : (HomSp.ofRealization _ _
      (AbstractSimplicialComplex.vertex _ η)).pt v c = NonemptyFinset.uniform (![A, B] v) c :=
    HomSp.pt_ofRealization_vertex η v c
  have hη' (v : Fin 2) (c : Fin 3) : (HomSp.ofRealization _ _
      (AbstractSimplicialComplex.vertex _ η')).pt v c = NonemptyFinset.uniform (![B, A] v) c :=
    HomSp.pt_ofRealization_vertex η' v c
  refine ⟨η, η', ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, hinv, ?_⟩
  · refine (Fin.sum_univ_two _).trans ?_
    change #A.1 - 1 + (#B.1 - 1) = 1
    rw [hA, card_singleton]
  · refine (Fin.sum_univ_two _).trans ?_
    change #B.1 - 1 + (#A.1 - 1) = 1
    rw [hA, card_singleton]
  · refine Subtype.ext <| funext fun v => ?_
    match v with
    | 0 => rfl
    | 1 => rfl
  · refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨c, hc⟩ := x.exists_pt_ne_zero 0
    exact hAB c (hx 0 c hc) c (hx' 0 c hc) rfl
  · ext x
    refine (hfix x).trans ⟨fun h => ?_, ?_⟩
    · have h₀ := hsum x 0
      have h₁ := hsum x 1
      have e₀ := h 0
      have e₁ := h 1
      by_cases h0 : x.pt 0 i = 0
      · have hk : x.pt 0 k = 1 := by linarith
        have hk' := hrel x k (hk ▸ one_ne_zero)
        refine Or.inr (hext fun v => ?_)
        rw [hη', hη', hη']
        match v with
        | 0 => exact ⟨h0.trans uBi.symm, (e₀.symm.trans h0).trans uBj.symm, hk.trans uBk.symm⟩
        | 1 => exact ⟨Eq.trans (by linarith) uAi.symm, Eq.trans (by linarith) uAj.symm,
            hk'.trans uAk.symm⟩
      · have hi := hrel x i h0
        have hk : x.pt 1 k = 1 := by linarith
        have hk' : x.pt 0 k = 0 := by
          by_contra hne
          exact one_ne_zero (hk.symm.trans (hrel x k hne))
        refine Or.inl (hext fun v => ?_)
        rw [hη, hη, hη]
        match v with
        | 0 => exact ⟨Eq.trans (by linarith) uAi.symm, Eq.trans (by linarith) uAj.symm,
            hk'.trans uAk.symm⟩
        | 1 => exact ⟨hi.trans uBi.symm, (e₁.symm.trans hi).trans uBj.symm, hk.trans uBk.symm⟩
    · rintro (rfl | rfl) v
      · rw [hη, hη]
        match v with
        | 0 => exact uAi.trans uAj.symm
        | 1 => exact uBi.trans uBj.symm
      · rw [hη', hη']
        match v with
        | 0 => exact uBi.trans uBj.symm
        | 1 => exact uAi.trans uAj.symm

/-- **Example 18.7 (2)** (p. 316). The symmetric group `S_n` acts on `Hom(G, K_n)` by polyhedral
maps, which are cellular if `G` is finite: `σ` permutes the colours. The vertices of `Hom(G, K_n)`
are the colourings of `G` with `n` colours. -/
theorem example_18_7_2 (G : LoopGraph V) (n : ℕ) :
    (∃ ρ : Equiv.Perm (Fin n) →* (HomSp G.Adj (LoopGraph.complete n).Adj ≃ₜ
        HomSp G.Adj (LoopGraph.complete n).Adj),
      (∀ σ x v c, (ρ σ x).pt v (σ c) = x.pt v c) ∧
      ∀ σ, HomSp.IsPolyhedral (ρ σ) ∧ ∀ [Fintype V], HomSp.IsCellular (ρ σ)) ∧
    ∀ c : V → Fin n, vertexCell c ∈ homCells G.Adj (LoopGraph.complete n).Adj ↔
      ∀ v w, G.Adj v w → c v ≠ c w := by
  refine ⟨⟨(HomSp.autRight _ _).comp (completeIso n).toMonoidHom, fun σ x v c => ?_, fun σ =>
    ⟨HomSp.isPolyhedral_map (completeIso n σ).toRelEmbedding.toRelHom,
      HomSp.isCellular_map (completeIso n σ).toRelEmbedding.toRelHom⟩⟩, fun c => ?_⟩
  · exact HomSp.pt_map_apply (completeIso n σ).injective x v c
  · rw [vertexCell_mem_homCells]
    exact ⟨by rintro ⟨f, rfl⟩ v w h; exact f.map_rel h, fun h => ⟨⟨c, h _ _⟩, rfl⟩⟩

end AutRight

/-! ### Section 18.3.3: Functoriality on the left -/

section Left

variable {U V V' W : Type} [Fintype W]

/-- **The map `ψ_K`** (pp. 316–317). For a homomorphism `ψ : T → G` the order-preserving map
`g(η)(v) = η(ψ(v))` of the posets of cells, and the map of spaces `ψ_K : Hom(G, K) → Hom(T, K)`,
`x ↦ x ∘ ψ`. Under the homeomorphism of `section_18_3_realization` the latter is the simplicial map
`Δ(g)` of the barycentric subdivisions. -/
theorem section_18_3_3 {T : LoopGraph V} {G : LoopGraph V'} (K : LoopGraph W)
    [DecidableEq (HomCell T.Adj K.Adj)] (ψ : T.Hom G) :
    (∀ (η : HomCell G.Adj K.Adj) v, (HomCell.comap ψ η).1 v = η.1 (ψ v)) ∧
    (∀ (x : HomSp G.Adj K.Adj) v, (HomSp.comap ψ x).pt v = x.pt (ψ v)) ∧
    ∀ z, HomSp.ofRealization T.Adj K.Adj ((orderComplexMap (HomCell.comap ψ)).realizationMap z) =
      HomSp.comap ψ (HomSp.ofRealization G.Adj K.Adj z) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, HomSp.ofRealization_comap ψ⟩

/-- **Example 18.8** (p. 317). There are homomorphisms `ψ : L₃ → K₂`, and none of the induced maps
`ψ_{K₃} : Bip(K₃) → Hom(L₃, K₃)` is cellular: there is an edge `η` of `Bip(K₃)` for which
`g(η)` has dimension `2`. The map is simplicial on the barycentric subdivisions. -/
theorem example_18_8 [DecidableEq (HomCell (LoopGraph.ofSimple (SimpleGraph.pathGraph 3)).Adj
      (LoopGraph.complete 3).Adj)] :
    Nonempty ((LoopGraph.ofSimple (SimpleGraph.pathGraph 3)).Hom (.complete 2)) ∧
    ∀ ψ : (LoopGraph.ofSimple (SimpleGraph.pathGraph 3)).Hom (.complete 2),
      (∃ η : HomCell (LoopGraph.complete 2).Adj (LoopGraph.complete 3).Adj,
        dim η.1 = 1 ∧ dim (HomCell.comap ψ η).1 = 2) ∧
      ¬ HomSp.IsCellular (HomSp.comap (s := (LoopGraph.complete 3).Adj) ψ) ∧
      ∀ z, HomSp.ofRealization _ _ ((orderComplexMap (HomCell.comap ψ)).realizationMap z) =
        HomSp.comap (s := (LoopGraph.complete 3).Adj) ψ (HomSp.ofRealization _ _ z) := by
  refine ⟨⟨⟨![0, 1, 0], fun {a b} h => ?_⟩⟩, fun ψ => ?_⟩
  · exact (show ∀ a b : Fin 3, a.val + 1 = b.val ∨ b.val + 1 = a.val →
      (![0, 1, 0] : Fin 3 → Fin 2) a ≠ (![0, 1, 0] : Fin 3 → Fin 2) b by decide) a b
        (SimpleGraph.pathGraph_adj.1 h)
  · have h01 : ψ 0 ≠ ψ 1 := ψ.map_rel (a := 0) (b := 1) (SimpleGraph.pathGraph_adj.2 (Or.inl rfl))
    have h21 : ψ 2 ≠ ψ 1 := ψ.map_rel (a := 2) (b := 1) (SimpleGraph.pathGraph_adj.2 (Or.inr rfl))
    -- the edge with the set `{0, 1}` at `ψ 0 = ψ 2` and `{2}` at `ψ 1`
    let f (v : Fin 2) : NonemptyFinset (Fin 3) :=
      if v = ψ 1 then ⟨{2}, singleton_nonempty _⟩ else ⟨{0, 1}, insert_nonempty _ _⟩
    have hf₁ : f (ψ 1) = ⟨{2}, singleton_nonempty _⟩ := ite_eq_left rfl
    have hf₀ {v : Fin 2} (hv : v ≠ ψ 1) : f v = ⟨{0, 1}, insert_nonempty _ _⟩ := ite_eq_right hv
    let η : HomCell (LoopGraph.complete 2).Adj (LoopGraph.complete 3).Adj := ⟨f, by
      have key : ∀ u ∈ ({2} : Finset (Fin 3)), ∀ w ∈ ({0, 1} : Finset (Fin 3)), u ≠ w := by decide
      intro a b (hab : a ≠ b) u hu w hw
      by_cases ha : a = ψ 1
      · rw [ha, hf₁] at hu
        rw [hf₀ fun hb => hab (ha.trans hb.symm)] at hw
        exact key u hu w hw
      · have hb : b = ψ 1 :=
          (show ∀ a b c : Fin 2, a ≠ b → a ≠ c → b = c by decide) a b _ hab ha
        rw [hf₀ ha] at hu
        rw [hb, hf₁] at hw
        exact (key w hw u hu).symm⟩
    have hη : dim η.1 = 1 := by
      have huniv : (univ : Finset (Fin 2)) = {ψ 0, ψ 1} := by
        revert h01
        generalize ψ 1 = c
        generalize ψ 0 = d
        revert c d
        decide
      change ∑ v, (#(f v).1 - 1) = 1
      rw [huniv, sum_pair h01, hf₁, hf₀ h01]
      rfl
    have hη' : dim (HomCell.comap ψ η).1 = 2 := by
      change ∑ v, (#(f (ψ v)).1 - 1) = 2
      rw [Fin.sum_univ_three, hf₁, hf₀ h01, hf₀ h21]
      rfl
    refine ⟨⟨η, hη, hη'⟩, fun h => ?_, HomSp.ofRealization_comap ψ⟩
    obtain ⟨x, hx⟩ := HomSp.cell_surjective η
    have := HomSp.isCellular_iff.1 h x
    rw [HomSp.cell_comap, hx, hη, hη'] at this
    omega

/-- **Proposition 18.9** (p. 317). If `ψ : T → G` is injective on the vertices, then `ψ_K` is a
polyhedral map: it sends the closed cell of `η` onto the closed cell of `η ∘ ψ` and is linear on it.
For finite `T` and `G` the dimension of the cells is not raised, and `ψ_K` is cellular. -/
theorem proposition_18_9 {T : LoopGraph V} {G : LoopGraph V'} (K : LoopGraph W) (ψ : T.Hom G)
    (hψ : Function.Injective ψ) :
    HomSp.IsPolyhedral (HomSp.comap (s := K.Adj) ψ) ∧
    (∀ η : HomCell G.Adj K.Adj, HomSp.comap ψ '' HomSp.closedCell η.1 =
      (HomSp.closedCell (HomCell.comap ψ η).1 : Set (HomSp T.Adj K.Adj))) ∧
    ∀ [Fintype V] [Fintype V'], (∀ η : HomCell G.Adj K.Adj, dim (HomCell.comap ψ η).1 ≤ dim η.1) ∧
      HomSp.IsCellular (HomSp.comap (s := K.Adj) ψ) :=
  ⟨HomSp.isPolyhedral_comap hψ, HomSp.image_comap_closedCell hψ,
    HomCell.dim_comap_le hψ, HomSp.isCellular_comap hψ⟩

/-- **Proposition 18.10** (p. 318). `Hom(−, K)` is a contravariant functor: `(id_T)_K = id` and
`ψ_K ∘ φ_K = (φ ∘ ψ)_K`, for the posets of cells and for the spaces. -/
theorem proposition_18_10 {T : LoopGraph U} {G : LoopGraph V} {L : LoopGraph V'} (K : LoopGraph W)
    (ψ : T.Hom G) (φ : G.Hom L) :
    (∀ η : HomCell T.Adj K.Adj, HomCell.comap (RelHom.id T.Adj) η = η) ∧
    (∀ η : HomCell L.Adj K.Adj, HomCell.comap ψ (HomCell.comap φ η) =
      HomCell.comap (φ.comp ψ) η) ∧
    HomSp.comap (s := K.Adj) (RelHom.id T.Adj) = ContinuousMap.id _ ∧
    (HomSp.comap ψ).comp (HomSp.comap φ) = HomSp.comap (s := K.Adj) (φ.comp ψ) :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩

open scoped Classical in
/-- **Proposition 18.10** (p. 318), in the language of categories: for a finite graph `K` there are
functors from the opposite of the category of graphs to the categories of posets and of topological
spaces, given by `T ↦ ℱ(Hom(T, K))` and `T ↦ Hom(T, K)` on objects and by the maps induced by
homomorphisms. -/
theorem proposition_18_10_functor (K : LoopGraph W) :
    (∃ F : LoopGraphCat.{0}ᵒᵖ ⥤ PartOrd.{0},
      ∃ h : ∀ T, F.obj T = .of (HomCell T.unop.graph.Adj K.Adj),
      ∀ {G T : LoopGraphCat.{0}ᵒᵖ} (ψ : G ⟶ T), F.map ψ = eqToHom (h G) ≫
        PartOrd.ofHom (HomCell.comap (LoopGraphCat.hom ψ.unop)) ≫ eqToHom (h T).symm) ∧
    ∃ F : LoopGraphCat.{0}ᵒᵖ ⥤ TopCat.{0},
      ∃ h : ∀ T, F.obj T = .of (HomSp T.unop.graph.Adj K.Adj),
      ∀ {G T : LoopGraphCat.{0}ᵒᵖ} (ψ : G ⟶ T), F.map ψ = eqToHom (h G) ≫
        TopCat.ofHom (HomSp.comap (LoopGraphCat.hom ψ.unop)) ≫ eqToHom (h T).symm := by
  refine ⟨⟨HomCell.bifunctor.flip.obj (.of W K), fun _ => rfl, fun _ => rfl⟩, ?_⟩
  exact ⟨{ obj := fun T => .of (HomSp T.unop.graph.Adj K.Adj)
           map := fun ψ => TopCat.ofHom (HomSp.comap (LoopGraphCat.hom ψ.unop)) },
    fun _ => rfl, fun _ => rfl⟩

end Left

/-! ### Section 18.3.4: The action of `Aut(T)` on `Hom(T, G)` -/

section AutLeft

variable {V W : Type} [Fintype W]

/-- **Proposition 18.11** (p. 318). The group `Aut(T)` acts on `Hom(T, G)` by polyhedral maps, which
are cellular if `T` is finite. The automorphism `φ` acts as the map `(φ⁻¹)_G`, so that the action
is a homomorphism of groups. -/
theorem proposition_18_11 [DecidableEq W] (T : LoopGraph V) (G : LoopGraph W) :
    (∃ ρ : T.Iso T →* (HomCell T.Adj G.Adj ≃o HomCell T.Adj G.Adj),
      ∀ φ η, ρ φ η = HomCell.comap φ.symm.toRelEmbedding.toRelHom η) ∧
    ∃ ρ : T.Iso T →* (HomSp T.Adj G.Adj ≃ₜ HomSp T.Adj G.Adj),
      (∀ φ x, ρ φ x = HomSp.comap φ.symm.toRelEmbedding.toRelHom x) ∧
      ∀ φ, HomSp.IsPolyhedral (ρ φ) ∧ ∀ [Fintype V], HomSp.IsCellular (ρ φ) := by
  have h (φ : T.Iso T) : (HomSp.autLeft T.Adj G.Adj φ : HomSp T.Adj G.Adj → _) =
      HomSp.comap φ.symm.toRelEmbedding.toRelHom := funext (HomSp.autLeft_apply φ)
  refine ⟨⟨HomCell.autLeft _ _, HomCell.autLeft_apply⟩, HomSp.autLeft _ _, HomSp.autLeft_apply,
    fun φ => ?_⟩
  rw [h]
  exact ⟨HomSp.isPolyhedral_comap φ.symm.injective, HomSp.isCellular_comap φ.symm.injective⟩

/-- **Proposition 18.12** (p. 318). Let `G` be a graph without loops and `γ : T → T` a homomorphism,
for example an automorphism, such that `(v, γ(v)) ∈ E(T)` for some vertex `v`. Then `γ_G` has no
fixed points, and no cell is mapped to itself. -/
theorem proposition_18_12 {T : LoopGraph V} {G : LoopGraph W} (hG : G.IsLoopless) (γ : T.Hom T)
    {v : V} (hv : T.Adj v (γ v)) :
    (∀ x : HomSp T.Adj G.Adj, HomSp.comap γ x ≠ x) ∧
      ∀ η : HomCell T.Adj G.Adj, HomCell.comap γ η ≠ η :=
  have : Std.Irrefl G.Adj := ⟨hG⟩
  ⟨HomSp.comap_ne_self hv, HomCell.comap_ne_self hv⟩

/-- **`Hom(T, G)` as a `ℤ₂`-space** (p. 318, after Proposition 18.12). If `G` has no loops and `γ`
is an involution of `T` that flips an edge, then `ℤ₂` acts freely on `Hom(T, G)`, and the generator
acts as `γ_G`. -/
theorem section_18_3_4 {T : LoopGraph V} {G : LoopGraph W} (hG : G.IsLoopless)
    (γ : RelInvolution T.Adj) (hγ : ∃ v, T.Adj v (γ v)) :
    ContinuousConstSMul ℤˣ (HomInv γ G.Adj) ∧
    (∀ x : HomInv γ G.Adj, HomInv.toHomSp γ ((-1 : ℤˣ) • x) =
      HomSp.comap γ.toRelHom (HomInv.toHomSp γ x)) ∧
    ∀ (g : ℤˣ) (x : HomInv γ G.Adj), g • x = x → g = 1 := by
  have : Std.Irrefl G.Adj := ⟨hG⟩
  have : γ.FlipsEdge := ⟨hγ⟩
  exact ⟨inferInstance, HomInv.neg_one_smul, fun g x h => IsCancelSMul.eq_one_of_smul h⟩

private theorem val_sub_fin {n : ℕ} (a b : Fin n) :
    (b.val ≤ a.val → (a - b).val = a.val - b.val) ∧
      (a.val < b.val → (a - b).val = n - b.val + a.val) := by
  have ha := a.isLt
  have hb := b.isLt
  rw [Fin.val_sub]
  refine ⟨fun h => ?_, fun h => Nat.mod_eq_of_lt (by omega)⟩
  rw [show n - b.val + a.val = (a.val - b.val) + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

/-- **The reflections of `K₂`, `C_{2r+1}` and `C_{2r}`** (p. 318): the exchange of the vertices of
`K₂`, the reflection `v ↦ -v` of `C_{2r+1}` for `r ≥ 1`, and the reflection `v ↦ 1 - v` of `C_{2r}`
for `r ≥ 2` are involutions that flip an edge. In the last case exactly two edges are flipped,
`{0, 1}` and `{r, r + 1}`. -/
theorem section_18_3_4_reflections :
    (∃ γ : RelInvolution (LoopGraph.complete 2).Adj, (∀ v, γ v = Equiv.swap 0 1 v) ∧
      (LoopGraph.complete 2).Adj 0 (γ 0)) ∧
    (∀ r : ℕ, 1 ≤ r → ∃ γ : RelInvolution (SimpleGraph.cycleGraph (2 * r + 1)).Adj,
      (∀ v, γ v = -v) ∧ ∃ v, (SimpleGraph.cycleGraph (2 * r + 1)).Adj v (γ v)) ∧
    ∀ r : ℕ, 2 ≤ r → ∀ [NeZero (2 * r)],
      ∃ γ : RelInvolution (SimpleGraph.cycleGraph (2 * r)).Adj, (∀ v, γ v = 1 - v) ∧
        ∀ v, (SimpleGraph.cycleGraph (2 * r)).Adj v (γ v) ↔
          v.val = 0 ∨ v.val = 1 ∨ v.val = r ∨ v.val = r + 1 := by
  refine ⟨⟨swapInvolution 0, swapInvolution_apply 0, ?_⟩, fun r hr => ?_, fun r hr _ => ?_⟩
  · exact Fin.zero_ne_one
  · have : NeZero r := ⟨by omega⟩
    exact ⟨oddCycleInvolution r, fun _ => rfl, RelInvolution.FlipsEdge.exists_rel⟩
  · refine ⟨⟨⟨fun v => 1 - v, fun {a b} h => ?_⟩, fun v => sub_sub_cancel 1 v⟩, fun _ => rfl,
      fun v => ?_⟩
    · rw [SimpleGraph.cycleGraph_adj'] at h ⊢
      rw [sub_sub_sub_cancel_left, sub_sub_sub_cancel_left]
      exact h.symm
    · have h1 : (1 : Fin (2 * r)).val = 1 := by
        rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      have hv := v.isLt
      have hw := val_sub_fin 1 v
      have hw' := val_sub_fin v (1 - v)
      have hw'' := val_sub_fin (1 - v) v
      change (SimpleGraph.cycleGraph (2 * r)).Adj v (1 - v) ↔ _
      rw [SimpleGraph.cycleGraph_adj']
      omega

/-- **The `ℤ₂`-space and the subdivision** (p. 318). For finite graphs and an involution `γ` of
`T`, the homeomorphism of `section_18_3_realization` is equivariant for the action of `ℤ₂` on
`Hom(T, G)` by `γ_G` and the simplicial action on the barycentric subdivision. -/
theorem section_18_3_4_realization [Finite V] {T : LoopGraph V} (γ : RelInvolution T.Adj)
    (G : LoopGraph W) : ∃ e : HomInvCells γ G.Adj ≃ₜ HomInv γ G.Adj,
      (∀ z, HomInv.toHomSp γ (e z) =
        HomSp.ofRealization T.Adj G.Adj (HomInvCells.toRealization γ z)) ∧
      ∀ (g : ℤˣ) z, e (g • z) = g • e z :=
  ⟨HomSp.realizationHomeomorph _ _, fun _ => rfl, (HomInvCells.toHomInv γ G.Adj).map_smul⟩

end AutLeft

/-! ### Section 18.3.5: Commuting relations -/

section Commuting

variable {V V' W W' : Type} [Fintype W] [Fintype W'] [DecidableEq W']

/-- **Proposition 18.13**, display (18.2) (p. 318). For homomorphisms `φ : T → T'` and `ψ : G → G'`
the maps `φ_{G'} ∘ ψ^{T'}` and `ψ^T ∘ φ_G` from `Hom(T', G)` to `Hom(T, G')` agree, for the posets
of cells and for the spaces. -/
theorem proposition_18_13 {T : LoopGraph V} {T' : LoopGraph V'} {G : LoopGraph W}
    {G' : LoopGraph W'} (φ : T.Hom T') (ψ : G.Hom G') :
    (HomCell.comap φ).comp (HomCell.map ψ) =
      (HomCell.map ψ).comp (HomCell.comap (r' := T'.Adj) (s := G.Adj) φ) ∧
    (HomSp.comap φ).comp (HomSp.map ψ) =
      (HomSp.map ψ).comp (HomSp.comap (r' := T'.Adj) (s := G.Adj) φ) :=
  ⟨rfl, (HomSp.map_comap ψ φ).symm⟩

/-- **Equivariance of the induced maps** (p. 319, after Proposition 18.13). The map
`ψ^T : Hom(T, G) → Hom(T, G')` commutes with the actions of `Aut(T)`, and the map
`φ_G : Hom(T', G) → Hom(T, G)` commutes with the actions of `Aut(G)`. -/
theorem section_18_3_5_equivariant [DecidableEq W] {T : LoopGraph V} {T' : LoopGraph V'}
    {G : LoopGraph W} {G' : LoopGraph W'} (φ : T.Hom T') (ψ : G.Hom G') :
    (∀ (a : T.Iso T) (x : HomSp T.Adj G.Adj),
      HomSp.map ψ (HomSp.autLeft _ _ a x) = HomSp.autLeft _ _ a (HomSp.map ψ x)) ∧
    ∀ (b : G.Iso G) (x : HomSp T'.Adj G.Adj),
      HomSp.comap φ (HomSp.autRight _ _ b x) = HomSp.autRight _ _ b (HomSp.comap φ x) := by
  refine ⟨fun a x => ?_, fun b x => rfl⟩
  rw [HomSp.autLeft_apply, HomSp.autLeft_apply]
  rfl

/-- **`ℤ₂`-maps** (p. 319, after Proposition 18.13). Let `γ` be an involution of `T` that flips an
edge, let `G` and `G'` be graphs without loops, and let `φ : G → G'` be a homomorphism. Then
`Hom(T, G)` and `Hom(T, G')` are free `ℤ₂`-spaces, and `φ^T` is a `ℤ₂`-map. -/
theorem section_18_3_5_z2_map {T : LoopGraph V} (γ : RelInvolution T.Adj)
    (hγ : ∃ v, T.Adj v (γ v)) {G : LoopGraph W} {G' : LoopGraph W'} (hG : G.IsLoopless)
    (hG' : G'.IsLoopless) (φ : G.Hom G') :
    IsCancelSMul ℤˣ (HomInv γ G.Adj) ∧ IsCancelSMul ℤˣ (HomInv γ G'.Adj) ∧
    ∃ F : EquivariantMap ℤˣ (HomInv γ G.Adj) (HomInv γ G'.Adj),
      ∀ x, HomInv.toHomSp γ (F x) = HomSp.map φ (HomInv.toHomSp γ x) := by
  have : Std.Irrefl G.Adj := ⟨hG⟩
  have : Std.Irrefl G'.Adj := ⟨hG'⟩
  have : γ.FlipsEdge := ⟨hγ⟩
  exact ⟨inferInstance, inferInstance, HomInv.mapEquivariant φ, fun _ => rfl⟩

/-- **Example 18.14** (p. 319). A homomorphism `φ : G → G'` of graphs without loops induces
`ℤ₂`-maps `Bip(G) → Bip(G')` and `Hom(C_{2r+1}, G) → Hom(C_{2r+1}, G')`, for the exchange of the
vertices of `K₂` and the reflection of `C_{2r+1}`, `r ≥ 1`. The actions are free. -/
theorem example_18_14 {G : LoopGraph W} {G' : LoopGraph W'} (hG : G.IsLoopless)
    (hG' : G'.IsLoopless) (φ : G.Hom G') :
    (IsCancelSMul ℤˣ (HomInv (swapInvolution 0) G.Adj) ∧
      IsCancelSMul ℤˣ (HomInv (swapInvolution 0) G'.Adj) ∧
      ∃ F : EquivariantMap ℤˣ (HomInv (swapInvolution 0) G.Adj) (HomInv (swapInvolution 0) G'.Adj),
        ∀ x, HomInv.toHomSp _ (F x) = HomSp.map φ (HomInv.toHomSp _ x)) ∧
    ∀ r : ℕ, 1 ≤ r → IsCancelSMul ℤˣ (HomInv (oddCycleInvolution r) G.Adj) ∧
      IsCancelSMul ℤˣ (HomInv (oddCycleInvolution r) G'.Adj) ∧
      ∃ F : EquivariantMap ℤˣ (HomInv (oddCycleInvolution r) G.Adj)
        (HomInv (oddCycleInvolution r) G'.Adj),
        ∀ x, HomInv.toHomSp _ (F x) = HomSp.map φ (HomInv.toHomSp _ x) := by
  refine ⟨section_18_3_5_z2_map (T := .complete 2) (swapInvolution 0)
    (RelInvolution.FlipsEdge.exists_rel (γ := swapInvolution 0)) hG hG' φ, fun r hr => ?_⟩
  have : NeZero r := ⟨by omega⟩
  exact section_18_3_5_z2_map (T := .ofSimple (SimpleGraph.cycleGraph (2 * r + 1)))
    (oddCycleInvolution r) (RelInvolution.FlipsEdge.exists_rel (γ := oddCycleInvolution r)) hG hG' φ

/-- **Equivariant homomorphisms** (p. 319, before (18.3)). Let a group `Γ` act on the graphs `T` and
`T'`, and let `φ : T → T'` be an equivariant homomorphism. Then `φ_G : Hom(T', G) → Hom(T, G)` is
equivariant for the actions of `Γ` on the first argument, and `φ^G : Hom(G, T) → Hom(G, T')` is
equivariant for the actions of `Γ` on the second argument, where the graphs `T` and `T'` are
finite. -/
theorem section_18_3_5_group {Γ : Type*} [Group Γ] :
    (∀ [DecidableEq W] {T : LoopGraph V} {T' : LoopGraph V'} (G : LoopGraph W) (α : Γ →* T.Iso T)
      (α' : Γ →* T'.Iso T') (φ : T.Hom T') (_ : ∀ g v, φ (α g v) = α' g (φ v)) (g : Γ)
      (x : HomSp T'.Adj G.Adj), HomSp.comap φ (HomSp.autLeft _ _ (α' g) x) =
        HomSp.autLeft _ _ (α g) (HomSp.comap φ x)) ∧
    ∀ [DecidableEq W] {T : LoopGraph W} {T' : LoopGraph W'} (G : LoopGraph V) (α : Γ →* T.Iso T)
      (α' : Γ →* T'.Iso T') (φ : T.Hom T') (_ : ∀ g v, φ (α g v) = α' g (φ v)) (g : Γ)
      (x : HomSp G.Adj T.Adj), HomSp.map φ (HomSp.autRight _ _ (α g) x) =
        HomSp.autRight _ _ (α' g) (HomSp.map φ x) := by
  refine ⟨fun {_ T T'} G α α' φ h g x => ?_, fun {_ T T'} G α α' φ h g x => ?_⟩
  · rw [HomSp.autLeft_apply, HomSp.autLeft_apply]
    refine HomSp.ext <| funext fun v => congrArg x.pt ?_
    change (α' g).symm (φ v) = φ ((α g).symm v)
    rw [RelIso.symm_apply_eq, ← h, RelIso.apply_symm_apply]
  · rw [HomSp.autRight_apply, HomSp.autRight_apply]
    have hc : φ.comp (α g).toRelEmbedding.toRelHom = (α' g).toRelEmbedding.toRelHom.comp φ :=
      RelHom.ext (h g)
    exact (DFunLike.congr_fun (HomSp.map_comp (r := G.Adj) φ _) x).symm.trans
      ((congrArg (fun f => HomSp.map f x) hc).trans (DFunLike.congr_fun (HomSp.map_comp _ φ) x))

/-- **Displays (18.3) and (18.4)** (p. 319). Let `α : T₁ → T₂`, `φ : T₁ → T₃`, `β : T₂ → T₄` and
`ψ : T₃ → T₄` be homomorphisms with `β ∘ α = ψ ∘ φ`. Then `α_G ∘ β_G = φ_G ∘ ψ_G` as maps
`Hom(T₄, G) → Hom(T₁, G)`, and `β^G ∘ α^G = ψ^G ∘ φ^G` as maps `Hom(G, T₁) → Hom(G, T₄)`. -/
theorem display_18_3_18_4 {U U' : Type} [Fintype U] [Fintype U'] [DecidableEq U] [DecidableEq U'] :
    (∀ {T₁ : LoopGraph V} {T₂ : LoopGraph V'} {T₃ : LoopGraph U} {T₄ : LoopGraph U'}
      (G : LoopGraph W) (α : T₁.Hom T₂) (φ : T₁.Hom T₃) (β : T₂.Hom T₄) (ψ : T₃.Hom T₄),
      β.comp α = ψ.comp φ →
        (HomSp.comap (s := G.Adj) α).comp (HomSp.comap β) =
          (HomSp.comap φ).comp (HomSp.comap ψ)) ∧
    ∀ {T₁ : LoopGraph W} {T₂ : LoopGraph W'} {T₃ : LoopGraph U} {T₄ : LoopGraph U'}
      (G : LoopGraph V) (α : T₁.Hom T₂) (φ : T₁.Hom T₃) (β : T₂.Hom T₄) (ψ : T₃.Hom T₄),
      β.comp α = ψ.comp φ →
        (HomSp.map (r := G.Adj) β).comp (HomSp.map α) = (HomSp.map ψ).comp (HomSp.map φ) := by
  refine ⟨fun G α φ β ψ h => ?_, fun G α φ β ψ h => ?_⟩
  · rw [← HomSp.comap_comp, h, HomSp.comap_comp]
  · rw [← HomSp.map_comp, h, HomSp.map_comp]

/-- **Example 18.15** (p. 319). For `r ≥ 1` there is an equivariant inclusion `i : K₂ → C_{2r+1}`,
for the exchange of the vertices of `K₂` and the reflection of `C_{2r+1}`. Every equivariant
homomorphism `i` induces a `ℤ₂`-map `i_G : Hom(C_{2r+1}, G) → Bip(G)`. -/
theorem example_18_15 {r : ℕ} (hr : 1 ≤ r) (G : LoopGraph W) :
    (∃ i : (LoopGraph.complete 2).Adj →r (SimpleGraph.cycleGraph (2 * r + 1)).Adj,
      Function.Injective i ∧ ∀ v, i (swapInvolution 0 v) = oddCycleInvolution r (i v)) ∧
    ∀ i : (LoopGraph.complete 2).Adj →r (SimpleGraph.cycleGraph (2 * r + 1)).Adj,
      (∀ v, i (swapInvolution 0 v) = oddCycleInvolution r (i v)) →
        ∃ F : EquivariantMap ℤˣ (HomInv (oddCycleInvolution r) G.Adj)
          (HomInv (swapInvolution 0) G.Adj),
          ∀ x, HomInv.toHomSp _ (F x) = HomSp.comap i (HomInv.toHomSp _ x) := by
  have : NeZero r := ⟨by omega⟩
  refine ⟨?_, fun i hi => ⟨HomInv.comapEquivariant i hi, fun _ => rfl⟩⟩
  obtain ⟨v, hv⟩ := RelInvolution.FlipsEdge.exists_rel (γ := oddCycleInvolution r)
  refine ⟨⟨![v, oddCycleInvolution r v], fun {a b} hab => ?_⟩, fun a b hab => ?_, fun a => ?_⟩
  · match a, b with
    | 0, 0 => exact (hab rfl).elim
    | 0, 1 => exact hv
    | 1, 0 => exact hv.symm
    | 1, 1 => exact (hab rfl).elim
  · match a, b with
    | 0, 0 => rfl
    | 0, 1 => exact (hv.ne hab).elim
    | 1, 0 => exact (hv.ne hab.symm).elim
    | 1, 1 => rfl
  · match a with
    | 0 => rfl
    | 1 => exact ((oddCycleInvolution r).apply_apply v).symm

end Commuting

/-! ### General complexes of morphisms -/

section Morphism

variable {A A' A'' B B' B'' : Type*} [DecidableEq B] [DecidableEq B'] [DecidableEq B'']

/-- **Remark 18.16** (p. 319), the functor laws for the complexes `Hom_M`. Let `M`, `M'`, `M''` be
sets of maps. A map `f : B → B'` with `f ∘ φ ∈ M'` for all `φ ∈ M` induces a map
`Hom_M(A, B) → Hom_{M'}(A, B')` of posets of cells, `η ↦ 2^f ∘ η`. An injective map `g : A' → A`
with `φ ∘ g ∈ M'` for all `φ ∈ M` induces a map `Hom_M(A, B) → Hom_{M'}(A', B)`, `η ↦ η ∘ g`. These
maps preserve identities and compositions, and the maps in the two arguments commute. -/
theorem remark_18_16 :
    (∀ (M : Set (A → B)) (M' : Set (A → B')) (f : B → B') (h : ∀ φ ∈ M, f ∘ φ ∈ M')
      (η : morphismComplex M), (mapMorphismComplex f h η).1 = mapCell A f η.1) ∧
    (∀ (M : Set (A → B)) (M' : Set (A' → B)) (g : A' → A) (hg : Function.Injective g)
      (h : ∀ φ ∈ M, φ ∘ g ∈ M') (η : morphismComplex M),
      (comapMorphismComplex g hg h η).1 = comapCell g B η.1) ∧
    (∀ (M : Set (A → B)) (M' : Set (A → B')) (M'' : Set (A → B'')) (f : B → B') (f' : B' → B'')
      (h : ∀ φ ∈ M, f ∘ φ ∈ M') (h' : ∀ φ ∈ M', f' ∘ φ ∈ M'') (η : morphismComplex M),
      mapMorphismComplex id (fun _ hφ => hφ) η = η ∧
      mapMorphismComplex (f' ∘ f) (fun φ hφ => h' _ (h φ hφ)) η =
        mapMorphismComplex f' h' (mapMorphismComplex f h η)) ∧
    (∀ (M : Set (A → B)) (M' : Set (A' → B)) (M'' : Set (A'' → B)) (g : A' → A) (g' : A'' → A')
      (hg : Function.Injective g) (hg' : Function.Injective g') (h : ∀ φ ∈ M, φ ∘ g ∈ M')
      (h' : ∀ φ ∈ M', φ ∘ g' ∈ M'') (η : morphismComplex M),
      comapMorphismComplex id Function.injective_id (fun _ hφ => hφ) η = η ∧
      comapMorphismComplex (g ∘ g') (hg.comp hg') (fun φ hφ => h' _ (h φ hφ)) η =
        comapMorphismComplex g' hg' h' (comapMorphismComplex g hg h η)) ∧
    ∀ (M : Set (A → B)) (M₁ : Set (A' → B)) (M₂ : Set (A → B')) (M' : Set (A' → B')) (f : B → B')
      (g : A' → A) (hg : Function.Injective g) (h₁ : ∀ φ ∈ M, φ ∘ g ∈ M₁)
      (h₁' : ∀ φ ∈ M₁, f ∘ φ ∈ M') (h₂ : ∀ φ ∈ M, f ∘ φ ∈ M₂) (h₂' : ∀ φ ∈ M₂, φ ∘ g ∈ M')
      (η : morphismComplex M), mapMorphismComplex f h₁' (comapMorphismComplex g hg h₁ η) =
        comapMorphismComplex g hg h₂' (mapMorphismComplex f h₂ η) :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ h h' η =>
    ⟨DFunLike.congr_fun mapMorphismComplex_id η,
      DFunLike.congr_fun (mapMorphismComplex_comp h h') η⟩,
    fun _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

/-- **Remark 18.16** (p. 319), automorphisms. If bijections `a : A → A'` and `b : B → B'` satisfy
`φ ∈ M ↔ b ∘ φ ∘ a⁻¹ ∈ M'`, then `Hom_M` and `Hom_{M'}` are isomorphic. If `g : A → A` is injective,
maps `M` to `M` by `φ ↦ φ ∘ g`, and there is an element `v` with `φ(v) ≠ φ(g(v))` for all `φ ∈ M`,
then the induced map fixes no cell. -/
theorem remark_18_16_automorphisms :
    (∀ (M : Set (A → B)) (M' : Set (A' → B')) (a : A ≃ A') (b : B ≃ B'),
      (∀ φ, φ ∈ M ↔ b ∘ φ ∘ a.symm ∈ M') → ∃ e : morphismComplex M ≃o morphismComplex M',
        ∀ η v, ((e η).1 v).1 = (η.1 (a.symm v)).1.image b) ∧
    ∀ (M : Set (A → B)) (g : A → A) (hg : Function.Injective g) (h : ∀ φ ∈ M, φ ∘ g ∈ M) (v : A),
      (∀ φ ∈ M, φ v ≠ φ (g v)) → ∀ η, comapMorphismComplex g hg h η ≠ η :=
  ⟨fun _ _ a b h => ⟨congrMorphismComplex a b h, fun _ _ => rfl⟩,
    fun _ _ hg h _ hv => comapMorphismComplex_ne_self hg h hv⟩

/-- **Remark 18.16** (p. 319), the condition on the set maps in the first argument. For a map `g`
that is not injective, `φ ∘ g ∈ M'` for all `φ ∈ M` does not imply that `η ∘ g` is a cell of
`Hom_{M'}` for every cell `η` of `Hom_M`. -/
theorem remark_18_16_not_injective :
    ∃ (M : Set (Unit → Bool)) (M' : Set (Bool → Bool)) (g : Bool → Unit)
      (η : Unit → NonemptyFinset Bool), (∀ φ ∈ M, φ ∘ g ∈ M') ∧ η ∈ morphismComplex M ∧
        comapCell g Bool η ∉ morphismComplex M' :=
  comapCell_notMem_morphismComplex

end Morphism

end CombinatorialAlgebraicTopology
