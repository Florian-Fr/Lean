module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.GroupTheory.PGroup
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge

/-!
# Tait colourings of cubic graphs

A graph is cubic if every vertex has exactly three neighbours. A Tait colouring of a cubic graph is
a proper edge-colouring with three colours; its existence is `SimpleGraph.EdgeColorable 3`.

* `TopComb.GrunbaumColoring.IsCubic`: cubic graphs.
* `TopComb.GrunbaumColoring.IsTaitColoring`: Tait colourings, as symmetric functions of two
  vertices.
* `TopComb.GrunbaumColoring.edgeColorable_three_iff`: a graph has a proper edge-colouring with three
  colours if and only if it has a colouring of this form.
* `TopComb.GrunbaumColoring.IsTaitColoring.parity`: **the parity lemma.** For a set `P` of vertices
  of a finite cubic graph, the number of edges of any given colour that leave `P` has the same
  parity as the number of elements of `P`.

## References

* A. Ulrigg, *Grünbaum's Edge-Coloring Conjecture Fails in Every Orientable Genus at Least Three*,
  arXiv:2612.12823v1, Section 1.
* R. Isaacs, *Infinite families of nontrivial trivalent graphs which are not Tait colorable*, Amer.
  Math. Monthly 82 (1975), 221–239.
-/

@[expose] public section

namespace TopComb.GrunbaumColoring

variable {V W : Type*}

/-- A graph is **cubic** if every vertex has exactly three neighbours. -/
def IsCubic (G : SimpleGraph V) : Prop :=
  ∀ v, (G.neighborSet v).ncard = 3

/-- A **Tait colouring** as a symmetric function of two vertices: edges with a common end have
different colours. The values at pairs of vertices that are not adjacent have no meaning. -/
def IsTaitColoring (G : SimpleGraph V) (c : V → V → Fin 3) : Prop :=
  (∀ x y, c x y = c y x) ∧ ∀ x y z, G.Adj x y → G.Adj x z → c x y = c x z → y = z

/-- A graph has a proper edge-colouring with three colours if and only if it has a Tait
colouring. -/
theorem edgeColorable_three_iff {G : SimpleGraph V} :
    G.EdgeColorable 3 ↔ ∃ c, IsTaitColoring G c := by
  classical
  constructor
  · rintro ⟨c⟩
    refine ⟨fun x y => if h : s(x, y) ∈ G.edgeSet then c ⟨s(x, y), h⟩ else 0, fun x y => ?_,
      fun x y z hy hz h => ?_⟩
    · simp only [Sym2.eq_swap (a := x) (b := y)]
    · by_contra hyz
      have hy' : s(x, y) ∈ G.edgeSet := hy
      have hz' : s(x, z) ∈ G.edgeSet := hz
      beta_reduce at h
      rw [dite_eq_left hy', dite_eq_left hz'] at h
      refine c.valid (SimpleGraph.lineGraph_adj_iff_exists.2 ⟨fun h1 => hyz ?_, x, ?_, ?_⟩) h
      · have h2 : y = z ∨ x = z ∧ y = x := by simpa using congrArg Subtype.val h1
        exact h2.elim id fun h3 => h3.2.trans h3.1
      · simp
      · simp
  · rintro ⟨c, hs, hc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun e => Sym2.lift ⟨c, hs⟩ e.1) fun {e f} hef => ?_⟩
    obtain ⟨hne, x, hx, hx'⟩ := SimpleGraph.lineGraph_adj_iff_exists.1 hef
    obtain ⟨e, he⟩ := e
    obtain ⟨f, hf⟩ := f
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hx
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hx'
    intro h
    exact hne (Subtype.ext (congrArg (fun y => s(x, y)) (hc x y z he hf h)))

/-- Cubic graphs are preserved by isomorphisms. -/
theorem IsCubic.of_iso {G : SimpleGraph V} {H : SimpleGraph W} (h : IsCubic G) (e : G ≃g H) :
    IsCubic H := fun w => by
  have h1 : H.neighborSet w = e '' G.neighborSet (e.symm w) := by
    ext y
    constructor
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      exact e.symm.map_adj_iff.2 hy
    · rintro ⟨x, hx, rfl⟩
      have := e.map_adj_iff.2 hx
      rwa [e.apply_symm_apply] at this
  rw [h1, Set.ncard_image_of_injective _ e.injective, h]

/-- Edge-colourability is preserved by isomorphisms. -/
theorem edgeColorable_three_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (h : G.EdgeColorable 3) : H.EdgeColorable 3 := by
  obtain ⟨c, hs, hc⟩ := edgeColorable_three_iff.1 h
  refine edgeColorable_three_iff.2 ⟨fun x y => c (e.symm x) (e.symm y), fun x y => hs _ _,
    fun x y z hy hz h => ?_⟩
  exact e.symm.injective (hc _ _ _ (e.symm.map_adj_iff.2 hy) (e.symm.map_adj_iff.2 hz) h)

/-- Each dart is one of the two darts of its edge. -/
theorem two_mul_card_edgeSet [Finite V] (G : SimpleGraph V) :
    2 * Nat.card G.edgeSet = Nat.card G.Dart := by
  classical
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, G.dart_card_eq_twice_card_edges,
    ← SimpleGraph.edgeFinset_card]

namespace IsCubic

variable {G : SimpleGraph V} (hG : IsCubic G)

include hG

theorem finite_neighborSet (v : V) : (G.neighborSet v).Finite :=
  Set.finite_of_ncard_ne_zero (by rw [hG v]; decide)

/-- A finite cubic graph has three darts at each vertex. -/
theorem card_dart [Finite V] : Nat.card G.Dart = 3 * Nat.card V := by
  classical
  have := Fintype.ofFinite V
  have e : G.Dart ≃ Σ v, G.neighborSet v :=
    { toFun := fun d => ⟨d.fst, d.snd, d.adj⟩
      invFun := fun s => ⟨(s.fst, s.snd), s.snd.property⟩ }
  rw [Nat.card_congr e, Nat.card_sigma]
  have h : ∀ v, Nat.card (G.neighborSet v) = 3 := fun v => by rw [Nat.card_coe_set_eq, hG v]
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card,
    mul_comm]

/-- A finite cubic graph has an even number of vertices. -/
theorem even_card [Finite V] : Even (Nat.card V) := by
  have h1 := hG.card_dart
  have h2 := two_mul_card_edgeSet G
  rw [Nat.even_iff]
  omega

/-- In a Tait colouring of a cubic graph each colour occurs at each vertex. -/
theorem exists_color {c : V → V → Fin 3} (hc : IsTaitColoring G c) (x : V) (i : Fin 3) :
    ∃ y, G.Adj x y ∧ c x y = i := by
  have h1 : Set.InjOn (c x) (G.neighborSet x) := fun y hy z hz h => hc.2 x y z hy hz h
  have h2 : (c x '' G.neighborSet x).ncard = 3 := by rw [h1.ncard_image, hG x]
  have h3 : c x '' G.neighborSet x = Set.univ := by
    refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_
    rw [h2, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨y, hy, h⟩ : i ∈ c x '' G.neighborSet x := h3 ▸ Set.mem_univ i
  exact ⟨y, hy, h⟩

end IsCubic

/-- **The parity lemma.** Let `P` be a set of vertices of a finite cubic graph with a Tait
colouring. The number of edges with the colour `i` that join `P` to its complement has the same
parity as the number of elements of `P`. The edges are counted by their ends in `P`. -/
theorem IsTaitColoring.parity [Finite V] {G : SimpleGraph V} (hG : IsCubic G)
    {c : V → V → Fin 3} (hc : IsTaitColoring G c) (P : Set V) (i : Fin 3) :
    {x | x ∈ P ∧ ∃ y, y ∉ P ∧ G.Adj x y ∧ c x y = i}.ncard ≡ P.ncard [MOD 2] := by
  classical
  have := Fintype.ofFinite V
  choose m hm hmi using fun x => hG.exists_color hc x i
  have hmm : ∀ x, m (m x) = x := fun x =>
    hc.2 (m x) _ _ (hm _) (hm x).symm (by rw [hmi, hc.1, hmi])
  let f : P → P := fun x => if h : m x ∈ P then ⟨m x, h⟩ else x
  have hf : f^[2 ^ 1] = id := by
    funext x
    change f (f x) = x
    by_cases h : m x ∈ P
    · have h1 : f x = ⟨m x, h⟩ := dite_eq_left h
      rw [h1]
      have h2 : m (⟨m x, h⟩ : P).1 ∈ P := by change m (m x) ∈ P; rw [hmm]; exact x.2
      exact (dite_eq_left h2).trans (Subtype.ext (hmm x))
    · have h1 : f x = x := dite_eq_right h
      rw [h1, h1]
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have key := Equiv.Perm.card_fixedPoints_modEq hf
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at key
  refine Nat.ModEq.trans ?_ key.symm
  rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  refine congrArg (fun s : Set V => s.ncard % 2) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨hx, y, hy, hxy, hi⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    have h1 : m x = y := hc.2 x _ _ (hm x) hxy (by rw [hmi, hi])
    have h3 : m x ∉ P := h1 ▸ hy
    exact (dite_eq_right h3 : f ⟨x, hx⟩ = _)
  · rintro ⟨⟨x, hx⟩, h, rfl⟩
    refine ⟨hx, m x, fun h1 => ?_, hm x, hmi x⟩
    have h3 : f ⟨x, hx⟩ = ⟨m x, h1⟩ := dite_eq_left h1
    have h4 : f ⟨x, hx⟩ = ⟨x, hx⟩ := h
    exact (hm x).ne (congrArg Subtype.val (h4.symm.trans h3))

end TopComb.GrunbaumColoring
