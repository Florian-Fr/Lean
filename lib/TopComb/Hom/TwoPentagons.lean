module

public import TopComb.Hom.PathComponents
public import TopComb.Index.HomOddCycle
public import TopComb.Index.HomotopyTestGraphs

@[expose] public section

/-!
# Two involutions of a graph made of two pentagons

The graph `twoPentagons` has ten vertices: the pentagons `0, 1, 2, 3, 4` and `5, 6, 7, 8, 9`, and
the two edges `{2, 7}` and `{3, 8}`. In a drawing where the first pentagon is on the left and the
second one is its mirror image on the right,

* `twoPentagonsReflection` is the reflection in the horizontal line: it fixes `0` and `5` and
  exchanges `1` with `4`, `2` with `3`, `6` with `9`, and `7` with `8`;
* `twoPentagonsExchange` is the reflection in the vertical line: it exchanges `v` and `v + 5`.

Both flip an edge, and they behave differently.

* `isStiefelWhitneyTestGraph_twoPentagonsReflection`: with the first one the graph is a
  Stiefel–Whitney test graph, since it lies between two pentagons.
* `not_isStiefelWhitneyTestGraph_twoPentagonsExchange`: with the second one it is not. A path of 16
  colourings with three colours, in which consecutive colourings differ at one vertex, leads from a
  colouring `f` to `f ∘ twoPentagonsExchange`. So `w₁(Hom(T, K₃)) ≠ 0`
  (`heightGE_one_twoPentagonsExchange`), while `χ(T) = 3`. The bound
  `ht Hom(T, G) + χ(T) ≤ χ(G)` does not hold for `G = K₃` either
  (`not_satisfiesHeightBound_twoPentagonsExchange`).
* `exists_isStiefelWhitneyTestGraph_and_not`: a graph with two involutions, one of which makes it a
  Stiefel–Whitney test graph and the other one does not.
* `exists_isHomotopyTestGraph_and_not_isStiefelWhitneyTestGraph`: a homotopy test graph with an
  involution that flips an edge need not be a Stiefel–Whitney test graph.

## References

* T. Matsushita, *Answers to some problems about graph coloring test graphs*, European J. Combin. 45
  (2015), 59–64, arXiv:1303.1277.
-/

noncomputable section

open SimpleGraph

namespace TopComb.HomComplex

/-! ### A path from a homomorphism to its image -/

/-- If a homomorphism `f : r → s` is joined to `f ∘ γ` by a path in `Hom(r, s)`, then
`w₁(Hom(r, s)) ≠ 0`, that is, the height of `Hom(r, s)` is at least `1`. -/
theorem HomInv.heightGE_one_of_joined {V W : Type} [Fintype W] {r : V → V → Prop}
    {s : W → W → Prop} [Std.Irrefl s] {γ : RelInvolution r} [γ.FlipsEdge] {f g : r →r s}
    (hg : ∀ v, g v = f (γ v)) (h : Joined (HomSp.ofRelHom f) (HomSp.ofRelHom g)) :
    Z2.HeightGE (HomInv γ s) 1 := by
  refine Z2.heightGE_one_of_joined (X := HomInv γ s) (x := HomSp.ofRelHom f) ?_
  have he : (-1 : ℤˣ) • (show HomInv γ s from HomSp.ofRelHom f) = HomSp.ofRelHom g := by
    refine HomSp.eq_ofRelHom fun v w hw => ?_
    rw [hg]
    exact HomSp.pt_ofRelHom_ne_zero.mp hw
  exact he ▸ h

/-! ### The graph and its involutions -/

/-- The edges of `twoPentagons`, each of them in one direction. -/
def twoPentagonsEdges : List (Fin 10 × Fin 10) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 6), (6, 7), (7, 8), (8, 9), (9, 5), (2, 7), (3, 8)]

/-- The graph `K` of Figure 1 of arXiv:1303.1277: two pentagons `0, 1, 2, 3, 4` and
`5, 6, 7, 8, 9`, and the edges `{2, 7}` and `{3, 8}`. -/
def twoPentagons : SimpleGraph (Fin 10) where
  Adj u v := (u, v) ∈ twoPentagonsEdges ∨ (v, u) ∈ twoPentagonsEdges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel twoPentagons.Adj := fun u v =>
  inferInstanceAs (Decidable ((u, v) ∈ twoPentagonsEdges ∨ (v, u) ∈ twoPentagonsEdges))

/-- The involution `γ₁` of arXiv:1303.1277, the reflection in the horizontal line: it reflects each
of the two pentagons. -/
def twoPentagonsReflection : RelInvolution twoPentagons.Adj where
  toFun := ![0, 4, 3, 2, 1, 5, 9, 8, 7, 6]
  map_rel' {a b} := by revert a b; decide +kernel
  involutive := by unfold Function.Involutive; decide

/-- The involution `γ₂` of arXiv:1303.1277, the reflection in the vertical line: it exchanges the
two pentagons. -/
def twoPentagonsExchange : RelInvolution twoPentagons.Adj where
  toFun v := v + 5
  map_rel' {a b} := by revert a b; decide +kernel
  involutive := by unfold Function.Involutive; decide

/-- The reflection flips the edge `{2, 3}`. -/
instance : twoPentagonsReflection.FlipsEdge :=
  ⟨2, show twoPentagons.Adj 2 3 by decide⟩

/-- The exchange of the pentagons flips the edge `{2, 7}`. -/
instance : twoPentagonsExchange.FlipsEdge :=
  ⟨2, show twoPentagons.Adj 2 7 by decide⟩

/-- The inclusion of the first pentagon. -/
def pentagonToTwoPentagons : cycleGraph 5 →g twoPentagons where
  toFun := ![0, 1, 2, 3, 4]
  map_rel' {a b} := by revert a b; decide +kernel

/-- The map to the first pentagon that is the identity there and sends `v + 5` to `-v`. -/
def twoPentagonsToPentagon : twoPentagons →g cycleGraph 5 where
  toFun := ![0, 1, 2, 3, 4, 0, 4, 3, 2, 1]
  map_rel' {a b} := by revert a b; decide +kernel

/-- The chromatic number of `twoPentagons` is that of the pentagon. -/
theorem chromaticNumber_twoPentagons_eq :
    twoPentagons.chromaticNumber = (cycleGraph 5).chromaticNumber :=
  le_antisymm (chromaticNumber_mono_of_hom twoPentagonsToPentagon)
    (chromaticNumber_mono_of_hom pentagonToTwoPentagons)

/-- The chromatic number of `twoPentagons` is `3`. -/
theorem chromaticNumber_twoPentagons : twoPentagons.chromaticNumber = 3 :=
  chromaticNumber_twoPentagons_eq.trans (isStiefelWhitneyTestGraph_oddCycle 2).1

/-! ### The reflection -/

/-- **Corollary 9 of arXiv:1303.1277**: with the reflection `γ₁` the graph `twoPentagons` is a
Stiefel–Whitney test graph. -/
theorem isStiefelWhitneyTestGraph_twoPentagonsReflection :
    IsStiefelWhitneyTestGraph twoPentagonsReflection :=
  have h : IsStiefelWhitneyTestGraph (T := cycleGraph 5) (oddCycleInvolution 2) :=
    (isStiefelWhitneyTestGraph_oddCycle 2).2
  h.of_between h rfl
    pentagonToTwoPentagons (show ∀ v : Fin 5, pentagonToTwoPentagons (-v) =
      twoPentagonsReflection (pentagonToTwoPentagons v) by decide)
    twoPentagonsToPentagon (show ∀ v : Fin 10, twoPentagonsToPentagon (twoPentagonsReflection v) =
      -twoPentagonsToPentagon v by decide)

/-! ### The exchange of the pentagons -/

/-- The path of colourings in Figure 3 of arXiv:1303.1277, with the colours `0`, `1`, `2` instead of
`1`, `2`, `3`. Row `k` lists the colours of the vertices `0, …, 9` in the colouring `k`. -/
def twoPentagonsColoring : Fin 16 → Fin 10 → Fin 3 :=
  ![![1, 0, 1, 2, 0, 0, 2, 0, 1, 2], ![2, 0, 1, 2, 0, 0, 2, 0, 1, 2],
    ![2, 0, 1, 2, 1, 0, 2, 0, 1, 2], ![2, 0, 1, 0, 1, 0, 2, 0, 1, 2],
    ![2, 0, 2, 0, 1, 0, 2, 0, 1, 2], ![2, 0, 2, 0, 1, 1, 2, 0, 1, 2],
    ![2, 0, 2, 0, 1, 1, 2, 0, 1, 0], ![2, 0, 2, 0, 1, 1, 2, 0, 2, 0],
    ![2, 0, 2, 0, 1, 1, 2, 1, 2, 0], ![2, 0, 2, 0, 1, 1, 0, 1, 2, 0],
    ![2, 1, 2, 0, 1, 1, 0, 1, 2, 0], ![0, 1, 2, 0, 1, 1, 0, 1, 2, 0],
    ![0, 1, 2, 0, 2, 1, 0, 1, 2, 0], ![0, 1, 2, 1, 2, 1, 0, 1, 2, 0],
    ![0, 1, 0, 1, 2, 1, 0, 1, 2, 0], ![0, 2, 0, 1, 2, 1, 0, 1, 2, 0]]

/-- Row `k` of `twoPentagonsColoring` as a homomorphism to `K₃`. -/
def twoPentagonsColoringHom (k : Fin 16) :
    twoPentagons.Adj →r (completeGraph (Fin 3)).Adj where
  toFun := twoPentagonsColoring k
  map_rel' {a b} := by revert k a b; decide +kernel

/-- Consecutive rows of `twoPentagonsColoring` differ at one vertex only. -/
theorem exists_twoPentagonsColoring_eq_off (k : Fin 15) : ∃ v, ∀ u, u ≠ v →
    twoPentagonsColoring k.castSucc u = twoPentagonsColoring k.succ u := by
  revert k
  decide +kernel

/-- The last row of `twoPentagonsColoring` is the composition of the first row with the exchange of
the pentagons. -/
theorem twoPentagonsColoring_last (v : Fin 10) :
    twoPentagonsColoring (Fin.last 15) v = twoPentagonsColoring 0 (twoPentagonsExchange v) := by
  revert v
  decide +kernel

/-- All rows of `twoPentagonsColoring` belong to one path component of `Hom(T, K₃)`. -/
theorem joined_twoPentagonsColoringHom (k : Fin 16) :
    Joined (HomSp.ofRelHom (twoPentagonsColoringHom 0))
      (HomSp.ofRelHom (twoPentagonsColoringHom k)) := by
  induction k using Fin.induction with
  | zero => exact Joined.refl _
  | succ k ih =>
    obtain ⟨v, hv⟩ := exists_twoPentagonsColoring_eq_off k
    exact ih.trans (HomSp.joined_ofRelHom_of_eq_off v hv)

/-- For the exchange `γ₂` of the pentagons `w₁(Hom(T, K₃)) ≠ 0`, that is, the height of
`Hom(T, K₃)` is at least `1`. -/
theorem heightGE_one_twoPentagonsExchange :
    Z2.HeightGE (HomInv twoPentagonsExchange (completeGraph (Fin 3)).Adj) 1 :=
  HomInv.heightGE_one_of_joined twoPentagonsColoring_last
    (joined_twoPentagonsColoringHom (Fin.last 15))

/-- For the exchange `γ₂` of the pentagons `w₁(Hom(T, K₃)) ≠ 0` in the first cohomology group of the
orbit space with coefficients in `𝔽₂`. -/
theorem w₁Power_one_twoPentagonsExchange_ne_zero :
    Z2.w₁Power (HomInv twoPentagonsExchange (completeGraph (Fin 3)).Adj) 1 ≠ 0 :=
  Z2.w₁Power_ne_zero_iff.mpr heightGE_one_twoPentagonsExchange

/-- **The remark after Proposition 10 of arXiv:1303.1277**: with the exchange `γ₂` of the pentagons
the inequality `ht Hom(T, G) + χ(T) ≤ χ(G)` does not hold for `G = K₃`. -/
theorem not_satisfiesHeightBound_twoPentagonsExchange :
    ¬ SatisfiesHeightBound twoPentagonsExchange := by
  intro h
  have h1 := h (Fin 3) (completeGraph (Fin 3))
  have h2 := (add_le_add_left heightGE_one_twoPentagonsExchange.le_ht _).trans h1
  rw [chromaticNumber_twoPentagons, chromaticNumber_top, Fintype.card_fin] at h2
  exact absurd h2 (by decide)

/-- **Proposition 10 of arXiv:1303.1277**: with the exchange `γ₂` of the pentagons the graph
`twoPentagons` is not a Stiefel–Whitney test graph. -/
theorem not_isStiefelWhitneyTestGraph_twoPentagonsExchange :
    ¬ IsStiefelWhitneyTestGraph twoPentagonsExchange :=
  fun h => not_satisfiesHeightBound_twoPentagonsExchange h.satisfiesHeightBound

/-! ### The results on test graphs -/

/-- **Theorem 4 of arXiv:1303.1277**: there is a finite graph `T` with two involutions `γ₁` and `γ₂`
that flip an edge, such that `(T, γ₁)` is a Stiefel–Whitney test graph and `(T, γ₂)` is not. The
pair `(T, γ₂)` does not satisfy the bound `ht Hom(T, G) + χ(T) ≤ χ(G)` either. -/
theorem exists_isStiefelWhitneyTestGraph_and_not :
    ∃ (V : Type) (_ : Finite V) (T : SimpleGraph V) (γ₁ γ₂ : RelInvolution T.Adj),
      γ₁.FlipsEdge ∧ γ₂.FlipsEdge ∧ IsStiefelWhitneyTestGraph γ₁ ∧
        ¬ IsStiefelWhitneyTestGraph γ₂ ∧ ¬ SatisfiesHeightBound γ₂ :=
  ⟨Fin 10, inferInstance, twoPentagons, twoPentagonsReflection, twoPentagonsExchange, inferInstance,
    inferInstance, isStiefelWhitneyTestGraph_twoPentagonsReflection,
    not_isStiefelWhitneyTestGraph_twoPentagonsExchange,
    not_satisfiesHeightBound_twoPentagonsExchange⟩

/-- The graph `twoPentagons` is a homotopy test graph. -/
theorem isHomotopyTestGraph_twoPentagons : IsHomotopyTestGraph twoPentagons :=
  isStiefelWhitneyTestGraph_twoPentagonsReflection.isHomotopyTestGraph

/-- **Corollary 12 of arXiv:1303.1277**: there is a finite homotopy test graph `T` with an
involution `γ` that flips an edge, such that `(T, γ)` is not a Stiefel–Whitney test graph. -/
theorem exists_isHomotopyTestGraph_and_not_isStiefelWhitneyTestGraph :
    ∃ (V : Type) (_ : Finite V) (T : SimpleGraph V) (γ : RelInvolution T.Adj),
      γ.FlipsEdge ∧ IsHomotopyTestGraph T ∧ ¬ IsStiefelWhitneyTestGraph γ :=
  ⟨Fin 10, inferInstance, twoPentagons, twoPentagonsExchange, inferInstance,
    isHomotopyTestGraph_twoPentagons, not_isStiefelWhitneyTestGraph_twoPentagonsExchange⟩

end TopComb.HomComplex
