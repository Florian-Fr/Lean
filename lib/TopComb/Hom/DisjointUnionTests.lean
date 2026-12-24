module

public import TopComb.Hom.Coproduct
public import TopComb.Hom.HomologyTestBound
public import TopComb.Hom.PathComponents

/-!
# Homology tests for disjoint unions of graphs

Let `T` be a connected graph with at least one edge. Then `Hom(T, G ⊔ G') ≅ Hom(T, G) ⊔ Hom(T, G')`.

* `HomComplex.homologyTestBound_sum`: if both spaces are nonempty, the bound of the homology test
  with `T` for `G ⊔ G'` is `χ(T)`.
* `HomComplex.homologyTestBound_sum_of_isEmpty`: if `Hom(T, G)` is empty, the bounds for `G ⊔ G'`
  and `G'` agree.
* `HomComplex.nonempty_homeomorph_complete_self`: the complex `Hom(K_n, K_n)` consists of `n!`
  isolated points.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 19.3.4, Example 1,
  p. 341.
-/

@[expose] public section

open SimpleGraph
open scoped Nat

namespace TopComb.HomComplex

variable {V W W' : Type} [Fintype W] [Fintype W'] {T : SimpleGraph V} {G : SimpleGraph W}
  {G' : SimpleGraph W'}

/-! ### Disjoint unions -/

/-- The adjacency relation of a disjoint union of graphs. -/
def sumGraphIso (G : SimpleGraph W) (G' : SimpleGraph W') :
    Sum.LiftRel G.Adj G'.Adj ≃r (G ⊕g G').Adj where
  toEquiv := Equiv.refl _
  map_rel_iff' {a b} := by cases a <;> cases b <;> simp

/-- **Disjoint unions.** If `T` is connected and has an edge, the space `Hom(T, G ⊔ G')` is the
disjoint union of `Hom(T, G)` and `Hom(T, G')`. -/
noncomputable def homeomorphGraphSum (hT : T.Connected) (hT' : ∃ a b, T.Adj a b)
    (G : SimpleGraph W) (G' : SimpleGraph W') :
    HomSp T.Adj G.Adj ⊕ HomSp T.Adj G'.Adj ≃ₜ HomSp T.Adj (G ⊕g G').Adj := by
  classical
  exact (HomSp.sumTargetHomeomorph (fun a b => Relation.EqvGen.reflTransGen_le_eqvGen _ a b
    ((reachable_iff_reflTransGen a b).mp (hT.preconnected a b))) hT').trans
      (HomSp.congr (RelIso.refl T.Adj) (sumGraphIso G G'))

/-- **The homology test for a disjoint union.** If `T` is connected with at least one edge and there
are homomorphisms from `T` to `G` and to `G'`, then the homology test with `T` gives the bound
`χ(T)` for the disjoint union `G ⊔ G'`. -/
theorem homologyTestBound_sum (hT : T.Connected) (hT' : ∃ a b, T.Adj a b)
    (h : Nonempty (HomSp T.Adj G.Adj)) (h' : Nonempty (HomSp T.Adj G'.Adj)) :
    homologyTestBound T (G ⊕g G') = T.chromaticNumber := by
  let e := homeomorphGraphSum hT hT' G G'
  obtain ⟨x⟩ := h
  obtain ⟨y⟩ := h'
  refine homologyTestBound_of_not_pathConnectedSpace ⟨e (Sum.inl x)⟩ fun _ => ?_
  have : PathConnectedSpace (HomSp T.Adj G.Adj ⊕ HomSp T.Adj G'.Adj) :=
    e.symm.surjective.pathConnectedSpace e.symm.continuous
  have h := (isClopen_iff (s := Set.range
    (Sum.inl : HomSp T.Adj G.Adj → _ ⊕ HomSp T.Adj G'.Adj))).mp isClopen_range_inl
  rcases h with h | h
  · exact Set.notMem_empty _ (h ▸ Set.mem_range_self x)
  · obtain ⟨z, hz⟩ := h.superset (Set.mem_univ (Sum.inr y))
    cases hz

/-- If there is no homomorphism from `T` to `G`, then `Hom(T, G ⊔ G') ≅ Hom(T, G')`. -/
noncomputable def homeomorphGraphSumOfIsEmpty (hT : T.Connected) (hT' : ∃ a b, T.Adj a b)
    (h : IsEmpty (HomSp T.Adj G.Adj)) (G' : SimpleGraph W') :
    HomSp T.Adj G'.Adj ≃ₜ HomSp T.Adj (G ⊕g G').Adj :=
  (Homeomorph.emptySum _ _).symm.trans (homeomorphGraphSum hT hT' G G')

/-- If there is no homomorphism from `T` to `G`, then the homology test with `T` gives the same
bound for `G ⊔ G'` and for `G'`. -/
theorem homologyTestBound_sum_of_isEmpty (hT : T.Connected) (hT' : ∃ a b, T.Adj a b)
    (h : IsEmpty (HomSp T.Adj G.Adj)) :
    homologyTestBound T (G ⊕g G') = homologyTestBound T G' :=
  (homologyTestBound_congr (homeomorphGraphSumOfIsEmpty hT hT' h G').toHomotopyEquiv).symm

/-- There is no homomorphism from `T` to `K_n` for `n < χ(T)`. -/
theorem isEmpty_homSp_complete {n : ℕ} (h : n < T.chromaticNumber) :
    IsEmpty (HomSp T.Adj (⊤ : SimpleGraph (Fin n)).Adj) :=
  not_nonempty_iff.mp fun hne =>
    h.not_ge (Colorable.chromaticNumber_le (HomSp.nonempty_iff.mp hne))

/-! ### Complete graphs with the same number of vertices -/

/-- Every point of `Hom(K_V, K_W)` for `|V| = |W|` is a vertex. -/
theorem exists_eq_ofRelHom_complete [Fintype V] (h : Fintype.card V = Fintype.card W)
    (x : HomSp (⊤ : SimpleGraph V).Adj (⊤ : SimpleGraph W).Adj) :
    ∃ f, x = HomSp.ofRelHom f := by
  choose c hc using x.exists_pt_ne_zero
  have hinj : Function.Injective c := fun u v huv => by
    by_contra hne
    exact x.rel hne (hc u) (hc v) huv
  refine ⟨⟨c, fun h he => h (hinj he)⟩, HomSp.eq_ofRelHom fun v w hw => ?_⟩
  obtain ⟨u, rfl⟩ := ((Fintype.bijective_iff_injective_and_card c).mpr ⟨hinj, h⟩).2 w
  by_contra hne
  exact x.rel (fun he => hne (congrArg c he)) (hc u) hw rfl

/-- **The complex `Hom(K_n, K_n)` consists of `n!` isolated points.** -/
theorem nonempty_homeomorph_complete_self [Fintype V] (h : Fintype.card V = Fintype.card W) :
    Nonempty (HomSp (⊤ : SimpleGraph V).Adj (⊤ : SimpleGraph W).Adj ≃ₜ
      Fin (Fintype.card V)!) := by
  classical
  let e : (V ↪ W) ≃ HomSp (⊤ : SimpleGraph V).Adj (⊤ : SimpleGraph W).Adj :=
    Equiv.ofBijective (fun f => HomSp.ofRelHom ⟨f, fun h he => h (f.injective he)⟩)
      ⟨fun f g hfg => DFunLike.ext _ _ fun v =>
          DFunLike.congr_fun (HomSp.ofRelHom_injective hfg) v, fun x => by
        obtain ⟨f, rfl⟩ := exists_eq_ofRelHom_complete h x
        exact ⟨⟨f, fun u v huv => by_contra fun hne => f.map_rel hne huv⟩, rfl⟩⟩
  have : Finite (HomSp (⊤ : SimpleGraph V).Adj (⊤ : SimpleGraph W).Adj) := .of_equiv _ e
  refine ⟨(e.symm.trans (Fintype.equivFinOfCardEq ?_)).toHomeomorphOfDiscrete⟩
  rw [Fintype.card_embedding_eq, ← h, Nat.descFactorial_self]

end TopComb.HomComplex
