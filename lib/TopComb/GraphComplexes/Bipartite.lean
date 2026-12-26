module

public import TopComb.GraphComplexes.BipartiteCount
public import TopComb.GraphComplexes.SpanAvoidingSets

/-!
# The complex of the bipartite graphs

* `TopComb.GraphComplexes.bipartiteGraphs V`, `TopComb.GraphComplexes.bipartiteComplex V`: the
  bipartite graphs on `V` and their complex, whose points are the potential edges.
* `TopComb.GraphComplexes.isBipartite_graphOfEdges_iff_notMem_span`: a graph is bipartite if and
  only if the vector `(0, 1)` does not belong to the span of the vectors `(x + y, 1)` of the edges
  `xy` in `(ℤ/2)^V × ℤ/2`.
* `TopComb.GraphComplexes.nonempty_homotopyEquiv_bipartiteComplex`: **for `n ≥ 2` vertices the
  complex of the bipartite graphs is homotopy equivalent to a wedge of spheres of dimension
  `n - 2`.** The number of the spheres is `|∑ (-1) ^ e(G)|`, the sum over all bipartite graphs on
  `n` vertices. By `TopComb.GraphComplexes.bipartiteSignSum_exp_generatingFunction` the
  exponential generating function of these sums is a square root of `2 * exp X - 1`.
* `TopComb.GraphComplexes.bipartiteSignSum_three`, `TopComb.GraphComplexes.bipartiteSignSum_four`:
  there is one sphere for `n = 3`, and there are three spheres for `n = 4`.

## References

* M. K. Chari, *On discrete Morse functions and combinatorial decompositions*, Discrete Math. 217
  (2000), 101–113.
* J. Jonsson, *Simplicial Complexes of Graphs*, Lecture Notes in Mathematics 1928, Springer, 2008.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset Module
open scoped ContinuousMap

namespace TopComb.GraphComplexes

/-! ### The property -/

section Property

variable (V : Type*)

/-- The bipartite graphs with the vertex set `V`. -/
def bipartiteGraphs : Set (SimpleGraph V) := {G | G.IsBipartite}

variable {V}

theorem mem_bipartiteGraphs {G : SimpleGraph V} : G ∈ bipartiteGraphs V ↔ G.IsBipartite := Iff.rfl

theorem isLowerSet_bipartiteGraphs : IsLowerSet (bipartiteGraphs V) :=
  fun _ _ h hG => SimpleGraph.Colorable.mono_left h hG

theorem isGraphProperty_bipartiteGraphs : IsGraphProperty (bipartiteGraphs V) :=
  fun _ _ ⟨e⟩ hG => hG.of_hom e.symm.toHom

variable (V) in
/-- **The complex of the bipartite graphs**, with the potential edges as points. -/
def bipartiteComplex : PreAbstractSimplicialComplex (PotentialEdge V) :=
  graphPropertyComplex (bipartiteGraphs V) isLowerSet_bipartiteGraphs

end Property

/-! ### Bipartite graphs and spans of vectors -/

section Span

variable {V : Type*} [DecidableEq V]

/-- The vector `(x + y, 1)` of an edge `xy`, in `(ℤ/2)^V × ℤ/2`. -/
def edgeVector (e : PotentialEdge V) : (V → ZMod 2) × ZMod 2 :=
  Sym2.lift ⟨fun x y => (Pi.single x 1 + Pi.single y 1, 1), fun x y =>
    Prod.ext (add_comm (Pi.single x 1 : V → ZMod 2) (Pi.single y 1)) rfl⟩ e.1

theorem edgeVector_potentialEdge {x y : V} (h : x ≠ y) :
    edgeVector (potentialEdge h) = (Pi.single x 1 + Pi.single y 1, 1) := rfl

/-- **A graph is bipartite if and only if `(0, 1)` is not in the span of the vectors of its
edges.** -/
theorem isBipartite_graphOfEdges_iff_notMem_span [Finite V] {S : Set (PotentialEdge V)} :
    (graphOfEdges S).IsBipartite ↔
      ((0, 1) : (V → ZMod 2) × ZMod 2) ∉ Submodule.span (ZMod 2) (edgeVector '' S) := by
  have := Fintype.ofFinite V
  rw [isBipartite_graphOfEdges_iff]
  constructor
  · rintro ⟨f, hf⟩ h
    -- the linear form `(u, t) ↦ ∑ f x * u x + t`
    let φ : (V → ZMod 2) × ZMod 2 →ₗ[ZMod 2] ZMod 2 :=
      (Fintype.linearCombination (ZMod 2) f).coprod LinearMap.id
    have hφ : Submodule.span (ZMod 2) (edgeVector '' S) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨e, he, rfl⟩
      have h₁ := hf e he
      obtain ⟨x, y, hxy, rfl⟩ := exists_eq_potentialEdge e
      rw [endSum_potentialEdge] at h₁
      change φ _ = 0
      rw [edgeVector_potentialEdge, LinearMap.coprod_apply, map_add,
        Fintype.linearCombination_apply_single, Fintype.linearCombination_apply_single, one_smul,
        one_smul, h₁]
      exact CharTwo.add_self_eq_zero (1 : ZMod 2)
    have h₂ : φ (0, 1) = 0 := hφ h
    rw [LinearMap.coprod_apply, map_zero, zero_add] at h₂
    exact one_ne_zero h₂
  · intro h
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_notMem h
    refine ⟨fun x => φ (Pi.single x 1, 0), fun e he => ?_⟩
    have h₁ : φ (edgeVector e) = 0 := hle (Submodule.subset_span ⟨e, he, rfl⟩)
    obtain ⟨x, y, hxy, rfl⟩ := exists_eq_potentialEdge e
    have h₂ : ((Pi.single x 1 + Pi.single y 1, 1) : (V → ZMod 2) × ZMod 2) =
        (Pi.single x 1, 0) + (Pi.single y 1, 0) + (0, 1) := by simp
    rw [edgeVector_potentialEdge, h₂, map_add, map_add] at h₁
    rw [endSum_potentialEdge]
    have key : ∀ a b c : ZMod 2, c ≠ 0 → a + b + c = 0 → a + b = 1 := by decide
    exact key _ _ _ hφ h₁

/-- The vector `(0, 1)` and the vectors of all edges span a space of dimension `n`. -/
theorem finrank_span_insert_range_edgeVector [Fintype V] [Nonempty V] :
    finrank (ZMod 2) (Submodule.span (ZMod 2) (insert (0, 1) (Set.range (edgeVector (V := V))))) =
      Fintype.card V := by
  -- the span is the kernel of the linear form `(u, t) ↦ ∑ u x`
  let φ : (V → ZMod 2) × ZMod 2 →ₗ[ZMod 2] ZMod 2 :=
    (Fintype.linearCombination (ZMod 2) fun _ : V => (1 : ZMod 2)) ∘ₗ LinearMap.fst _ _ _
  have hφ : ∀ u t, φ (u, t) = ∑ x, u x := fun u t => by
    simp [φ, Fintype.linearCombination_apply]
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have hspan : Submodule.span (ZMod 2) (insert (0, 1) (Set.range (edgeVector (V := V)))) =
      LinearMap.ker φ := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ (rfl | ⟨e, rfl⟩)
      · exact (hφ _ _).trans (by simp)
      · obtain ⟨x, y, hxy, rfl⟩ := exists_eq_potentialEdge e
        refine (hφ _ _).trans ?_
        simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, ite_true]
        decide
    · rintro ⟨u, t⟩ hu
      have hu : ∑ x, u x = 0 := (hφ u t).symm.trans hu
      set P := Submodule.span (ZMod 2) (insert (0, 1) (Set.range (edgeVector (V := V)))) with hP
      have h₁ : ((0, 1) : (V → ZMod 2) × ZMod 2) ∈ P := Submodule.subset_span (.inl rfl)
      have h₂ : ∀ x : V, ((Pi.single x 1 + Pi.single x₀ 1, 0) : (V → ZMod 2) × ZMod 2) ∈ P := by
        intro x
        by_cases hx : x = x₀
        · subst hx
          have h0 : ((Pi.single x 1 + Pi.single x 1, 0) : (V → ZMod 2) × ZMod 2) = 0 :=
            Prod.ext (funext fun z => CharTwo.add_self_eq_zero _) rfl
          exact h0 ▸ P.zero_mem
        · have h0 : ((Pi.single x 1 + Pi.single x₀ 1, 0) : (V → ZMod 2) × ZMod 2) =
              edgeVector (potentialEdge hx) - (0, 1) := by
            rw [edgeVector_potentialEdge]
            simp
          rw [h0]
          exact P.sub_mem (Submodule.subset_span (.inr ⟨_, rfl⟩)) h₁
      have h₃ : ((u, t) : (V → ZMod 2) × ZMod 2) =
          ∑ x, u x • ((Pi.single x 1 + Pi.single x₀ 1, 0) : (V → ZMod 2) × ZMod 2) +
            t • (0, 1) := by
        refine Prod.ext ?_ (by simp [Prod.snd_sum])
        funext z
        simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, ← Finset.sum_mul, hu, zero_mul,
          Pi.zero_apply, mul_zero, add_zero]
        simp [Pi.single_apply]
      rw [h₃]
      exact P.add_mem (P.sum_mem fun x _ => P.smul_mem _ (h₂ x)) (P.smul_mem _ h₁)
  have hsurj : Function.Surjective φ := fun c => ⟨(Pi.single x₀ c, 0), by simp [hφ]⟩
  have h := φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_prod, finrank_self,
    finrank_fintype_fun_eq_card] at h
  rw [hspan]
  omega

end Span

/-! ### The homotopy type -/

/-- **The complex of the bipartite graphs** with `n = d + 2` vertices is homotopy equivalent to a
wedge of spheres of dimension `n - 2`. The number of the spheres is the absolute value of the sum of
`(-1) ^ e(G)` over all bipartite graphs `G` on `n` vertices. -/
theorem nonempty_homotopyEquiv_bipartiteComplex {V : Type} [Finite V] {d : ℕ}
    (hV : Nat.card V = d + 2) :
    Nonempty (Nerve.Poly (bipartiteComplex V) ≃ₕ
      TopCat.sphereBouquet (bipartiteSignSum (d + 2)).natAbs d) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite (PotentialEdge V)
  have : Nonempty V := Finite.card_pos_iff.1 (by omega)
  have hbip : ∀ S : Finset (PotentialEdge V), (graphOfEdges (S : Set (PotentialEdge V))).IsBipartite
      ↔ ((0, 1) : (V → ZMod 2) × ZMod 2) ∉ Submodule.span (ZMod 2) (edgeVector '' S) :=
    fun S => isBipartite_graphOfEdges_iff_notMem_span
  have hK : bipartiteComplex V = spanAvoidingComplex (ZMod 2) (edgeVector (V := V)) (0, 1) :=
    SetLike.ext fun S => and_congr_right' (hbip S)
  have hsum : bipartiteSignSum (d + 2) = ∑ S ∈ univ.filter fun S : Finset (PotentialEdge V) =>
      ((0, 1) : (V → ZMod 2) × ZMod 2) ∉ Submodule.span (ZMod 2) (edgeVector '' S),
        (-1 : ℤ) ^ #S := by
    rw [← sum_powerset_edgesWithin (V := V) (X := univ)
      (by rw [card_univ, ← Nat.card_eq_fintype_card, hV])]
    refine sum_congr (Finset.ext fun S => ?_) fun _ _ => rfl
    rw [mem_filter, mem_filter, mem_powerset, isTwoColorable_iff, hbip]
    exact and_congr_left' (iff_of_true (fun e _ => by simp [edgesWithin]) (mem_univ _))
  rw [hK, hsum]
  exact nonempty_homotopyEquiv_spanAvoidingComplex (fun h => one_ne_zero (congrArg Prod.snd h))
    (finrank_span_insert_range_edgeVector.trans (by rw [← Nat.card_eq_fintype_card, hV]))

/-! ### Small numbers of vertices -/

theorem bipartiteSignSum_one : bipartiteSignSum 1 = 1 := by
  have h := sum_choose_mul_bipartiteSignSum one_ne_zero
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  norm_num [sum_range_succ, bipartiteSignSum_zero] at h
  omega

/-- For two vertices the complex is a point. -/
theorem bipartiteSignSum_two : bipartiteSignSum 2 = 0 := by
  have h := sum_choose_mul_bipartiteSignSum two_ne_zero
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  norm_num [sum_range_succ, bipartiteSignSum_zero, bipartiteSignSum_one] at h
  omega

/-- For three vertices the complex is a circle. -/
theorem bipartiteSignSum_three : bipartiteSignSum 3 = 1 := by
  have h := sum_choose_mul_bipartiteSignSum three_ne_zero
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  norm_num [sum_range_succ, bipartiteSignSum_zero, bipartiteSignSum_one, bipartiteSignSum_two] at h
  omega

/-- For four vertices the complex is a wedge of three spheres of dimension two. -/
theorem bipartiteSignSum_four : bipartiteSignSum 4 = -3 := by
  have h := sum_choose_mul_bipartiteSignSum four_ne_zero
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  norm_num [sum_range_succ, bipartiteSignSum_zero, bipartiteSignSum_one, bipartiteSignSum_two,
    bipartiteSignSum_three] at h
  omega

end TopComb.GraphComplexes
