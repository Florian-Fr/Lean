module

public import TopComb.Polytopes.RationalPolars
public import TopComb.Planar.DeltaWyeConnectivity

/-!
# Simple Δ-to-Y transformations and cuts at a vertex

Let `T` be a triangle of the graph `H`, and let the graph obtained from `H` by the simple Δ-to-Y
transformation of `T` be the graph of a polytope `Q` of dimension three. The added vertex
corresponds to a vertex `v` of `Q` with three neighbours, one for every vertex `t` of `T`: the
vertex `t` itself, or its third neighbour if `t` has degree three in `H`. In the first case the edge
from `v` is cut at its end, in the second case at its midpoint. The remaining part of `Q` has the
graph `H`.

* `TopComb.Polytopes.exists_graph_iso_of_simpleDeltaToWye`: **a simple Δ-to-Y transformation is
  reversed by cutting off a vertex**.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Lemma 4.3.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

section Step

variable {V : Type*} {H : SimpleGraph V} {T : Finset V}

/-- A vertex of `H` outside of the omitted vertices as a vertex of the transformed graph. -/
private abbrev old (x : V) (hx : x ∉ cubicVertices H T) :
    {o : Option V // ∀ t ∈ cubicVertices H T, o ≠ some t} :=
  ⟨some x, fun _ ht h => hx (Option.some_injective _ h ▸ ht)⟩

/-- The added vertex. -/
private abbrev added (H : SimpleGraph V) (T : Finset V) :
    {o : Option V // ∀ t ∈ cubicVertices H T, o ≠ some t} :=
  ⟨none, fun _ _ h => Option.some_ne_none _ h.symm⟩

/-- A vertex of degree three of a triangle has a neighbour outside of the triangle. -/
private theorem exists_third_neighbor (hT : H.IsNClique 3 T) {t : V} (ht : t ∈ cubicVertices H T) :
    ∃ x ∉ T, H.Adj t x := by
  classical
  by_contra! hcon
  have hsub : H.neighborSet t ⊆ ((T.erase t : Finset V) : Set V) := fun x hx => by
    refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨(H.ne_of_adj hx).symm, ?_⟩)
    by_contra hxT
    exact hcon x hxT hx
  have h := encard_le_encard hsub
  rw [ht.2, encard_coe_eq_coe_finsetCard, Finset.card_erase_of_mem ht.1, hT.card_eq] at h
  exact absurd h (by decide)

/-- **A simple Δ-to-Y transformation is reversed by cutting off a vertex.** Let `T` be a triangle of
the graph `H` with a further vertex. If the graph obtained by the simple Δ-to-Y transformation of
`T` is the graph of a polytope `Q` of dimension three, then `H` is the graph of a polytope of
dimension three; its vertices are rational if those of `Q` are rational. -/
theorem exists_graph_iso_of_simpleDeltaToWye (hT : H.IsNClique 3 T) (hV : ∃ x, x ∉ T)
    {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : IsPolytope Q) (hd : affineDim Q = 3)
    (e : simpleDeltaToWye H T ≃g graph Q) :
    ∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope P ∧ affineDim P = 3 ∧
      (HasRationalVertices Q → HasRationalVertices P) ∧ Nonempty (H ≃g graph P) := by
  classical
  let S := {o : Option V // ∀ t ∈ cubicVertices H T, o ≠ some t}
  set v : EuclideanSpace ℝ (Fin 3) := (e (added H T)).1 with hvdef
  have hv : v ∈ Q.extremePoints ℝ := (e (added H T)).2
  have heinj {a b : S} (h : (e a).1 = (e b).1) : a = b :=
    e.injective (Subtype.ext h)
  -- the neighbour of `v` that belongs to the vertex `t` of the triangle
  have hm (t : T) : ∃ m : S, (simpleDeltaToWye H T).Adj (added H T) m ∧
      ((t.1 ∈ cubicVertices H T ∧ ∃ x, ∃ hx : x ∉ cubicVertices H T, x ∉ T ∧ H.Adj t x ∧
        m = old x hx) ∨ ∃ ht : t.1 ∉ cubicVertices H T, m = old t.1 ht) := by
    by_cases ht : t.1 ∈ cubicVertices H T
    · obtain ⟨x, hxT, hx⟩ := exists_third_neighbor hT ht
      have hxc : x ∉ cubicVertices H T := fun h => hxT h.1
      exact ⟨old x hxc, (simpleDeltaToWye_adj_none_some _ _).2 (Or.inr ⟨t, ht, hx⟩),
        Or.inl ⟨ht, x, hxc, hxT, hx, rfl⟩⟩
    · exact ⟨old t.1 ht, (simpleDeltaToWye_adj_none_some _ _).2 (Or.inl t.2), Or.inr ⟨ht, rfl⟩⟩
  choose m hmadj hm using hm
  let n : T → EuclideanSpace ℝ (Fin 3) := fun t => (e (m t)).1
  have hn : range n = neighbors Q v := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact graph_adj_iff_mem_neighbors.1 (e.map_rel_iff.2 (hmadj t))
    · intro hy
      obtain ⟨a, ha⟩ := e.surjective ⟨y, hy.1⟩
      have ha' : (simpleDeltaToWye H T).Adj (added H T) a := by
        rw [← e.map_rel_iff, ha]
        exact graph_adj_iff_mem_neighbors.2 hy
      obtain ⟨_ | x, hx⟩ := a
      · exact absurd ha' ((simpleDeltaToWye H T).loopless.irrefl _)
      have hxc : x ∉ cubicVertices H T := fun h => hx x h rfl
      suffices h : ∃ t : T, m t = old x hxc by
        obtain ⟨t, ht⟩ := h
        refine ⟨t, ?_⟩
        change (e (m t)).1 = y
        rw [ht]
        exact congrArg Subtype.val ha
      rcases (simpleDeltaToWye_adj_none_some _ _).1 ha' with hxT | ⟨t, ht, htx⟩
      · rcases hm ⟨x, hxT⟩ with ⟨h, -⟩ | ⟨h, h'⟩
        exacts [absurd h hxc, ⟨_, h'⟩]
      · by_cases hxT : x ∈ T
        · rcases hm ⟨x, hxT⟩ with ⟨h, -⟩ | ⟨h, h'⟩
          exacts [absurd h hxc, ⟨_, h'⟩]
        · rcases hm ⟨t, ht.1⟩ with ⟨-, z, hz, hzT, htz, h'⟩ | ⟨h, -⟩
          · obtain rfl : z = x := eq_of_adj_cubicVertices hT ht hzT hxT htz htx
            exact ⟨_, h'⟩
          · exact absurd ht h
  let s : T → ℝ := fun t => if t.1 ∈ cubicVertices H T then 1 / 2 else 1
  have hs1 (t : T) : s t = 1 ↔ t.1 ∉ cubicVertices H T := by
    by_cases ht : t.1 ∈ cubicVertices H T
    · simp only [s, ite_eq_left ht, ht, not_true_eq_false, iff_false]
      norm_num
    · simp only [s, ite_eq_right ht, ht, not_false_eq_true]
  have hli := linearIndependent_neighbors hQ hv hn (by
    rw [Fintype.card_coe, hT.card_eq, hd])
  obtain ⟨f, hf⟩ := exists_isVertexCut hQ hv hn hli (s := s)
    (fun t => by simp only [s]; split_ifs <;> norm_num)
    (fun t => by simp only [s]; split_ifs <;> norm_num)
  have hnt (t : T) (ht : t.1 ∉ cubicVertices H T) :
      cutPoint v n s t = (e (old t.1 ht)).1 := by
    rw [cutPoint_eq ((hs1 t).2 ht)]
    rcases hm t with ⟨h, -⟩ | ⟨h, h'⟩
    · exact absurd h ht
    · change (e (m t)).1 = _
      rw [h']
  -- the vertices outside of the triangle
  have hout (x : V) (hx : x ∉ T) (hxc : x ∉ cubicVertices H T) :
      f v + 1 < f (e (old x hxc)).1 := by
    have h1 := hf.le_apply_of_mem_extremePoints (e (old x hxc)).2 fun h =>
      Option.some_ne_none x (congrArg Subtype.val (heinj (h.trans hvdef)))
    refine h1.1.lt_of_ne fun h => ?_
    obtain ⟨t, ht, htx⟩ := h1.2 h.symm
    have ht' := (hs1 t).1 ht
    rw [← cutPoint_eq (v := v) (n := n) ht, hnt t ht'] at htx
    exact hx (Option.some_injective _ (congrArg Subtype.val (heinj htx)) ▸ t.2)
  let φ : V → EuclideanSpace ℝ (Fin 3) := fun x =>
    if hx : x ∈ T then cutPoint v n s ⟨x, hx⟩ else (e (old x fun h => hx h.1)).1
  have hφT (t : T) : φ t = cutPoint v n s t := dite_eq_left t.2
  have hφ (x : V) (hx : x ∉ cubicVertices H T) : φ x = (e (old x hx)).1 := by
    by_cases hxT : x ∈ T
    · exact (hφT ⟨x, hxT⟩).trans (hnt ⟨x, hxT⟩ hx)
    · exact dite_eq_right hxT
  have hφc (t : T) (ht : t.1 ∈ cubicVertices H T) : φ t ∉ Q.extremePoints ℝ := by
    rw [hφT]
    exact fun h => (hs1 t).1 (hf.eq_one_of_cutPoint_mem t h) ht
  have hφinj : Function.Injective φ := by
    intro x y hxy
    by_cases hx : x ∈ cubicVertices H T
    · by_cases hy : y ∈ cubicVertices H T
      · have h1 : φ (⟨x, hx.1⟩ : T).1 = φ (⟨y, hy.1⟩ : T).1 := hxy
        rw [hφT, hφT] at h1
        exact congrArg Subtype.val (hf.cutPoint_injective h1)
      · refine absurd ?_ (hφc ⟨x, hx.1⟩ hx)
        change φ x ∈ _
        rw [hxy, hφ y hy]
        exact (e _).2
    · by_cases hy : y ∈ cubicVertices H T
      · refine absurd ?_ (hφc ⟨y, hy.1⟩ hy)
        change φ y ∈ _
        rw [← hxy, hφ x hx]
        exact (e _).2
      · rw [hφ x hx, hφ y hy] at hxy
        exact Option.some_injective _ (congrArg Subtype.val (heinj hxy))
  set P := upperPart Q f (f v + 1) with hPdef
  have hP : IsPolytope P := isPolytope_upperPart hQ f _
  have hPV := hf.extremePoints_upperPart
  have hφP : range φ = P.extremePoints ℝ := by
    rw [hPV]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x ∈ T
      · exact Or.inr ⟨⟨x, hx⟩, (hφT ⟨x, hx⟩).symm⟩
      · have hxc : x ∉ cubicVertices H T := fun h => hx h.1
        rw [hφ x hxc]
        refine Or.inl ⟨(e _).2, fun h => ?_⟩
        exact Option.some_ne_none x (congrArg Subtype.val (heinj (h.trans hvdef)))
    · rintro (⟨hy, hyv⟩ | ⟨t, rfl⟩)
      · obtain ⟨⟨_ | x, hx⟩, ha⟩ := e.surjective ⟨y, hy⟩
        · exact absurd (congrArg Subtype.val ha).symm hyv
        · have hxc : x ∉ cubicVertices H T := fun h => hx x h rfl
          exact ⟨x, (hφ x hxc).trans (congrArg Subtype.val ha)⟩
      · exact ⟨t, hφT t⟩
  -- the edges with an end outside of the triangle
  have key (x y : V) (hx : x ∉ T) (hxy : x ≠ y) :
      IsFace P (segment ℝ (φ x) (φ y)) ↔ H.Adj x y := by
    have hxc : x ∉ cubicVertices H T := fun h => hx h.1
    have hx1 := hout x hx hxc
    rw [← hφ x hxc] at hx1
    have hx2 : φ x ∈ Q.extremePoints ℝ := hφ x hxc ▸ (e _).2
    rw [hf.isFace_segment_iff hx1 hx2 (hφP ▸ mem_range_self y) (hφinj.ne hxy)]
    by_cases hy : y ∈ cubicVertices H T
    · -- the end `y` is a cutting point in the interior of an edge
      have hy' := hφc ⟨y, hy.1⟩ hy
      refine ⟨?_, fun h => Or.inr ⟨⟨y, hy.1⟩, ?_, hφT ⟨y, hy.1⟩⟩⟩
      · rintro (⟨h, -⟩ | ⟨t, h1, h2⟩)
        · exact absurd h hy'
        · obtain rfl : y = t := hφinj (h2.trans (hφT t).symm)
          rcases hm t with ⟨-, z, hz, -, htz, h'⟩ | ⟨h, -⟩
          · rw [hφ x hxc] at h1
            have h3 := heinj (h1.trans (show n t = (e (old z hz)).1 by rw [← h']))
            rw [Option.some_injective _ (congrArg Subtype.val h3)]
            exact htz.symm
          · exact absurd hy h
      · rcases hm ⟨y, hy.1⟩ with ⟨-, z, hz, hzT, htz, h'⟩ | ⟨h, -⟩
        · obtain rfl : z = x := eq_of_adj_cubicVertices hT hy hzT hx htz h.symm
          rw [hφ z hxc]
          change _ = (e (m ⟨y, hy.1⟩)).1
          rw [h']
        · exact absurd hy h
    · have hadj : (graph Q).Adj (e (old x hxc)) (e (old y hy)) ↔ H.Adj x y := by
        rw [e.map_adj_iff, simpleDeltaToWye_adj_some_some]
        exact and_iff_left fun h => hx h.1
      rw [← hadj, graph_adj, hφ x hxc, hφ y hy]
      constructor
      · rintro (⟨-, h⟩ | ⟨t, h1, h2⟩)
        · refine ⟨fun h' => hxy ?_, h⟩
          exact Option.some_injective _ (congrArg Subtype.val (e.injective h'))
        · rw [← hφ y hy, ← hφT] at h2
          obtain rfl : y = t := hφinj h2
          rcases hm t with ⟨h, -⟩ | ⟨h, h'⟩
          · exact absurd h hy
          · have h3 := heinj (h1.trans (show n t = (e (old t.1 h)).1 by rw [← h']))
            exact absurd (Option.some_injective _ (congrArg Subtype.val h3)) hxy
      · exact fun h => Or.inl ⟨(e _).2, h.2⟩
  refine ⟨P, hP, ?_, hf.hasRationalVertices fun t => ?_, ⟨?_⟩⟩
  · obtain ⟨x, hx⟩ := hV
    have hxc : x ∉ cubicVertices H T := fun h => hx h.1
    exact (affineDim_inter_halfspace hQ.convex (e (old x hxc)).2.1 (hout x hx hxc)).trans hd
  · by_cases ht : t.1 ∈ cubicVertices H T
    · exact ⟨1 / 2, by simp [s, ht]⟩
    · exact ⟨1, by simp [s, ht]⟩
  · refine
      { toEquiv := Equiv.ofBijective (fun x => ⟨φ x, hφP ▸ mem_range_self x⟩)
          ⟨fun x y h => hφinj (congrArg Subtype.val h), fun ⟨y, hy⟩ => ?_⟩
        map_rel_iff' := ?_ }
    · rw [← hφP] at hy
      exact hy.imp fun x hx => Subtype.ext hx
    · intro x y
      change (graph P).Adj ⟨φ x, _⟩ ⟨φ y, _⟩ ↔ _
      rw [graph_adj, Ne, Subtype.mk.injEq, hφinj.eq_iff]
      by_cases hxy : x = y
      · subst hxy
        simp
      by_cases hx : x ∈ T
      · by_cases hy : y ∈ T
        · refine iff_of_true ⟨hxy, ?_⟩ (hT.isClique hx hy hxy)
          have h1 := hf.isFace_segment_cutPoint ⟨x, hx⟩ ⟨y, hy⟩
          rwa [← hφT, ← hφT] at h1
        · rw [segment_symm, H.adj_comm]
          exact (and_iff_right hxy).trans (key y x hy (Ne.symm hxy))
      · exact (and_iff_right hxy).trans (key x y hx hxy)

end Step

end TopComb.Polytopes
