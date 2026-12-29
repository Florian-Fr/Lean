module

public import TopComb.Planar.FiveColorPlane

/-!
# Subdivisions of `K₅` and `K_{3,3}` in planar graphs

A graph `H` is a *topological minor* of a graph `G` if `G` contains a subdivision of `H`: there are
different vertices `φ w` of `G` for the vertices `w` of `H`, and a path in `G` from `φ a` to `φ b`
for every edge `ab` of `H`, such that these paths meet only at common ends.

* `TopComb.IsTopologicalMinorOf.isMinorOf`: a topological minor is a minor.
* `TopComb.not_isMinorOf_completeBipartite`: `K_{3,3}` is not a minor of a finite planar graph; the
  statement for `K₅` is `TopComb.not_isMinorOf_completeGraph_five`.
* `TopComb.IsPlanarGraph.not_isTopologicalMinorOf`: a finite graph drawn in the plane, with
  arbitrary curves as edges, contains no subdivision of `K₅` and no subdivision of `K_{3,3}`. This
  is the easy half of Kuratowski's theorem.

A finite graph without subdivisions of `K₅` and `K_{3,3}` has a plane drawing with straight edges,
by the proofs of Kuratowski's theorem that produce convex drawings (C. Thomassen). Together with
the last statement this gives the theorem of I. Fáry, *On straight-line representation of planar
graphs*, Acta Sci. Math. (Szeged) 11 (1948), 229-233: every finite planar graph has a drawing with
straight edges (`TopComb.IsPlanarGraph.exists_isStraightDrawing`).
-/

@[expose] public section

open Set SimpleGraph

namespace TopComb

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The graph `H` is a **topological minor** of `G`: some subgraph of `G` is a subdivision of `H`.
The vertex `w` of `H` is placed at the vertex `φ w` of `G`, and the edge `ab` is replaced by a path
of `G`. The path meets the points `φ w` only at its ends, and paths of different edges meet only in
points `φ w`. -/
def IsTopologicalMinorOf (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ (φ : W → V) (P : ∀ a b, H.Adj a b → G.Walk (φ a) (φ b)), Function.Injective φ ∧
    (∀ a b h, (P a b h).IsPath) ∧
    (∀ a b h w, φ w ∈ (P a b h).support → w = a ∨ w = b) ∧
    ∀ a b h c d h', s(a, b) ≠ s(c, d) → ∀ v ∈ (P a b h).support, v ∈ (P c d h').support →
      v ∈ range φ

/-- A subgraph is a topological minor. -/
theorem IsTopologicalMinorOf.of_hom (f : H →g G) (hf : Function.Injective f) :
    IsTopologicalMinorOf H G := by
  refine ⟨f, fun a b h => (f.map_adj h).toWalk, hf, fun a b h => ?_, fun a b h w hw => ?_,
    fun a b h c d h' _ v hv _ => ?_⟩
  · exact (Walk.isPath_def _).mpr (by simpa using fun e => h.ne (hf e))
  · simpa [hf.eq_iff] using hw
  · have hv' : v = f a ∨ v = f b := by simpa using hv
    rcases hv' with rfl | rfl
    exacts [mem_range_self a, mem_range_self b]

/-- **A topological minor is a minor.** Each path is contracted to its last edge. -/
theorem IsTopologicalMinorOf.isMinorOf (h : IsTopologicalMinorOf H G) : IsMinorOf H G := by
  classical
  obtain ⟨φ, P, hφ, hpath, hends, hdisj⟩ := h
  -- the edges are directed from `a` to `b` if the chosen order of the ends of `s(a, b)` is `(a, b)`
  let B : W → Set V := fun w => {v | v = φ w ∨ ∃ b, ∃ h : H.Adj w b, s(w, b).out = (w, b) ∧
    v ∈ (P w b h).support ∧ v ≠ φ b}
  have hB : ∀ w, φ w ∈ B w := fun w => .inl rfl
  refine ⟨B, fun w => ?_, fun w w' hne => ?_, ?_⟩
  · have hreach : ∀ v : B w, (G.induce (B w)).Reachable ⟨φ w, hB w⟩ v := by
      rintro ⟨v, hv⟩
      obtain rfl | ⟨b, h, ho, hvs, hvb⟩ := hv
      · exact .refl _
      · have hsub : ∀ x ∈ ((P w b h).takeUntil v hvs).support, x ∈ B w := fun x hx =>
          .inr ⟨b, h, ho, Walk.support_takeUntil_subset_support _ hvs hx, fun hxb =>
            Walk.endpoint_notMem_support_takeUntil (hpath w b h) hvs hvb.symm (hxb ▸ hx)⟩
        exact ⟨((P w b h).takeUntil v hvs).induce _ hsub⟩
    exact (connected_iff _).mpr ⟨fun u v => (hreach u).symm.trans (hreach v), ⟨⟨φ w, hB w⟩⟩⟩
  · refine disjoint_left.mpr fun v hv hv' => ?_
    obtain rfl | ⟨b, h, ho, hvs, hvb⟩ := hv <;> obtain hv' | ⟨b', h', ho', hvs', hvb'⟩ := hv'
    · exact hne (hφ hv')
    · rcases hends _ _ _ _ hvs' with e | e
      exacts [hne e, hvb' (congrArg φ e)]
    · subst hv'
      rcases hends _ _ _ _ hvs with e | e
      exacts [hne e.symm, hvb (congrArg φ e)]
    · by_cases he : s(w, b) = s(w', b')
      · rw [he, ho'] at ho
        exact hne (congrArg Prod.fst ho).symm
      · obtain ⟨x, rfl⟩ := hdisj _ _ h _ _ h' he v hvs hvs'
        rcases hends _ _ _ _ hvs with rfl | rfl
        · rcases hends _ _ _ _ hvs' with e | rfl
          exacts [hne e, hvb' rfl]
        · exact hvb rfl
  · have key : ∀ a b, H.Adj a b → s(a, b).out = (a, b) → ∃ v ∈ B a, G.Adj v (φ b) := by
      intro a b h ho
      have hn : ¬ (P a b h).Nil := Walk.not_nil_of_ne (hφ.ne h.ne)
      have hadj := (P a b h).adj_penultimate hn
      exact ⟨_, .inr ⟨b, h, ho, (P a b h).getVert_mem_support _, hadj.ne⟩, hadj⟩
    intro a b h
    have hout : s(a, b).out = (a, b) ∨ s(a, b).out = (b, a) := by
      have h1 : s(s(a, b).out.1, s(a, b).out.2) = s(a, b) := Quot.out_eq s(a, b)
      rcases Sym2.eq_iff.mp h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      exacts [.inl (Prod.ext e1 e2), .inr (Prod.ext e1 e2)]
    rcases hout with ho | ho
    · obtain ⟨v, hv, hadj⟩ := key a b h ho
      exact ⟨v, hv, φ b, hB b, hadj⟩
    · obtain ⟨v, hv, hadj⟩ := key b a h.symm (by rwa [Sym2.eq_swap])
      exact ⟨φ a, hB a, v, hv, hadj.symm⟩

section Planar

variable [Finite V]

/-- Minors without triangles of planar graphs have few edges: if such a minor has `v ≥ 3` vertices,
it has at most `2 v - 4` edges. -/
theorem IsPlanarGraph.ncard_edgeSet_minor_add_four_le (hG : IsPlanarGraph G) [Finite W]
    (hH : IsMinorOf H G) (hg : 4 ≤ H.egirth) (hW : 3 ≤ Nat.card W) :
    H.edgeSet.ncard + 4 ≤ 2 * Nat.card W := by
  obtain ⟨D⟩ := hG
  exact D.ncard_edgeSet_add_four_le euclideanPlaneHomeomorph (by rwa [edgeGraph_val_univ]) hg hW

/-- **`K_{3,3}` is not a minor of a finite planar graph.** -/
theorem not_isMinorOf_completeBipartite (hG : IsPlanarGraph G) :
    ¬ IsMinorOf (completeBipartiteGraph (Fin 3) (Fin 3)) G := fun h => by
  have := hG.ncard_edgeSet_minor_add_four_le h
    (four_le_egirth_of_coloring (CompleteBipartiteGraph.bicoloring _ _)) (by simp)
  rw [ncard, encard_edgeSet_completeBipartiteGraph] at this
  simp at this

/-- **The easy half of Kuratowski's theorem.** A finite graph that can be drawn in the plane, with
arbitrary curves as edges, contains no subdivision of `K₅` and no subdivision of `K_{3,3}`. -/
theorem IsPlanarGraph.not_isTopologicalMinorOf (hG : IsPlanarGraph G) :
    ¬ IsTopologicalMinorOf (⊤ : SimpleGraph (Fin 5)) G ∧
      ¬ IsTopologicalMinorOf (completeBipartiteGraph (Fin 3) (Fin 3)) G :=
  ⟨fun h => not_isMinorOf_completeGraph_five hG h.isMinorOf,
    fun h => not_isMinorOf_completeBipartite hG h.isMinorOf⟩

end Planar

end TopComb
