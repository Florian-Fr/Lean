module

public import TopComb.Planar.StraightLineGluing
public import TopComb.Polytopes.ConvexDrawings

/-!
# Planar graphs have drawings with straight edges

* `TopComb.IsPlanarMinor.exists_isStraightDrawing`,
  `TopComb.IsPlanarGraph.exists_isStraightDrawing`: **every finite planar graph has a
  drawing with straight edges** (theorem of Wagner, Fáry and Stein). Any edge can be the
  lowest edge of the drawing.
* `TopComb.isPlanarGraph_iff_exists_isStraightDrawing`: a finite graph is planar if and only if it
  has a straight drawing in the plane.
* `TopComb.isPlanarMinor_iff_isPlanarGraph`, `TopComb.IsPlanarGraph.of_isMinorOf`: **minors of
  finite planar graphs are planar**.

The proof is by induction on the number of vertices. A 3-connected graph is the graph of a polytope
by Steinitz' theorem, and has a convex drawing. Otherwise at most two vertices separate the graph.
Then there are two adjacent vertices that separate the graph after at most one edge is added, and
the drawings of the two parts are glued along this edge.

## References

* K. Wagner, *Bemerkungen zum Vierfarbenproblem*, Jahresber. Deutsch. Math.-Verein. 46 (1936),
  26–32.
* I. Fáry, *On straight-line representation of planar graphs*, Acta Sci. Math. Szeged 11 (1948),
  229–233.
* G. M. Ziegler, *Lectures on Polytopes*, Section 4.4 and Exercise 4.7.
-/

@[expose] public section

open Set Convex TopComb.Polytopes

universe u

namespace TopComb

variable {V : Type u} {G : SimpleGraph V}

/-! ### Graphs that are 3-connected -/

/-- **Steinitz' theorem for minors**: a 3-connected minor of a finite planar graph is the graph of a
polytope of dimension three. -/
theorem IsPlanarMinor.exists_graph_iso (hG : IsPlanarMinor G) (h3 : G.IsVertexConnected 3) :
    ∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope P ∧ affineDim P = 3 ∧
      Nonempty (G ≃g graph P) := by
  refine hG.induction_isVertexConnected_three (P := fun W H =>
    ∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope P ∧ affineDim P = 3 ∧
      Nonempty (H ≃g graph P)) (fun W hW => ?_) ?_ ?_ h3
  · have : Finite W := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨P, hP, hd, -, h⟩ := exists_graph_iso_of_isPlanarGraph
      (IsPlanarGraph.of_card_le_four hW.le (⊤ : SimpleGraph W))
      (SimpleGraph.isVertexConnected_top_iff.2 (by
        rw [ENat.card_eq_coe_natCard, hW]
        decide))
    exact ⟨P, hP, hd, h⟩
  · rintro W _ H w hH h3 - hw - - ⟨Q, hQ, hd, ⟨e⟩⟩
    obtain ⟨P, hP, hPd, -, h⟩ := exists_graph_iso_of_eliminateVertex
      (le_encard_neighborSet_of_isVertexConnected h3) hw
      (preconnected_induce_eliminateVertex_of_not_isMinorOf h3 hw
        hH.not_isMinorOf_completeBipartite) hQ hd e
    exact ⟨P, hP, hPd, h⟩
  · rintro W _ H T - - h5 hT - - ⟨Q, hQ, hd, ⟨e⟩⟩
    have hV : ∃ x, x ∉ T := by
      by_contra! h
      have h1 : Nat.card W ≤ T.card := by
        rw [← Nat.card_eq_finsetCard]
        exact Nat.card_le_card_of_injective (fun x => (⟨x, h x⟩ : T))
          fun x y hxy => congrArg Subtype.val hxy
      rw [hT.card_eq] at h1
      omega
    obtain ⟨P, hP, hPd, -, h⟩ := exists_graph_iso_of_simpleDeltaToWye hT hV hQ hd e
    exact ⟨P, hP, hPd, h⟩

/-- **Based drawings of 3-connected graphs**: a Schlegel diagram for a facet that contains the given
edge. -/
theorem IsPlanarMinor.exists_isBasedDrawing_of_isVertexConnected (hG : IsPlanarMinor G)
    (h3 : G.IsVertexConnected 3) {a b : V} (hab : G.Adj a b) :
    ∃ p, IsBasedDrawing G a b p := by
  obtain ⟨P, hP, hd, ⟨τ⟩⟩ := hG.exists_graph_iso h3
  have : Finite V := by
    have : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
    exact Finite.of_equiv _ τ.toEquiv.symm
  -- a facet that contains the edge, and its Schlegel diagram
  have hτ := τ.map_adj_iff.2 hab
  obtain ⟨F, hF, hEF⟩ := exists_isFacet_superset hP hτ.2 ⟨_, left_mem_segment ℝ _ _⟩ (by
    intro h
    have h1 := affineDim_segment fun h => hτ.1 (Subtype.ext h)
    rw [h, hd] at h1
    omega)
  obtain ⟨Γ, h, σ, hσ⟩ := exists_isDiagram_graph_iso_of_isFacet hP hd hF
  let e : G ≃g Γ.graph := τ.trans σ.symm
  have hσe (v : V) : σ (e v) = τ v := σ.apply_symm_apply _
  have hae : ((e a : Γ.vertices) : EuclideanSpace ℝ (Fin 2)) ∈ (⋃₀ Γ.cells).extremePoints ℝ :=
    (hσ _).2 (by rw [hσe]; exact hEF (left_mem_segment ℝ _ _))
  have hbe : ((e b : Γ.vertices) : EuclideanSpace ℝ (Fin 2)) ∈ (⋃₀ Γ.cells).extremePoints ℝ :=
    (hσ _).2 (by rw [hσe]; exact hEF (right_mem_segment ℝ _ _))
  have hedge := ((h.graph_adj_iff le_rfl ((h.mem_extremePoints_iff (by omega)).1 hae).2
    ((h.mem_extremePoints_iff (by omega)).1 hbe).2).1 (e.map_adj_iff.2 hab)).2
  have hp : IsStraightDrawing G ((Subtype.val : Γ.vertices → _) ∘ e) :=
    GeometricPolyhedralComplex.isStraightDrawing_graph.comp_hom e.toHom e.injective
  set x : EuclideanSpace ℝ (Fin 2) := (e a).1 with hx
  set y : EuclideanSpace ℝ (Fin 2) := (e b).1 with hy
  have hxy : y - x ≠ 0 := sub_ne_zero.2 fun h' => hab.ne (hp.injective h'.symm)
  -- a functional that is maximal on the edge, and a coordinate along the edge
  obtain ⟨f, hf⟩ := hedge ⟨x, left_mem_segment ℝ _ _⟩
  have hfx : ∀ z ∈ ⋃₀ Γ.cells, f z ≤ f x := by
    have h1 : x ∈ segment ℝ x y := left_mem_segment ℝ _ _
    rw [hf] at h1
    exact h1.2
  have hfy : f y = f x := by
    have h1 : y ∈ segment ℝ x y := right_mem_segment ℝ _ _
    rw [hf] at h1
    exact (hfx y h1.1).antisymm (h1.2 x hae.1)
  have hflt (v : V) (hva : v ≠ a) (hvb : v ≠ b) :
      f ((e v : Γ.vertices) : EuclideanSpace ℝ (Fin 2)) < f x := by
    refine (hfx _ (GeometricPolyhedralComplex.vertices_subset_sUnion (e v).2)).lt_of_ne fun h' => ?_
    have h1 : ((e v : Γ.vertices) : EuclideanSpace ℝ (Fin 2)) ∈ segment ℝ x y := by
      rw [hf]
      exact ⟨GeometricPolyhedralComplex.vertices_subset_sUnion (e v).2, fun z hz => h' ▸ hfx z hz⟩
    exact (hp.eq_or_eq a b v hab h1).elim hva hvb
  obtain ⟨g, hg⟩ : ∃ g : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)), g (y - x) = 1 := by
    obtain ⟨g, hg⟩ := exists_dual_vector'' ℝ (y - x)
    refine ⟨(g (y - x))⁻¹ • g, ?_⟩
    rw [smul_apply, smul_eq_mul, inv_mul_cancel₀]
    rw [hg.2]
    simpa using hxy
  have hf0 : f ≠ 0 := by
    -- there is a vertex outside of the edge
    obtain ⟨w, hwa, hwb⟩ : ∃ w, w ≠ a ∧ w ≠ b := by
      by_contra! hcon
      have h1 := h3.add_one_le_card
      have h2 : ENat.card V ≤ 2 := by
        rw [← encard_univ]
        refine (encard_le_encard (fun v _ => ?_ : univ ⊆ {a, b})).trans (by
          rw [encard_pair hab.ne])
        by_cases hva : v = a
        exacts [Or.inl hva, Or.inr (hcon v hva)]
      exact absurd (h1.trans h2) (by decide)
    rintro rfl
    exact (hflt w hwa hwb).ne rfl
  -- the affine coordinates
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ := g.toLinearMap.prod (-f.toLinearMap)
  have hL (z) : L z = (g z, -f z) := rfl
  have hLinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    rw [hL, Prod.mk_eq_zero, neg_eq_zero] at hz
    have h1 : Module.finrank ℝ (LinearMap.ker f.toLinearMap) = 1 := by
      have h2 := LinearMap.finrank_range_add_finrank_ker f.toLinearMap
      have h3 : LinearMap.range f.toLinearMap = ⊤ :=
        LinearMap.range_eq_top.2 (LinearMap.surjective fun h' => hf0 (by
          ext z
          exact LinearMap.congr_fun h' z))
      rw [h3, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at h2
      omega
    have h4 : f (y - x) = 0 := by rw [map_sub, hfy, sub_self]
    obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨y - x, h4⟩ : LinearMap.ker f.toLinearMap)
      fun h' => hxy (congrArg Subtype.val h')).1 h1 ⟨z, hz.2⟩
    have h5 : t • (y - x) = z := congrArg Subtype.val ht
    have h6 := hz.1
    rw [← h5, map_smul, hg, smul_eq_mul, mul_one] at h6
    rw [← h5, h6, zero_smul]
  let A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ × ℝ := L.toAffineMap + AffineMap.const ℝ _ (-L x)
  have hA (z) : A z = (g z - g x, f x - f z) := by
    change L z + -L x = _
    rw [hL, hL, Prod.neg_mk, Prod.mk_add_mk, neg_neg, sub_eq_add_neg, neg_add_eq_sub]
  have hAinj : Function.Injective A := fun z w hzw => hLinj (add_right_cancel hzw)
  refine (hp.map A convex_univ (fun _ => mem_univ _) hAinj.injOn).exists_isBasedDrawing ?_ ?_
    fun v hva hvb => ?_
  · change A x = _
    rw [hA, sub_self, sub_self]
  · change A y = _
    rw [hA, ← map_sub, hg, hfy, sub_self]
  · rw [Function.comp_apply, hA]
    exact sub_pos.2 (hflt v hva hvb)

/-- Based drawings of graphs with at most four vertices. -/
theorem exists_isBasedDrawing_of_card_le_four [Finite V] (hV : Nat.card V ≤ 4) {a b : V}
    (hab : G.Adj a b) : ∃ p, IsBasedDrawing G a b p := by
  let e : V ↪ Fin 4 := (Finite.equivFin V).toEmbedding.trans (Fin.castLEEmb hV)
  have hK : IsPlanarMinor (⊤ : SimpleGraph (Fin 4)) :=
    IsPlanarGraph.completeGraph_four.isPlanarMinor (isMinorOf_refl _)
  obtain ⟨p, hp⟩ := hK.exists_isBasedDrawing_of_isVertexConnected
    (SimpleGraph.isVertexConnected_top_iff.2 (by
      rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, Fintype.card_fin]
      decide)) (SimpleGraph.top_adj _ _ |>.2 (e.injective.ne hab.ne))
  exact ⟨p ∘ e, hp.isStraightDrawing.comp_hom (G := G) ⟨e, fun h => e.injective.ne h.ne⟩
    e.injective, hp.left, hp.right, fun v hva hvb =>
      hp.pos _ (e.injective.ne hva) (e.injective.ne hvb)⟩

/-! ### Separations -/

/-- Let `A` and `Y` be disjoint sets of vertices, let `c ∈ A`, and let `Y` be nonempty. If every
nonempty subset of `Y` without further neighbors in `Y` has neighbors `c` and `d`, then the edge
from `c` to `d` can be obtained by a contraction in `Y ∪ {c}`: the subgraph induced by `A`, with
this edge added, is a minor of the graph. -/
theorem isMinorOf_induce_sup_edge {A Y : Set V} (hAY : Disjoint A Y) {c d y : V} (hc : c ∈ A)
    (hy : y ∈ Y)
    (h : ∀ C ⊆ Y, C.Nonempty → (∀ u ∈ C, ∀ v ∈ Y, G.Adj u v → v ∈ C) →
      (∃ u ∈ C, G.Adj c u) ∧ ∃ u ∈ C, G.Adj d u) :
    IsMinorOf ((G ⊔ SimpleGraph.edge c d).induce A) G := by
  classical
  -- the component of `y` in the part `Y`
  let C : Set V := {v | ∃ hv : v ∈ Y, (G.induce Y).Reachable ⟨y, hy⟩ ⟨v, hv⟩}
  have hCY : C ⊆ Y := fun v hv => hv.1
  have hyC : y ∈ C := ⟨hy, .refl _⟩
  have hclosed : ∀ u ∈ C, ∀ v ∈ Y, G.Adj u v → v ∈ C := fun u ⟨hu, hyu⟩ v hv huv =>
    ⟨hv, hyu.trans (SimpleGraph.Adj.reachable (G := G.induce Y) (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv)⟩
  have hCconn : (G.induce C).Connected := by
    refine connected_induce_iff.2 ⟨⟨y, hyC⟩, fun x hx S hxS hS v hv => ?_⟩
    exact (mem_of_reachable (hx.2.symm.trans hv.2) (X := {w | (w : V) ∈ C ∧ (w : V) ∈ S})
      (fun u hu w huw => ⟨hclosed u hu.1 w w.2 huw,
        hS u hu.1 hu.2 w (hclosed u hu.1 w w.2 huw) huw⟩) ⟨hx, hxS⟩).2
  obtain ⟨⟨u, hu, hcu⟩, ⟨w, hw, hdw⟩⟩ := h C hCY ⟨y, hyC⟩ hclosed
  have hcC : (G.induce (insert c C)).Connected := by
    refine connected_induce_iff.2 ⟨⟨c, mem_insert _ _⟩, fun x hx S hxS hS => ?_⟩
    have h1 (hCS : (C ∩ S).Nonempty) : C ⊆ S := by
      obtain ⟨z, hz, hzS⟩ := hCS
      exact (connected_induce_iff.1 hCconn).2 z hz S hzS fun a ha haS b hb hab =>
        hS a (Or.inr ha) haS b (Or.inr hb) hab
    have h2 : C ⊆ S := by
      rcases hx with rfl | hx
      · exact h1 ⟨u, hu, hS _ (Or.inl rfl) hxS u (Or.inr hu) hcu⟩
      · exact h1 ⟨x, hx, hxS⟩
    exact insert_subset (hS u (Or.inr hu) (h2 hu) c (Or.inl rfl) hcu.symm) h2
  have hAC {v : V} (hv : v ∈ A) : v ∉ C := fun h' => disjoint_left.1 hAY hv (hCY h')
  refine ⟨fun v => if (v : V) = c then insert c C else {(v : V)}, fun v => ?_, fun v v' hne => ?_,
    fun v v' hadj => ?_⟩
  · beta_reduce
    by_cases hv : (v : V) = c
    · rw [ite_eq_left hv]
      exact hcC
    · rw [ite_eq_right hv]
      exact connected_induce_singleton _
  · have hne' : (v : V) ≠ v' := fun h' => hne (Subtype.ext h')
    change Disjoint (ite _ _ _) (ite _ _ _)
    by_cases hv : (v : V) = c <;> by_cases hv' : (v' : V) = c
    · exact (hne' (hv.trans hv'.symm)).elim
    · rw [ite_eq_left hv, ite_eq_right hv', disjoint_singleton_right]
      exact fun h' => h'.elim hv' (hAC v'.2)
    · rw [ite_eq_right hv, ite_eq_left hv', disjoint_singleton_left]
      exact fun h' => h'.elim hv (hAC v.2)
    · rw [ite_eq_right hv, ite_eq_right hv', disjoint_singleton]
      exact hne'
  · have hself (v : A) : (v : V) ∈ (if (v : V) = c then insert c C else {(v : V)} : Set V) := by
      by_cases hv : (v : V) = c
      · rw [ite_eq_left hv, hv]
        exact mem_insert _ _
      · rw [ite_eq_right hv]
        rfl
    have hmem {v : A} (hv : (v : V) = c) :
        w ∈ (if (v : V) = c then insert c C else {(v : V)} : Set V) := by
      rw [ite_eq_left hv]
      exact Or.inr hw
    rcases hadj with h' | h'
    · exact ⟨v, hself v, v', hself v', h'⟩
    · rw [SimpleGraph.edge_adj] at h'
      rcases h'.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨w, hmem h1, v', hself v', (show (v' : V) = d from h2) ▸ hdw.symm⟩
      · exact ⟨v, hself v, w, hmem h2, (show (v : V) = d from h1) ▸ hdw⟩

/-- **Every finite graph that is a minor of a planar graph has a based drawing** for each edge. -/
theorem IsPlanarMinor.exists_isBasedDrawing [Finite V] (hG : IsPlanarMinor G) {a b : V}
    (hab : G.Adj a b) : ∃ p, IsBasedDrawing G a b p := by
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
  by_cases hn4 : Nat.card V ≤ 4
  · exact exists_isBasedDrawing_of_card_le_four hn4 hab
  by_cases h3 : G.IsVertexConnected 3
  · exact hG.exists_isBasedDrawing_of_isVertexConnected h3 hab
  -- gluing along an edge
  have hglue {G' : SimpleGraph V} {A B : Set V} (hA : A ≠ univ) (hB : B ≠ univ)
      (hAB : ∀ v, v ∈ A ∨ v ∈ B)
      (hadj : ∀ u v, G'.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) {c d : V}
      (hinter : ∀ v ∈ A, v ∈ B → v = c ∨ v = d) (hc : c ∈ A) (hd : d ∈ A) (hc' : c ∈ B)
      (hd' : d ∈ B) (hcd : G'.Adj c d) (hGA : IsPlanarMinor (G'.induce A))
      (hGB : IsPlanarMinor (G'.induce B)) (hab : G'.Adj a b) : ∃ p, IsBasedDrawing G' a b p := by
    have hcard {S : Set V} (hS : S ≠ univ) : Nat.card S < n := by
      rw [← hn, Nat.card_coe_set_eq, ← ncard_univ]
      exact ncard_lt_ncard (ssubset_univ_iff.2 hS)
    -- the edge from `a` to `b` lies in the first part
    have key {A B : Set V} (hA : A ≠ univ) (hB : B ≠ univ) (hAB : ∀ v, v ∈ A ∨ v ∈ B)
        (hadj : ∀ u v, G'.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
        (hinter : ∀ v ∈ A, v ∈ B → v = c ∨ v = d) (hc : c ∈ A) (hd : d ∈ A) (hc' : c ∈ B)
        (hd' : d ∈ B) (hGA : IsPlanarMinor (G'.induce A)) (hGB : IsPlanarMinor (G'.induce B))
        (ha : a ∈ A) (hb : b ∈ A) : ∃ p, IsBasedDrawing G' a b p := by
      obtain ⟨p₁, h₁⟩ := ih _ (hcard hA) hGA (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hab rfl
      by_cases h : s(a, b) = s(c, d)
      · have h' : a ∈ B ∧ b ∈ B ∧ ∀ v ∈ A, v ∈ B → v = a ∨ v = b := by
          rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [⟨hc', hd', hinter⟩, ⟨hd', hc', fun v hv hv' => (hinter v hv hv').symm⟩]
        obtain ⟨p₂, h₂⟩ := ih _ (hcard hB) hGB (a := ⟨a, h'.1⟩) (b := ⟨b, h'.2.1⟩) hab rfl
        exact exists_isBasedDrawing_of_induce hAB hadj h'.2.2 ha hb ha hb h'.1 h'.2.1 hab
          (fun _ => ⟨rfl, rfl⟩) h₁ h₂
      · obtain ⟨p₂, h₂⟩ := ih _ (hcard hB) hGB (a := ⟨c, hc'⟩) (b := ⟨d, hd'⟩) hcd rfl
        exact exists_isBasedDrawing_of_induce hAB hadj hinter ha hb hc hd hc' hd' hcd
          (fun h' => (h h').elim) h₁ h₂
    rcases hadj a b hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact key hA hB hAB hadj hinter hc hd hc' hd' hGA hGB ha hb
    · exact key hB hA (fun v => (hAB v).symm) (fun u v huv => (hadj u v huv).symm)
        (fun v hv hv' => hinter v hv' hv) hc' hd' hc hd hGB hGA ha hb
  have hind (S : Set V) : IsPlanarMinor (G.induce S) := hG.of_isMinorOf (isMinorOf_induce S)
  -- a separation of the graph
  obtain ⟨S, X, Y, hS, hX, hY, hXY, hXS, hYS, hcov, hadj⟩ : ∃ S X Y : Set V, S.encard < 3 ∧
      X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ Disjoint X S ∧ Disjoint Y S ∧
        (∀ v, v ∈ X ∨ v ∈ Y ∨ v ∈ S) ∧ ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y := by
    by_contra! hcon
    refine h3 (isVertexConnected_of_forall ?_ fun S X Y h1 h2 h3 h4 h5 h6 h7 h8 => ?_)
    · rw [ENat.card_eq_coe_natCard]
      exact_mod_cast (show 3 + 1 ≤ Nat.card V by omega)
    · obtain ⟨x, hx, y, hy, hxy⟩ := hcon S X Y h1 h2 h3 h4 h5 h6 h7
      exact h8 x hx y hy hxy
  -- graphs that are not connected
  by_cases h0 : ∃ X : Set V, X.Nonempty ∧ Xᶜ.Nonempty ∧ ∀ x ∈ X, ∀ y ∉ X, ¬ G.Adj x y
  · obtain ⟨X, ⟨x, hx⟩, ⟨y, hy⟩, hadj, haX⟩ : ∃ X : Set V, X.Nonempty ∧ Xᶜ.Nonempty ∧
        (∀ x ∈ X, ∀ y ∉ X, ¬ G.Adj x y) ∧ a ∈ X := by
      obtain ⟨X, hX, hX', h⟩ := h0
      by_cases ha : a ∈ X
      · exact ⟨X, hX, hX', h, ha⟩
      · exact ⟨Xᶜ, hX', by rwa [compl_compl], fun u hu v hv huv =>
          h v (not_not.1 hv) u hu huv.symm, ha⟩
    have hbX : b ∈ X := by_contra fun h => hadj a haX b h hab
    by_cases h1 : ∃ z ∈ X, z ≠ a ∧ z ≠ b
    · obtain ⟨z, hz, hza, hzb⟩ := h1
      refine hglue (A := X) (B := Xᶜ ∪ {a, b}) (c := a) (d := b) (fun h => hy (h ▸ mem_univ y))
        (fun h => ?_) (fun v => (em (v ∈ X)).imp_right Or.inl) (fun u v huv => ?_)
        (fun v hv hv' => hv'.resolve_left (not_not.2 hv)) haX hbX (Or.inr (Or.inl rfl))
        (Or.inr (Or.inr rfl)) hab (hind _) (hind _) hab
      · rcases (h ▸ mem_univ z : z ∈ Xᶜ ∪ {a, b}) with h | h | h
        exacts [h hz, hza h, hzb h]
      · by_cases hu : u ∈ X
        · exact Or.inl ⟨hu, by_contra fun hv => hadj u hu v hv huv⟩
        · exact Or.inr ⟨Or.inl hu, Or.inl fun hv => hadj v hv u hu huv.symm⟩
    · push Not at h1
      have hXab {z : V} (hz : z ∈ X) : z = a ∨ z = b := or_iff_not_imp_left.2 (h1 z hz)
      by_cases h2 : ∃ u v, u ∉ X ∧ G.Adj u v
      · obtain ⟨c, d, hc, hcd⟩ := h2
        have hd : d ∉ X := fun hd => hadj d hd c hc hcd.symm
        refine hglue (A := X ∪ {c, d}) (B := Xᶜ) (c := c) (d := d) (fun h => ?_)
          (fun h => (h ▸ mem_univ a : a ∈ Xᶜ) haX)
          (fun v => (em (v ∈ X)).imp_left Or.inl) (fun u v huv => ?_)
          (fun v hv hv' => hv.resolve_left hv') (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hc hd
          hcd (hind _) (hind _) hab
        · -- the graph has at least five vertices
          have h4 : (univ : Set V) ⊆ {a, b, c, d} := fun v _ => by
            rcases (h ▸ mem_univ v : v ∈ X ∪ {c, d}) with h | h | h
            · rcases hXab h with rfl | rfl <;> simp
            · simp [h]
            · simp [mem_singleton_iff.1 h]
          have h5 := (ncard_le_ncard h4).trans (ncard_insert_le _ _)
          have h6 := ncard_insert_le b ({c, d} : Set V)
          have h7 := ncard_insert_le c ({d} : Set V)
          rw [ncard_singleton] at h7
          rw [ncard_univ] at h5
          omega
        · by_cases hu : u ∈ X
          · exact Or.inl ⟨Or.inl hu, Or.inl (by_contra fun hv => hadj u hu v hv huv)⟩
          · exact Or.inr ⟨hu, fun hv => hadj v hv u hu huv.symm⟩
      · push Not at h2
        refine exists_isBasedDrawing_of_forall_eq hab.ne fun u v huv => ?_
        have hu : u ∈ X := by_contra fun hu => h2 u v hu huv
        have hv : v ∈ X := by_contra fun hv => h2 v u hv huv.symm
        rcases hXab hu with rfl | rfl <;> rcases hXab hv with rfl | rfl
        exacts [(huv.ne rfl).elim, rfl, Sym2.eq_swap, (huv.ne rfl).elim]
  -- connected graphs with a vertex that separates the graph
  push Not at h0
  by_cases h1 : ∃ (c : V) (X Y : Set V), X.Nonempty ∧ Y.Nonempty ∧ c ∉ X ∧ c ∉ Y ∧
      Disjoint X Y ∧ (∀ v, v ∈ X ∨ v ∈ Y ∨ v = c) ∧ ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y
  · obtain ⟨c, X, Y, ⟨x, hx, x', hx', hxx'⟩, ⟨y, hy⟩, hcX, hcY, hXY, hcov, hadj⟩ : ∃ (c : V)
        (X Y : Set V), (∃ x ∈ X, ∃ x' ∈ X, x ≠ x') ∧ Y.Nonempty ∧ c ∉ X ∧ c ∉ Y ∧ Disjoint X Y ∧
          (∀ v, v ∈ X ∨ v ∈ Y ∨ v = c) ∧ ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y := by
      obtain ⟨c, X, Y, ⟨x, hx⟩, ⟨y, hy⟩, hcX, hcY, hXY, hcov, hadj⟩ := h1
      by_cases hX : ∃ x' ∈ X, x ≠ x'
      · exact ⟨c, X, Y, ⟨x, hx, hX⟩, ⟨y, hy⟩, hcX, hcY, hXY, hcov, hadj⟩
      by_cases hY : ∃ y' ∈ Y, y ≠ y'
      · exact ⟨c, Y, X, ⟨y, hy, hY⟩, ⟨x, hx⟩, hcY, hcX, hXY.symm,
          fun v => or_left_comm.1 (hcov v), fun u hu v hv huv => hadj v hv u hu huv.symm⟩
      push Not at hX hY
      have h4 : (univ : Set V) ⊆ {x, y, c} := fun v _ => by
        rcases hcov v with h | h | h
        · exact Or.inl (hX v h).symm
        · exact Or.inr (Or.inl (hY v h).symm)
        · exact Or.inr (Or.inr h)
      have h5 := (ncard_le_ncard h4).trans (ncard_insert_le _ _)
      have h6 := ncard_insert_le y ({c} : Set V)
      rw [ncard_singleton] at h6
      rw [ncard_univ] at h5
      omega
    have hyX : y ∉ X := disjoint_right.1 hXY hy
    -- a neighbor of the separating vertex
    obtain ⟨d, hd, e, he, hde⟩ := h0 X ⟨x, hx⟩ ⟨c, hcX⟩
    obtain rfl : e = c := ((hcov e).resolve_left he).resolve_left fun h => hadj d hd e h hde
    refine hglue (A := insert e X) (B := insert e (insert d Y)) (c := e) (d := d) (fun h => ?_)
      (fun h => ?_) (fun v => ?_) (fun u v huv => ?_) (fun v hv hv' => ?_) (Or.inl rfl) (Or.inr hd)
      (Or.inl rfl) (Or.inr (Or.inl rfl)) hde.symm (hind _) (hind _) hab
    · rcases (h ▸ mem_univ y : y ∈ insert e X) with rfl | h
      exacts [hcY hy, hyX h]
    · have h4 {z : V} (hz : z ∈ X) : z = d := by
        rcases (h ▸ mem_univ z : z ∈ insert e (insert d Y)) with rfl | h | h
        exacts [(hcX hz).elim, h, (disjoint_left.1 hXY hz h).elim]
      exact hxx' ((h4 hx).trans (h4 hx').symm)
    · rcases hcov v with h | h | h
      exacts [Or.inl (Or.inr h), Or.inr (Or.inr (Or.inr h)), Or.inl (Or.inl h)]
    · rcases hcov u with hu | hu | rfl
      · refine Or.inl ⟨Or.inr hu, ?_⟩
        rcases hcov v with h | h | h
        exacts [Or.inr h, (hadj u hu v h huv).elim, Or.inl h]
      · refine Or.inr ⟨Or.inr (Or.inr hu), ?_⟩
        rcases hcov v with h | h | h
        exacts [(hadj v h u hu huv.symm).elim, Or.inr (Or.inr h), Or.inl h]
      · rcases hcov v with h | h | h
        exacts [Or.inl ⟨Or.inl rfl, Or.inr h⟩, Or.inr ⟨Or.inl rfl, Or.inr (Or.inr h)⟩,
          Or.inl ⟨Or.inl rfl, Or.inl h⟩]
    · rcases hv with h | h
      · exact Or.inl h
      · rcases hv' with h' | h' | h'
        exacts [Or.inl h', Or.inr h', (disjoint_left.1 hXY h h').elim]
  -- graphs that are separated by two vertices, but not by one vertex
  obtain ⟨c, d, hcd, rfl⟩ : ∃ c d, c ≠ d ∧ S = {c, d} := by
    rw [← encard_eq_two]
    obtain ⟨x, hx⟩ := hX
    obtain ⟨y, hy⟩ := hY
    have hfin := toFinite S
    rw [← hfin.cast_ncard_eq] at hS ⊢
    have h2 : S.ncard < 3 := by exact_mod_cast hS
    obtain h3 | h3 | h3 : S.ncard = 0 ∨ S.ncard = 1 ∨ S.ncard = 2 := by omega
    · rw [ncard_eq_zero hfin] at h3
      obtain ⟨u, hu, v, hv, huv⟩ := h0 X ⟨x, hx⟩ ⟨y, disjoint_right.1 hXY hy⟩
      refine (hadj u hu v ?_ huv).elim
      exact ((hcov v).resolve_left hv).resolve_right fun h => by simp [h3] at h
    · obtain ⟨c, rfl⟩ := ncard_eq_one.1 h3
      exact (h1 ⟨c, X, Y, ⟨x, hx⟩, ⟨y, hy⟩, disjoint_singleton_right.1 hXS,
        disjoint_singleton_right.1 hYS, hXY, hcov, hadj⟩).elim
    · rw [h3]
      rfl
  have hminor {X Y : Set V} (hX : X.Nonempty) (hY : Y.Nonempty) (hXY : Disjoint X Y)
      (hXS : Disjoint X {c, d}) (hYS : Disjoint Y {c, d})
      (hcov : ∀ v, v ∈ X ∨ v ∈ Y ∨ v = c ∨ v = d)
      (hadj : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) :
      IsPlanarMinor ((G ⊔ SimpleGraph.edge c d).induce (X ∪ {c, d})) := by
    obtain ⟨x, hx⟩ := hX
    obtain ⟨y, hy⟩ := hY
    have key {c d : V} (hcY : c ∉ Y) (hdY : d ∉ Y) (hdX : d ∉ X)
        (hcov : ∀ v, v ∈ X ∨ v ∈ Y ∨ v = c ∨ v = d) {C : Set V} (hCY : C ⊆ Y) (hC : C.Nonempty)
        (hCc : ∀ u ∈ C, ∀ v ∈ Y, G.Adj u v → v ∈ C) : ∃ u ∈ C, G.Adj c u := by
      by_contra! hcon
      refine h1 ⟨d, C, (insert d C)ᶜ, hC, ⟨x, ?_⟩, fun h => hdY (hCY h),
        not_not.2 (mem_insert _ _), ?_, fun v => ?_, fun u hu v hv huv => ?_⟩
      · rintro (rfl | h)
        exacts [hdX hx, disjoint_left.1 hXY hx (hCY h)]
      · exact disjoint_left.2 fun v hv hv' => hv' (Or.inr hv)
      · by_cases h : v = d
        · exact Or.inr (Or.inr h)
        · by_cases h' : v ∈ C
          · exact Or.inl h'
          · exact Or.inr (Or.inl fun h2 => h2.elim h h')
      · rcases hcov v with h | h | rfl | rfl
        · exact hadj v h u (hCY hu) huv.symm
        · exact hv (Or.inr (hCc u hu v h huv))
        · exact hcon u hu huv.symm
        · exact hv (Or.inl rfl)
    have hcX : c ∉ X := disjoint_right.1 hXS (Or.inl rfl)
    have hdX : d ∉ X := disjoint_right.1 hXS (Or.inr rfl)
    have hcY : c ∉ Y := disjoint_right.1 hYS (Or.inl rfl)
    have hdY : d ∉ Y := disjoint_right.1 hYS (Or.inr rfl)
    exact hG.of_isMinorOf (isMinorOf_induce_sup_edge (hXY.union_left hYS.symm)
      (Or.inr (Or.inl rfl)) hy fun C hCY hC hCc =>
        ⟨key hcY hdY hdX hcov hCY hC hCc,
          key hdY hcY hcX (fun v => (hcov v).imp_right (Or.imp_right Or.symm)) hCY hC hCc⟩)
  have hcov' (v : V) : v ∈ X ∨ v ∈ Y ∨ v = c ∨ v = d := hcov v
  have hne {X Y : Set V} (hY : Y.Nonempty) (hXY : Disjoint X Y) (hYS : Disjoint Y {c, d}) :
      X ∪ {c, d} ≠ univ := fun h => by
    obtain ⟨y, hy⟩ := hY
    rcases (h ▸ mem_univ y : y ∈ X ∪ {c, d}) with h | h
    exacts [disjoint_left.1 hXY h hy, disjoint_left.1 hYS hy h]
  have hparts (u v : V) (huv : (G ⊔ SimpleGraph.edge c d).Adj u v) :
      (u ∈ X ∪ {c, d} ∧ v ∈ X ∪ {c, d}) ∨ (u ∈ Y ∪ {c, d} ∧ v ∈ Y ∪ {c, d}) := by
    rcases huv with huv | huv
    · rcases hcov u with hu | hu | hu <;> rcases hcov v with hv | hv | hv
      · exact Or.inl ⟨Or.inl hu, Or.inl hv⟩
      · exact (hadj u hu v hv huv).elim
      · exact Or.inl ⟨Or.inl hu, Or.inr hv⟩
      · exact (hadj v hv u hu huv.symm).elim
      · exact Or.inr ⟨Or.inl hu, Or.inl hv⟩
      · exact Or.inr ⟨Or.inl hu, Or.inr hv⟩
      · exact Or.inl ⟨Or.inr hu, Or.inl hv⟩
      · exact Or.inr ⟨Or.inr hu, Or.inl hv⟩
      · exact Or.inl ⟨Or.inr hu, Or.inr hv⟩
    · rw [SimpleGraph.edge_adj] at huv
      rcases huv.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
      · exact Or.inl ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
  obtain ⟨p, hp⟩ := hglue (G' := G ⊔ SimpleGraph.edge c d) (A := X ∪ {c, d}) (B := Y ∪ {c, d})
    (c := c) (d := d) (hne hY hXY hYS) (hne hX hXY.symm hXS)
    (fun v => (hcov v).elim (fun h => Or.inl (Or.inl h)) fun h => Or.inr h) hparts
    (fun v hv hv' => hv.elim (fun h => hv'.resolve_left (disjoint_left.1 hXY h)) id)
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
    (Or.inr (Or.inr rfl)) (Or.inr ((SimpleGraph.edge_adj ..).2 ⟨Or.inl ⟨rfl, rfl⟩, hcd⟩))
    (hminor hX hY hXY hXS hYS hcov' hadj)
    (hminor hY hX hXY.symm hYS hXS (fun v => or_left_comm.1 (hcov' v))
      fun u hu v hv huv => hadj v hv u hu huv.symm) (Or.inl hab)
  exact ⟨p, hp.isStraightDrawing.comp_hom (SimpleGraph.Hom.ofLE le_sup_left)
    Function.injective_id, hp.left, hp.right, hp.pos⟩

/-! ### Main results -/

/-- **Straight drawings of the minors of planar graphs.** -/
theorem IsPlanarMinor.exists_isStraightDrawing [Finite V] (hG : IsPlanarMinor G) :
    ∃ p : V → ℝ × ℝ, IsStraightDrawing G p := by
  by_cases h : ∃ a b, G.Adj a b
  · obtain ⟨a, b, hab⟩ := h
    obtain ⟨p, hp⟩ := hG.exists_isBasedDrawing hab
    exact ⟨p, hp.isStraightDrawing⟩
  · push Not at h
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
    refine ⟨fun v => (((e v : ℕ) : ℝ), 0), fun u v huv => ?_, fun a b _ hab => (h a b hab).elim,
      fun a b _ _ hab => (h a b hab).elim⟩
    exact e.injective (Fin.ext (Nat.cast_injective (Prod.mk.inj huv).1))

/-- **A finite graph is a minor of a finite planar graph if and only if it is planar.** -/
theorem isPlanarMinor_iff_isPlanarGraph [Finite V] : IsPlanarMinor G ↔ IsPlanarGraph G := by
  refine ⟨fun h => ?_, fun h => h.isPlanarMinor (isMinorOf_refl G)⟩
  obtain ⟨p, hp⟩ := h.exists_isStraightDrawing
  exact hp.isPlanarGraph (by rw [Module.finrank_prod, Module.finrank_self])

/-- **Minors of finite planar graphs are planar.** -/
theorem IsPlanarGraph.of_isMinorOf {W : Type*} [Finite V] {H : SimpleGraph W} (hG : IsPlanarGraph G)
    (h : IsMinorOf H G) : IsPlanarGraph H := by
  have := h.finite
  exact isPlanarMinor_iff_isPlanarGraph.1 (hG.isPlanarMinor h)

/-- **Drawings with straight edges** (theorem of Wagner, Fáry and Stein; G. M. Ziegler, *Lectures on
Polytopes*, Exercise 4.7): every finite planar simple graph has a drawing in the plane with straight
edges. -/
theorem IsPlanarGraph.exists_isStraightDrawing [Finite V] (hG : IsPlanarGraph G) :
    ∃ p : V → EuclideanSpace ℝ (Fin 2), IsStraightDrawing G p := by
  obtain ⟨p, hp⟩ := (isPlanarMinor_iff_isPlanarGraph.2 hG).exists_isStraightDrawing
  have e : (ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearEquiv.ofFinrankEq _ _
    (by rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin])
  exact ⟨_, hp.map e.toLinearMap.toAffineMap convex_univ (fun _ => mem_univ _) e.injective.injOn⟩

/-- **A finite simple graph is planar if and only if it has a straight drawing in the plane.** -/
theorem isPlanarGraph_iff_exists_isStraightDrawing [Finite V] :
    IsPlanarGraph G ↔ ∃ p : V → EuclideanSpace ℝ (Fin 2), IsStraightDrawing G p :=
  ⟨fun h => h.exists_isStraightDrawing, fun ⟨_, h⟩ => h.isPlanarGraph finrank_euclideanSpace_fin⟩

end TopComb
