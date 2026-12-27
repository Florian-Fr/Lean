module

public import TopComb.Polytopes.RationalPolars
public import TopComb.Polytopes.TriangularFacets
public import TopComb.Polytopes.SimpleVertices
public import TopComb.Planar.DeltaWye

/-!
# Y-to-Δ transformations and cuts at a vertex of the polar polytope

Let `w` be a vertex of degree three of the graph `H`, and let the graph obtained from `H` by the
Y-to-Δ transformation at `w` be the graph of a polytope `Q` of dimension three, where the triangle
of the neighbours of `w` does not separate the graph. Then the triangle is a facet of `Q` and
corresponds to a simple vertex `v` of a polar polytope `D`. The three edges of `D` at `v` correspond
to the edges of the triangle. An edge at `v` is cut at its midpoint if the edge of the triangle is
an edge of `H`, and at its end otherwise. The facet graph of the remaining part of `D` is `H`, so
its polar has the graph `H`.

* `TopComb.Polytopes.exists_facetGraph_iso_of_eliminateVertex`: the step for the polar polytope.
* `TopComb.Polytopes.exists_graph_iso_of_eliminateVertex`: **a Y-to-Δ transformation is reversed by
  cutting off a vertex of the polar polytope**.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Lemma 4.3.
-/

@[expose] public section

open Set Convex OrderDual

namespace TopComb.Polytopes

variable {V : Type*} {H : SimpleGraph V} {w : V}

/-- **The step for the polar polytope.** Let `w` be a vertex of the graph `H`, all of whose vertices
have at least three neighbours. Let `D` be a polytope of dimension three whose facet graph is the
graph obtained from `H` by elimination of `w`, and let `v` be a simple vertex of `D` that lies in
the facets that correspond to the neighbours of `w`, and in no other facet. Then `H` is the facet
graph of a polytope of dimension three, whose vertices are rational if those of `D` are rational. -/
theorem exists_facetGraph_iso_of_eliminateVertex (h3 : ∀ x, 3 ≤ (H.neighborSet x).encard)
    {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : IsPolytope D) (hd : affineDim D = 3)
    (g : eliminateVertex H w ≃g facetGraph D) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : IsSimpleVertex D v) (hvg : ∀ x, v ∈ (g x).1 ↔ H.Adj w x) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope U ∧ affineDim U = 3 ∧
      (HasRationalVertices D → HasRationalVertices U) ∧ Nonempty (H ≃g facetGraph U) := by
  classical
  have hvD := hv.1
  have hrD : faceRank D = 4 := by rw [faceRank_of_nonempty ⟨v, hvD.1⟩, hd]
  have hrank {x y : {x // x ≠ w}} (hxy : (eliminateVertex H w).Adj x y) :
      faceRank ((g x).1 ∩ (g y).1) = 2 := by
    have h1 := (g.map_rel_iff.2 hxy).2
    omega
  have hginj {x y : {x // x ≠ w}} (h : (g x).1 = (g y).1) : x = y := g.injective (Subtype.ext h)
  -- the cut
  have := (finite_neighbors hD v).fintype
  let s : neighbors D v → ℝ := fun u =>
    if ∃ x y : {x // x ≠ w}, H.Adj x y ∧ v ∈ (g x).1 ∩ (g y).1 ∧ u.1 ∈ (g x).1 ∩ (g y).1
    then 1 / 2 else 1
  have hli := linearIndependent_neighbors hD hvD (n := ((↑) : neighbors D v → _))
    Subtype.range_coe (by rw [← hv.2, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
  obtain ⟨f, hf⟩ := exists_isVertexCut hD hvD Subtype.range_coe hli (s := s)
    (fun t => by simp only [s]; split_ifs <;> norm_num)
    (fun t => by simp only [s]; split_ifs <;> norm_num)
  have hfv : f v < f v + 1 := lt_add_one _
  -- faces without `v` lie in the remaining part
  have hge {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsFace D K) (hvK : v ∉ K) :
      ∀ z ∈ K, f v + 1 ≤ f z := by
    have h1 : convexHull ℝ (K.extremePoints ℝ) ⊆ f ⁻¹' Ici (f v + 1) := by
      refine convexHull_min (fun u hu => ?_) ((convex_Ici _).linear_preimage f)
      have hu' := (mem_extremePoints_face hK).1 hu
      exact (hf.le_apply_of_mem_extremePoints hu'.1 fun h => hvK (h ▸ hu'.2)).1
    rw [← (hD.of_isFace hK).convexHull_extremePoints] at h1
    exact h1
  -- the edges of `D` at `v`
  have hedge (x y : {x // x ≠ w}) (hxy : x ≠ y) (hx : v ∈ (g x).1) (hy : v ∈ (g y).1) :
      (∃ z ∈ (g x).1 ∩ (g y).1, f v + 1 < f z) ↔ H.Adj x y := by
    have hadj : (eliminateVertex H w).Adj x y :=
      ⟨fun h => hxy (Subtype.ext h), Or.inr ⟨(hvg x).1 hx, (hvg y).1 hy⟩⟩
    have hK := (g x).2.1.inter (g y).2.1
    have h2 := hrank hadj
    have hvK : v ∈ (g x).1 ∩ (g y).1 := ⟨hx, hy⟩
    rw [faceRank_of_nonempty ⟨v, hvK⟩] at h2
    obtain ⟨p, q, hpq, hKpq⟩ := exists_eq_segment_of_affineDim_eq_one (hD.of_isFace hK) (by omega)
    obtain ⟨u, hvu, hKu⟩ : ∃ u, v ≠ u ∧ (g x).1 ∩ (g y).1 = segment ℝ v u := by
      have h1 := (mem_extremePoints_face hK).2 ⟨hvD, hx, hy⟩
      rw [hKpq, extremePoints_segment_eq] at h1
      rcases h1 with rfl | rfl
      · exact ⟨q, hpq, hKpq⟩
      · exact ⟨p, hpq.symm, by rw [hKpq, segment_symm]⟩
    have huK : u ∈ (g x).1 ∩ (g y).1 := hKu ▸ right_mem_segment ℝ v u
    have hu : u ∈ neighbors D v := by
      refine ⟨((mem_extremePoints_face hK).1 ?_).1, hvu.symm, hKu ▸ hK⟩
      rw [hKu, extremePoints_segment_eq]
      exact Or.inr rfl
    have hfu := hf.apply_eq ⟨u, hu⟩
    change s ⟨u, hu⟩ * f (u - v) = 1 at hfu
    rw [map_sub] at hfu
    constructor
    · rintro ⟨z, hz, hzc⟩
      by_contra hnot
      have hs : s ⟨u, hu⟩ = 1 := by
        refine ite_eq_right ?_
        rintro ⟨x', y', hxy', hv', hu'⟩
        have hsub : (g x).1 ∩ (g y).1 ⊆ (g x').1 ∩ (g y').1 := by
          rw [hKu]
          exact (hD.of_isFace ((g x').2.1.inter (g y').2.1)).convex.segment_subset hv' hu'
        have hne : (g x).1 ≠ (g y).1 := fun h => hxy (hginj h)
        have key {z : {x // x ≠ w}} (hz : (g x).1 ∩ (g y).1 ⊆ (g z).1) : z = x ∨ z = y :=
          (facet_eq_or_eq_of_ridge hD hK (by rw [hrank hadj, hrD]) (g x).2 (g y).2 (g z).2 hne
            inter_subset_left inter_subset_right hz).imp hginj hginj
        rcases key (hsub.trans inter_subset_left) with rfl | rfl <;>
          rcases key (hsub.trans inter_subset_right) with rfl | rfl
        · exact H.loopless.irrefl _ hxy'
        · exact hnot hxy'
        · exact hnot hxy'.symm
        · exact H.loopless.irrefl _ hxy'
      rw [hs, one_mul] at hfu
      have h1 : segment ℝ v u ⊆ f ⁻¹' Iic (f v + 1) :=
        ((convex_Iic _).linear_preimage f).segment_subset hfv.le (by
          change f u ≤ f v + 1
          linarith)
      exact absurd (h1 (hKu ▸ hz)) (not_le.2 hzc)
    · intro hadj'
      have hs : s ⟨u, hu⟩ = 1 / 2 := ite_eq_left ⟨x, y, hadj', ⟨hx, hy⟩, huK⟩
      rw [hs] at hfu
      exact ⟨u, huK, by linarith⟩
  -- the facets that contain `v` have a point in the interior of the remaining part
  have hnc1 (x : {x // x ≠ w}) (hx : v ∈ (g x).1) : ∃ z ∈ (g x).1, f v + 1 < f z := by
    by_contra! hcon
    -- `x` has two neighbours outside of the triangle
    have hN : H.neighborSet x ⊆ {w} ∪ {y | ∃ hy : y ≠ w, v ∉ (g ⟨y, hy⟩).1 ∧ H.Adj x y} := by
      intro y hy
      by_cases hyw : y = w
      · exact Or.inl hyw
      · refine Or.inr ⟨hyw, fun hvy => ?_, hy⟩
        obtain ⟨z, hz, hzc⟩ := (hedge x ⟨y, hyw⟩
          (fun h => (H.ne_of_adj hy) (congrArg Subtype.val h)) hx hvy).2 hy
        exact absurd (hcon z hz.1) (not_le.2 hzc)
    have h2 : 2 ≤ {y | ∃ hy : y ≠ w, v ∉ (g ⟨y, hy⟩).1 ∧ H.Adj x y}.encard := by
      have h1 := (h3 x).trans ((encard_le_encard hN).trans (encard_union_le _ _))
      rw [encard_singleton, add_comm] at h1
      exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 (h1.trans' (by norm_num))
    obtain ⟨y, ⟨hyw, hvy, hxy⟩, y', ⟨hyw', hvy', hxy'⟩, hyy'⟩ := one_lt_encard_iff_nontrivial.1
      (lt_of_lt_of_le (by norm_num) h2)
    -- both neighbours give the same edge of the facet
    have hM : IsFace (g x).1 {z ∈ (g x).1 | f z = f v + 1} :=
      isFace_iff_exists_functional.2 ⟨f.toContinuousLinearMap, _, hcon, rfl⟩
    have hMD : IsFace D {z ∈ (g x).1 | f z = f v + 1} := (g x).2.1.trans hD hM
    have hMne : (⟨_, hMD⟩ : FaceLattice D) < ⟨_, (g x).2.1⟩ := by
      refine lt_of_le_of_ne (sep_subset _ _) fun h => ?_
      have h1 : v ∈ {z ∈ (g x).1 | f z = f v + 1} := by
        rw [show {z ∈ (g x).1 | f z = f v + 1} = (g x).1 from congrArg Subtype.val h]
        exact hx
      exact hfv.ne h1.2
    have h4 := faceRank_lt hD hMne
    have h5 : faceRank (g x).1 = 3 := by
      rw [faceRank_of_nonempty (g x).2.2.1]
      have := (g x).2.2.2.2
      omega
    have key {z : V} (hzw : z ≠ w) (hvz : v ∉ (g ⟨z, hzw⟩).1) (hxz : H.Adj x z) :
        (g x).1 ∩ (g ⟨z, hzw⟩).1 = {z ∈ (g x).1 | f z = f v + 1} := by
      have hK := (g x).2.1.inter (g ⟨z, hzw⟩).2.1
      have hadj : (eliminateVertex H w).Adj x ⟨z, hzw⟩ := ⟨H.ne_of_adj hxz, Or.inl hxz⟩
      have h6 := hrank hadj
      by_contra hne
      have h7 := faceRank_lt hD (F := ⟨_, hK⟩) (G := ⟨_, hMD⟩) (lt_of_le_of_ne
        (fun p hp => ⟨hp.1, (hcon p hp.1).antisymm (hge (g ⟨z, hzw⟩).2.1 hvz p hp.2)⟩)
        fun h => hne (congrArg Subtype.val h))
      change faceRank ((g x).1 ∩ (g ⟨z, hzw⟩).1) < _ at h7
      change _ < faceRank (g x).1 at h4
      omega
    have h6 := key hyw hvy hxy
    have h7 := key hyw' hvy' hxy'
    have hadj : (eliminateVertex H w).Adj x ⟨y, hyw⟩ := ⟨H.ne_of_adj hxy, Or.inl hxy⟩
    rcases facet_eq_or_eq_of_ridge hD ((g x).2.1.inter (g ⟨y, hyw⟩).2.1)
      (by rw [hrank hadj, hrD]) (g x).2 (g ⟨y, hyw⟩).2 (g ⟨y', hyw'⟩).2
      (fun h => hadj.ne (hginj h)) inter_subset_left inter_subset_right
      (by rw [h6, ← h7]; exact inter_subset_right) with h | h
    · exact H.ne_of_adj hxy' (congrArg Subtype.val (hginj h)).symm
    · exact hyy' (congrArg Subtype.val (hginj h)).symm
  obtain ⟨a, ha⟩ : ∃ a, H.Adj w a := by
    have h1 : (H.neighborSet w).Nonempty :=
      encard_pos.1 (lt_of_lt_of_le (by norm_num) (h3 w))
    exact h1
  have hy : ∃ y ∈ D, f v + 1 < f y := by
    obtain ⟨z, hz, hzc⟩ := hnc1 ⟨a, (H.ne_of_adj ha).symm⟩ ((hvg _).2 ha)
    exact ⟨z, (g _).2.1.subset hz, hzc⟩
  have hx : ∃ x ∈ D, f x < f v + 1 := ⟨v, hvD.1, hfv⟩
  have hU := isPolytope_upperPart hD f (f v + 1)
  -- all facets have a point in the interior of the remaining part
  have hnc : ∀ F, IsFacet D F → ∃ z ∈ F, f v + 1 < f z := by
    intro F hF
    by_cases hvF : v ∈ F
    · obtain ⟨x, hx'⟩ := g.surjective ⟨F, hF⟩
      have h1 : (g x).1 = F := congrArg Subtype.val hx'
      exact h1 ▸ hnc1 x (h1 ▸ hvF)
    · by_contra! hcon
      obtain ⟨y, hyD, hyc⟩ := hy
      have hL := isFacet_level hD hvD.1 hfv hyD hyc
      have hFU : IsFace (upperPart D f (f v + 1)) F := by
        have h1 := isFace_inter_upperPart (f := f) (c := f v + 1) hF.1
        rwa [inter_eq_left.2 fun z hz => hge hF.1 hvF z hz] at h1
      have h1 : affineDim (upperPart D f (f v + 1)) = affineDim D :=
        affineDim_inter_halfspace hD.convex hyD hyc
      have hFU' : IsFacet (upperPart D f (f v + 1)) F := by
        have h2 := hF.2.2.2
        refine ⟨hFU, hF.2.1, fun h => ?_, h2.trans h1.symm⟩
        rw [h] at h2
        omega
      have h2 : F = {z ∈ D | f z = f v + 1} := hFU'.eq_of_subset hU hL.1 hL.2.2.1
        fun z hz => ⟨hF.1.subset hz, (hcon z hz).antisymm (hge hF.1 hvF z hz)⟩
      -- the segment from `v` to `y` meets `F`
      obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
          f (AffineMap.lineMap v y t) = f v + 1 := by
        have hpos : 0 < f y - f v := by linarith
        refine ⟨1 / (f y - f v), by positivity, (div_lt_one hpos).2 (by linarith), ?_⟩
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub,
          smul_eq_mul, one_div_mul_cancel hpos.ne', add_comm]
      have h4 := lineMap_mem_openSegment (x := v) (y := y) ht0 ht1
      have h5 : AffineMap.lineMap v y t ∈ F := by
        rw [h2]
        exact ⟨hD.convex.segment_subset hvD.1 hyD (openSegment_subset_segment ℝ v y h4), ht⟩
      exact hvF (hF.1.isExtreme.left_mem_of_mem_openSegment hvD.1 hyD h5 h4)
  -- the facet graph of the remaining part
  have hUd : affineDim (upperPart D f (f v + 1)) = 3 := by
    obtain ⟨y, hyD, hyc⟩ := hy
    exact (affineDim_inter_halfspace hD.convex hyD hyc).trans hd
  refine ⟨_, hU, hUd, hf.hasRationalVertices fun t => ?_, ⟨RelIso.symm ?_⟩⟩
  · by_cases ht : ∃ x y : {x // x ≠ w}, H.Adj x y ∧ v ∈ (g x).1 ∩ (g y).1 ∧
        t.1 ∈ (g x).1 ∩ (g y).1
    · exact ⟨1 / 2, by rw [show s t = 1 / 2 from ite_eq_left ht]; norm_num⟩
    · exact ⟨1, by rw [show s t = 1 from ite_eq_right ht]; norm_num⟩
  · let I : Option {x // x ≠ w} ≃ {F // IsFacet (upperPart D f (f v + 1)) F} :=
      (Equiv.optionCongr g.toEquiv).trans (Equiv.ofBijective _ (bijective_cutFacet hD hx hy hnc))
    have hInone : I none = cutFacet hD hx hy hnc none := rfl
    have hIsome (x) : I (some x) = cutFacet hD hx hy hnc (some (g x)) := rfl
    have hadj1 (x : {x // x ≠ w}) :
        (facetGraph (upperPart D f (f v + 1))).Adj (I none) (I (some x)) ↔ H.Adj w x := by
      rw [hInone, hIsome, facetGraph_cut_adj_level_iff, ← hvg]
      refine ⟨fun ⟨z, hz, hzc⟩ => ?_, fun h => ⟨v, h, hfv⟩⟩
      by_contra h
      exact absurd (hge (g x).2.1 h z hz) (not_le.2 hzc)
    have hadj2 (x y : {x // x ≠ w}) :
        (facetGraph (upperPart D f (f v + 1))).Adj (I (some x)) (I (some y)) ↔ H.Adj x y := by
      rw [hIsome, hIsome, facetGraph_cut_adj_iff, g.map_adj_iff]
      by_cases hxy : x = y
      · subst hxy
        simp
      by_cases hvxy : v ∈ (g x).1 ∧ v ∈ (g y).1
      · rw [hedge x y hxy hvxy.1 hvxy.2]
        exact and_iff_right_of_imp fun h => ⟨H.ne_of_adj h, Or.inl h⟩
      · constructor
        · rintro ⟨h, -⟩
          exact h.2.resolve_right fun h' => hvxy ⟨(hvg x).2 h'.1, (hvg y).2 h'.2⟩
        · intro h
          have h1 : (eliminateVertex H w).Adj x y := ⟨H.ne_of_adj h, Or.inl h⟩
          refine ⟨h1, ?_⟩
          -- otherwise the common edge lies in three facets of the remaining part
          by_contra! hcon
          have hK := (g x).2.1.inter (g y).2.1
          have hKge := hge hK hvxy
          have hKU : IsFace (upperPart D f (f v + 1)) ((g x).1 ∩ (g y).1) := by
            have h2 := isFace_inter_upperPart (f := f) (c := f v + 1) hK
            rwa [inter_eq_left.2 fun z hz => hKge z hz] at h2
          have hrU : faceRank (upperPart D f (f v + 1)) = 4 := by
            obtain ⟨z, hz, hzc⟩ := hy
            rw [faceRank_upperPart hD.convex hz hzc, hrD]
          have hinj := (bijective_cutFacet hD hx hy hnc).1
          rcases facet_eq_or_eq_of_ridge hU hKU (by rw [hrank h1, hrU])
            (cutFacet hD hx hy hnc (some (g x))).2 (cutFacet hD hx hy hnc (some (g y))).2
            (cutFacet hD hx hy hnc none).2
            (fun h' => hxy (g.injective (Option.some_injective _ (hinj (Subtype.ext h')))))
            (fun z hz => ⟨hz.1, hKge z hz⟩) (fun z hz => ⟨hz.2, hKge z hz⟩)
            (fun z hz => ⟨hK.subset hz, (hcon z hz).antisymm (hKge z hz)⟩) with h' | h'
          · exact cutFacet_some_ne_none hD hx hy hnc _ (Subtype.ext h'.symm)
          · exact cutFacet_some_ne_none hD hx hy hnc _ (Subtype.ext h'.symm)
    refine
      { toEquiv := I.symm.trans (Equiv.optionSubtypeNe w)
        map_rel_iff' := ?_ }
    intro F G
    obtain ⟨o, rfl⟩ := I.surjective F
    obtain ⟨o', rfl⟩ := I.surjective G
    change H.Adj (Equiv.optionSubtypeNe w (I.symm (I o)))
      (Equiv.optionSubtypeNe w (I.symm (I o'))) ↔ _
    rw [I.symm_apply_apply, I.symm_apply_apply]
    rcases o with _ | x <;> rcases o' with _ | y
    · exact iff_of_false (H.loopless.irrefl _) ((facetGraph _).loopless.irrefl _)
    · exact (hadj1 y).symm
    · rw [H.adj_comm, SimpleGraph.adj_comm (facetGraph _)]
      exact (hadj1 x).symm
    · exact (hadj2 x y).symm

/-- **A Y-to-Δ transformation is reversed by cutting off a vertex of the polar polytope.** Let `w`
be a vertex of degree three of the graph `H`, all of whose vertices have at least three neighbours.
Let the graph obtained from `H` by the Y-to-Δ transformation at `w`, with omission of parallel
edges, be the graph of a polytope `Q` of dimension three, and let the neighbours of `w` not separate
this graph. Then `H` is the graph of a polytope of dimension three; its vertices are rational if
those of `Q` are rational. -/
theorem exists_graph_iso_of_eliminateVertex (h3 : ∀ x, 3 ≤ (H.neighborSet x).encard)
    (hw : (H.neighborSet w).encard = 3)
    (hconn : ((eliminateVertex H w).induce {x : {x // x ≠ w} | ¬ H.Adj w x}).Preconnected)
    {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : IsPolytope Q) (hd : affineDim Q = 3)
    (e : eliminateVertex H w ≃g graph Q) :
    ∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope P ∧ affineDim P = 3 ∧
      (HasRationalVertices Q → HasRationalVertices P) ∧ Nonempty (H ≃g graph P) := by
  obtain ⟨a, b, c, hab, hac, hbc, hN⟩ := encard_eq_three.1 hw
  have hmem (x : V) : H.Adj w x ↔ x = a ∨ x = b ∨ x = c := by
    rw [← SimpleGraph.mem_neighborSet, hN]
    rfl
  have ha := (hmem a).2 (Or.inl rfl)
  have hb := (hmem b).2 (Or.inr (Or.inl rfl))
  have hc := (hmem c).2 (Or.inr (Or.inr rfl))
  let a' : {x // x ≠ w} := ⟨a, (H.ne_of_adj ha).symm⟩
  let b' : {x // x ≠ w} := ⟨b, (H.ne_of_adj hb).symm⟩
  let c' : {x // x ≠ w} := ⟨c, (H.ne_of_adj hc).symm⟩
  have hmem' (x : {x // x ≠ w}) : H.Adj w x ↔ x = a' ∨ x = b' ∨ x = c' := by
    rw [hmem, Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
  -- the triangle is a facet
  have hF₀ : IsFacet Q (convexHull ℝ {(e a').1, (e b').1, (e c').1}) := by
    refine isFacet_convexHull_triangle hQ hd (e.map_rel_iff.2 ⟨hab, Or.inr ⟨ha, hb⟩⟩)
      (e.map_rel_iff.2 ⟨hac, Or.inr ⟨ha, hc⟩⟩) (e.map_rel_iff.2 ⟨hbc, Or.inr ⟨hb, hc⟩⟩) ?_
    have hmap (x : {x // x ≠ w}) :
        e x ∈ ({e a', e b', e c'} : Set (Q.extremePoints ℝ))ᶜ ↔ ¬ H.Adj w x := by
      rw [hmem', mem_compl_iff, mem_insert_iff, mem_insert_iff, mem_singleton_iff,
        e.injective.eq_iff, e.injective.eq_iff, e.injective.eq_iff]
    let φ : (eliminateVertex H w).induce {x : {x // x ≠ w} | ¬ H.Adj w x} →g
        (graph Q).induce ({e a', e b', e c'} : Set (Q.extremePoints ℝ))ᶜ :=
      ⟨fun x => ⟨e x.1, (hmap x.1).2 x.2⟩, fun {x y} h => e.map_rel_iff.2 h⟩
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨x, rfl⟩ := e.surjective u
    obtain ⟨y, rfl⟩ := e.surjective v
    exact (hconn ⟨x, (hmap x).1 hu⟩ ⟨y, (hmap y).1 hv⟩).map φ
  have hsubQ : {(e a').1, (e b').1, (e c').1} ⊆ Q := by
    rintro _ (rfl | rfl | rfl)
    exacts [(e a').2.1, (e b').2.1, (e c').2.1]
  have hmemF (x : {x // x ≠ w}) :
      (e x).1 ∈ convexHull ℝ {(e a').1, (e b').1, (e c').1} ↔ H.Adj w x := by
    rw [hmem']
    constructor
    · intro h
      have h1 := extremePoints_convexHull_subset
        (inter_extremePoints_subset_extremePoints_of_subset
          (convexHull_min hsubQ hQ.convex) ⟨h, (e x).2⟩)
      exact h1.imp (fun h => e.injective (Subtype.ext h))
        (Or.imp (fun h => e.injective (Subtype.ext h)) fun h => e.injective (Subtype.ext h))
    · intro h
      refine subset_convexHull ℝ _ ?_
      rcases h with rfl | rfl | rfl <;> simp
  have hF₀s : IsSimplex (convexHull ℝ {(e a').1, (e b').1, (e c').1}) := by
    have hp := hQ.of_isFace hF₀.1
    rw [isSimplex_iff_ncard_extremePoints hp]
    refine le_antisymm ?_ (faceRank_le_ncard_extremePoints hp)
    refine (ncard_le_ncard extremePoints_convexHull_subset (toFinite _)).trans ?_
    have h1 := hF₀.2.2.2
    rw [faceRank_of_nonempty hF₀.2.1, h1, hd]
    refine (ncard_insert_le _ _).trans (Nat.succ_le_succ ((ncard_insert_le _ _).trans ?_))
    rw [ncard_singleton]
  -- the polar polytope and the vertex that corresponds to the triangle
  have hQne : Q.Nonempty := hF₀.2.1.mono hF₀.1.subset
  obtain ⟨D, hD, hDd, hDr, ⟨L⟩⟩ := exists_polar_realization hQ hQne hd
  let L' : FaceLattice D ≃o (FaceLattice Q)ᵒᵈ := (OrderIso.dualDual _).trans L.symm.dual
  let F₀ : FaceLattice Q := ⟨_, hF₀.1⟩
  have hL' : ofDual (L' (ofDual (L F₀))) = F₀ := L.symm_apply_apply F₀
  obtain ⟨v, hv, hvL⟩ := (isFacet_orderIso_dual_iff hD hQ (by omega) L' (ofDual (L F₀))).1
    (hL'.symm ▸ hF₀)
  have hvF : vertexFace hD hv = ofDual (L F₀) := Subtype.ext hvL.symm
  have hvs : IsSimpleVertex D v := by
    rw [isSimpleVertex_iff_isSimplex_dual hD hQ hv L', hvF, hL']
    exact hF₀s
  let g := e.trans (graphIsoFacetGraph hQ hD (by omega) L)
  have hvg (x : {x // x ≠ w}) : v ∈ (g x).1 ↔ H.Adj w x := by
    rw [← hmemF, ← vertexFace_le_iff hQ (e x).2 (G := F₀), ← L.le_iff_le]
    change v ∈ (ofDual (L (vertexFace hQ (e x).2))).1 ↔ _
    rw [← vertexFace_le_iff hD hv, hvF]
    exact Iff.rfl
  obtain ⟨U, hU, hUd, hUr, ⟨i⟩⟩ := exists_facetGraph_iso_of_eliminateVertex h3 hD hDd g hvs hvg
  -- the polar of the remaining part
  have hUne : U.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hUd
  obtain ⟨P, hP, hPd, hPr, ⟨M⟩⟩ := exists_polar_realization hU hUne hUd
  exact ⟨P, hP, hPd, fun h => hPr (hUr (hDr h)),
    ⟨i.trans (graphIsoFacetGraph hP hU (by omega)
      ((OrderIso.dualDual _).trans M.symm.dual)).symm⟩⟩

end TopComb.Polytopes
