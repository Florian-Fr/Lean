module

public import TopComb.Polytopes.CombinatorialPolarity
public import TopComb.Polytopes.VertexFigures
public import Mathlib.Logic.Relation

/-!
# Vertex figures, iterated vertex figures, and polarity

Consequences of the description of the face lattice of a face figure in
`TopComb.Polytopes.VertexFigures`.

* `TopComb.Polytopes.IsVertexFigure.orderIso`: **the faces of a vertex figure of `P` at `v`
  correspond to the faces of `P` that contain `v`**.
* `IsFaceFigure.ncard_faces`, `IsFaceFigure.ncard_facets`, `IsVertexFigure.ncard_extremePoints`:
  the numbers of faces of a face figure; the vertices of a vertex figure at `v` correspond to the
  edges of `P` at `v`, that is, to the neighbors of `v`.
* `IsIteratedVertexFigure P Q`: `Q` is obtained from `P` by taking vertex figures one or more
  times. `IsIteratedVertexFigure.exists_orderIso`, `exists_isIteratedVertexFigure`: **up to
  combinatorial equivalence the iterated vertex figures are the face figures**.
* `isCombinatoriallyPolar_of_isFaceFigure`, `StrongDual.isCombinatoriallyPolar_dualFace`,
  `StrongDual.isCombinatoriallyPolar_of_isFaceFigure_dualFace`: **a face figure at `F` is
  combinatorially polar to the dual face of `F`**; so the vertex figures of a polytope are polar to
  the facets of the polar polytope, and the facets to the vertex figures of the polar polytope.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Sections 2.1, 2.3 and Exercise 2.9.
-/

@[expose] public section

open Set Convex OrderDual

namespace TopComb.Polytopes

/-! ### Intervals of ordered sets -/

section Order

variable {X Y : Type*} [PartialOrder X] [PartialOrder Y]

/-- An isomorphism of ordered sets restricts to the elements above a given one. -/
def orderIsoIci (e : X ≃o Y) (x : X) : Set.Ici x ≃o Set.Ici (e x) where
  toFun y := ⟨e y.1, e.monotone y.2⟩
  invFun y := ⟨e.symm y.1, (e.le_symm_apply).2 y.2⟩
  left_inv y := Subtype.ext (e.symm_apply_apply y.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' {a b} := e.le_iff_le (x := a.1) (y := b.1)

/-- An isomorphism of ordered sets restricts to the elements below a given one. -/
def orderIsoIic (e : X ≃o Y) (x : X) : Set.Iic x ≃o Set.Iic (e x) where
  toFun y := ⟨e y.1, e.monotone y.2⟩
  invFun y := ⟨e.symm y.1, (e.symm_apply_le).2 y.2⟩
  left_inv y := Subtype.ext (e.symm_apply_apply y.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' {a b} := e.le_iff_le (x := a.1) (y := b.1)

/-- The elements above `y` among the elements above `x`, for `x ≤ y`. -/
def orderIsoIciIci {x : X} (y : Set.Ici x) : Set.Ici y ≃o Set.Ici y.1 where
  toFun z := ⟨z.1.1, z.2⟩
  invFun z := ⟨⟨z.1, le_trans (show x ≤ y.1 from y.2) z.2⟩, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The interval from `x` to `y`, as elements below `y` in the set of the elements above `x` and as
elements above `x` in the set of the elements below `y`. -/
def orderIsoIicIci {x : X} (y : Set.Ici x) :
    Set.Iic y ≃o Set.Ici (⟨x, y.2⟩ : Set.Iic y.1) where
  toFun z := ⟨⟨z.1.1, z.2⟩, z.1.2⟩
  invFun z := ⟨⟨z.1.1, z.2⟩, z.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The elements above `x` and the elements below its image under an anti-isomorphism. -/
def orderIsoIciDual (e : X ≃o Yᵒᵈ) (x : X) : Set.Ici x ≃o (Set.Iic (ofDual (e x)))ᵒᵈ where
  toFun y := toDual ⟨ofDual (e y.1), e.monotone y.2⟩
  invFun y := ⟨e.symm (toDual (ofDual y).1), (e.le_symm_apply).2 (ofDual y).2⟩
  left_inv y := Subtype.ext (e.symm_apply_apply y.1)
  right_inv y := congrArg toDual (Subtype.ext (congrArg ofDual
    (e.apply_symm_apply (toDual (ofDual y).1))))
  map_rel_iff' {a b} := e.le_iff_le (x := a.1) (y := b.1)

/-- An anti-isomorphism in the other direction. -/
def orderIsoSwapDual (e : X ≃o Yᵒᵈ) : Y ≃o Xᵒᵈ := (OrderIso.dualDual Y).trans e.symm.dual

theorem orderIsoSwapDual_apply (e : X ≃o Yᵒᵈ) (x : X) :
    orderIsoSwapDual e (ofDual (e x)) = toDual x :=
  congrArg toDual (e.symm_apply_apply x)

end Order

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {P F G K Q Q' : Set E} {v w : E}

/-! ### Vertex figures -/

/-- A vertex as an element of the face lattice. -/
def vertexFace (hP : IsPolytope P) (hv : v ∈ P.extremePoints ℝ) : FaceLattice P :=
  ⟨{v}, (isFace_singleton_iff hP).2 hv⟩

@[simp] theorem coe_vertexFace (hP : IsPolytope P) (hv : v ∈ P.extremePoints ℝ) :
    (vertexFace hP hv).1 = {v} := rfl

theorem vertexFace_le_iff (hP : IsPolytope P) (hv : v ∈ P.extremePoints ℝ) {G : FaceLattice P} :
    vertexFace hP hv ≤ G ↔ v ∈ G.1 := singleton_subset_iff

omit [FiniteDimensional ℝ E] in
@[simp] theorem faceRank_singleton (v : E) : faceRank ({v} : Set E) = 1 := by
  rw [faceRank_of_nonempty (singleton_nonempty v), affineDim_singleton]

namespace IsVertexFigure

theorem isFaceFigure (hP : IsPolytope P) (h : IsVertexFigure P v Q) : IsFaceFigure P {v} Q :=
  (isFaceFigure_singleton_iff hP).2 h

/-- **The face lattice of a vertex figure** (G. M. Ziegler, *Lectures on Polytopes*, Proposition
2.4): the faces of `P` that contain the vertex `v` correspond to the faces of a vertex figure `Q`
at `v`. The isomorphism maps `G` to `G ∩ Q`. -/
noncomputable def orderIso (hP : IsPolytope P) (h : IsVertexFigure P v Q) :
    Set.Ici (vertexFace hP h.1) ≃o FaceLattice Q :=
  IsFaceFigure.orderIso hP (F := vertexFace hP h.1) (h.isFaceFigure hP)

@[simp] theorem coe_orderIso (hP : IsPolytope P) (h : IsVertexFigure P v Q)
    (G : Set.Ici (vertexFace hP h.1)) : (h.orderIso hP G).1 = G.1.1 ∩ Q := rfl

/-- The inverse of the isomorphism maps a face `K` of the vertex figure to `P ∩ aff ({v} ∪ K)`. -/
theorem coe_orderIso_symm (hP : IsPolytope P) (h : IsVertexFigure P v Q) (K : FaceLattice Q) :
    ((h.orderIso hP).symm K).1.1 = P ∩ (affineSpan ℝ ({v} ∪ K.1) : Set E) :=
  IsFaceFigure.coe_orderIso_symm hP (F := vertexFace hP h.1) (h.isFaceFigure hP) K

/-- The rank of the face `G ∩ Q` of the vertex figure `Q` at `v`. -/
theorem faceRank_inter (hP : IsPolytope P) (h : IsVertexFigure P v Q) (hG : IsFace P G)
    (hv : v ∈ G) : faceRank (G ∩ Q) + 1 = faceRank G := by
  have h1 := (h.isFaceFigure hP).faceRank_inter hP hG (singleton_subset_iff.2 hv)
  rwa [faceRank_singleton, add_comm] at h1

/-- The dimension of the section of a face of dimension at least one with the vertex figure. -/
theorem affineDim_inter (hP : IsPolytope P) (h : IsVertexFigure P v Q) (hG : IsFace P G)
    (hv : v ∈ G) (hd : 1 ≤ affineDim G) : affineDim (G ∩ Q) + 1 = affineDim G := by
  have h1 := h.faceRank_inter hP hG hv
  rw [faceRank_of_nonempty ⟨v, hv⟩] at h1
  have h2 : (G ∩ Q).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h0
    rw [h0, faceRank_empty] at h1
    omega
  rw [faceRank_of_nonempty h2] at h1
  omega

theorem faceRank_add_one (hP : IsPolytope P) (h : IsVertexFigure P v Q) :
    faceRank Q + 1 = faceRank P := by
  have h1 := (h.isFaceFigure hP).faceRank_add hP
  rwa [faceRank_singleton, add_comm] at h1

/-- The rank of a vertex figure is the dimension of the polytope. -/
theorem faceRank_eq (hP : IsPolytope P) (h : IsVertexFigure P v Q) :
    faceRank Q = affineDim P := by
  have h1 := h.faceRank_add_one hP
  rw [faceRank_of_nonempty ⟨v, h.1.1⟩] at h1
  omega

/-- **The dimension of a vertex figure** of a polytope of dimension at least one. -/
theorem affineDim_add_one (hP : IsPolytope P) (h : IsVertexFigure P v Q)
    (hd : 1 ≤ affineDim P) : affineDim Q + 1 = affineDim P := by
  have h1 := h.affineDim_inter hP (Convex.isFace_self P) h.1.1 hd
  rwa [inter_eq_right.2 h.subset] at h1

/-- **The combinatorial type of a vertex figure does not depend on the hyperplane.** -/
theorem nonempty_orderIso (hP : IsPolytope P) (h : IsVertexFigure P v Q)
    (h' : IsVertexFigure P v Q') : Nonempty (FaceLattice Q ≃o FaceLattice Q') :=
  (h.isFaceFigure hP).nonempty_orderIso hP (h'.isFaceFigure hP)

end IsVertexFigure

/-! ### Numbers of faces -/

omit [FiniteDimensional ℝ E] in
/-- The facets are the nonempty faces of corank one. -/
theorem isFacet_iff_faceRank {H : Set E} :
    IsFacet P H ↔ IsFace P H ∧ H.Nonempty ∧ faceRank H + 1 = faceRank P := by
  constructor
  · rintro ⟨h1, h2, -, h4⟩
    refine ⟨h1, h2, ?_⟩
    rw [faceRank_of_nonempty h2, faceRank_of_nonempty (h2.mono h1.subset), h4]
  · rintro ⟨h1, h2, h3⟩
    rw [faceRank_of_nonempty h2, faceRank_of_nonempty (h2.mono h1.subset)] at h3
    exact ⟨h1, h2, by rintro rfl; omega, by omega⟩

/-- **The faces of a face figure `Q` at `F` and the faces of `P` that contain `F`**, counted by a
condition on the rank. -/
theorem IsFaceFigure.ncard_faces (hP : IsPolytope P) (h : IsFaceFigure P F Q) (q : ℕ → Prop) :
    {K | IsFace Q K ∧ q (faceRank F + faceRank K)}.ncard =
      {G | IsFace P G ∧ F ⊆ G ∧ q (faceRank G)}.ncard := by
  have h1 : (· ∩ Q) '' {G | IsFace P G ∧ F ⊆ G ∧ q (faceRank G)} =
      {K | IsFace Q K ∧ q (faceRank F + faceRank K)} := by
    ext K
    constructor
    · rintro ⟨G, ⟨hG, hFG, hq⟩, rfl⟩
      exact ⟨h.isFace_inter hG, by rwa [h.faceRank_inter hP hG hFG]⟩
    · rintro ⟨hK, hq⟩
      obtain ⟨G, hG, hFG, rfl⟩ := h.exists_isFace hP hK
      exact ⟨G, ⟨hG, hFG, by rwa [h.faceRank_inter hP hG hFG] at hq⟩, rfl⟩
  rw [← h1]
  refine InjOn.ncard_image fun G hG H hH hGH => ?_
  have hGH : G ∩ Q = H ∩ Q := hGH
  exact (h.subset_of_inter_subset hP hG.1 hG.2.1 hH.1 hH.2.1
    (hGH.subset.trans inter_subset_left)).antisymm (h.subset_of_inter_subset hP hH.1 hH.2.1 hG.1
      hG.2.1 (hGH.superset.trans inter_subset_left))

/-- The vertices of a polytope are its faces of rank one. -/
theorem ncard_extremePoints_eq (hP : IsPolytope P) :
    (P.extremePoints ℝ).ncard = {G | IsFace P G ∧ faceRank G = 1}.ncard := by
  rw [← ncard_image_of_injective (P.extremePoints ℝ) (singleton_injective (α := E))]
  congr 1
  ext G
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(isFace_singleton_iff hP).2 hv, faceRank_singleton v⟩
  · rintro ⟨hG, hr⟩
    obtain ⟨v, hv, hGv⟩ := (isAtom_iff hP).1 ((isAtom_iff_faceRank hP (F := ⟨G, hG⟩)).2 hr)
    exact ⟨v, hv, hGv.symm⟩

/-- The number of the vertices of a face figure at `F` is the number of the faces of `P` that
contain `F` and have one dimension more. -/
theorem IsFaceFigure.ncard_extremePoints (hP : IsPolytope P) (h : IsFaceFigure P F Q) :
    (Q.extremePoints ℝ).ncard = {G | IsFace P G ∧ F ⊆ G ∧ faceRank G = faceRank F + 1}.ncard := by
  rw [ncard_extremePoints_eq (h.isPolytope hP), ← h.ncard_faces hP (· = faceRank F + 1)]
  simp

/-- **The facets of a face figure at `F`** correspond to the facets of `P` that contain `F`. The
facets of the face figure are counted as its faces of corank one, which includes the case that it
is a point. -/
theorem IsFaceFigure.ncard_facets (hP : IsPolytope P) (h : IsFaceFigure P F Q) :
    {K | IsFace Q K ∧ faceRank K + 1 = faceRank Q}.ncard = {H | IsFacet P H ∧ F ⊆ H}.ncard := by
  have h1 := h.ncard_faces hP (· + 1 = faceRank P)
  have h2 := h.faceRank_add hP
  convert h1 using 2
  · ext K
    exact and_congr_right fun _ => by omega
  · ext H
    rw [mem_ofPred_eq, mem_ofPred_eq, isFacet_iff_faceRank]
    exact ⟨fun ⟨⟨a, _, c⟩, d⟩ => ⟨a, d, c⟩, fun ⟨a, d, c⟩ => ⟨⟨a, h.nonempty.mono d, c⟩, d⟩⟩

omit [FiniteDimensional ℝ E] in
/-- The segment from a vertex to a neighbor is an edge. -/
theorem isEdge_segment (hw : w ∈ neighbors P v) : IsEdge P (segment ℝ v w) := by
  refine ⟨hw.2.2, ⟨v, left_mem_segment ℝ v w⟩, ?_⟩
  rw [affineDim, ← convexHull_pair, ← direction_affineSpan, affineSpan_convexHull,
    direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.2 hw.2.1.symm)

/-- An edge that contains the vertex `v` is the segment from `v` to a neighbor. -/
theorem exists_eq_segment (hP : IsPolytope P) (hv : v ∈ P.extremePoints ℝ) (hF : IsEdge P F)
    (hvF : v ∈ F) : ∃ w ∈ neighbors P v, F = segment ℝ v w := by
  obtain ⟨hF1, hF2, hF3⟩ := hF
  have hFp := hP.of_isFace hF1
  have h1 := affineDim_le_card_neighbors hFp ((mem_extremePoints_face hF1).2 ⟨hv, hvF⟩)
  rw [hF3] at h1
  obtain ⟨w, hw⟩ := (ncard_pos (finite_neighbors hFp v)).1 h1
  have hwP : w ∈ neighbors P v := by
    rw [neighbors_face hP hF1 hvF] at hw
    exact hw.1
  refine ⟨w, hwP, ?_⟩
  by_contra hne
  have h2 := affineDim_lt_of_isFace_ne hFp.convex hw.2.2 ⟨v, left_mem_segment ℝ v w⟩ (Ne.symm hne)
  rw [(isEdge_segment hw).2.2, hF3] at h2
  exact lt_irrefl _ h2

/-- **The number of the edges at a vertex is the number of its neighbors.** -/
theorem ncard_edges_eq (hP : IsPolytope P) (hv : v ∈ P.extremePoints ℝ) :
    {F | IsEdge P F ∧ v ∈ F}.ncard = (neighbors P v).ncard := by
  have h1 : segment ℝ v '' neighbors P v = {F | IsEdge P F ∧ v ∈ F} := by
    ext F
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨isEdge_segment hw, left_mem_segment ℝ v w⟩
    · rintro ⟨hF, hvF⟩
      obtain ⟨w, hw, rfl⟩ := exists_eq_segment hP hv hF hvF
      exact ⟨w, hw, rfl⟩
  rw [← h1]
  refine InjOn.ncard_image fun w hw u hu hwu => ?_
  have hwu : segment ℝ v w = segment ℝ v u := hwu
  have h2 : w ∈ segment ℝ v u := hwu ▸ right_mem_segment ℝ v w
  have h3 := (mem_extremePoints_iff_left.1 hw.1)
  rw [← insert_endpoints_openSegment] at h2
  rcases h2 with h2 | h2 | h2
  · exact absurd h2 hw.2.1
  · exact h2
  · exact absurd (h3.2 v hv.1 u hu.1.1 h2).symm hw.2.1

/-- **The vertices of a vertex figure at `v`** correspond to the neighbors of `v`. -/
theorem IsVertexFigure.ncard_extremePoints (hP : IsPolytope P) (h : IsVertexFigure P v Q) :
    (Q.extremePoints ℝ).ncard = (neighbors P v).ncard := by
  rw [(h.isFaceFigure hP).ncard_extremePoints hP, ← ncard_edges_eq hP h.1]
  congr 1
  ext G
  rw [mem_ofPred_eq, mem_ofPred_eq, faceRank_singleton, singleton_subset_iff]
  constructor
  · rintro ⟨hG, hv, hr⟩
    rw [faceRank_of_nonempty ⟨v, hv⟩] at hr
    exact ⟨⟨hG, ⟨v, hv⟩, by omega⟩, hv⟩
  · rintro ⟨⟨hG, hne, hd⟩, hv⟩
    exact ⟨hG, hv, by rw [faceRank_of_nonempty hne, hd]⟩

/-- The facets of a vertex figure at `v`, counted as faces of corank one, correspond to the facets
of `P` that contain `v`. -/
theorem IsVertexFigure.ncard_facets (hP : IsPolytope P) (h : IsVertexFigure P v Q) :
    {K | IsFace Q K ∧ faceRank K + 1 = faceRank Q}.ncard = {H | IsFacet P H ∧ v ∈ H}.ncard := by
  simpa only [singleton_subset_iff] using (h.isFaceFigure hP).ncard_facets hP

/-! ### Iterated vertex figures -/

/-- `Q` is an **iterated vertex figure** of `P`: it is obtained from `P` by taking a vertex figure
one or more times. -/
def IsIteratedVertexFigure (P Q : Set E) : Prop :=
  Relation.TransGen (fun P Q => ∃ v, IsVertexFigure P v Q) P Q

omit [FiniteDimensional ℝ E] in
theorem IsVertexFigure.isIteratedVertexFigure (h : IsVertexFigure P v Q) :
    IsIteratedVertexFigure P Q := .single ⟨v, h⟩

theorem IsIteratedVertexFigure.isPolytope (hP : IsPolytope P) (h : IsIteratedVertexFigure P Q) :
    IsPolytope Q := by
  induction h with
  | single h => exact h.choose_spec.isPolytope hP
  | tail _ h ih => exact h.choose_spec.isPolytope ih

/-- The face lattice of an iterated vertex figure of `P` is the interval above a nonempty face of
`P`. -/
theorem IsIteratedVertexFigure.exists_orderIso (hP : IsPolytope P)
    (h : IsIteratedVertexFigure P Q) :
    ∃ F : FaceLattice P, F.1.Nonempty ∧ Nonempty (Set.Ici F ≃o FaceLattice Q) := by
  induction h with
  | single h =>
    obtain ⟨v, h⟩ := h
    exact ⟨vertexFace hP h.1, singleton_nonempty v, ⟨h.orderIso hP⟩⟩
  | @tail Q R h1 h2 ih =>
    obtain ⟨v, h2⟩ := h2
    obtain ⟨F, hF, ⟨e⟩⟩ := ih
    have hQ := IsIteratedVertexFigure.isPolytope hP h1
    let G := e.symm (vertexFace hQ h2.1)
    refine ⟨G.1, hF.mono G.2, ⟨(orderIsoIciIci G).symm.trans ?_⟩⟩
    exact (orderIsoIci e.symm (vertexFace hQ h2.1)).symm.trans (h2.orderIso hQ)

/-- For every nonempty face `F` of `P` there is an iterated vertex figure whose face lattice is the
interval above `F`. -/
theorem exists_isIteratedVertexFigure (hP : IsPolytope P) (F : FaceLattice P)
    (hF : F.1.Nonempty) :
    ∃ Q, IsIteratedVertexFigure P Q ∧ Nonempty (Set.Ici F ≃o FaceLattice Q) := by
  induction hn : faceRank F.1 generalizing P with
  | zero => exact absurd (faceRank_eq_zero_iff.1 hn) hF.ne_empty
  | succ n ih =>
    obtain ⟨v, hv, hvF⟩ := exists_extremePoint_mem hP F.2 hF
    obtain ⟨Q, hQ⟩ := exists_isVertexFigure hP hv
    let F' : Set.Ici (vertexFace hP hv) := ⟨F, (vertexFace_le_iff hP hv).2 hvF⟩
    let K := hQ.orderIso hP F'
    have e : Set.Ici F ≃o Set.Ici K :=
      (orderIsoIciIci F').symm.trans (orderIsoIci (hQ.orderIso hP) F')
    have hr : faceRank K.1 + 1 = faceRank F.1 := hQ.faceRank_inter hP F.2 hvF
    rcases K.1.eq_empty_or_nonempty with h0 | h0
    · have hK : K = ⊥ := Subtype.ext h0
      rw [hK] at e
      exact ⟨Q, hQ.isIteratedVertexFigure,
        ⟨e.trans ((orderIsoOfEq _ _ Ici_bot).trans OrderIso.Set.univ)⟩⟩
    · obtain ⟨R, hR, ⟨e'⟩⟩ := ih (hQ.isPolytope hP) K h0 (by omega)
      exact ⟨R, Relation.TransGen.head ⟨v, hQ⟩ hR, ⟨e.trans e'⟩⟩

/-- **Every face figure is combinatorially equivalent to an iterated vertex figure.** -/
theorem IsFaceFigure.exists_isIteratedVertexFigure (hP : IsPolytope P) (h : IsFaceFigure P F Q) :
    ∃ Q', IsIteratedVertexFigure P Q' ∧ Nonempty (FaceLattice Q ≃o FaceLattice Q') := by
  obtain ⟨Q', hQ', ⟨e⟩⟩ :=
    Polytopes.exists_isIteratedVertexFigure hP ⟨F, h.isFace⟩ h.nonempty
  exact ⟨Q', hQ', ⟨(IsFaceFigure.orderIso hP (F := ⟨F, h.isFace⟩) h).symm.trans e⟩⟩

/-- **Every iterated vertex figure is combinatorially equivalent to a face figure.** -/
theorem IsIteratedVertexFigure.exists_isFaceFigure (hP : IsPolytope P)
    (h : IsIteratedVertexFigure P Q) :
    ∃ F Q', IsFaceFigure P F Q' ∧ Nonempty (FaceLattice Q ≃o FaceLattice Q') := by
  obtain ⟨F, hF, ⟨e⟩⟩ := h.exists_orderIso hP
  obtain ⟨Q', hQ'⟩ := Polytopes.exists_isFaceFigure hP F.2 hF
  exact ⟨F.1, Q', hQ', ⟨e.symm.trans (hQ'.orderIso hP)⟩⟩

/-! ### Polarity -/

/-- **Face figures and polarity.** Let `e` be an anti-isomorphism between the face lattices of `P`
and `R`. A face figure of `P` at `F` is combinatorially polar to the face `e F` of `R`. -/
theorem isCombinatoriallyPolar_of_isFaceFigure {R : Set E'} (hP : IsPolytope P)
    (hR : IsPolytope R) (e : FaceLattice P ≃o (FaceLattice R)ᵒᵈ) {F : FaceLattice P}
    (h : IsFaceFigure P F.1 Q) : IsCombinatoriallyPolar (ofDual (e F)).1 Q :=
  ⟨(iicFaceOrderIso hR (ofDual (e F))).symm.trans
    ((OrderIso.dualDual _).trans ((orderIsoIciDual e F).symm.trans (h.orderIso hP)).dual)⟩

/-- Let `e` be an anti-isomorphism between the face lattices of `P` and `R`. A face figure of `R` at
`e F` is combinatorially polar to the face `F` of `P`. -/
theorem isCombinatoriallyPolar_of_isFaceFigure_dual {R Q : Set E'} (hP : IsPolytope P)
    (hR : IsPolytope R) (e : FaceLattice P ≃o (FaceLattice R)ᵒᵈ) {F : FaceLattice P}
    (h : IsFaceFigure R (ofDual (e F)).1 Q) : IsCombinatoriallyPolar F.1 Q := by
  have h1 := isCombinatoriallyPolar_of_isFaceFigure hR hP (orderIsoSwapDual e) h
  rwa [orderIsoSwapDual_apply] at h1

end TopComb.Polytopes

namespace StrongDual

open TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P F Q : Set E} {v : E}

/-- **Face figures and dual faces** (compare G. M. Ziegler, *Lectures on Polytopes*, Exercise 2.9):
for `0` in the interior of `P`, a face figure of `P` at `F` is combinatorially polar to the dual
face of `F`. -/
theorem isCombinatoriallyPolar_dualFace (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (h : IsFaceFigure P F Q) : IsCombinatoriallyPolar (dualFace P F) Q := by
  have h1 := isCombinatoriallyPolar_of_isFaceFigure (F := ⟨F, h.isFace⟩) hP
    (isPolytope_oneSidedPolar hP h0) (dualFaceOrderIso hP h0) h
  rwa [coe_dualFaceOrderIso] at h1

/-- A face `F` of `P` is combinatorially polar to a face figure of the polar at the dual face of
`F`. -/
theorem isCombinatoriallyPolar_of_isFaceFigure_dualFace (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (hF : IsFace P F) {Q : Set (StrongDual ℝ E)}
    (h : IsFaceFigure (oneSidedPolar P) (dualFace P F) Q) : IsCombinatoriallyPolar F Q :=
  isCombinatoriallyPolar_of_isFaceFigure_dual (F := ⟨F, hF⟩) hP (isPolytope_oneSidedPolar hP h0)
    (dualFaceOrderIso hP h0) (by rwa [coe_dualFaceOrderIso])

/-- **Vertex figures and facets of the polar**: for a vertex `v` of `P`, the dual face of `v` is a
facet of the polar, and it is combinatorially polar to the vertex figures of `P` at `v`. -/
theorem isFacet_dualFace_singleton (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (hE : 1 ≤ Module.finrank ℝ E) (h : IsVertexFigure P v Q) :
    IsFacet (oneSidedPolar P) (dualFace P {v}) ∧ IsCombinatoriallyPolar (dualFace P {v}) Q :=
  ⟨(isFacet_dualFace_iff hP h0 hE ((isFace_singleton_iff hP).2 h.1)).2 ⟨v, h.1, rfl⟩,
    isCombinatoriallyPolar_dualFace hP h0 (h.isFaceFigure hP)⟩

/-- **Facets and vertex figures of the polar** (G. M. Ziegler, *Lectures on Polytopes*, p. 64): the
dual face of a facet `H` of `P` is a vertex `f` of the polar, and `H` is combinatorially polar to
the vertex figures of the polar at `f`. -/
theorem exists_isCombinatoriallyPolar_of_isFacet (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    {H : Set E} (hH : IsFacet P H) :
    ∃ f ∈ (oneSidedPolar P).extremePoints ℝ, dualFace P H = {f} ∧
      ∀ Q, IsVertexFigure (oneSidedPolar P) f Q → IsCombinatoriallyPolar H Q := by
  have hE : 1 ≤ Module.finrank ℝ E := hH.affineDim_pos.trans (Submodule.finrank_le _)
  obtain ⟨f, hf, hfH⟩ := (dualFace_eq_singleton_iff hP h0 hE hH.1).2 hH
  refine ⟨f, hf, hfH, fun Q hQ => ?_⟩
  refine isCombinatoriallyPolar_of_isFaceFigure_dualFace hP h0 hH.1 ?_
  rw [hfH]
  exact hQ.isFaceFigure (isPolytope_oneSidedPolar hP h0)

end StrongDual
