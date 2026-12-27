module

public import TopComb.Polytopes.FaceFigures

/-!
# Lecture 2: vertex figures and face figures

G. M. Ziegler, *Lectures on Polytopes*, Sections 2.1 and 2.3, pp. 54–55 and 64, and Exercise 2.9,
p. 71.

`TopComb.Polytopes.IsVertexFigure P v Q` says that `Q` is the section of the polytope `P` by a
hyperplane that separates the vertex `v` from the other vertices. It is a relation, since the
hyperplane can be chosen. `IsFaceFigure P F Q` is the analogous relation for a nonempty face `F`.
The rank `faceRank F` of a face is its dimension plus one, and `0` for the empty face.
-/

public section

open Set Convex OrderDual TopComb.Polytopes

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Set E} {v : E}

/-- **Vertex figures** (p. 54). The vertex figures of `P` at `v` are the sets `P ∩ {x | c x = c₁}`,
where `c x ≤ c₀` is a valid inequality that is an equation only for `x = v`, and `c₁ < c₀` is a
number with `c w < c₁` for all other vertices `w`. -/
theorem page_54_vertex_figure (hP : IsPolytope P) {Q : Set E} :
    IsVertexFigure P v Q ↔ ∃ (c : StrongDual ℝ E) (c₀ c₁ : ℝ), (∀ x ∈ P, c x ≤ c₀) ∧
      {v} = P ∩ {x | c x = c₀} ∧ c₁ < c₀ ∧ (∀ w ∈ P.extremePoints ℝ, w ≠ v → c w < c₁) ∧
        Q = P ∩ {x | c x = c₁} := by
  constructor
  · rintro ⟨hv, l, c, hc, hlt, rfl⟩
    have hle : ∀ x ∈ P, l x ≤ l v := by
      obtain ⟨u, hu, hmax⟩ := exists_vertex_max hP ⟨v, hv.1⟩ l
      by_cases huv : u = v
      · exact huv ▸ hmax
      · exact absurd ((hlt u hu huv).trans hc) (not_lt.2 (hmax v hv.1))
    refine ⟨l, l v, c, hle, ?_, hc, hlt, rfl⟩
    have hG : IsFace P (P ∩ {x | l x = l v}) := fun _ => ⟨l, ext fun x => and_congr_right fun hx =>
      ⟨fun (h : l x = l v) y hy => h ▸ hle y hy, fun h => (hle x hx).antisymm (h v hv.1)⟩⟩
    refine Subset.antisymm (singleton_subset_iff.2 ⟨hv.1, rfl⟩) ?_
    refine (face_subset_iff hP hG ((isFace_singleton_iff hP).2 hv)).2 fun w hw hwG => ?_
    by_contra hwv
    have h1 : l w = l v := hwG.2
    linarith [hlt w hw hwv]
  · rintro ⟨l, c₀, c₁, hle, hv, hc, hlt, rfl⟩
    have hv' : v ∈ P ∩ {x | l x = c₀} := hv.subset rfl
    refine ⟨(isFace_singleton_iff hP).1 ?_, l, c₁, ?_, hlt, rfl⟩
    · rw [hv]
      exact fun _ => ⟨l, ext fun x => and_congr_right fun hx =>
        ⟨fun (h : l x = c₀) y hy => h ▸ hle y hy,
          fun h => (hle x hx).antisymm (hv'.2.symm.trans_le (h v hv'.1))⟩⟩
    · rwa [show l v = c₀ from hv'.2]

/-- **Existence of vertex figures** (p. 54). Every vertex of a polytope has a vertex figure. -/
theorem page_54_exists_vertex_figure (hP : IsPolytope P) (hv : v ∈ P.extremePoints ℝ) :
    ∃ Q, IsVertexFigure P v Q ∧ IsPolytope Q :=
  (exists_isVertexFigure hP hv).imp fun _ hQ => ⟨hQ, hQ.isPolytope hP⟩

/-- **Proposition 2.4** (p. 55). Let `c x = c₁` be a hyperplane that separates the vertex `v` of
`P` from the other vertices, and let `Q = P ∩ {x | c x = c₁}` be the vertex figure. The maps
`F ↦ F ∩ {x | c x = c₁}` and `F' ↦ P ∩ aff ({v} ∪ F')` are inverse bijections between the faces of
`P` that contain `v` and the faces of `Q`; here `{v}` corresponds to the empty face. They map faces
of dimension `k + 1` to faces of dimension `k` and conversely, and they preserve inclusions. -/
theorem proposition_2_4 (hP : IsPolytope P) (hv : v ∈ P.extremePoints ℝ) (c : StrongDual ℝ E)
    {c₁ : ℝ} (hc : c₁ < c v) (hlt : ∀ w ∈ P.extremePoints ℝ, w ≠ v → c w < c₁) :
    BijOn (fun F => F ∩ {x | c x = c₁}) {F | IsFace P F ∧ v ∈ F}
        {F' | IsFace (P ∩ {x | c x = c₁}) F'} ∧
      InvOn (fun F' => P ∩ (affineSpan ℝ ({v} ∪ F') : Set E)) (fun F => F ∩ {x | c x = c₁})
        {F | IsFace P F ∧ v ∈ F} {F' | IsFace (P ∩ {x | c x = c₁}) F'} ∧
      (∀ k : ℕ, BijOn (fun F => F ∩ {x | c x = c₁}) {F | IsKFace P (k + 1) F ∧ v ∈ F}
        {F' | IsKFace (P ∩ {x | c x = c₁}) k F'}) ∧
      ∀ F G, IsFace P F → v ∈ F → IsFace P G → v ∈ G →
        (F ∩ {x | c x = c₁} ⊆ G ∩ {x | c x = c₁} ↔ F ⊆ G) := by
  have hQ : IsVertexFigure P v (P ∩ {x | c x = c₁}) := ⟨hv, c, c₁, hc, hlt, rfl⟩
  have h0 : ∀ F, IsFace P F → F ∩ {x | c x = c₁} = F ∩ (P ∩ {x | c x = c₁}) := fun F hF => by
    rw [← inter_assoc, inter_eq_left.2 hF.subset]
  have h1 : ∀ F G, IsFace P F → v ∈ F → IsFace P G → v ∈ G →
      (F ∩ {x | c x = c₁} ⊆ G ∩ {x | c x = c₁} ↔ F ⊆ G) := fun F G hF hvF hG hvG =>
    ⟨fun h => hQ.subset_of_inter_subset hP hF hvF hG hvG
      (h0 F hF ▸ h.trans inter_subset_left), fun h => inter_subset_inter_left _ h⟩
  have h2 : ∀ F, IsFace P F → v ∈ F → IsFace (P ∩ {x | c x = c₁}) (F ∩ {x | c x = c₁}) :=
    fun F hF _ => h0 F hF ▸ hQ.isFace_inter hF
  have h3 : ∀ F', IsFace (P ∩ {x | c x = c₁}) F' →
      ∃ F, IsFace P F ∧ v ∈ F ∧ F ∩ {x | c x = c₁} = F' := fun F' hF' => by
    obtain ⟨F, hF, hvF, hFF⟩ := hQ.exists_isFace hP hF'
    exact ⟨F, hF, hvF, (h0 F hF).trans hFF.symm⟩
  have h4 : ∀ F, IsFace P F → v ∈ F →
      P ∩ (affineSpan ℝ ({v} ∪ F ∩ {x | c x = c₁}) : Set E) = F := fun F hF hvF => by
    rw [h0 F hF, singleton_union, hQ.affineSpan_insert_inter hP hF hvF, inter_affineSpan_eq hF]
  have hinj : InjOn (fun F => F ∩ {x | c x = c₁}) {F | IsFace P F ∧ v ∈ F} :=
    fun F hF G hG h => ((h1 F G hF.1 hF.2 hG.1 hG.2).1 (Eq.subset h)).antisymm
      ((h1 G F hG.1 hG.2 hF.1 hF.2).1 (Eq.superset h))
  refine ⟨⟨fun F hF => h2 F hF.1 hF.2, hinj, fun F' hF' => ?_⟩,
    ⟨fun F hF => h4 F hF.1 hF.2, fun F' hF' => ?_⟩, fun k => ⟨?_, ?_, ?_⟩, h1⟩
  · obtain ⟨F, hF, hvF, h⟩ := h3 F' hF'
    exact ⟨F, ⟨hF, hvF⟩, h⟩
  · obtain ⟨F, hF, hvF, rfl⟩ := h3 F' hF'
    exact congrArg (· ∩ {x | c x = c₁}) (h4 F hF hvF)
  · rintro F ⟨⟨hF, hne, hd⟩, hvF⟩
    have h5 := hQ.faceRank_inter hP hF hvF
    rw [← h0 F hF, faceRank_of_nonempty hne, hd] at h5
    have h6 : (F ∩ {x | c x = c₁}).Nonempty := by
      rw [nonempty_iff_ne_empty, ne_eq, ← faceRank_eq_zero_iff]
      omega
    rw [faceRank_of_nonempty h6] at h5
    have h7 : affineDim (F ∩ {x | c x = c₁}) = k := by omega
    exact ⟨h2 F hF hvF, h6, h7⟩
  · exact hinj.mono (show {F | IsKFace P (k + 1) F ∧ v ∈ F} ⊆ {F | IsFace P F ∧ v ∈ F} from
      fun F hF => ⟨hF.1.1, hF.2⟩)
  · rintro F' ⟨hF', hne, hd⟩
    obtain ⟨F, hF, hvF, rfl⟩ := h3 F' hF'
    have h5 := hQ.faceRank_inter hP hF hvF
    rw [← h0 F hF, faceRank_of_nonempty hne, hd, faceRank_of_nonempty ⟨v, hvF⟩] at h5
    exact ⟨F, ⟨⟨hF, ⟨v, hvF⟩, by omega⟩, hvF⟩, rfl⟩

/-- **The face lattice of a vertex figure** (after Proposition 2.4, p. 55): it is isomorphic to the
interval `[{v}, P]` of the face lattice of `P`, by `F ↦ F ∩ Q`. -/
theorem page_55_face_lattice (hP : IsPolytope P) {Q : Set E} (h : IsVertexFigure P v Q) :
    ∃ e : Set.Icc (vertexFace hP h.1) ⊤ ≃o FaceLattice Q, ∀ F, (e F).1 = F.1.1 ∩ Q :=
  ⟨(orderIsoOfEq _ _ Icc_top).trans (h.orderIso hP), fun _ => rfl⟩

/-- **The combinatorial type of a vertex figure** (p. 54) does not depend on the choice of the
hyperplane. -/
theorem page_54_combinatorial_type (hP : IsPolytope P) {Q Q' : Set E} (h : IsVertexFigure P v Q)
    (h' : IsVertexFigure P v Q') : CombinatoriallyEquivalent Q Q' :=
  h.nonempty_orderIso hP h'

/-- **Facets and vertex figures under polarity** (p. 64). Let `0` be in the interior of `P`. The
dual face of a facet `H` of `P` is a vertex `f` of the polar polytope, and the face lattice of `H`
is the opposite of the face lattice of every vertex figure of the polar at `f`. The dual face of a
vertex `v` of `P` is a facet of the polar, and its face lattice is the opposite of the face lattice
of every vertex figure of `P` at `v` (for dimension at least one). -/
theorem page_64_facets_vertex_figures (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (hd : 1 ≤ Module.finrank ℝ E) :
    (∀ H, IsFacet P H → ∃ f ∈ (StrongDual.oneSidedPolar P).extremePoints ℝ,
      StrongDual.dualFace P H = {f} ∧ ∀ Q, IsVertexFigure (StrongDual.oneSidedPolar P) f Q →
        Nonempty (FaceLattice H ≃o (FaceLattice Q)ᵒᵈ)) ∧
    ∀ v ∈ P.extremePoints ℝ, IsFacet (StrongDual.oneSidedPolar P) (StrongDual.dualFace P {v}) ∧
      ∀ Q, IsVertexFigure P v Q →
        Nonempty (FaceLattice (StrongDual.dualFace P {v}) ≃o (FaceLattice Q)ᵒᵈ) :=
  ⟨fun _ hH => StrongDual.exists_isCombinatoriallyPolar_of_isFacet hP h0 hH, fun v hv =>
    ⟨(StrongDual.isFacet_dualFace_iff hP h0 hd ((isFace_singleton_iff hP).2 hv)).2 ⟨v, hv, rfl⟩,
      fun _ hQ => (StrongDual.isFacet_dualFace_singleton hP h0 hd hQ).2⟩⟩

/-- **Exercise 2.9** (p. 71). Let `0` be in the interior of `P` and let `F` be a nonempty face. A
face figure `P / F` is a polytope `R` that is combinatorially polar to the dual face of `F`. Its
face lattice is the interval `[F, P]`; for `F ≠ P` its dimension is `dim P - dim F - 1`; it is
combinatorially equivalent to every section of `P` near `F` in the sense of `IsFaceFigure`, and
to an iterated vertex figure of `P`. -/
theorem exercise_2_9 (hP : IsPolytope P) (h0 : 0 ∈ interior P) {F : FaceLattice P}
    (hF : F.1.Nonempty) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {R : Set E'} (hR : IsPolytope R)
    (h : IsCombinatoriallyPolar (StrongDual.dualFace P F.1) R) :
    Nonempty (Set.Icc F ⊤ ≃o FaceLattice R) ∧
      (F.1 ≠ P → affineDim F.1 + affineDim R + 1 = affineDim P) ∧
      (∃ Q, IsFaceFigure P F.1 Q) ∧
      (∀ Q, IsFaceFigure P F.1 Q → Nonempty (FaceLattice Q ≃o FaceLattice R)) ∧
      ∃ Q, IsIteratedVertexFigure P Q ∧ Nonempty (FaceLattice Q ≃o FaceLattice R) := by
  have h1 : ∀ Q, IsFaceFigure P F.1 Q → Nonempty (FaceLattice Q ≃o FaceLattice R) := fun Q hQ =>
    (StrongDual.isCombinatoriallyPolar_dualFace hP h0 hQ).symm.trans h
  obtain ⟨Q, hQ⟩ := exists_isFaceFigure hP F.2 hF
  obtain ⟨e⟩ := h1 Q hQ
  refine ⟨⟨(orderIsoOfEq _ _ Icc_top).trans ((hQ.orderIso hP).trans e)⟩, fun hFP => ?_, ⟨Q, hQ⟩, h1,
    ?_⟩
  · rw [← affineDim_eq_of_orderIso (hQ.isPolytope hP) hR e]
    exact hQ.affineDim_add hP hFP
  · obtain ⟨Q', hQ', ⟨e'⟩⟩ := hQ.exists_isIteratedVertexFigure hP
    exact ⟨Q', hQ', ⟨e'.symm.trans e⟩⟩

/-- **Quotients and iterated vertex figures** (Exercise 2.9, p. 71). Every iterated vertex figure of
a polytope is combinatorially equivalent to a face figure, and conversely. -/
theorem exercise_2_9_iterated (hP : IsPolytope P) :
    (∀ Q, IsIteratedVertexFigure P Q →
      ∃ F Q', IsFaceFigure P F Q' ∧ CombinatoriallyEquivalent Q Q') ∧
    ∀ F Q, IsFaceFigure P F Q →
      ∃ Q', IsIteratedVertexFigure P Q' ∧ CombinatoriallyEquivalent Q Q' :=
  ⟨fun _ h => h.exists_isFaceFigure hP, fun _ _ h => h.exists_isIteratedVertexFigure hP⟩

end LecturesOnPolytopes
