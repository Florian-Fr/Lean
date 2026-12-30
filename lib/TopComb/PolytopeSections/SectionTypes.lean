module

public import TopComb.HyperplaneSections.UpperBound
public import TopComb.PolytopeSections.VertexSigns

/-!
# The combinatorial type of a hyperplane section

The faces of a polytope `P` that meet a hyperplane, and the face lattice of the section of `P` by
the hyperplane, depend only on the signs of the vertices of `P` with respect to the hyperplane.

* `TopComb.PolytopeSections.nonempty_intrinsicInterior_inter_iff`: a hyperplane meets the relative
  interior of a nonempty face `G` if and only if all vertices of `G` lie in the hyperplane or there
  are vertices of `G` strictly on both sides.
* `TopComb.PolytopeSections.nonempty_inter_iff`: a hyperplane meets a face `G` if and only if `G`
  has a vertex in the hyperplane or vertices strictly on both sides.
* `TopComb.PolytopeSections.sameVertexSigns_iff_forall_isFace`: **two hyperplanes give the vertices
  the same signs, up to a common change of sign, if and only if they meet the same faces of `P` in
  their relative interiors**.
* `TopComb.PolytopeSections.SameVertexSigns.sectionOrderIso`: the isomorphism of the face lattices
  of the two sections; it maps `G ∩ H` to `G ∩ H'` for each face `G` that meets `H` in its relative
  interior.
* `TopComb.PolytopeSections.sameVertexSigns_iff_forall_adj`: **two hyperplanes that contain no
  vertex of `P` give the same signs, up to a common change of sign, if and only if they meet the
  same edges of `P`**.

Different pairs `(l, c)` can give the same hyperplane, and `l = 0` is allowed.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239, Theorem 1.1 (i).
-/

@[expose] public section

open Set Convex TopComb.Polytopes TopComb.HyperplaneSections

namespace TopComb.PolytopeSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P G : Set E} {l l' : E →ₗ[ℝ] ℝ} {c c' : ℝ}

/-! ### The faces that meet a hyperplane -/

omit [FiniteDimensional ℝ E] in
/-- A face of a polytope `P` lies in each convex set that contains its vertices. -/
theorem subset_of_forall_vertex_mem (hP : IsPolytope P) (hG : IsFace P G) {S : Set E}
    (hS : Convex ℝ S) (h : ∀ v : P.extremePoints ℝ, (v : E) ∈ G → (v : E) ∈ S) : G ⊆ S := by
  rw [(hP.of_isFace hG).convexHull_extremePoints]
  refine convexHull_min (fun v hv => ?_) hS
  have hv' := (mem_extremePoints_face hG).1 hv
  exact h ⟨v, hv'.1⟩ hv'.2

/-- **The faces that meet a hyperplane in their relative interior.** A hyperplane meets the relative
interior of a nonempty face `G` of `P` if and only if all vertices of `G` lie in the hyperplane or
there are vertices of `G` strictly on both sides. -/
theorem nonempty_intrinsicInterior_inter_iff (hP : IsPolytope P) (hG : IsFace P G)
    (hne : G.Nonempty) : (intrinsicInterior ℝ G ∩ {x | l x = c}).Nonempty ↔
      (∀ v : P.extremePoints ℝ, (v : E) ∈ G → vertexSigns P l c v = 0) ∨
        (∃ v : P.extremePoints ℝ, (v : E) ∈ G ∧ vertexSigns P l c v = 1) ∧
          ∃ v : P.extremePoints ℝ, (v : E) ∈ G ∧ vertexSigns P l c v = -1 := by
  have hGc : Convex ℝ G := (hP.of_isFace hG).convex
  simp only [vertexSigns_eq_zero_iff, vertexSigns_eq_one_iff, vertexSigns_eq_neg_one_iff]
  constructor
  · rintro ⟨x, hx, hxc : l x = c⟩
    by_contra! hcon
    obtain ⟨⟨v, hvG, hv⟩, h2⟩ := hcon
    -- a small step from `x` away from `v` stays in `G`
    obtain ⟨ε, hε, hε0⟩ := ((eventually_add_smul_sub_mem hx hvG).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have hε0 : 0 < ε := hε0
    have h3 : l (x + ε • (x - v)) = c + ε * (c - l v) := by simp [hxc]
    by_cases h4 : ∃ v : P.extremePoints ℝ, (v : E) ∈ G ∧ c < l v
    · have h5 : G ⊆ {x | c ≤ l x} :=
        subset_of_forall_vertex_mem hP hG (convex_halfSpace_ge l.isLinear c) (h2 h4)
      have h6 : c ≤ l (x + ε • (x - v)) := h5 hε
      have h7 : c < l v := lt_of_le_of_ne (h5 hvG) hv.symm
      nlinarith
    · push Not at h4
      have h5 : G ⊆ {x | l x ≤ c} :=
        subset_of_forall_vertex_mem hP hG (convex_halfSpace_le l.isLinear c) h4
      have h6 : l (x + ε • (x - v)) ≤ c := h5 hε
      have h7 : l v < c := lt_of_le_of_ne (h5 hvG) hv
      nlinarith
  · obtain ⟨x, hx⟩ := hne.intrinsicInterior hGc
    rintro (h | ⟨⟨w, hwG, hw⟩, v, hvG, hv⟩)
    · exact ⟨x, hx, subset_of_forall_vertex_mem hP hG (convex_hyperplane l.isLinear c) h
        (intrinsicInterior_subset hx)⟩
    · rcases lt_trichotomy (l x) c with h | h | h
      · exact ⟨_, mem_intrinsicInterior_of_mem_openSegment hGc hx hwG
          (crossingPoint_mem_openSegment h hw), apply_crossingPoint (h.trans hw).ne⟩
      · exact ⟨x, hx, h⟩
      · refine ⟨crossingPoint l c v x, mem_intrinsicInterior_of_mem_openSegment hGc hx hvG ?_,
          apply_crossingPoint (hv.trans h).ne⟩
        rw [openSegment_symm]
        exact crossingPoint_mem_openSegment hv h

/-- **The faces that meet a hyperplane.** A hyperplane meets a face `G` of `P` if and only if `G`
has a vertex in the hyperplane or vertices strictly on both sides. -/
theorem nonempty_inter_iff (hP : IsPolytope P) (hG : IsFace P G) :
    (G ∩ {x | l x = c}).Nonempty ↔
      (∃ v : P.extremePoints ℝ, (v : E) ∈ G ∧ vertexSigns P l c v = 0) ∨
        (∃ v : P.extremePoints ℝ, (v : E) ∈ G ∧ vertexSigns P l c v = 1) ∧
          ∃ v : P.extremePoints ℝ, (v : E) ∈ G ∧ vertexSigns P l c v = -1 := by
  constructor
  · rintro ⟨x, hxG, hxc : l x = c⟩
    by_contra! hcon
    obtain ⟨h1, h2⟩ := hcon
    simp only [ne_eq, vertexSigns_eq_zero_iff, vertexSigns_eq_one_iff,
      vertexSigns_eq_neg_one_iff, not_lt] at h1 h2
    by_cases h4 : ∃ v : P.extremePoints ℝ, (v : E) ∈ G ∧ c < l v
    · exact absurd hxc (ne_of_gt (subset_of_forall_vertex_mem hP hG
        (convex_halfSpace_gt l.isLinear c)
        (fun v hv => lt_of_le_of_ne (h2 h4 v hv) (Ne.symm (h1 v hv))) hxG))
    · push Not at h4
      exact absurd hxc (ne_of_lt (subset_of_forall_vertex_mem hP hG
        (convex_halfSpace_lt l.isLinear c)
        (fun v hv => lt_of_le_of_ne (h4 v hv) (h1 v hv)) hxG))
  · rintro (⟨v, hvG, hv⟩ | h)
    · exact ⟨v, hvG, vertexSigns_eq_zero_iff.1 hv⟩
    · have hne : G.Nonempty := let ⟨v, hv⟩ := h.1; ⟨v, hv.1⟩
      exact ((nonempty_intrinsicInterior_inter_iff hP hG hne).2 (Or.inr h)).mono
        (inter_subset_inter_left _ intrinsicInterior_subset)

/-- Hyperplanes with the same vertex signs meet the same faces of `P` in their relative
interiors. -/
theorem SameVertexSigns.nonempty_intrinsicInterior_inter_iff (hP : IsPolytope P)
    (h : SameVertexSigns P l c l' c') (hG : IsFace P G) :
    (intrinsicInterior ℝ G ∩ {x | l x = c}).Nonempty ↔
      (intrinsicInterior ℝ G ∩ {x | l' x = c'}).Nonempty := by
  rcases G.eq_empty_or_nonempty with rfl | hne
  · simp
  rw [PolytopeSections.nonempty_intrinsicInterior_inter_iff hP hG hne,
    PolytopeSections.nonempty_intrinsicInterior_inter_iff hP hG hne]
  rcases h with h | h
  · rw [h]
  · simp only [h, Pi.neg_apply, neg_eq_iff_eq_neg, neg_neg, neg_zero]
    rw [and_comm (a := ∃ v : P.extremePoints ℝ, (v : E) ∈ G ∧ vertexSigns P l c v = 1)]

/-- Hyperplanes with the same vertex signs meet the same faces of `P`. -/
theorem SameVertexSigns.nonempty_inter_iff (hP : IsPolytope P)
    (h : SameVertexSigns P l c l' c') (hG : IsFace P G) :
    (G ∩ {x | l x = c}).Nonempty ↔ (G ∩ {x | l' x = c'}).Nonempty := by
  rw [PolytopeSections.nonempty_inter_iff hP hG, PolytopeSections.nonempty_inter_iff hP hG]
  rcases h with h | h
  · rw [h]
  · simp only [h, Pi.neg_apply, neg_eq_iff_eq_neg, neg_neg, neg_zero]
    rw [and_comm (a := ∃ v : P.extremePoints ℝ, (v : E) ∈ G ∧ vertexSigns P l c v = 1)]

/-! ### The face lattice of a section -/

/-- The face lattice of the section of `P` by the hyperplane `{x | l x = c}` is isomorphic to the
ordered set of the faces of `P` that are empty or meet the hyperplane in their relative interior;
the isomorphism maps `G` to its intersection with the hyperplane. -/
noncomputable def hyperplaneSectionOrderIso (hP : IsPolytope P) (l : E →ₗ[ℝ] ℝ) (c : ℝ) :
    {G : FaceLattice P // G = ⊥ ∨ (intrinsicInterior ℝ G.1 ∩ {x | l x = c}).Nonempty} ≃o
      FaceLattice {x ∈ P | l x = c} :=
  have hA := (exists_affineSubspace_coe_eq l c).choose_spec
  have hs : P ∩ (exists_affineSubspace_coe_eq l c).choose = {x ∈ P | l x = c} := by rw [hA]; rfl
  let e₁ : {G : FaceLattice P // G = ⊥ ∨ (intrinsicInterior ℝ G.1 ∩ {x | l x = c}).Nonempty} ≃o
      {G : FaceLattice P // G = ⊥ ∨ (intrinsicInterior ℝ G.1 ∩
        (exists_affineSubspace_coe_eq l c).choose).Nonempty} :=
    ⟨Equiv.subtypeEquivRight fun _ => by rw [hA], Iff.rfl⟩
  let e₂ : FaceLattice (P ∩ (exists_affineSubspace_coe_eq l c).choose) ≃o
      FaceLattice {x ∈ P | l x = c} :=
    ⟨Equiv.subtypeEquivRight fun _ => by rw [hs], Iff.rfl⟩
  (e₁.trans (sectionFaceOrderIso hP _)).trans e₂

@[simp]
theorem coe_hyperplaneSectionOrderIso (hP : IsPolytope P)
    (G : {G : FaceLattice P // G = ⊥ ∨ (intrinsicInterior ℝ G.1 ∩ {x | l x = c}).Nonempty}) :
    (hyperplaneSectionOrderIso hP l c G).1 = G.1.1 ∩ {x | l x = c} :=
  congrArg (G.1.1 ∩ ·) (exists_affineSubspace_coe_eq l c).choose_spec

/-- **The face lattice of a section depends only on the signs of the vertices** (compare Theorem 1.1
(i) of arXiv:2304.14239): if two hyperplanes `H` and `H'` give the vertices of `P` the same signs,
up to a common change of sign, then the face lattices of `P ∩ H` and `P ∩ H'` are isomorphic. The
isomorphism maps `G ∩ H` to `G ∩ H'` for each face `G` of `P` that meets `H` in its relative
interior, see `SameVertexSigns.coe_sectionOrderIso`. -/
noncomputable def SameVertexSigns.sectionOrderIso (hP : IsPolytope P)
    (h : SameVertexSigns P l c l' c') :
    FaceLattice {x ∈ P | l x = c} ≃o FaceLattice {x ∈ P | l' x = c'} :=
  let e : {G : FaceLattice P // G = ⊥ ∨ (intrinsicInterior ℝ G.1 ∩ {x | l x = c}).Nonempty} ≃o
      {G : FaceLattice P // G = ⊥ ∨ (intrinsicInterior ℝ G.1 ∩ {x | l' x = c'}).Nonempty} :=
    ⟨Equiv.subtypeEquivRight fun G =>
      or_congr_right (h.nonempty_intrinsicInterior_inter_iff hP G.2), Iff.rfl⟩
  ((hyperplaneSectionOrderIso hP l c).symm.trans e).trans (hyperplaneSectionOrderIso hP l' c')

/-- The isomorphism `SameVertexSigns.sectionOrderIso` maps the face `G ∩ H` of the first section to
the face `G ∩ H'` of the second section, for each face `G` of `P` that meets `H` in its relative
interior. By `isFace_inter_affineSubspace_iff` every nonempty face of the first section has this
form. -/
theorem SameVertexSigns.coe_sectionOrderIso (hP : IsPolytope P)
    (h : SameVertexSigns P l c l' c') (hG : IsFace P G)
    (hGH : (intrinsicInterior ℝ G ∩ {x | l x = c}).Nonempty)
    {F : FaceLattice {x ∈ P | l x = c}} (hF : F.1 = G ∩ {x | l x = c}) :
    (h.sectionOrderIso hP F).1 = G ∩ {x | l' x = c'} := by
  have h1 : (hyperplaneSectionOrderIso hP l c).symm F = ⟨⟨G, hG⟩, Or.inr hGH⟩ := by
    rw [OrderIso.symm_apply_eq]
    exact Subtype.ext (hF.trans (coe_hyperplaneSectionOrderIso hP ⟨⟨G, hG⟩, Or.inr hGH⟩).symm)
  unfold SameVertexSigns.sectionOrderIso
  simp only [OrderIso.trans_apply, h1]
  exact coe_hyperplaneSectionOrderIso hP _

/-- Hyperplanes with the same vertex signs give combinatorially equivalent sections (compare Theorem
1.1 (i) of arXiv:2304.14239). -/
theorem SameVertexSigns.nonempty_orderIso (hP : IsPolytope P) (h : SameVertexSigns P l c l' c') :
    Nonempty (FaceLattice {x ∈ P | l x = c} ≃o FaceLattice {x ∈ P | l' x = c'}) :=
  ⟨h.sectionOrderIso hP⟩

/-! ### Hyperplanes that meet the same edges -/

/-- A function on the vertices that agrees on adjacent vertices above a hyperplane agrees on all
vertices above it. -/
private theorem iff_of_gt (hP : IsPolytope P) {r : P.extremePoints ℝ → Prop}
    (hr : ∀ u v, (graph P).Adj u v → c < l u → c < l v → (r u ↔ r v))
    {u v : P.extremePoints ℝ} (hu : c < l u) (hv : c < l v) : r u ↔ r v := by
  obtain ⟨p⟩ := (connected_induce_gt hP ⟨u, u.2.1, hu⟩).preconnected ⟨u, hu⟩ ⟨v, hv⟩
  have key : ∀ {a b : {v : P.extremePoints ℝ | c < l v}},
      ((graph P).induce {v : P.extremePoints ℝ | c < l v}).Walk a b → (r a ↔ r b) := by
    intro a b p
    induction p with
    | nil => rfl
    | @cons a b _ h _ ih => exact (hr _ _ h a.2 b.2).trans ih
  exact key p

private theorem iff_of_lt (hP : IsPolytope P) {r : P.extremePoints ℝ → Prop}
    (hr : ∀ u v, (graph P).Adj u v → l u < c → l v < c → (r u ↔ r v))
    {u v : P.extremePoints ℝ} (hu : l u < c) (hv : l v < c) : r u ↔ r v :=
  iff_of_gt (l := -l) (c := -c) hP
    (fun a b hab ha hb => hr a b hab (by simpa using ha) (by simpa using hb))
    (by simpa using hu) (by simpa using hv)

/-- Two hyperplanes that contain the same vertices of `P` and separate the ends of the same edges
give the vertices the same signs, up to a common change of sign. -/
theorem sameVertexSigns_of_forall_adj (hP : IsPolytope P)
    (h0 : ∀ v : P.extremePoints ℝ, l v = c ↔ l' v = c')
    (h1 : ∀ u v, (graph P).Adj u v → (l u < c ∧ c < l v ∨ l v < c ∧ c < l u ↔
      l' u < c' ∧ c' < l' v ∨ l' v < c' ∧ c' < l' u)) :
    SameVertexSigns P l c l' c' := by
  -- the vertices that lie on the same side of both hyperplanes
  let r (v : P.extremePoints ℝ) : Prop := c < l v ↔ c' < l' v
  have hlt (v : P.extremePoints ℝ) (hv : l v ≠ c) : l v < c ↔ ¬c < l v :=
    ⟨fun h => h.not_gt, fun h => lt_of_le_of_ne (not_lt.1 h) hv⟩
  have hlt' (v : P.extremePoints ℝ) (hv : l v ≠ c) : l' v < c' ↔ ¬c' < l' v :=
    ⟨fun h => h.not_gt, fun h => lt_of_le_of_ne (not_lt.1 h) fun h => hv ((h0 v).2 h)⟩
  have hadj (u v) (h : (graph P).Adj u v) (hu : l u ≠ c) (hv : l v ≠ c) : r u ↔ r v := by
    have h2 := h1 u v h
    rw [hlt u hu, hlt v hv, hlt' u hu, hlt' v hv] at h2
    simp only [r]
    tauto
  have hr (u v : P.extremePoints ℝ) (hu : l u ≠ c) (hv : l v ≠ c) : r u ↔ r v := by
    have hu' : l' u ≠ c' := fun h => hu ((h0 u).2 h)
    have hv' : l' v ≠ c' := fun h => hv ((h0 v).2 h)
    rcases hu.lt_or_gt with h2 | h2 <;> rcases hv.lt_or_gt with h3 | h3
    · exact iff_of_lt hP (fun a b hab ha hb => hadj a b hab ha.ne hb.ne) h2 h3
    all_goals try exact iff_of_gt hP (fun a b hab ha hb => hadj a b hab ha.ne' hb.ne') h2 h3
    all_goals
      rcases hu'.lt_or_gt with h4 | h4 <;> rcases hv'.lt_or_gt with h5 | h5
      · exact iff_of_lt hP (fun a b hab ha hb => hadj a b hab (fun h => ha.ne ((h0 a).1 h))
          fun h => hb.ne ((h0 b).1 h)) h4 h5
      · have := h2.not_gt; have := h3.not_gt; have := h4.not_gt
        have := h5.not_gt
        simp only [r]
        tauto
      · have := h2.not_gt; have := h3.not_gt; have := h4.not_gt
        have := h5.not_gt
        simp only [r]
        tauto
      · exact iff_of_gt hP (fun a b hab ha hb => hadj a b hab (fun h => ha.ne' ((h0 a).1 h))
          fun h => hb.ne' ((h0 b).1 h)) h4 h5
  by_cases h : ∀ v : P.extremePoints ℝ, l v ≠ c → r v
  · left
    ext v
    rcases lt_trichotomy (l v) c with h2 | h2 | h2
    · rw [vertexSigns_eq_neg_one_iff.2 h2,
        vertexSigns_eq_neg_one_iff.2 ((hlt' v h2.ne).2 fun h3 => h2.not_gt ((h v h2.ne).2 h3))]
    · rw [vertexSigns_eq_zero_iff.2 h2, vertexSigns_eq_zero_iff.2 ((h0 v).1 h2)]
    · rw [vertexSigns_eq_one_iff.2 h2, vertexSigns_eq_one_iff.2 ((h v h2.ne').1 h2)]
  · right
    push Not at h
    obtain ⟨u, hu, hur⟩ := h
    have h' (v : P.extremePoints ℝ) (hv : l v ≠ c) : ¬r v := fun h => hur ((hr u v hu hv).2 h)
    ext v
    rw [Pi.neg_apply]
    rcases lt_trichotomy (l v) c with h2 | h2 | h2
    · have h3 : c' < l' v := by
        by_contra h3
        exact h' v h2.ne (iff_of_false h2.not_gt h3)
      rw [vertexSigns_eq_neg_one_iff.2 h2, vertexSigns_eq_one_iff.2 h3, neg_neg]
    · rw [vertexSigns_eq_zero_iff.2 h2, vertexSigns_eq_zero_iff.2 ((h0 v).1 h2), neg_zero]
    · have h3 : l' v < c' := (hlt' v h2.ne').2 fun h3 => h' v h2.ne' (iff_of_true h2 h3)
      rw [vertexSigns_eq_one_iff.2 h2, vertexSigns_eq_neg_one_iff.2 h3]

omit [FiniteDimensional ℝ E] in
/-- The vertices of `P` in an edge are the ends of the edge. -/
private theorem mem_segment_iff {u v w : P.extremePoints ℝ} (h : (graph P).Adj u v) :
    (w : E) ∈ segment ℝ (u : E) v ↔ w = u ∨ w = v := by
  constructor
  · intro hw
    have h1 : (w : E) ∈ (segment ℝ (u : E) v).extremePoints ℝ :=
      (mem_extremePoints_face h.2).2 ⟨w.2, hw⟩
    rw [extremePoints_segment_eq] at h1
    simpa [Subtype.ext_iff] using h1
  · rintro (rfl | rfl)
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _

/-- A hyperplane meets the relative interior of an edge of `P` if and only if it contains both ends
of the edge or has them strictly on different sides. -/
theorem nonempty_intrinsicInterior_segment_inter_iff (hP : IsPolytope P)
    {u v : P.extremePoints ℝ} (h : (graph P).Adj u v) :
    (intrinsicInterior ℝ (segment ℝ (u : E) v) ∩ {x | l x = c}).Nonempty ↔
      l u = c ∧ l v = c ∨ (l u < c ∧ c < l v ∨ l v < c ∧ c < l u) := by
  rw [nonempty_intrinsicInterior_inter_iff hP h.2 ⟨u, left_mem_segment ℝ _ _⟩]
  simp only [mem_segment_iff h, vertexSigns_eq_zero_iff, vertexSigns_eq_one_iff,
    vertexSigns_eq_neg_one_iff, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact absurd h1 h2.not_gt
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact absurd h1 h2.not_gt
  · rintro (h1 | h1)
    · exact ⟨Or.inr h1.2, Or.inl h1.1⟩
    · exact ⟨Or.inl h1.2, Or.inr h1.1⟩

/-- **The signs of the vertices and the faces met by a hyperplane** (compare Theorem 1.1 (i) of
arXiv:2304.14239): two hyperplanes give the vertices of `P` the same signs, up to a common change of
sign, if and only if they meet the same faces of `P` in their relative interiors. The hyperplanes
may contain vertices of `P`. The proof uses only the vertices and the edges among the faces. -/
theorem sameVertexSigns_iff_forall_isFace (hP : IsPolytope P) :
    SameVertexSigns P l c l' c' ↔ ∀ G, IsFace P G →
      ((intrinsicInterior ℝ G ∩ {x | l x = c}).Nonempty ↔
        (intrinsicInterior ℝ G ∩ {x | l' x = c'}).Nonempty) := by
  refine ⟨fun h G hG => h.nonempty_intrinsicInterior_inter_iff hP hG, fun h => ?_⟩
  have h0 (v : P.extremePoints ℝ) : l v = c ↔ l' v = c' := by
    simpa using h {(v : E)} ((isFace_singleton_iff hP).2 v.2)
  refine sameVertexSigns_of_forall_adj hP h0 fun u v huv => ?_
  have h2 := h _ huv.2
  rw [nonempty_intrinsicInterior_segment_inter_iff hP huv,
    nonempty_intrinsicInterior_segment_inter_iff hP huv, ← h0, ← h0] at h2
  by_cases h3 : l u = c ∧ l v = c
  · have h4 := (h0 u).1 h3.1
    have h5 := (h0 v).1 h3.2
    simp [h3.1, h3.2, h4, h5]
  · simpa only [h3, false_or] using h2

/-- **Hyperplanes that meet the same edges** (compare Theorem 1.1 (i) of arXiv:2304.14239): let
`{x | l x = c}` and `{x | l' x = c'}` be hyperplanes that contain no vertex of `P`. They give the
vertices of `P` the same signs, up to a common change of sign, if and only if they intersect the
same edges of `P`. This includes hyperplanes that do not meet `P`; they intersect no edge and give
all vertices the same sign. -/
theorem sameVertexSigns_iff_forall_adj (hP : IsPolytope P)
    (hv : ∀ v ∈ P.extremePoints ℝ, l v ≠ c) (hv' : ∀ v ∈ P.extremePoints ℝ, l' v ≠ c') :
    SameVertexSigns P l c l' c' ↔ ∀ u v, (graph P).Adj u v →
      ((segment ℝ (u : E) v ∩ {x | l x = c}).Nonempty ↔
        (segment ℝ (u : E) v ∩ {x | l' x = c'}).Nonempty) := by
  refine ⟨fun h u v huv => h.nonempty_inter_iff hP huv.2, fun h => ?_⟩
  refine sameVertexSigns_of_forall_adj hP
    (fun v => iff_of_false (hv v v.2) (hv' v v.2)) fun u v huv => ?_
  have key {l : E →ₗ[ℝ] ℝ} {c : ℝ} (hv : ∀ v ∈ P.extremePoints ℝ, l v ≠ c) :
      (segment ℝ (u : E) v ∩ {x | l x = c}).Nonempty ↔
        l u < c ∧ c < l v ∨ l v < c ∧ c < l u := by
    have h1 := nonempty_intrinsicInterior_segment_inter_iff (l := l) (c := c) hP huv
    simp only [hv u u.2, false_and, false_or] at h1
    rw [← h1, nonempty_inter_iff hP huv.2,
      nonempty_intrinsicInterior_inter_iff hP huv.2 ⟨u, left_mem_segment ℝ _ _⟩]
    simp only [vertexSigns_eq_zero_iff, hv _ (Subtype.prop _), and_false, exists_false, false_or,
      imp_false]
    refine ⟨Or.inr, fun h2 => h2.resolve_left fun h3 => h3 u (left_mem_segment ℝ _ _)⟩
  rw [← key hv, ← key hv']
  exact h u v huv

end TopComb.PolytopeSections
