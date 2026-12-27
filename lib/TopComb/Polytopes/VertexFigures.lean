module

public import TopComb.Polytopes.AffineSections

/-!
# Vertex figures and face figures of polytopes

A vertex figure of a polytope `P` at a vertex `v` is the section of `P` by a hyperplane that
separates `v` from the other vertices. A face figure at a nonempty face `F` is the section of `P`
near a relative interior point `y` of `F` by a subspace that is complementary to `F`: it is a vertex
figure at `y` of the section of `P` by an affine subspace through `y` that is complementary to the
affine hull of `F`. Both depend on choices, so they are defined as relations. The combinatorial
type does not depend on the choices, since the face lattice of a face figure at `F` is the interval
`[F, P]` of the face lattice of `P`.

* `TopComb.Polytopes.IsVertexFigure P v Q`, `IsFaceFigure P F Q`: `Q` is a vertex figure of `P` at
  `v`, or a face figure of `P` at `F`.
* `isFaceFigure_singleton_iff`: the face figures at a vertex are the vertex figures.
* `exists_isVertexFigure`, `exists_isFaceFigure`: existence.
* `IsFaceFigure.orderIso`: **the faces of a face figure `Q` at `F` correspond to the faces of `P`
  that contain `F`**; `G` corresponds to `G ∩ Q`, and `K` to `P ∩ aff (F ∪ K)`.
* `IsFaceFigure.faceRank_add`, `IsFaceFigure.affineDim_add`: the dimensions.
* `IsFaceFigure.nonempty_orderIso`: two face figures at the same face are combinatorially
  equivalent.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Proposition 2.4 and Exercise 2.9.
-/

@[expose] public section

open Set Convex Filter Topology

namespace TopComb.Polytopes

/-! ### Definitions -/

section Def

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `Q` is a **vertex figure** of the polytope `P` at the vertex `v`: the section of `P` by a
hyperplane `l x = c` that separates `v` from the other vertices of `P`. -/
def IsVertexFigure (P : Set E) (v : E) (Q : Set E) : Prop :=
  v ∈ P.extremePoints ℝ ∧ ∃ (l : StrongDual ℝ E) (c : ℝ), c < l v ∧
    (∀ w ∈ P.extremePoints ℝ, w ≠ v → l w < c) ∧ Q = {x ∈ P | l x = c}

/-- `Q` is a **face figure** (or quotient) of the polytope `P` at the nonempty face `F`: for a point
`y` in the relative interior of `F` and an affine subspace `B` through `y` that is complementary to
the affine hull of `F`, the set `Q` is a vertex figure of `P ∩ B` at the vertex `y`. -/
def IsFaceFigure (P F Q : Set E) : Prop :=
  IsFace P F ∧ ∃ y ∈ intrinsicInterior ℝ F, ∃ B : AffineSubspace ℝ E, y ∈ B ∧
    Disjoint B.direction (vectorSpan ℝ F) ∧ vectorSpan ℝ P ≤ B.direction ⊔ vectorSpan ℝ F ∧
      IsVertexFigure (P ∩ B) y Q

variable {P F Q : Set E} {v : E}

theorem IsVertexFigure.mem_extremePoints (h : IsVertexFigure P v Q) : v ∈ P.extremePoints ℝ := h.1

theorem IsVertexFigure.subset (h : IsVertexFigure P v Q) : Q ⊆ P := by
  obtain ⟨-, l, c, -, -, rfl⟩ := h
  exact sep_subset _ _

theorem IsVertexFigure.notMem (h : IsVertexFigure P v Q) : v ∉ Q := by
  obtain ⟨-, l, c, hc, -, rfl⟩ := h
  exact fun h => hc.ne' h.2

theorem IsFaceFigure.isFace (h : IsFaceFigure P F Q) : IsFace P F := h.1

theorem IsFaceFigure.nonempty (h : IsFaceFigure P F Q) : F.Nonempty := by
  obtain ⟨-, y, hy, -⟩ := h
  exact ⟨y, intrinsicInterior_subset hy⟩

theorem IsFaceFigure.subset (h : IsFaceFigure P F Q) : Q ⊆ P := by
  obtain ⟨-, y, -, B, -, -, -, hQ⟩ := h
  exact hQ.subset.trans inter_subset_left

/-- The face figures at a vertex are the vertex figures. -/
theorem isFaceFigure_singleton_iff [FiniteDimensional ℝ E] (hP : IsPolytope P) :
    IsFaceFigure P {v} Q ↔ IsVertexFigure P v Q := by
  have h0 : ∀ B : AffineSubspace ℝ E, v ∈ P → v ∈ B → vectorSpan ℝ P ≤ B.direction →
      P ∩ B = P := fun B hvP hvB hB => inter_eq_left.2 fun x hx => by
    have h := AffineSubspace.vadd_mem_of_mem_direction
      (hB (vsub_mem_vectorSpan ℝ hx hvP)) hvB
    rwa [vsub_vadd] at h
  constructor
  · rintro ⟨hF, y, hy, B, hyB, -, hB, hQ⟩
    rw [intrinsicInterior_singleton] at hy
    obtain rfl := hy
    rwa [h0 B (hF.subset rfl) hyB (by simpa using hB)] at hQ
  · intro h
    refine ⟨(isFace_singleton_iff hP).2 h.1, v, by simp, ⊤, by simp, by simp, by simp, ?_⟩
    simpa using h

end Def

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P F G H K Q Q' : Set E} {v : E}

/-! ### The faces of a vertex figure -/

namespace IsVertexFigure

theorem isPolytope (hP : IsPolytope P) (h : IsVertexFigure P v Q) : IsPolytope Q := by
  obtain ⟨-, l, c, -, -, rfl⟩ := h
  exact isPolytope_sep_eq hP l.toLinearMap c

omit [FiniteDimensional ℝ E] in
theorem isFace_inter (h : IsVertexFigure P v Q) (hG : IsFace P G) : IsFace Q (G ∩ Q) :=
  IsExposed.inter_of_subset hG h.subset

omit [FiniteDimensional ℝ E] in
/-- The segment from `v` to another vertex meets the vertex figure. -/
theorem exists_mem_openSegment (h : IsVertexFigure P v Q) (hP : Convex ℝ P) {w : E}
    (hw : w ∈ P.extremePoints ℝ) (hwv : w ≠ v) : ∃ x ∈ Q, x ∈ openSegment ℝ v w := by
  obtain ⟨hv, l, c, hc, hlt, rfl⟩ := h
  have h1 := hlt w hw hwv
  have h2 : 0 < l v - l w := by linarith
  have h3 : AffineMap.lineMap v w ((l v - c) / (l v - l w)) ∈ openSegment ℝ v w :=
    lineMap_mem_openSegment (by apply div_pos <;> linarith) (by rw [div_lt_one h2]; linarith)
  refine ⟨_, ⟨hP.segment_subset hv.1 hw.1 (openSegment_subset_segment ℝ v w h3), ?_⟩, h3⟩
  rw [AffineMap.lineMap_apply_module', map_add, map_smul, map_sub, smul_eq_mul]
  field_simp
  ring

/-- A face that contains `v` and another point has a relative interior point in the vertex
figure. -/
theorem exists_mem_intrinsicInterior (hP : IsPolytope P) (h : IsVertexFigure P v Q)
    (hG : IsFace P G) (hv : v ∈ G) (hne : G ≠ {v}) : ∃ x ∈ intrinsicInterior ℝ G, x ∈ Q := by
  have hGc := (hP.of_isFace hG).convex
  obtain ⟨w, hw, hwG, hwv⟩ : ∃ w ∈ P.extremePoints ℝ, w ∈ G ∧ w ≠ v := by
    by_contra! hcon
    exact hne (Subset.antisymm ((face_subset_iff hP hG ((isFace_singleton_iff hP).2 h.1)).2 hcon)
      (singleton_subset_iff.2 hv))
  obtain ⟨z, hz⟩ := (show G.Nonempty from ⟨v, hv⟩).intrinsicInterior hGc
  obtain ⟨-, l, c, hc, hlt, rfl⟩ := h
  -- points of the relative interior close to a vertex
  have key : ∀ (u : E), u ∈ G → ∀ U : Set ℝ, IsOpen U → l u ∈ U →
      ∃ p ∈ intrinsicInterior ℝ G, l p ∈ U := by
    intro u hu U hU hlu
    have h1 : Tendsto (fun t : ℝ => l (AffineMap.lineMap z u t)) (𝓝[<] 1) (𝓝 (l u)) := by
      have h2 : Continuous fun t : ℝ => l (AffineMap.lineMap z u t) :=
        l.continuous.comp AffineMap.lineMap_continuous
      have h3 := h2.tendsto 1
      rw [AffineMap.lineMap_apply_one] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0, ht1⟩ := ((h1.eventually (hU.mem_nhds hlu)).and
      (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
    exact ⟨_, mem_intrinsicInterior_of_mem_openSegment hGc hz hu
      (lineMap_mem_openSegment ht0 ht1), ht⟩
  obtain ⟨p, hp, hpc⟩ := key v hv (Ioi c) isOpen_Ioi hc
  obtain ⟨q, hq, hqc⟩ := key w hwG (Iio c) isOpen_Iio (hlt w hw hwv)
  have hpc : c < l p := hpc
  have hqc : l q < c := hqc
  have h2 : 0 < l p - l q := by linarith
  have h3 : AffineMap.lineMap p q ((l p - c) / (l p - l q)) ∈ intrinsicInterior ℝ G :=
    mem_intrinsicInterior_of_mem_openSegment hGc hp (intrinsicInterior_subset hq)
      (lineMap_mem_openSegment (by apply div_pos <;> linarith) (by rw [div_lt_one h2]; linarith))
  refine ⟨_, h3, hG.subset (intrinsicInterior_subset h3), ?_⟩
  rw [AffineMap.lineMap_apply_module', map_add, map_smul, map_sub, smul_eq_mul]
  field_simp
  ring

/-- Inclusions between the faces that contain `v` can be seen in the vertex figure. -/
theorem subset_of_inter_subset (hP : IsPolytope P) (h : IsVertexFigure P v Q)
    (hG : IsFace P G) (hv : v ∈ G) (hH : IsFace P H) (hvH : v ∈ H) (hGH : G ∩ Q ⊆ H) :
    G ⊆ H := by
  by_cases hne : G = {v}
  · rw [hne]
    exact singleton_subset_iff.2 hvH
  · obtain ⟨x, hx, hxQ⟩ := h.exists_mem_intrinsicInterior hP hG hv hne
    exact Polytope.subset_of_isFace_of_mem_intrinsicInterior hH hG.subset
      (hGH ⟨intrinsicInterior_subset hx, hxQ⟩) hx

/-- Every face of the vertex figure comes from a face that contains `v`. -/
theorem exists_isFace (hP : IsPolytope P) (h : IsVertexFigure P v Q) (hK : IsFace Q K) :
    ∃ G, IsFace P G ∧ v ∈ G ∧ K = G ∩ Q := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · refine ⟨{v}, (isFace_singleton_iff hP).2 h.1, rfl, ?_⟩
    rw [singleton_inter_eq_empty.2 h.notMem]
  · obtain ⟨hv, l, c, hc, hlt, rfl⟩ := h
    let A : AffineSubspace ℝ E := (AffineSubspace.mk' c ⊥).comap l.toLinearMap.toAffineMap
    have hA : ∀ x, x ∈ A ↔ l x = c := fun x => by simp [A, sub_eq_zero]
    have hPA : {x ∈ P | l x = c} = P ∩ A := ext fun x => and_congr_right fun _ => (hA x).symm
    rw [hPA] at hK ⊢
    obtain ⟨G, hG, ⟨x, hx, hxA⟩, rfl⟩ := exists_isFace_inter_affineSubspace hP hK hne
    refine ⟨G, hG, ?_, ?_⟩
    · by_contra hvG
      have h1 : G ⊆ {x | l x < c} := by
        rw [hG.eq_convexHull_extremePoints hP]
        exact convexHull_min (fun w hw => hlt w hw.1 fun h => hvG (h ▸ hw.2))
          (convex_halfSpace_lt l.toLinearMap.isLinear c)
      exact (h1 (intrinsicInterior_subset hx)).ne ((hA x).1 hxA)
    · rw [← inter_assoc, inter_eq_left.2 hG.subset]

omit [FiniteDimensional ℝ E] in
/-- A face that contains `v` is spanned by `v` and its section with the vertex figure. -/
theorem affineSpan_insert_inter (hP : IsPolytope P) (h : IsVertexFigure P v Q)
    (hG : IsFace P G) (hv : v ∈ G) : affineSpan ℝ (insert v (G ∩ Q)) = affineSpan ℝ G := by
  refine le_antisymm (affineSpan_mono ℝ (insert_subset hv inter_subset_left)) (affineSpan_le.2 ?_)
  conv_lhs => rw [hG.eq_convexHull_extremePoints hP]
  refine convexHull_min (fun w hw => ?_) (AffineSubspace.convex _)
  have hvS := subset_affineSpan ℝ (insert v (G ∩ Q)) (mem_insert v _)
  by_cases hwv : w = v
  · exact hwv ▸ hvS
  obtain ⟨x, hxQ, hx⟩ := h.exists_mem_openSegment hP.convex hw.1 hwv
  have hxG := (hP.of_isFace hG).convex.segment_subset hv hw.2 (openSegment_subset_segment ℝ v w hx)
  have hxS := subset_affineSpan ℝ (insert v (G ∩ Q)) (mem_insert_of_mem v ⟨hxG, hxQ⟩)
  rw [openSegment_eq_image_lineMap] at hx
  obtain ⟨t, ⟨ht, -⟩, rfl⟩ := hx
  have h1 := AffineMap.lineMap_mem t⁻¹ hvS hxS
  rwa [AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ ht.ne', AffineMap.lineMap_apply_one] at h1

end IsVertexFigure

/-- **Existence of vertex figures.** -/
theorem exists_isVertexFigure (hP : IsPolytope P) (hv : v ∈ P.extremePoints ℝ) :
    ∃ Q, IsVertexFigure P v Q := by
  obtain ⟨l, hl⟩ := exists_strict_max hP hv
  have h1 : ∀ᶠ c in 𝓝[<] (l v), ∀ w ∈ P.extremePoints ℝ, w ≠ v → l w < c := by
    rw [hP.extremePoints_finite.eventually_all]
    intro w hw
    by_cases hwv : w = v
    · exact .of_forall fun _ h => absurd hwv h
    · filter_upwards [Ioo_mem_nhdsLT (hl w hw.1 hwv)] with c hc _ using hc.1
  obtain ⟨c, hc, hcv⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨_, hv, l, c, hcv, hc, rfl⟩

/-! ### The faces of a face figure -/

/-- An affine subspace through a relative interior point of `F` that is complementary to `F` meets
the relative interior of every face that contains `F`. -/
theorem nonempty_intrinsicInterior_inter {B : AffineSubspace ℝ E} {y : E} (hG : Convex ℝ G)
    (hFG : F ⊆ G) (hy : y ∈ intrinsicInterior ℝ F) (hyB : y ∈ B)
    (hB : vectorSpan ℝ G ≤ B.direction ⊔ vectorSpan ℝ F) :
    (intrinsicInterior ℝ G ∩ B).Nonempty := by
  have hyG := hFG (intrinsicInterior_subset hy)
  obtain ⟨z, hz⟩ := (show G.Nonempty from ⟨y, hyG⟩).intrinsicInterior hG
  obtain ⟨b, hb, f, hf, hbf⟩ :=
    Submodule.mem_sup.1 (hB (vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hz) hyG))
  have hf' : -f ∈ (affineSpan ℝ F).direction := by
    rw [direction_affineSpan]
    exact neg_mem hf
  obtain ⟨δ, hδ, hδ0⟩ :=
    (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hy hf').filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hδ0 : (0 : ℝ) < δ := hδ0
  have h1 : (1 : ℝ) + δ ≠ 0 := by positivity
  have hzy : z = y + (b + f) := by
    rw [hbf, vsub_eq_sub, add_sub_cancel]
  refine ⟨y + (δ / (1 + δ)) • b, mem_intrinsicInterior_of_mem_openSegment hG hz (hFG hδ)
    ⟨δ / (1 + δ), 1 / (1 + δ), by positivity, by positivity, by field_simp; ring, ?_⟩, ?_⟩
  · rw [hzy]
    match_scalars <;> field_simp <;> ring
  · rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction (B.direction.smul_mem _ hb) hyB

namespace IsFaceFigure

theorem isPolytope (hP : IsPolytope P) (h : IsFaceFigure P F Q) : IsPolytope Q := by
  obtain ⟨-, y, -, B, -, -, -, hQ⟩ := h
  exact hQ.isPolytope (isPolytope_inter_affineSubspace hP B)

omit [FiniteDimensional ℝ E] in
theorem isFace_inter (h : IsFaceFigure P F Q) (hG : IsFace P G) : IsFace Q (G ∩ Q) :=
  IsExposed.inter_of_subset hG h.subset

/-- Inclusions between the faces that contain `F` can be seen in the face figure at `F`. -/
theorem subset_of_inter_subset (hP : IsPolytope P) (h : IsFaceFigure P F Q)
    (hG : IsFace P G) (hFG : F ⊆ G) (hH : IsFace P H) (hFH : F ⊆ H) (hGH : G ∩ Q ⊆ H) :
    G ⊆ H := by
  obtain ⟨-, y, hy, B, hyB, -, hB, hQ⟩ := h
  have hyF := intrinsicInterior_subset hy
  refine subset_of_inter_affineSubspace_subset hG.subset (nonempty_intrinsicInterior_inter
    (hP.of_isFace hG).convex hFG hy hyB ((vectorSpan_mono ℝ hG.subset).trans hB)) hH
    (Subset.trans ?_ (inter_subset_left (t := (B : Set E))))
  refine hQ.subset_of_inter_subset (isPolytope_inter_affineSubspace hP B)
    (isFace_inter_affineSubspace hG B) ⟨hFG hyF, hyB⟩ (isFace_inter_affineSubspace hH B)
    ⟨hFH hyF, hyB⟩ fun x hx => ⟨hGH ⟨hx.1.1, hx.2⟩, hx.1.2⟩

/-- Every face of the face figure at `F` comes from a face that contains `F`. -/
theorem exists_isFace (hP : IsPolytope P) (h : IsFaceFigure P F Q) (hK : IsFace Q K) :
    ∃ G, IsFace P G ∧ F ⊆ G ∧ K = G ∩ Q := by
  obtain ⟨hF, y, hy, B, hyB, -, hB, hQ⟩ := h
  obtain ⟨H, hH, hyH, rfl⟩ := hQ.exists_isFace (isPolytope_inter_affineSubspace hP B) hK
  obtain ⟨G, hG, -, rfl⟩ := exists_isFace_inter_affineSubspace hP hH ⟨y, hyH⟩
  refine ⟨G, hG, Polytope.subset_of_isFace_of_mem_intrinsicInterior hG hF.subset hyH.1 hy, ?_⟩
  rw [inter_assoc, inter_eq_right.2 fun x hx => (hQ.subset hx).2]

/-- A face that contains `F` is spanned by `F` and its section with the face figure. -/
theorem affineSpan_union_inter (hP : IsPolytope P) (h : IsFaceFigure P F Q)
    (hG : IsFace P G) (hFG : F ⊆ G) : affineSpan ℝ (F ∪ G ∩ Q) = affineSpan ℝ G := by
  refine le_antisymm (affineSpan_mono ℝ (union_subset hFG inter_subset_left)) (affineSpan_le.2 ?_)
  obtain ⟨hF, y, hy, B, hyB, -, hB, hQ⟩ := h
  have hyF := intrinsicInterior_subset hy
  have hGB := (vectorSpan_mono ℝ hG.subset).trans hB
  have h1 := hQ.affineSpan_insert_inter (isPolytope_inter_affineSubspace hP B)
    (isFace_inter_affineSubspace hG B) ⟨hFG hyF, hyB⟩
  rw [affineSpan_inter_affineSubspace (nonempty_intrinsicInterior_inter
    (hP.of_isFace hG).convex hFG hy hyB hGB)] at h1
  have h2 : affineSpan ℝ G ⊓ B ≤ affineSpan ℝ (F ∪ G ∩ Q) := by
    rw [← h1]
    exact affineSpan_mono ℝ (insert_subset (Or.inl hyF) fun x hx => Or.inr ⟨hx.1.1, hx.2⟩)
  intro z hz
  obtain ⟨b, hb, f, hf, hbf⟩ :=
    Submodule.mem_sup.1 (hGB (vsub_mem_vectorSpan ℝ hz (hFG hyF)))
  have hf1 : f ∈ (affineSpan ℝ (F ∪ G ∩ Q)).direction := by
    rw [direction_affineSpan]
    exact vectorSpan_mono ℝ subset_union_left hf
  have hf2 : f ∈ (affineSpan ℝ G).direction := by
    rw [direction_affineSpan]
    exact vectorSpan_mono ℝ hFG hf
  have hz' : z = f +ᵥ (b +ᵥ y) := by
    rw [vadd_vadd, add_comm f b, hbf, vsub_vadd]
  rw [hz']
  refine AffineSubspace.vadd_mem_of_mem_direction hf1 (h2 ⟨?_, ?_⟩)
  · have h3 := AffineSubspace.vadd_mem_of_mem_direction (neg_mem hf2) (subset_affineSpan ℝ G hz)
    rwa [hz', vadd_vadd, neg_add_cancel, zero_vadd] at h3
  · exact AffineSubspace.vadd_mem_of_mem_direction hb hyB

/-- **The face lattice of a face figure** (G. M. Ziegler, *Lectures on Polytopes*, Proposition 2.4
for a vertex, Exercise 2.9 in general): the faces of `P` that contain `F` correspond to the faces
of a face figure `Q` of `P` at `F`. The isomorphism maps `G` to `G ∩ Q`. -/
noncomputable def orderIso (hP : IsPolytope P) {F : FaceLattice P} (h : IsFaceFigure P F.1 Q) :
    Set.Ici F ≃o FaceLattice Q :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun G : Set.Ici F => (⟨G.1.1 ∩ Q, h.isFace_inter G.1.2⟩ : FaceLattice Q))
    fun G H => ⟨fun hGH => h.subset_of_inter_subset hP G.1.2 G.2 H.1.2 H.2
      (Subset.trans hGH inter_subset_left), fun hGH => inter_subset_inter_left _ hGH⟩) fun K => by
    obtain ⟨G, hG, hFG, hK⟩ := h.exists_isFace hP K.2
    exact ⟨⟨⟨G, hG⟩, hFG⟩, Subtype.ext hK.symm⟩

@[simp] theorem coe_orderIso (hP : IsPolytope P) {F : FaceLattice P} (h : IsFaceFigure P F.1 Q)
    (G : Set.Ici F) : (h.orderIso hP G).1 = G.1.1 ∩ Q := rfl

/-- The inverse of the isomorphism maps a face `K` of the face figure to `P ∩ aff (F ∪ K)`. -/
theorem coe_orderIso_symm (hP : IsPolytope P) {F : FaceLattice P} (h : IsFaceFigure P F.1 Q)
    (K : FaceLattice Q) :
    ((h.orderIso hP).symm K).1.1 = P ∩ (affineSpan ℝ (F.1 ∪ K.1) : Set E) := by
  obtain ⟨G, rfl⟩ := (h.orderIso hP).surjective K
  rw [OrderIso.symm_apply_apply, coe_orderIso, h.affineSpan_union_inter hP G.1.2 G.2,
    inter_affineSpan_eq G.1.2]

end IsFaceFigure

/-! ### Ranks and dimensions -/

/-- If the interval above the face `F` of `P` is isomorphic to the face lattice of a polytope `Q`,
then the ranks of the corresponding faces differ by the rank of `F`. -/
theorem faceRank_add_of_orderIso_Ici {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {Q : Set E'} (hP : IsPolytope P) (hQ : IsPolytope Q)
    {F : FaceLattice P} (e : Set.Ici F ≃o FaceLattice Q) (G : Set.Ici F) :
    faceRank F.1 + faceRank (e G).1 = faceRank G.1.1 := by
  refine (faceRank_eq_add_of_covBy hP (fun G => faceRank (e G).1) ?_ (fun G H h => ?_) G).symm
  · simp only [e.map_bot]
    exact faceRank_empty
  · exact faceRank_covBy hQ ((apply_covBy_apply_iff e).2 h)

/-- If the interval above the nonempty face `F` of `P` is isomorphic to the face lattice of a
nonempty polytope `Q`, then `dim F + dim Q + 1 = dim P`. -/
theorem affineDim_add_of_orderIso_Ici {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {Q : Set E'} (hP : IsPolytope P) (hQ : IsPolytope Q)
    {F : FaceLattice P} (e : Set.Ici F ≃o FaceLattice Q) (hF : F.1.Nonempty) (hne : Q.Nonempty) :
    affineDim F.1 + affineDim Q + 1 = affineDim P := by
  have h := faceRank_add_of_orderIso_Ici hP hQ e ⊤
  rw [e.map_top] at h
  change faceRank F.1 + faceRank Q = faceRank P at h
  rw [faceRank_of_nonempty hF, faceRank_of_nonempty hne,
    faceRank_of_nonempty (hF.mono F.2.subset)] at h
  omega

namespace IsFaceFigure

/-- The rank of the face `G ∩ Q` of the face figure `Q` at `F`. -/
theorem faceRank_inter (hP : IsPolytope P) (h : IsFaceFigure P F Q) (hG : IsFace P G)
    (hFG : F ⊆ G) : faceRank F + faceRank (G ∩ Q) = faceRank G :=
  faceRank_add_of_orderIso_Ici hP (h.isPolytope hP)
    (IsFaceFigure.orderIso hP (F := ⟨F, h.isFace⟩) h) ⟨⟨G, hG⟩, hFG⟩

theorem faceRank_add (hP : IsPolytope P) (h : IsFaceFigure P F Q) :
    faceRank F + faceRank Q = faceRank P := by
  have h1 := h.faceRank_inter hP (Convex.isFace_self P) h.isFace.subset
  rwa [inter_eq_right.2 h.subset] at h1

/-- A face figure at `F` is empty only if `F = P`. -/
theorem nonempty_iff (hP : IsPolytope P) (h : IsFaceFigure P F Q) : Q.Nonempty ↔ F ≠ P := by
  have h1 := h.faceRank_add hP
  rw [nonempty_iff_ne_empty, not_iff_not, ← faceRank_eq_zero_iff]
  constructor
  · intro h0
    by_contra hne
    have := faceRank_lt hP (F := (⟨F, h.isFace⟩ : FaceLattice P)) (G := ⊤)
      (lt_of_le_of_ne h.isFace.subset fun h => hne (congrArg Subtype.val h))
    change faceRank F < faceRank P at this
    omega
  · rintro rfl
    omega

/-- **The dimension of a face figure** at a proper face `F` is `dim P - dim F - 1`. -/
theorem affineDim_add (hP : IsPolytope P) (h : IsFaceFigure P F Q) (hFP : F ≠ P) :
    affineDim F + affineDim Q + 1 = affineDim P := by
  have h1 := h.faceRank_add hP
  rw [faceRank_of_nonempty h.nonempty, faceRank_of_nonempty ((h.nonempty_iff hP).2 hFP),
    faceRank_of_nonempty (h.nonempty.mono h.isFace.subset)] at h1
  omega

/-- **The combinatorial type of a face figure does not depend on the choices.** -/
theorem nonempty_orderIso (hP : IsPolytope P) (h : IsFaceFigure P F Q)
    (h' : IsFaceFigure P F Q') : Nonempty (FaceLattice Q ≃o FaceLattice Q') :=
  ⟨(IsFaceFigure.orderIso hP (F := ⟨F, h.isFace⟩) h).symm.trans
    (IsFaceFigure.orderIso hP (F := ⟨F, h.isFace⟩) h')⟩

end IsFaceFigure

/-- **Existence of face figures** at every nonempty face. -/
theorem exists_isFaceFigure (hP : IsPolytope P) (hF : IsFace P F) (hne : F.Nonempty) :
    ∃ Q, IsFaceFigure P F Q := by
  obtain ⟨y, hy⟩ := hne.intrinsicInterior (hP.of_isFace hF).convex
  have hyF := intrinsicInterior_subset hy
  obtain ⟨W, hW⟩ := (vectorSpan ℝ F).exists_isCompl
  let B := AffineSubspace.mk' y W
  have hyB : y ∈ B := AffineSubspace.self_mem_mk' y W
  have hB : B.direction = W := AffineSubspace.direction_mk' y W
  have hv : y ∈ (P ∩ B).extremePoints ℝ := by
    rw [← isFace_singleton_iff (isPolytope_inter_affineSubspace hP B)]
    convert isFace_inter_affineSubspace hF B using 1
    refine Subset.antisymm (singleton_subset_iff.2 ⟨hyF, hyB⟩) fun x hx => ?_
    have h1 : x -ᵥ y ∈ W := hB ▸ AffineSubspace.vsub_mem_direction hx.2 hyB
    exact vsub_eq_zero_iff_eq.1
      (Submodule.disjoint_def.1 hW.disjoint _ (vsub_mem_vectorSpan ℝ hx.1 hyF) h1)
  obtain ⟨Q, hQ⟩ := exists_isVertexFigure (isPolytope_inter_affineSubspace hP B) hv
  refine ⟨Q, hF, y, hy, B, hyB, hB ▸ hW.disjoint.symm, ?_, hQ⟩
  rw [hB, sup_comm, hW.sup_eq_top]
  exact le_top

end TopComb.Polytopes
