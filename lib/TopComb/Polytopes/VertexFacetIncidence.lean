module

public import TopComb.Polytopes.Facets

/-!
# Isomorphisms of face lattices and the incidences of vertices with facets

An isomorphism between the face lattices of two polytopes preserves the dimensions of the faces, so
it maps vertices to vertices and facets to facets. It is determined by the bijection of the
vertices, and the vertex sets of the facets determine the face lattice.

* `TopComb.Polytopes.faceRank_orderIso`, `affineDim_orderIso`, `isFacet_orderIso_iff`: an
  isomorphism of face lattices preserves dimensions and facets.
* `faceVertexSets P`, `facetVertexSets P`: the sets of vertices of the faces, and of the facets.
* `mem_faceVertexSets_iff`: **a set of vertices is the vertex set of a face if and only if it is
  empty or an intersection of vertex sets of facets**.
* `exists_vertexEquiv`: the bijection of the vertices that belongs to an isomorphism.
* `nonempty_orderIso_iff_faceVertexSets`, `nonempty_orderIso_iff_facetVertexSets`: **the face
  lattices are isomorphic if and only if there is a bijection of the vertices that respects the
  vertex sets of all faces, or only those of the facets**.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 2.2.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {P F : Set E} {Q : Set E'}

/-! ### Dimensions -/

/-- **An isomorphism of face lattices preserves the rank.** -/
theorem faceRank_orderIso (hP : IsPolytope P) (hQ : IsPolytope Q)
    (e : FaceLattice P ≃o FaceLattice Q) (F : FaceLattice P) : faceRank (e F).1 = faceRank F.1 := by
  have := Fact.mk hP
  induction hn : faceRank F.1 generalizing F with
  | zero =>
    have h : F = ⊥ := Subtype.ext (faceRank_eq_zero_iff.1 hn)
    rw [h, e.map_bot]
    exact faceRank_empty
  | succ n ih =>
    have hF : ⊥ < F := bot_lt_iff_ne_bot.2 fun h => by
      rw [h] at hn
      exact absurd (hn.symm.trans faceRank_empty) n.succ_ne_zero
    obtain ⟨G, -, hG⟩ := exists_le_covBy_of_lt hF
    have h1 := faceRank_covBy hP hG
    rw [faceRank_covBy hQ ((apply_covBy_apply_iff e).2 hG), ih G (by omega)]

/-- Polytopes with isomorphic face lattices have the same dimension. -/
theorem affineDim_eq_of_orderIso (hP : IsPolytope P) (hQ : IsPolytope Q)
    (e : FaceLattice P ≃o FaceLattice Q) : affineDim P = affineDim Q := by
  have h := faceRank_orderIso hP hQ e ⊤
  rw [e.map_top] at h
  change faceRank Q = faceRank P at h
  rcases P.eq_empty_or_nonempty with rfl | hP'
  · rw [faceRank_empty, faceRank_eq_zero_iff] at h
    subst h
    simp
  · have hQ' : Q.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      rw [faceRank_empty, faceRank_of_nonempty hP'] at h
      omega
    rw [faceRank_of_nonempty hP', faceRank_of_nonempty hQ'] at h
    omega

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
theorem nonempty_orderIso_iff (e : FaceLattice P ≃o FaceLattice Q) (F : FaceLattice P) :
    (e F).1.Nonempty ↔ F.1.Nonempty := by
  rw [← FaceLattice.ne_bot_iff, ← FaceLattice.ne_bot_iff, Ne, Ne, map_eq_bot_iff e]

/-- An isomorphism of face lattices preserves the dimensions of the nonempty faces. -/
theorem affineDim_orderIso (hP : IsPolytope P) (hQ : IsPolytope Q)
    (e : FaceLattice P ≃o FaceLattice Q) (F : FaceLattice P) (hF : F.1.Nonempty) :
    affineDim (e F).1 = affineDim F.1 := by
  have h := faceRank_orderIso hP hQ e F
  rw [faceRank_of_nonempty hF, faceRank_of_nonempty ((nonempty_orderIso_iff e F).2 hF)] at h
  omega

/-- An isomorphism of face lattices maps facets to facets. -/
theorem isFacet_orderIso_iff (hP : IsPolytope P) (hQ : IsPolytope Q)
    (e : FaceLattice P ≃o FaceLattice Q) (F : FaceLattice P) :
    IsFacet Q (e F).1 ↔ IsFacet P F.1 := by
  have h1 : (e F).1 ≠ Q ↔ F.1 ≠ P := by
    have : e F = ⊤ ↔ F = ⊤ := map_eq_top_iff e
    rw [Subtype.ext_iff, Subtype.ext_iff] at this
    exact not_congr this
  rw [isFacet_iff, isFacet_iff, nonempty_orderIso_iff, h1]
  refine and_congr (iff_of_true (e F).2 F.2)
    (and_congr_right fun hne => and_congr_right fun _ => ?_)
  rw [affineDim_orderIso hP hQ e F hne, affineDim_eq_of_orderIso hP hQ e]

/-! ### The vertex sets of the faces -/

omit [FiniteDimensional ℝ E] in
variable (P) in
/-- The vertex sets of the faces of `P`; the empty face is included. -/
def faceVertexSets : Set (Set (P.extremePoints ℝ)) :=
  {S | ∃ F, IsFace P F ∧ S = Subtype.val ⁻¹' F}

variable (P) in
/-- The vertex sets of the facets of `P`. -/
def facetVertexSets : Set (Set (P.extremePoints ℝ)) :=
  {S | ∃ H, IsFacet P H ∧ S = Subtype.val ⁻¹' H}

omit [FiniteDimensional ℝ E] in
/-- A face is determined by its vertex set. -/
theorem eq_of_preimage_eq (hP : IsPolytope P) {F G : Set E} (hF : IsFace P F) (hG : IsFace P G)
    (h : (Subtype.val ⁻¹' F : Set (P.extremePoints ℝ)) = Subtype.val ⁻¹' G) : F = G := by
  have h' : ∀ v : P.extremePoints ℝ, (v : E) ∈ F ↔ (v : E) ∈ G := fun v => Set.ext_iff.1 h v
  exact ((face_subset_iff hP hF hG).2 fun v hv => (h' ⟨v, hv⟩).1).antisymm
    ((face_subset_iff hP hG hF).2 fun v hv => (h' ⟨v, hv⟩).2)

/-- **The vertex sets of the faces in terms of the facets**: a set of vertices is the vertex set of
a face if and only if it is empty or an intersection of vertex sets of facets. The intersection of
the empty family is the set of all vertices. -/
theorem mem_faceVertexSets_iff (hP : IsPolytope P) {S : Set (P.extremePoints ℝ)} :
    S ∈ faceVertexSets P ↔ S = ∅ ∨ ∃ T ⊆ facetVertexSets P, S = ⋂₀ T := by
  constructor
  · rintro ⟨F, hF, rfl⟩
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl rfl
    · refine Or.inr ⟨{T | ∃ H, (IsFacet P H ∧ F ⊆ H) ∧ T = Subtype.val ⁻¹' H},
        fun T ⟨H, hH, h⟩ => ⟨H, hH.1, h⟩, ?_⟩
      ext v
      have h := Set.ext_iff.1 (eq_inter_facets_of_nonempty hP hF hne) v
      rw [mem_preimage, h]
      constructor
      · rintro ⟨-, hv⟩ _ ⟨H, hH, rfl⟩
        exact hv H hH
      · exact fun hv => ⟨v.2.1, fun H hH => hv _ ⟨H, hH, rfl⟩⟩
  · rintro (rfl | ⟨T, hT, rfl⟩)
    · exact ⟨∅, isFace_empty P, rfl⟩
    · refine ⟨P ∩ ⋂₀ {H | IsFacet P H ∧ Subtype.val ⁻¹' H ∈ T},
        isFace_sInter hP fun H hH => hH.1.1, ?_⟩
      ext v
      constructor
      · exact fun hv => ⟨v.2.1, fun H hH => hv _ hH.2⟩
      · rintro ⟨-, hv⟩ S hS
        obtain ⟨H, hH, rfl⟩ := hT hS
        exact hv H ⟨hH, hS⟩

/-- **The bijection of the vertices** that belongs to an isomorphism of face lattices. -/
theorem exists_vertexEquiv (hP : IsPolytope P) (hQ : IsPolytope Q)
    (e : FaceLattice P ≃o FaceLattice Q) :
    ∃ σ : P.extremePoints ℝ ≃ Q.extremePoints ℝ, ∀ (F : FaceLattice P) (v : P.extremePoints ℝ),
      ((σ v : E') ∈ (e F).1 ↔ (v : E) ∈ F.1) := by
  have key : ∀ v : P.extremePoints ℝ, ∃ w : Q.extremePoints ℝ,
      (e ⟨{(v : E)}, isFace_vertex hP v⟩).1 = {(w : E')} := fun v => by
    obtain ⟨w, hw, h⟩ := (isAtom_iff hQ).1 ((e.isAtom_iff _).2
      ((isAtom_iff hP (F := ⟨{(v : E)}, isFace_vertex hP v⟩)).2 ⟨v, v.2, rfl⟩))
    exact ⟨⟨w, hw⟩, h⟩
  choose σ hσ using key
  have hmem : ∀ (F : FaceLattice P) (v : P.extremePoints ℝ),
      ((σ v : E') ∈ (e F).1 ↔ (v : E) ∈ F.1) := fun F v => by
    rw [← singleton_subset_iff, ← hσ, ← singleton_subset_iff]
    exact e.le_iff_le
  refine ⟨Equiv.ofBijective σ ⟨fun v w h => ?_, fun w => ?_⟩, hmem⟩
  · have h1 := (hmem ⟨{(w : E)}, isFace_vertex hP w⟩ v).1 (by rw [h, hσ]; rfl)
    exact Subtype.ext h1
  · obtain ⟨v, hv, h⟩ := (isAtom_iff hP).1
      ((e.symm.isAtom_iff _).2
        ((isAtom_iff hQ (F := ⟨{(w : E')}, isFace_vertex hQ w⟩)).2 ⟨w, w.2, rfl⟩))
    refine ⟨⟨v, hv⟩, Subtype.ext ?_⟩
    have h1 := (hmem (e.symm ⟨{(w : E')}, isFace_vertex hQ w⟩) ⟨v, hv⟩).2 (by rw [h]; rfl)
    rwa [e.apply_symm_apply] at h1

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A bijection of the vertices that respects the vertex sets of the faces extends to an isomorphism
of the face lattices. -/
theorem exists_orderIso_of_vertexEquiv (hP : IsPolytope P) (hQ : IsPolytope Q)
    (σ : P.extremePoints ℝ ≃ Q.extremePoints ℝ)
    (h : ∀ S, S ∈ faceVertexSets P ↔ σ '' S ∈ faceVertexSets Q) :
    ∃ e : FaceLattice P ≃o FaceLattice Q, ∀ (F : FaceLattice P) (v : P.extremePoints ℝ),
      ((σ v : E') ∈ (e F).1 ↔ (v : E) ∈ F.1) := by
  have h1 : ∀ F : FaceLattice P, ∃ G : FaceLattice Q, ∀ v : P.extremePoints ℝ,
      ((σ v : E') ∈ G.1 ↔ (v : E) ∈ F.1) := fun F => by
    obtain ⟨G, hG, hFG⟩ := (h _).1 ⟨F.1, F.2, rfl⟩
    refine ⟨⟨G, hG⟩, fun v => ?_⟩
    rw [← mem_preimage, ← hFG, σ.injective.mem_set_image, mem_preimage]
  have h2 : ∀ G : FaceLattice Q, ∃ F : FaceLattice P, ∀ v : P.extremePoints ℝ,
      ((σ v : E') ∈ G.1 ↔ (v : E) ∈ F.1) := fun G => by
    obtain ⟨F, hF, hFG⟩ := (h (σ ⁻¹' (Subtype.val ⁻¹' G.1))).2
      (by rw [σ.surjective.image_preimage]; exact ⟨G.1, G.2, rfl⟩)
    exact ⟨⟨F, hF⟩, fun v => Set.ext_iff.1 hFG v⟩
  choose φ hφ using h1
  choose ψ hψ using h2
  have hle : ∀ F F', φ F ≤ φ F' ↔ F ≤ F' := by
    intro F F'
    change (φ F).1 ⊆ (φ F').1 ↔ F.1 ⊆ F'.1
    rw [face_subset_iff hQ (φ F).2 (φ F').2, face_subset_iff hP F.2 F'.2]
    constructor
    · exact fun h v hv hvF => (hφ F' ⟨v, hv⟩).1 (h _ (σ ⟨v, hv⟩).2 ((hφ F ⟨v, hv⟩).2 hvF))
    · intro h w hw hwF
      obtain ⟨v, hv⟩ := σ.surjective ⟨w, hw⟩
      have hv' : ((σ v : Q.extremePoints ℝ) : E') = w := congrArg Subtype.val hv
      rw [← hv'] at hwF ⊢
      exact (hφ F' v).2 (h v v.2 ((hφ F v).1 hwF))
  have hsurj : Function.Surjective φ := fun G => ⟨ψ G, Subtype.ext <| by
    refine eq_of_preimage_eq hQ (φ (ψ G)).2 G.2 (Set.ext fun w => ?_)
    obtain ⟨v, rfl⟩ := σ.surjective w
    exact (hφ _ v).trans (hψ G v).symm⟩
  have hinj : Function.Injective φ := fun F F' hFF =>
    ((hle F F').1 hFF.le).antisymm ((hle F' F).1 hFF.ge)
  exact ⟨⟨Equiv.ofBijective φ ⟨hinj, hsurj⟩, @fun F F' => hle F F'⟩, hφ⟩

/-- **Combinatorial equivalence by the vertex sets of the faces**: the face lattices of two
polytopes are isomorphic if and only if a bijection of the vertices respects the vertex sets of
faces. -/
theorem nonempty_orderIso_iff_faceVertexSets (hP : IsPolytope P) (hQ : IsPolytope Q) :
    Nonempty (FaceLattice P ≃o FaceLattice Q) ↔ ∃ σ : P.extremePoints ℝ ≃ Q.extremePoints ℝ,
      ∀ S, S ∈ faceVertexSets P ↔ σ '' S ∈ faceVertexSets Q := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨σ, hσ⟩ := exists_vertexEquiv hP hQ e
    refine ⟨σ, fun S => ⟨?_, ?_⟩⟩
    · rintro ⟨F, hF, rfl⟩
      refine ⟨(e ⟨F, hF⟩).1, (e ⟨F, hF⟩).2, ?_⟩
      ext w
      obtain ⟨v, rfl⟩ := σ.surjective w
      rw [σ.injective.mem_set_image]
      exact (hσ ⟨F, hF⟩ v).symm
    · rintro ⟨G, hG, h⟩
      refine ⟨(e.symm ⟨G, hG⟩).1, (e.symm ⟨G, hG⟩).2, ?_⟩
      ext v
      rw [mem_preimage, ← hσ, e.apply_symm_apply, ← σ.injective.mem_set_image, h]
      rfl
  · rintro ⟨σ, h⟩
    exact ⟨(exists_orderIso_of_vertexEquiv hP hQ σ h).choose⟩

/-- A bijection of the vertices that respects the vertex sets of the facets respects the vertex sets
of all faces. -/
theorem faceVertexSets_iff_of_facetVertexSets (hP : IsPolytope P) (hQ : IsPolytope Q)
    (σ : P.extremePoints ℝ ≃ Q.extremePoints ℝ)
    (h : ∀ S, S ∈ facetVertexSets P ↔ σ '' S ∈ facetVertexSets Q) (S : Set (P.extremePoints ℝ)) :
    S ∈ faceVertexSets P ↔ σ '' S ∈ faceVertexSets Q := by
  rw [mem_faceVertexSets_iff hP, mem_faceVertexSets_iff hQ, image_eq_empty]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨T, hT, rfl⟩
    refine ⟨image σ '' T, ?_, ?_⟩
    · rintro _ ⟨S, hS, rfl⟩
      exact (h S).1 (hT hS)
    · rw [sInter_eq_biInter, image_iInter₂ σ.bijective, sInter_image]
  · rintro ⟨T, hT, hS⟩
    refine ⟨image σ ⁻¹' T, fun S hS => (h S).2 (hT hS), ?_⟩
    apply σ.injective.image_injective
    rw [hS, sInter_eq_biInter (s := image σ ⁻¹' T), image_iInter₂ σ.bijective, ← sInter_image,
      image_preimage_eq _ σ.surjective.image_surjective]

/-- **Combinatorial equivalence by the vertices and facets**: the face lattices of two polytopes are
isomorphic if and only if a bijection of the vertices respects the vertex sets of facets
(G. M. Ziegler, *Lectures on Polytopes*, Section 2.2). -/
theorem nonempty_orderIso_iff_facetVertexSets (hP : IsPolytope P) (hQ : IsPolytope Q) :
    Nonempty (FaceLattice P ≃o FaceLattice Q) ↔ ∃ σ : P.extremePoints ℝ ≃ Q.extremePoints ℝ,
      ∀ S, S ∈ facetVertexSets P ↔ σ '' S ∈ facetVertexSets Q := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨σ, hσ⟩ := exists_vertexEquiv hP hQ e
    refine ⟨σ, fun S => ⟨?_, ?_⟩⟩
    · rintro ⟨H, hH, rfl⟩
      refine ⟨(e ⟨H, hH.1⟩).1, (isFacet_orderIso_iff hP hQ e _).2 hH, ?_⟩
      ext w
      obtain ⟨v, rfl⟩ := σ.surjective w
      rw [σ.injective.mem_set_image]
      exact (hσ ⟨H, hH.1⟩ v).symm
    · rintro ⟨G, hG, h⟩
      refine ⟨(e.symm ⟨G, hG.1⟩).1, (isFacet_orderIso_iff hQ hP e.symm _).2 hG, ?_⟩
      ext v
      rw [mem_preimage, ← hσ, e.apply_symm_apply, ← σ.injective.mem_set_image, h]
      rfl
  · rintro ⟨σ, h⟩
    exact (nonempty_orderIso_iff_faceVertexSets hP hQ).2
      ⟨σ, faceVertexSets_iff_of_facetVertexSets hP hQ σ h⟩

omit [FiniteDimensional ℝ E] in
/-- The number of facets is the number of vertex sets of facets. -/
theorem ncard_facetVertexSets (hP : IsPolytope P) :
    (facetVertexSets P).ncard = {H | IsFacet P H}.ncard := by
  have h : facetVertexSets P = (fun H => Subtype.val ⁻¹' H) '' {H | IsFacet P H} := by
    ext S
    exact ⟨fun ⟨H, hH, h⟩ => ⟨H, hH, h.symm⟩, fun ⟨H, hH, h⟩ => ⟨H, hH, h.symm⟩⟩
  rw [h]
  exact InjOn.ncard_image fun H (hH : IsFacet P H) H' (hH' : IsFacet P H') h =>
    eq_of_preimage_eq hP hH.1 hH'.1 h

end TopComb.Polytopes
