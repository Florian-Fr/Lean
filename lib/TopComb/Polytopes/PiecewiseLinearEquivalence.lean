module

public import TopComb.Convex.RelativeInteriorHomeomorph
public import TopComb.Polytopes.CellwiseHomeomorphisms
public import TopComb.Polytopes.InteriorPoints
public import TopComb.Polytopes.VertexFacetIncidence

/-!
# Combinatorial equivalence and piecewise linear homeomorphisms

Two polytopes are combinatorially equivalent if their face lattices are isomorphic. This holds if
and only if there is a homeomorphism of the polytopes that maps faces to faces, and the
homeomorphism can then be chosen piecewise linear.

* `TopComb.Polytopes.faceComplex`: the nonempty faces of a polytope `P`, as a polyhedral complex
  with the underlying space `P`.
* `TopComb.Polytopes.exists_plEquiv_of_orderIso`: **every isomorphism of face lattices is induced by
  a piecewise linear homeomorphism**.
* `TopComb.Polytopes.exists_orderIso_of_equiv`: a bijection of `P` and `Q` that identifies the faces
  induces an isomorphism of the face lattices.
* `TopComb.Polytopes.isFace_image_of_forall_isFacet`: if the images of the facets are faces, then
  the images of all faces are faces.
* `TopComb.Polytopes.isFacet_image_iff_of_homeomorph`: if a homeomorphism maps every facet of `P`
  onto a face of `Q`, then it identifies the facets of `P` with the facets of `Q`.
* `TopComb.Polytopes.nonempty_orderIso_tfae`: **the equivalent forms of combinatorial equivalence**.
* `TopComb.Polytopes.nonempty_orderIso_iff_cells`: combinatorial equivalence is the isomorphism of
  the complexes of the nonempty faces.

A piecewise linear homeomorphism is a `TopComb.PLEquiv`: a homeomorphism `P ≃ₜ Q` such that both
directions are restrictions of maps that are piecewise linear (`TauCeti.IsPLOn`), that is, each
point has a neighborhood in the set that is covered by finitely many closed convex polyhedra on each
of which the map is affine.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 2.2.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

section Images

variable {E F : Type*} {P : Set E} {Q : Set F}

/-! ### Images under bijections of sets -/

/-- The image of a subset of `P` under a bijection of `P` and `Q` determines the subset. -/
theorem image_subset_image_iff_of_equiv (h : P ≃ Q) {G G' : Set E} (hG : G ⊆ P) :
    (fun x => (h x : F)) '' {x | x.1 ∈ G} ⊆ (fun x => (h x : F)) '' {x | x.1 ∈ G'} ↔ G ⊆ G' := by
  have hinj : Function.Injective fun x => (h x : F) := Subtype.val_injective.comp h.injective
  rw [image_subset_image_iff hinj]
  exact ⟨fun h' x hx => h' (show (⟨x, hG hx⟩ : P) ∈ {x | x.1 ∈ G} from hx), fun h' x hx => h' hx⟩

/-- The image of the whole set. -/
theorem image_self_of_equiv (h : P ≃ Q) : (fun x => (h x : F)) '' {x | x.1 ∈ P} = Q := by
  ext y
  exact ⟨by rintro ⟨x, -, rfl⟩; exact (h x).2, fun hy => ⟨h.symm ⟨y, hy⟩, (h.symm _).2, by simp⟩⟩

/-- Every subset of `Q` is the image of a subset of `P`. -/
theorem image_image_symm_of_equiv (h : P ≃ Q) {K : Set F} (hK : K ⊆ Q) :
    (fun x => (h x : F)) '' {x | x.1 ∈ (fun y => (h.symm y : E)) '' {y | y.1 ∈ K}} = K := by
  ext y
  constructor
  · rintro ⟨x, ⟨z, hz, hzx⟩, rfl⟩
    rw [← Subtype.ext hzx]
    simpa using hz
  · intro hy
    exact ⟨h.symm ⟨y, hK hy⟩, ⟨⟨y, hK hy⟩, hy, rfl⟩, by simp⟩

end Images

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Set E} {Q : Set F}

/-! ### Bijections that identify faces -/

/-- **A bijection that identifies the faces of `P` with the faces of `Q` induces an isomorphism of
the face lattices.** -/
theorem exists_orderIso_of_equiv (h : P ≃ Q)
    (hF : ∀ G ⊆ P, IsFace P G ↔ IsFace Q ((fun x => (h x : F)) '' {x | x.1 ∈ G})) :
    ∃ e : FaceLattice P ≃o FaceLattice Q, ∀ G : FaceLattice P,
      (e G).1 = (fun x => (h x : F)) '' {x | x.1 ∈ G.1} := by
  let f : FaceLattice P → FaceLattice Q := fun G => ⟨_, (hF G.1 G.2.subset).1 G.2⟩
  have hle : ∀ G H, f G ≤ f H ↔ G ≤ H := fun G H => image_subset_image_iff_of_equiv h G.2.subset
  have hinj : Function.Injective f := fun G H hGH =>
    ((hle G H).1 hGH.le).antisymm ((hle H G).1 hGH.ge)
  have hsurj : Function.Surjective f := fun K => by
    have h1 := image_image_symm_of_equiv h K.2.subset
    have h2 : (fun y => (h.symm y : E)) '' {y | y.1 ∈ K.1} ⊆ P := by
      rintro _ ⟨y, -, rfl⟩
      exact (h.symm y).2
    exact ⟨⟨_, (hF _ h2).2 (h1.symm ▸ K.2)⟩, Subtype.ext h1⟩
  exact ⟨⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun {G H} => hle G H⟩, fun _ => rfl⟩

variable [FiniteDimensional ℝ E]

/-- **If the images of the facets are faces, then the images of all faces are faces.** -/
theorem isFace_image_of_forall_isFacet (hP : IsPolytope P) (hQ : IsPolytope Q) (h : P ≃ Q)
    (hF : ∀ H, IsFacet P H → IsFace Q ((fun x => (h x : F)) '' {x | x.1 ∈ H})) {G : Set E}
    (hG : IsFace P G) : IsFace Q ((fun x => (h x : F)) '' {x | x.1 ∈ G}) := by
  rcases G.eq_empty_or_nonempty with rfl | hne
  · simpa using isFace_empty Q
  have h1 := isFace_sInter hQ
    (S := {K | ∃ H, (IsFacet P H ∧ G ⊆ H) ∧ K = (fun x => (h x : F)) '' {x | x.1 ∈ H}}) (by
      rintro _ ⟨H, hH, rfl⟩
      exact hF H hH.1)
  convert h1 using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(h x).2, ?_⟩
    rintro _ ⟨H, hH, rfl⟩
    exact ⟨x, hH.2 hx, rfl⟩
  · rintro ⟨hy, hyS⟩
    refine ⟨h.symm ⟨y, hy⟩, ?_, by simp⟩
    by_contra hcon
    obtain ⟨H, hH, hGH, hxH⟩ := exists_isFacet_notMem hP hG hne (h.symm ⟨y, hy⟩).2 hcon
    obtain ⟨x, hx, hxy⟩ := hyS _ ⟨H, ⟨hH, hGH⟩, rfl⟩
    have h2 : x = h.symm ⟨y, hy⟩ := h.eq_symm_apply.2 (Subtype.ext hxy)
    exact hxH (h2 ▸ hx)

variable [FiniteDimensional ℝ F]

/-- If a bijection identifies the facets, then it identifies the faces. -/
theorem isFace_iff_of_forall_isFacet_iff (hP : IsPolytope P) (hQ : IsPolytope Q) (h : P ≃ Q)
    (hF : ∀ H ⊆ P, IsFacet P H ↔ IsFacet Q ((fun x => (h x : F)) '' {x | x.1 ∈ H})) :
    ∀ G ⊆ P, IsFace P G ↔ IsFace Q ((fun x => (h x : F)) '' {x | x.1 ∈ G}) := by
  refine fun G hGP => ⟨isFace_image_of_forall_isFacet hP hQ h
    fun H hH => ((hF H hH.1.subset).1 hH).1, fun hG => ?_⟩
  have h1 := isFace_image_of_forall_isFacet hQ hP h.symm (fun K hK => by
    refine ((hF _ ?_).2 ((image_image_symm_of_equiv h hK.1.subset).symm ▸ hK)).1
    rintro _ ⟨y, -, rfl⟩
    exact (h.symm y).2) hG
  have h2 := image_image_symm_of_equiv h.symm (K := G) hGP
  rw [Equiv.symm_symm] at h2
  rwa [h2] at h1

/-! ### The complex of the faces -/

/-- The nonempty faces of a polytope form a polyhedral complex. -/
def faceComplex (hP : IsPolytope P) : GeometricPolyhedralComplex E where
  cells := {G | IsFace P G ∧ G.Nonempty}
  nonempty h := h.2
  isPolytope h := hP.of_isFace h.1
  mem_of_isFace h hG hne := ⟨h.1.trans hP hG, hne⟩
  isFace_inter h h' := isFace_of_subset (h.1.inter h'.1) h.1 inter_subset_left

theorem mem_cells_faceComplex (hP : IsPolytope P) {G : Set E} :
    G ∈ (faceComplex hP).cells ↔ IsFace P G ∧ G.Nonempty := Iff.rfl

/-- The underlying space of the complex of the faces of `P` is `P`. -/
theorem sUnion_cells_faceComplex (hP : IsPolytope P) : ⋃₀ (faceComplex hP).cells = P := by
  refine (sUnion_subset fun G (hG : IsFace P G ∧ G.Nonempty) => hG.1.subset).antisymm
    fun x hx => ?_
  exact ⟨P, ⟨isFace_self P, x, hx⟩, hx⟩

/-- An isomorphism of face lattices restricts to the nonempty faces. -/
def cellsOrderIso (hP : IsPolytope P) (hQ : IsPolytope Q) (e : FaceLattice P ≃o FaceLattice Q) :
    (faceComplex hP).cells ≃o (faceComplex hQ).cells where
  toFun G := ⟨(e ⟨G.1, G.2.1⟩).1, (e _).2, (nonempty_orderIso_iff e _).2 G.2.2⟩
  invFun G := ⟨(e.symm ⟨G.1, G.2.1⟩).1, (e.symm _).2, (nonempty_orderIso_iff e.symm _).2 G.2.2⟩
  left_inv G := Subtype.ext (by
    change (e.symm (e ⟨G.1, G.2.1⟩)).1 = G.1
    rw [e.symm_apply_apply])
  right_inv G := Subtype.ext (by
    change (e (e.symm ⟨G.1, G.2.1⟩)).1 = G.1
    rw [e.apply_symm_apply])
  map_rel_iff' {G H} := e.le_iff_le (x := ⟨G.1, G.2.1⟩) (y := ⟨H.1, H.2.1⟩)

/-! ### Homeomorphisms -/

/-- **A homeomorphism that maps every facet of `P` onto a face of `Q` identifies the facets.** The
relative boundary of `P` is mapped onto the relative boundary of `Q` by the invariance of domain, so
every facet of `Q` is the image of a facet of `P`. -/
theorem isFacet_image_iff_of_homeomorph (hP : IsPolytope P) (hQ : IsPolytope Q) (h : P ≃ₜ Q)
    (hF : ∀ H, IsFacet P H → IsFace Q ((fun x => (h x : F)) '' {x | x.1 ∈ H})) :
    ∀ H ⊆ P, IsFacet P H ↔ IsFacet Q ((fun x => (h x : F)) '' {x | x.1 ∈ H}) := by
  have hle : ∀ {G G' : Set E}, G ⊆ P →
      ((fun x => (h x : F)) '' {x | x.1 ∈ G} ⊆ (fun x => (h x : F)) '' {x | x.1 ∈ G'} ↔ G ⊆ G') :=
    fun hG => image_subset_image_iff_of_equiv h.toEquiv hG
  have hself : (fun x => (h x : F)) '' {x | x.1 ∈ P} = Q := image_self_of_equiv h.toEquiv
  have hne : ∀ H, IsFacet P H → (fun x => (h x : F)) '' {x | x.1 ∈ H} ≠ Q := fun H hH hHQ =>
    hH.2.2.1 (hH.1.subset.antisymm ((hle Subset.rfl).1 (hself.trans hHQ.symm).subset))
  -- every facet of `Q` is the image of a facet of `P`
  have hsurj : ∀ K, IsFacet Q K → ∃ H, IsFacet P H ∧ K = (fun x => (h x : F)) '' {x | x.1 ∈ H} := by
    intro K hK
    obtain ⟨y, hy⟩ := hK.2.1.intrinsicInterior (hQ.of_isFace hK.1).convex
    have hyK := intrinsicInterior_subset hy
    have hyQ := hK.1.subset hyK
    have hx : (h.symm ⟨y, hyQ⟩).1 ∉ intrinsicInterior ℝ P := fun hx => by
      have h1 := mem_intrinsicInterior_of_homeomorph hP.convex hQ.convex h hx
      rw [Homeomorph.apply_symm_apply] at h1
      exact hK.2.2.1 ((TopComb.mem_intrinsicInterior_iff hQ hyQ).1 h1 K hK.1 hyK)
    have hx' : (h.symm ⟨y, hyQ⟩).1 ∈ intrinsicFrontier ℝ P := by
      rw [← closure_sdiff_intrinsicInterior]
      exact ⟨subset_closure (h.symm ⟨y, hyQ⟩).2, hx⟩
    rw [intrinsicFrontier_eq_sUnion_facets hP] at hx'
    obtain ⟨H, hH, hxH⟩ := hx'
    refine ⟨H, hH, hK.eq_of_subset hQ (hF H hH) (hne H hH) ?_⟩
    exact Polytope.subset_of_isFace_of_mem_intrinsicInterior (hF H hH) hK.1.subset
      ⟨_, hxH, by simp⟩ hy
  intro H hHP
  constructor
  · intro hH
    have h1 : ((fun x => (h x : F)) '' {x | x.1 ∈ H}).Nonempty := by
      obtain ⟨x, hx⟩ := hH.2.1
      exact ⟨_, ⟨x, hHP hx⟩, hx, rfl⟩
    obtain ⟨K, hK, hHK⟩ := exists_isFacet_superset hQ (hF H hH) h1 (hne H hH)
    obtain ⟨H', hH', rfl⟩ := hsurj K hK
    rwa [hH.eq_of_subset hP hH'.1 hH'.2.2.1 ((hle hHP).1 hHK)]
  · intro hK
    obtain ⟨H', hH', h1⟩ := hsurj _ hK
    rwa [((hle hHP).1 h1.subset).antisymm ((hle hH'.1.subset).1 h1.superset)]

/-- **Every isomorphism of the face lattices of two polytopes is induced by a piecewise linear
homeomorphism** (G. M. Ziegler, *Lectures on Polytopes*, Section 2.2). -/
theorem exists_plEquiv_of_orderIso (hP : IsPolytope P) (hQ : IsPolytope Q)
    (e : FaceLattice P ≃o FaceLattice Q) :
    ∃ h : PLEquiv P Q, ∀ G : FaceLattice P,
      (fun x => (h.toHomeomorph x : F)) '' {x | x.1 ∈ G.1} = (e G).1 := by
  have hfin : (faceComplex hP).cells.Finite := hP.finite_faces.subset fun _ h => h.1
  have key : ∀ (X : Set E) (Y : Set F), X = P → Y = Q → (∃ h : PLEquiv X Y,
      ∀ G : (faceComplex hP).cells, (fun x => (h.toHomeomorph x : F)) '' {x | x.1 ∈ G.1} =
        (cellsOrderIso hP hQ e G).1) → ∃ h : PLEquiv P Q, ∀ G : (faceComplex hP).cells,
      (fun x => (h.toHomeomorph x : F)) '' {x | x.1 ∈ G.1} = (cellsOrderIso hP hQ e G).1 := by
    rintro _ _ rfl rfl h
    exact h
  obtain ⟨h, hh⟩ := key _ _ (sUnion_cells_faceComplex hP) (sUnion_cells_faceComplex hQ)
    (GeometricPolyhedralComplex.exists_plEquiv_of_orderIso hfin (cellsOrderIso hP hQ e))
  refine ⟨h, fun G => ?_⟩
  by_cases hG : G = ⊥
  · rw [hG, map_bot]
    simp
  · exact hh ⟨G.1, G.2, FaceLattice.ne_bot_iff.1 hG⟩

/-- **Combinatorial equivalence by homeomorphisms** (G. M. Ziegler, *Lectures on Polytopes*,
Section 2.2). For polytopes `P` and `Q` the following are equivalent: the face lattices are
isomorphic; there is a piecewise linear homeomorphism that identifies the faces; there is one that
identifies the facets; there is a homeomorphism that identifies the faces; there is a homeomorphism
that maps every facet of `P` onto a face of `Q`. -/
theorem nonempty_orderIso_tfae (hP : IsPolytope P) (hQ : IsPolytope Q) :
    [Nonempty (FaceLattice P ≃o FaceLattice Q),
      ∃ h : PLEquiv P Q, ∀ G ⊆ P,
        IsFace P G ↔ IsFace Q ((fun x => (h.toHomeomorph x : F)) '' {x | x.1 ∈ G}),
      ∃ h : PLEquiv P Q, ∀ H ⊆ P,
        IsFacet P H ↔ IsFacet Q ((fun x => (h.toHomeomorph x : F)) '' {x | x.1 ∈ H}),
      ∃ h : P ≃ₜ Q, ∀ G ⊆ P, IsFace P G ↔ IsFace Q ((fun x => (h x : F)) '' {x | x.1 ∈ G}),
      ∃ h : P ≃ₜ Q, ∀ H, IsFacet P H → IsFace Q ((fun x => (h x : F)) '' {x | x.1 ∈ H})].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨e⟩
    obtain ⟨h, hh⟩ := exists_plEquiv_of_orderIso hP hQ e
    refine ⟨h, fun G hG => ⟨fun h1 => hh ⟨G, h1⟩ ▸ (e ⟨G, h1⟩).2, fun h1 => ?_⟩⟩
    have h2 := hh (e.symm ⟨_, h1⟩)
    rw [e.apply_symm_apply] at h2
    have h3 : ∀ {G G' : Set E}, G ⊆ P → ((fun x => (h.toHomeomorph x : F)) '' {x | x.1 ∈ G} ⊆
        (fun x => (h.toHomeomorph x : F)) '' {x | x.1 ∈ G'} ↔ G ⊆ G') :=
      fun hG => image_subset_image_iff_of_equiv h.toHomeomorph.toEquiv hG
    rw [((h3 hG).1 h2.superset).antisymm ((h3 (e.symm ⟨_, h1⟩).2.subset).1 h2.subset)]
    exact (e.symm ⟨_, h1⟩).2
  tfae_have 2 → 4 := fun ⟨h, hh⟩ => ⟨h.toHomeomorph, hh⟩
  tfae_have 4 → 5 := fun ⟨h, hh⟩ => ⟨h, fun H hH => (hh H hH.1.subset).1 hH.1⟩
  tfae_have 5 → 1 := by
    rintro ⟨h, hh⟩
    obtain ⟨e, -⟩ := exists_orderIso_of_equiv h.toEquiv (isFace_iff_of_forall_isFacet_iff hP hQ
      h.toEquiv (isFacet_image_iff_of_homeomorph hP hQ h hh))
    exact ⟨e⟩
  tfae_have 2 → 3 := fun ⟨h, hh⟩ => ⟨h, isFacet_image_iff_of_homeomorph hP hQ h.toHomeomorph
    fun H hH => (hh H hH.1.subset).1 hH.1⟩
  tfae_have 3 → 5 := fun ⟨h, hh⟩ => ⟨h.toHomeomorph, fun H hH => ((hh H hH.1.subset).1 hH).1⟩
  tfae_finish

/-- **Combinatorial equivalence by cell complexes** (G. M. Ziegler, *Lectures on Polytopes*,
Section 2.2). The face lattices of two polytopes are isomorphic if and only if the complexes of the
nonempty faces are isomorphic. -/
theorem nonempty_orderIso_iff_cells (hP : IsPolytope P) (hQ : IsPolytope Q) :
    Nonempty (FaceLattice P ≃o FaceLattice Q) ↔
      Nonempty ((faceComplex hP).cells ≃o (faceComplex hQ).cells) := by
  refine ⟨fun ⟨e⟩ => ⟨cellsOrderIso hP hQ e⟩, fun ⟨e⟩ => ?_⟩
  have hfin : (faceComplex hP).cells.Finite := hP.finite_faces.subset fun _ h => h.1
  have key : ∀ (X : Set E) (Y : Set F), X = P → Y = Q → (∃ h : PLEquiv X Y,
      ∀ G : (faceComplex hP).cells, (fun x => (h.toHomeomorph x : F)) '' {x | x.1 ∈ G.1} =
        (e G).1) → ∃ h : PLEquiv P Q, ∀ G : (faceComplex hP).cells,
      (fun x => (h.toHomeomorph x : F)) '' {x | x.1 ∈ G.1} = (e G).1 := by
    rintro _ _ rfl rfl h
    exact h
  obtain ⟨h, hh⟩ := key _ _ (sUnion_cells_faceComplex hP) (sUnion_cells_faceComplex hQ)
    (GeometricPolyhedralComplex.exists_plEquiv_of_orderIso hfin e)
  have h1 : ∃ h : P ≃ₜ Q, ∀ H, IsFacet P H → IsFace Q ((fun x => (h x : F)) '' {x | x.1 ∈ H}) :=
    ⟨h.toHomeomorph, fun H hH => hh ⟨H, hH.1, hH.2.1⟩ ▸ (e ⟨H, hH.1, hH.2.1⟩).2.1⟩
  exact ((nonempty_orderIso_tfae hP hQ).out 1 5).2 h1

end TopComb.Polytopes
