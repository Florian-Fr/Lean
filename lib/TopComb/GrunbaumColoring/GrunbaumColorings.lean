module

public import TopComb.GrunbaumColoring.DualTriangulations
public import TopComb.TriangulatedSurfaces.OrientationType

/-!
# Grünbaum colourings and the dual of a cubic graph

* `TopComb.GrunbaumColoring.IsGrunbaumColoring`: the colourings of the edges of a complex with three
  colours such that the three edges of each triangle have different colours.
* `TopComb.GrunbaumColoring.RotationSystem.exists_isGrunbaumColoring_dualComplex_iff`: **the dual
  triangulation of a polyhedral embedding of a cubic graph has a Grünbaum colouring if and only if
  the graph has a Tait colouring.**
* `TopComb.GrunbaumColoring.RotationSystem.faceCount_zero_dualComplex`,
  `TopComb.GrunbaumColoring.RotationSystem.faceCount_two_dualComplex`: the numbers of vertices and
  triangles of the dual are the numbers of faces and vertices of the embedded graph.
* `TopComb.GrunbaumColoring.RotationSystem.nonempty_dualComplex_homeomorph`: **the dual of a
  polyhedral embedding of genus `g` is homeomorphic to the closed orientable surface of genus `g`.**

## References

* A. Ulrigg, *Grünbaum's Edge-Coloring Conjecture Fails in Every Orientable Genus at Least Three*,
  arXiv:2612.12823v1, Section 1.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.Pseudomanifold TopComb.TriangulatedSurfaces

namespace TopComb.GrunbaumColoring

/-- A **Grünbaum colouring** of a complex is a colouring of the edges with three colours such that
the three edges of each triangle have different colours. (The values at sets that are not edges have
no meaning.) -/
def IsGrunbaumColoring {ι : Type*} (K : PreAbstractSimplicialComplex ι) (c : Finset ι → Fin 3) :
    Prop :=
  ∀ σ ∈ K, σ.card = 3 → ∀ e ⊆ σ, ∀ e' ⊆ σ, e.card = 2 → e'.card = 2 → c e = c e' → e = e'

namespace RotationSystem

variable {V : Type*} [Finite V] {G : SimpleGraph V} {R : RotationSystem G}

/-- The two faces at the edge of a dart. -/
noncomputable def edgeFaces (R : RotationSystem G) (d : G.Dart) : Finset R.Face :=
  {R.face d, R.face d.symm}

omit [Finite V] in
theorem edgeFaces_symm (d : G.Dart) : R.edgeFaces d.symm = R.edgeFaces d := by
  rw [edgeFaces, d.symm_symm, Finset.pair_comm, edgeFaces]

variable (hG : IsCubic G) (h1 : R.FacesAreCycles) (h2 : R.FacesShareAtMostOneEdge)

include h1 in
omit [Finite V] in
theorem face_ne_face_symm (d : G.Dart) : R.face d ≠ R.face d.symm := fun h =>
  h1.2 d (face_eq_iff.1 h)

include h1 in
omit [Finite V] in
theorem card_edgeFaces (d : G.Dart) : (R.edgeFaces d).card = 2 :=
  Finset.card_pair (face_ne_face_symm h1 d)

include h1 h2 in
omit [Finite V] in
/-- An edge is determined by its two faces. -/
theorem eq_or_eq_symm_of_edgeFaces {d d' : G.Dart} (h : R.edgeFaces d = R.edgeFaces d') :
    d = d' ∨ d = d'.symm := by
  have key := h1.shareAtMostOneEdge_iff.1 h2
  have h3 : R.face d ∈ R.edgeFaces d' := h ▸ Finset.mem_insert_self _ _
  have h4 : R.face d.symm ∈ R.edgeFaces d' :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [edgeFaces, Finset.mem_insert, Finset.mem_singleton] at h3 h4
  rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
  · exact absurd (h3.trans h4.symm) (face_ne_face_symm h1 d)
  · exact .inl (key _ _ (face_eq_iff.1 h3) (face_eq_iff.1 h4))
  · exact .inr (key _ _ (face_eq_iff.1 h3) (face_eq_iff.1 (by rw [h4, d'.symm_symm])))
  · exact absurd (h3.trans h4.symm) (face_ne_face_symm h1 d)

include h1 h2 in
omit [Finite V] in
theorem eq_of_edgeFaces {d d' : G.Dart} (h : R.edgeFaces d = R.edgeFaces d')
    (h' : d.fst = d'.fst) : d = d' := by
  refine (eq_or_eq_symm_of_edgeFaces h1 h2 h).resolve_right fun h3 => ?_
  rw [h3] at h'
  exact d'.snd_ne_fst h'

omit [Finite V] in
theorem mem_faceVertices_of_mem_edgeFaces {d : G.Dart} {F : R.Face} (hF : F ∈ R.edgeFaces d) :
    d.fst ∈ R.faceVertices F := by
  rcases Finset.mem_insert.1 hF with rfl | hF
  · exact ⟨d, rfl, rfl⟩
  · rw [Finset.mem_singleton.1 hF]
    exact ⟨R.next d, face_next d, R.fst_next d⟩

include hG in
/-- Two different faces at a vertex are the two faces at an edge with this vertex. -/
theorem exists_edgeFaces_eq {v : V} {e : Finset R.Face} (he : ∀ F ∈ e, v ∈ R.faceVertices F)
    (hcard : e.card = 2) : ∃ d : G.Dart, d.fst = v ∧ R.edgeFaces d = e := by
  obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.1 hcard
  obtain ⟨d, rfl, rfl⟩ := he A (Finset.mem_insert_self _ _)
  have hB := (mem_faceVertices_iff hG d B).1
    (he B (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  rcases hB with rfl | rfl | rfl
  · exact absurd rfl hAB
  · exact ⟨d, rfl, by rw [edgeFaces, face_next]⟩
  · refine ⟨R.next (R.next d), (R.fst_next _).trans (R.fst_next _), ?_⟩
    rw [edgeFaces, face_symm_next_next hG, Finset.pair_comm]

/-- **Tait colourings and Grünbaum colourings.** The dual triangulation of a polyhedral embedding
of a cubic graph has a Grünbaum colouring if and only if the graph has a Tait colouring (Section 1
of arXiv:2612.12823). -/
theorem exists_isGrunbaumColoring_dualComplex_iff (hG : IsCubic G) (hR : R.IsPolyhedral) :
    (∃ c, IsGrunbaumColoring R.dualComplex c) ↔ G.EdgeColorable 3 := by
  classical
  have h1 := hR.1
  have h2 := hR.shareAtMostOneEdge
  rw [edgeColorable_three_iff]
  constructor
  · rintro ⟨c, hc⟩
    let t : V → V → Fin 3 := fun x y =>
      if h : G.Adj x y then c (R.edgeFaces ⟨(x, y), h⟩) else 0
    refine ⟨t, fun x y => ?_, fun x y z hy hz h3 => ?_⟩
    · by_cases h : G.Adj x y
      · change dite _ _ _ = dite _ _ _
        rw [dite_eq_left h, dite_eq_left h.symm]
        exact congrArg c (edgeFaces_symm (R := R) ⟨(x, y), h⟩).symm
      · change dite _ _ _ = dite _ _ _
        rw [dite_eq_right h, dite_eq_right fun h' => h h'.symm]
    · change dite _ _ _ = dite _ _ _ at h3
      rw [dite_eq_left hy, dite_eq_left hz] at h3
      let d : G.Dart := ⟨(x, y), hy⟩
      let d' : G.Dart := ⟨(x, z), hz⟩
      have h4 : R.edgeFaces d = R.edgeFaces d' := by
        by_contra hne
        -- the triangle of the vertex `x`
        let σ := R.edgeFaces d ∪ R.edgeFaces d'
        have hσ : ∀ F ∈ σ, x ∈ R.faceVertices F := fun F hF => by
          rcases Finset.mem_union.1 hF with hF | hF
          · exact mem_faceVertices_of_mem_edgeFaces hF
          · exact mem_faceVertices_of_mem_edgeFaces hF
        have h5 : σ.card ≤ 3 := by
          refine (Finset.card_le_card fun F hF => ?_).trans
            (Finset.card_le_three (a := R.face d) (b := R.face (R.next d))
              (c := R.face (R.next (R.next d))))
          simpa using (mem_faceVertices_iff hG d F).1 (hσ F hF)
        have h6 : 2 < σ.card := by
          rw [← card_edgeFaces h1 d]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
            ⟨Finset.subset_union_left, fun h => hne ?_⟩)
          exact (Finset.eq_of_subset_of_card_le (h ▸ Finset.subset_union_right)
            (by rw [card_edgeFaces h1, card_edgeFaces h1])).symm
        exact hne (hc σ ⟨Finset.card_pos.1 (by omega), x, hσ⟩ (by omega) _
          Finset.subset_union_left _ Finset.subset_union_right (card_edgeFaces h1 d)
          (card_edgeFaces h1 d') h3)
      exact congrArg (fun d => d.snd) (eq_of_edgeFaces h1 h2 h4 rfl)
  · rintro ⟨t, ht, ht'⟩
    let c : Finset R.Face → Fin 3 := fun e =>
      if h : ∃ d, R.edgeFaces d = e then t h.choose.fst h.choose.snd else 0
    have hc : ∀ d, c (R.edgeFaces d) = t d.fst d.snd := fun d => by
      have h : ∃ d', R.edgeFaces d' = R.edgeFaces d := ⟨d, rfl⟩
      change dite _ _ _ = _
      rw [dite_eq_left h]
      rcases eq_or_eq_symm_of_edgeFaces h1 h2 h.choose_spec with h3 | h3
      · rw [h3]
      · rw [h3]
        exact ht _ _
    refine ⟨c, ?_⟩
    rintro σ ⟨-, v, hv⟩ - e he e' he' hcard hcard' h3
    obtain ⟨d, hd, rfl⟩ := exists_edgeFaces_eq hG (fun F hF => hv F (he hF)) hcard
    obtain ⟨d', hd', rfl⟩ := exists_edgeFaces_eq hG (fun F hF => hv F (he' hF)) hcard'
    rw [hc, hc] at h3
    subst hd
    obtain ⟨⟨a, b⟩, hab⟩ := d
    obtain ⟨⟨a', b'⟩, hab'⟩ := d'
    obtain rfl : a' = a := hd'
    obtain rfl : b = b' := ht' _ _ _ hab hab' h3
    rfl

/-! ### Numbers of faces -/

omit [Finite V] in
/-- The dual complex has one vertex for each face of the embedding. -/
theorem faceCount_zero_dualComplex : R.dualComplex.faceCount 0 = Nat.card R.Face := by
  rw [faceCount_def, ← Set.ncard_univ,
    ← Set.InjOn.ncard_image (Finset.singleton_injective.injOn (s := Set.univ))]
  congr 1
  ext σ
  simp only [Set.mem_ofPred_eq, Set.image_univ, Set.mem_range, zero_add, Finset.card_eq_one]
  constructor
  · rintro ⟨-, F, rfl⟩
    exact ⟨F, rfl⟩
  · rintro ⟨F, rfl⟩
    exact ⟨singleton_mem_dualComplex F, F, rfl⟩

/-- The dual complex has one triangle for each vertex of the graph. -/
theorem faceCount_two_dualComplex (hG : IsCubic G) (hR : R.IsPolyhedral) :
    R.dualComplex.faceCount 2 = Nat.card V := by
  classical
  have h1 := hR.1
  have h2 := hR.shareAtMostOneEdge
  have hd : ∀ v, ∃ d : G.Dart, d.fst = v := fun v => by
    obtain ⟨w, hw⟩ : (G.neighborSet v).Nonempty := by
      rw [← Set.ncard_pos (hG.finite_neighborSet v), hG v]
      decide
    exact ⟨⟨(v, w), hw⟩, rfl⟩
  choose d hd using hd
  let T : V → Finset R.Face := fun v =>
    {R.face (d v), R.face (R.next (d v)), R.face (R.next (R.next (d v)))}
  have hT : ∀ v F, F ∈ T v ↔ v ∈ R.faceVertices F := fun v F => by
    have h3 := mem_faceVertices_iff hG (d v) F
    rw [hd] at h3
    rw [h3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  have hne : ∀ d : G.Dart, R.face d ≠ R.face (R.next d) := fun d => by
    rw [face_next]
    exact face_ne_face_symm h1 d
  have hcard : ∀ v, (T v).card = 3 := fun v =>
    Finset.card_eq_three.2 ⟨_, _, _, hne _, fun h => hne _ (by
      rw [(R.cubic_darts hG _).2.2.1, h]), hne _, rfl⟩
  have hinj : Function.Injective T := by
    intro v w hvw
    have hA : R.face (d v) ∈ T w := hvw ▸ (hT v _).2 ⟨d v, rfl, hd v⟩
    have hB : R.face (R.next (d v)) ∈ T w :=
      hvw ▸ (hT v _).2 ⟨_, rfl, (R.fst_next _).trans (hd v)⟩
    have hC : R.face (R.next (R.next (d v))) ∈ T w :=
      hvw ▸ (hT v _).2 ⟨_, rfl, (R.fst_next _).trans ((R.fst_next _).trans (hd v))⟩
    obtain ⟨e, he, hew⟩ := (hT _ _).1 hA
    rw [hT, ← hew, mem_faceVertices_iff hG, he] at hB hC
    have h3 := R.cubic_darts hG (d v)
    have hB' := hB.resolve_left (hne _).symm
    have hC' := hC.resolve_left fun h => hne (R.next (R.next (d v))) (by rw [h3.2.2.1, h])
    rcases hB' with hB' | hB'
    · rw [← hd v, ← hew, eq_of_face_next h1 h2 he hB'.symm]
    · rcases hC' with hC' | hC'
      · exact (not_face_next_reversed hG h1 h2 (d := R.next (R.next (d v))) (d' := e)
          (by rw [h3.2.2.1, he]) hC'.symm (by rw [h3.2.2.1, hB'])).elim
      · exact absurd (hB'.trans hC'.symm) (hne _)
  rw [faceCount_def, ← Set.ncard_univ, ← Set.InjOn.ncard_image (hinj.injOn (s := Set.univ))]
  congr 1
  ext σ
  simp only [Set.mem_ofPred_eq, Set.image_univ, Set.mem_range]
  constructor
  · rintro ⟨⟨-, v, hv⟩, h3⟩
    refine ⟨v, (Finset.eq_of_subset_of_card_le (fun F hF => (hT v F).2 (hv F hF)) ?_).symm⟩
    rw [hcard, h3]
  · rintro ⟨v, rfl⟩
    exact ⟨⟨Finset.card_pos.1 (by rw [hcard]; decide), v, fun F hF => (hT v F).1 hF⟩, hcard v⟩

/-- The Euler characteristic of the dual complex is that of the embedding. -/
theorem eulerChar_dualComplex (hG : IsCubic G) (hR : R.IsPolyhedral) :
    R.dualComplex.eulerChar = R.eulerChar := by
  have h := isTriangulatedSurface_dualComplex hG hR.1 hR.shareAtMostOneEdge
  have h1 := h.two_mul_faceCount_one
  have h2 := h.eulerChar_eq
  have h3 := two_mul_card_edgeSet G
  rw [hG.card_dart] at h3
  rw [faceCount_two_dualComplex hG hR] at h1 h2
  rw [faceCount_zero_dualComplex] at h2
  rw [eulerChar]
  omega

/-- **The dual triangulation of a polyhedral embedding of genus `g` is homeomorphic to the closed
orientable surface of genus `g`**, given by the polygon with the word
`a₁ b₁ a₁⁻¹ b₁⁻¹ ⋯ a_g b_g a_g⁻¹ b_g⁻¹`. -/
theorem nonempty_dualComplex_homeomorph {V : Type} [Finite V] {G : SimpleGraph V}
    {R : RotationSystem G} (hG : IsCubic G) (hR : R.IsPolyhedral) {g : ℕ} (hg : R.HasGenus g) :
    Nonempty (Nerve.Poly R.dualComplex ≃ₜ WordSpace (SurfaceType.orientable g).word) := by
  have h := isTriangulatedSurface_dualComplex hG hR.1 hR.shareAtMostOneEdge
  have hc := isConnectedComplex_dualComplex (R := R) hG hg.1
  obtain ⟨t, ⟨e⟩, -⟩ := h.existsUnique_surfaceType hc
  have h1 := h.eulerChar_surfaceType e
  have h2 := (h.isOrientable_iff_surfaceType hc e).1
    (isOrientable_dualComplex hG hR.1 hR.shareAtMostOneEdge)
  rw [eulerChar_dualComplex hG hR, hg.2] at h1
  obtain rfl : t = .orientable g :=
    SurfaceType.ext_of_eulerChar (iff_of_true h2 trivial) (h1.trans rfl)
  exact ⟨e⟩

end RotationSystem

end TopComb.GrunbaumColoring
