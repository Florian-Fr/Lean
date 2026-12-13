module

public import TopComb.PLMfd.Derived
public import PaperLib.Analysis.PolyhedralBanach.Polytope

/-!
# Colored derived subdivisions

Let `K` be a finite geometric simplicial complex. In its barycentric derived subdivision `K'`
(`TopComb.derived` with the centroids) the vertex `b(s)`, the centroid of a face `s` of `K`, gets
the color `card s - 1`, the dimension of `s`. The simplices of `K'` are the images of chains
`s₀ ⊂ ⋯ ⊂ s_k`, whose faces have pairwise distinct cardinalities, so the coloring is injective on
every simplex of `K'`; every simplex of `K'` lies in the simplex of the top face `s` of its chain,
and its colors are smaller than `card s` (`exists_derived_coloring`).

If `K` triangulates a subset of a set `P`, its faces have at most `affineDim P + 1` vertices
(`TopComb.Polytope.card_le_affineDim_add_one` of `Polytope/Pebbles.lean`), so at most
`affineDim P + 1` colors occur.
-/

@[expose] public section

noncomputable section

open Set Geometry

namespace TopComb.Polytope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Colored derived subdivisions.** A finite complex `K` has a finite subdivision `K'` and a
coloring `col` of the points of `E` by natural numbers that is injective on every simplex `t` of
`K'`; moreover `t` lies in the simplex of a face `s` of `K` and its colors are smaller than
`card s`. -/
theorem exists_derived_coloring {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    ∃ (K' : SimplicialComplex ℝ E) (col : E → ℕ), K'.IsSubdivision K ∧ K'.faces.Finite ∧
      ∀ t ∈ K'.faces, InjOn col (t : Set E) ∧ ∃ s ∈ K.faces,
        convexHull ℝ (t : Set E) ⊆ convexHull ℝ (s : Set E) ∧ ∀ v ∈ t, col v < s.card := by
  classical
  set b : Finset E → E := fun s => s.centroid ℝ id
  have hFs : ∀ s, s ∈ hK.toFinset ↔ s ∈ K.faces := fun s => hK.mem_toFinset
  have hb : ∀ s ∈ K.faces, b s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) :=
    fun s hs => centroid_mem_intrinsicInterior hs
  -- the centroid determines the face
  have hbinj : ∀ s ∈ K.faces, ∀ u ∈ K.faces, b s = b u → s = u := fun s hs u hu h =>
    SimplicialComplex.eq_of_mem_intrinsicInterior hs hu (hb s hs) (h ▸ hb u hu)
  let col : E → ℕ := fun v =>
    if h : ∃ s ∈ K.faces, b s = v then h.choose.card - 1 else 0
  have hcol : ∀ s ∈ K.faces, col (b s) = s.card - 1 := by
    intro s hs
    have h : ∃ u ∈ K.faces, b u = b s := ⟨s, hs, rfl⟩
    simp only [col, h, ↓reduceDIte]
    rw [hbinj _ h.choose_spec.1 s hs h.choose_spec.2]
  refine ⟨derived hFs hb, col, isSubdivision_derived hFs hb, finite_faces_derived hFs hb, ?_⟩
  rintro t ⟨c, hc, rfl⟩
  obtain ⟨s, hs, htop⟩ := hc.exists_top
  have hcK : ∀ u ∈ c, u ∈ K.faces := fun u hu => (hFs u).1 (hc.2.1 hu)
  have hpos : ∀ u ∈ c, 0 < u.card := fun u hu => (K.nonempty_of_mem_faces (hcK u hu)).card_pos
  refine ⟨?_, s, (hFs s).1 (hc.2.1 hs), convexHull_image_subset_top hFs hb hc htop, ?_⟩
  · intro v hv w hw hvw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw)
    rw [hcol u (hcK u hu), hcol u' (hcK u' hu')] at hvw
    have hcard : u.card = u'.card := by
      have := hpos u hu
      have := hpos u' hu'
      omega
    rcases hc.2.2 u hu u' hu' with h | h
    · rw [Finset.eq_of_subset_of_card_le h hcard.ge]
    · rw [Finset.eq_of_subset_of_card_le h hcard.le]
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    rw [hcol u (hcK u hu)]
    have := Finset.card_le_card (htop u hu)
    have := hpos u hu
    omega

end TopComb.Polytope
