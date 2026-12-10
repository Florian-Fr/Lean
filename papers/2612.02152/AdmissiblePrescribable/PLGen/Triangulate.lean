module

public import AdmissiblePrescribable.RegNbhd.Triangulate

@[expose] public section

/-!
# Triangulating finitely many cells along finitely many convex polyhedra

`exists_triangulation_cells`: finitely many compact convex polyhedra `C i` (the cells) and
finitely many convex polyhedra `D k` in a finite-dimensional real normed space. There is a finite
simplicial complex `K` with `|K| = ⋃ C i` in which every `C i` and every `D k` is a union of
closed simplices: a simplex whose open simplex meets `C i` (resp. `D k`) lies in it (`IsSubOf`).

As in `RegNbhd.exists_triangulation`: put `⋃ C i` into a large simplex, cut it along all `C i` and
`D k` with TauCeti's `exists_isSubdivision_convexHull_subset_of_inter_nonempty`, and keep the
simplices lying in some cell (`restrictCells`).
-/

noncomputable section

open Set Geometry

namespace AdmissiblePrescribable.PLGen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `X` is a union of closed simplices of `K`: a simplex whose open simplex meets `X` lies in
`X`. -/
def IsSubOf (K : SimplicialComplex ℝ E) (X : Set E) : Prop :=
  ∀ s ∈ K.faces, (intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∩ X).Nonempty →
    convexHull ℝ (s : Set E) ⊆ X

/-- The faces of `K` lying in one of the cells `C i`. -/
def restrictCells (K : SimplicialComplex ℝ E) {ι : Type*} (C : ι → Set E) :
    SimplicialComplex ℝ E where
  faces := {s | s ∈ K.faces ∧ ∃ i, convexHull ℝ (s : Set E) ⊆ C i}
  isRelLowerSet_faces := by
    rintro s ⟨hs, i, hsi⟩
    exact ⟨K.nonempty_of_mem_faces hs, fun t hts ht =>
      ⟨K.down_closed hs hts ht, i, (convexHull_mono (Finset.coe_subset.2 hts)).trans hsi⟩⟩
  indep hs := K.indep hs.1
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1

theorem mem_restrictCells_faces {K : SimplicialComplex ℝ E} {ι : Type*} {C : ι → Set E}
    {s : Finset E} :
    s ∈ (restrictCells K C).faces ↔ s ∈ K.faces ∧ ∃ i, convexHull ℝ (s : Set E) ⊆ C i :=
  Iff.rfl

variable [FiniteDimensional ℝ E]

/-- **Triangulating cells along convex polyhedra.** -/
theorem exists_triangulation_cells {ι κ : Type*} [Finite ι] [Finite κ] (C : ι → Set E)
    (hCc : ∀ i, IsCompact (C i)) (hC : ∀ i, TauCeti.IsConvexPolyhedron (C i)) (D : κ → Set E)
    (hD : ∀ k, TauCeti.IsConvexPolyhedron (D k)) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = ⋃ i, C i ∧
      (∀ i, IsSubOf K (C i)) ∧ ∀ k, IsSubOf K (D k) := by
  classical
  have hb : Bornology.IsBounded (⋃ i, C i) :=
    (isCompact_iUnion hCc).isBounded
  obtain ⟨V, hVne, hVind, hPV⟩ := RegNbhd.exists_simplex_superset hb
  obtain ⟨K0, hK0f, hK0⟩ := RegNbhd.exists_complex_convexHull hVne hVind
  let F : ι ⊕ κ → Set E := Sum.elim C D
  have hF : ∀ j, TauCeti.IsConvexPolyhedron (F j) := by
    rintro (i | k)
    exacts [hC i, hD k]
  obtain ⟨K', hK'K, hK'f, hsub⟩ :=
    SimplicialComplex.exists_isSubdivision_convexHull_subset_of_inter_nonempty hK0f hF
  have hK'space : K'.space = convexHull ℝ (V : Set E) := hK'K.space_eq.trans hK0
  refine ⟨restrictCells K' C, hK'f.subset fun s hs => hs.1, ?_, fun i s hs => hsub s hs.1 (.inl i),
    fun k s hs => hsub s hs.1 (.inr k)⟩
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, ⟨-, i, hsi⟩, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact mem_iUnion.2 ⟨i, hsi hxs⟩
  · intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
    have hxK : x ∈ K'.space := hK'space ▸ hPV hx
    obtain ⟨t, ⟨ht, hxt⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hxK
    exact SimplicialComplex.mem_space_iff.2
      ⟨t, ⟨ht, i, hsub t ht (.inl i) ⟨x, hxt, hxi⟩⟩, intrinsicInterior_subset hxt⟩

end AdmissiblePrescribable.PLGen
