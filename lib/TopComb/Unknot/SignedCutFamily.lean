module

public import TopComb.Unknot.SignedCutExchange

@[expose] public section

/-!
# Lemma 1, uses: full triangulations of finite families

For the simultaneous use of Lemma 1 (signed cuts) one triangulation of a compact polyhedron `M`
must have finitely many given subpolyhedra as subcomplexes, some of them full.

* `exists_triangulation_full_family`: a triangulation of `M` in which every member of a finite
  family of compact subpolyhedra is triangulated by a full subcomplex (triangulate along the
  family, then take the derived subdivision).
* `TriangFullFamilyStmt`, `triangFullFamily`: the form used by Lemma 3, with a subfamily `ℐ` of
  sets required to be full.
-/

noncomputable section

open Set Geometry

namespace TopComb

/-- **Full triangulations of a finite family.** For a compact polyhedron `M` and finitely many
compact subpolyhedra `X i ⊆ M` there is a triangulation `K` of `M` in which every `X i` is
triangulated by a full subcomplex. -/
theorem exists_triangulation_full_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] {M : Set E} (hM : IsCompactPolyhedron M)
    {ι : Type*} [Finite ι] {X : ι → Set E} (hX : ∀ i, IsCompactPolyhedron (X i))
    (hXM : ∀ i, X i ⊆ M) :
    ∃ K : SimplicialComplex ℝ E, Triangulates K M ∧
      ∀ i, ∃ J : SimplicialComplex ℝ E, Triangulates J (X i) ∧ IsFullIn J K := by
  classical
  obtain ⟨K', hK', hKX, -⟩ := hM.exists_triangulation (ι := ι) (Y := X) hX hXM (M := Empty)
    (F := E) (f := fun m => m.elim) (fun m => m.elim)
  set Fs := hK'.1.toFinset
  have hFs : ∀ s, s ∈ Fs ↔ s ∈ K'.faces := fun s => hK'.1.mem_toFinset
  set b : Finset E → E := fun s => s.centroid ℝ id
  have hb : ∀ s ∈ K'.faces, b s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) :=
    fun s hs => centroid_mem_intrinsicInterior hs
  set Kd := derived hFs hb
  have hKd : Kd.IsSubdivision K' := isSubdivision_derived hFs hb
  refine ⟨Kd, ⟨finite_faces_derived hFs hb, hKd.space_eq.trans hK'.2⟩, fun i => ?_⟩
  set J' := subcomplexIn K' (X i)
  have hJ' : J'.space = X i := (hKX i).2
  have hJ'K' : J' ≤ K' := subcomplexIn_le K' _
  set Jd := subcomplexIn Kd (X i)
  have hpart : ∀ c, IsChainIn Fs c → ∀ y ∈ convexHull ℝ ((c.image b : Finset E) : Set E),
      y ∈ X i → (c.filter fun s => s ∈ J'.faces).image b ∈ Jd.faces ∧
        y ∈ convexHull ℝ (((c.filter fun s => s ∈ J'.faces).image b : Finset E) : Set E) := by
    intro c hc y hy hyD
    have hy' := derived_full hFs hb hJ'K' hc hy (hJ'.symm ▸ hyD)
    have hne : (c.filter fun s => s ∈ J'.faces).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hy'
    obtain ⟨t, ht, htop⟩ := (hc.mono (Finset.filter_subset _ _) hne).exists_top
    refine ⟨⟨image_mem_derived_faces hFs hb (hc.mono (Finset.filter_subset _ _) hne), ?_⟩, hy'⟩
    have h1 := (convexHull_image_subset_top hFs hb (hc.mono (Finset.filter_subset _ _) hne) htop)
    refine h1.trans ?_
    rw [← hJ']
    exact J'.convexHull_subset_space (Finset.mem_filter.1 ht).2
  have hJd : Jd.space = X i := by
    refine space_subcomplexIn_eq fun z hz => ?_
    have hzK : z ∈ Kd.space := by rw [hKd.space_eq, hK'.2]; exact hXM i hz
    obtain ⟨σ, ⟨c, hc, rfl⟩, hzσ⟩ := SimplicialComplex.mem_space_iff.1 hzK
    obtain ⟨h1, h2⟩ := hpart c hc z hzσ hz
    exact ⟨_, h1.1, h2, h1.2⟩
  refine ⟨Jd, ⟨finite_faces_subcomplexIn (finite_faces_derived hFs hb) _, hJd⟩,
    subcomplexIn_le Kd _, ?_⟩
  rintro σ ⟨c, hc, rfl⟩ y hy hyJ
  obtain ⟨h1, h2⟩ := hpart c hc y hy (hJd ▸ hyJ)
  refine ⟨_, h1, Finset.image_subset_image (Finset.filter_subset _ _), h2, fun v hv hvJ => ?_⟩
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hv
  have hsK : s ∈ K'.faces := (hFs s).1 (hc.2.1 hs)
  have : b s ∈ J'.space := by rw [hJ']; exact hJd ▸ hvJ
  exact Finset.mem_image_of_mem b (Finset.mem_filter.2 ⟨hs,
    (derivedPoint_mem_space_iff hb hJ'K' hsK).1 this⟩)

/-- **One triangulation for a finite family** (the form used by Lemma 3): a compact polyhedron
`M` has a triangulation in which every member of a finite family `𝒳` of compact subpolyhedra is a
subcomplex, and the members of `ℐ ⊆ 𝒳` are full. -/
def TriangFullFamilyStmt : Prop :=
  ∀ (s : ℕ) (M : Set (Fin s → ℝ)) (𝒳 ℐ : Set (Set (Fin s → ℝ))), 𝒳.Finite → ℐ ⊆ 𝒳 →
    IsCompactPolyhedron M → (∀ X ∈ 𝒳, IsCompactPolyhedron X ∧ X ⊆ M) →
    ∃ T : SimplicialComplex ℝ (Fin s → ℝ), Triangulates T M ∧
      (∀ X ∈ 𝒳, ∃ J ≤ T, Triangulates J X) ∧ ∀ X ∈ ℐ, IsFullSub X T

theorem triangFullFamily : TriangFullFamilyStmt := by
  classical
  intro s M 𝒳 ℐ h𝒳 hℐ hM hX
  have : Finite 𝒳 := h𝒳.to_subtype
  obtain ⟨T, hT, hfull⟩ := exists_triangulation_full_family (ι := 𝒳) (X := fun X => (X : Set _))
    hM (fun X => (hX X X.2).1) fun X => (hX X X.2).2
  refine ⟨T, hT, fun X hX' => ?_, fun X hX' => ?_⟩
  · obtain ⟨J, hJ, hJT⟩ := hfull ⟨X, hX'⟩
    exact ⟨J, hJT.1, hJ⟩
  · obtain ⟨J, hJ, hJT⟩ := hfull ⟨X, hℐ hX'⟩
    exact ⟨J, hJ, hJT⟩

end TopComb
