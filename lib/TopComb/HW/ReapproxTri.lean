module

public import TopComb.PLMfd.Polyhedron
public import TopComb.PLTop.PolyBasic
public import TopComb.Prescribable.Complex
public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier

@[expose] public section

/-!
# A PL map on `|K|` as an affine map on a new complex (re-approximation keeping nondegeneracy)

For a PL map `f` on `|K|` (`K : Cx N`), `TopComb.HW.exists_flat` gives a complex `K' : Cx M` and
vertex positions `v : Fin (M + 1) → ℝ^{N+1}` such that the linear map `λ = affMap v` maps `|K'|`
injectively onto `|K|`, every face of `K` is the image of faces of `K'` lying in it, and
`f ∘ λ` is the affine map `affMap (f ∘ v)` on `|K'|`. The complex `K'` is a triangulation of `|K|`
on which `f` is simplicial (`TopComb.exists_triangulation_cells`), with its vertices numbered.
-/

noncomputable section

open Set Finset Geometry

namespace TopComb.HW

variable {N M d : ℕ}

/-- An affine map preserves convex combinations. -/
theorem continuousAffineMap_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →ᴬ[ℝ] F) {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (p : ι → E) (hw : ∑ i ∈ s, w i = 1) :
    A (∑ i ∈ s, w i • p i) = ∑ i ∈ s, w i • A (p i) := by
  have h1 := s.affineCombination_eq_linear_combination p w hw
  have h2 := s.affineCombination_eq_linear_combination (A.toAffineMap ∘ p) w hw
  have h3 := s.map_affineCombination p w hw A.toAffineMap
  rw [← h1]
  change A.toAffineMap _ = _
  rw [h3, h2]
  rfl

/-- A point of `face s` is a convex combination of the vertices in `s`. -/
theorem affMap_eq_sum_of_mem_face {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : Fin (M + 1) → E) {s : Finset (Fin (M + 1))} {u : Fin (M + 1) → ℝ} (hu : u ∈ face s) :
    ∑ i, u i • v i = ∑ i ∈ s, u i • v i := by
  refine (Finset.sum_subset (subset_univ s) fun i _ hi => ?_).symm
  have : u i = 0 := by
    by_contra h
    exact hi (hu.2 (Finset.mem_filter.2 ⟨mem_univ i, h⟩))
  rw [this, zero_smul]

theorem sum_eq_one_of_mem_face {s : Finset (Fin (M + 1))} {u : Fin (M + 1) → ℝ}
    (hu : u ∈ face s) : ∑ i ∈ s, u i = 1 := by
  have := hu.1.2
  rw [← this]
  refine Finset.sum_subset (subset_univ s) fun i _ hi => ?_
  by_contra h
  exact hi (hu.2 (Finset.mem_filter.2 ⟨mem_univ i, h⟩))

section Vertices

variable (v : Fin (M + 1) → Fin (N + 1) → ℝ)

/-- The linear map `λ = affMap v` maps `face s` into the convex hull of the vertices `v '' s`. -/
theorem affMap_mem_convexHull {s : Finset (Fin (M + 1))} {u : Fin (M + 1) → ℝ}
    (hu : u ∈ face s) : affMap v u ∈ convexHull ℝ (↑(s.image v) : Set (Fin (N + 1) → ℝ)) := by
  show ∑ i, u i • v i ∈ _
  rw [affMap_eq_sum_of_mem_face v hu]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hu.1.1 i) (sum_eq_one_of_mem_face hu)
    fun i hi => subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem v hi))

/-- Every point of the convex hull of `v '' s` is the image of a point of `face s`. -/
theorem exists_mem_face_affMap (hv : Function.Injective v) {s : Finset (Fin (M + 1))}
    {y : Fin (N + 1) → ℝ} (hy : y ∈ convexHull ℝ (↑(s.image v) : Set (Fin (N + 1) → ℝ))) :
    ∃ u ∈ face s, affMap v u = y := by
  classical
  obtain ⟨w, hw0, hw1, hwy⟩ := (Finset.mem_convexHull' (R := ℝ)).1 hy
  set u : Fin (M + 1) → ℝ := fun i => if i ∈ s then w (v i) else 0 with hu
  have hsum : ∑ i, (if i ∈ s then w (v i) • v i else 0) = ∑ y ∈ s.image v, w y • y := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_image fun i _ j _ h => hv h]
  have hsumR : ∑ i, u i = 1 := by
    rw [← hw1, Finset.sum_image fun i _ j _ h => hv h]
    simp only [hu]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  refine ⟨u, ⟨⟨fun i => ?_, hsumR⟩, fun i hi => ?_⟩, ?_⟩
  · simp only [hu]
    split_ifs with h
    · exact hw0 _ (Finset.mem_image_of_mem v h)
    · exact le_rfl
  · by_contra h
    exact (Finset.mem_filter.1 hi).2 (by simp [hu, h])
  · show ∑ i, u i • v i = y
    rw [← hwy, ← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hu]
    split_ifs <;> simp

/-- `λ` is injective on `face s` when the vertices `v '' s` are affinely independent. -/
theorem affMap_injOn_face (hv : Function.Injective v) {s : Finset (Fin (M + 1))}
    (hind : AffineIndependent ℝ (fun y : ↥(s.image v) => (y : Fin (N + 1) → ℝ)))
    {u u' : Fin (M + 1) → ℝ} (hu : u ∈ face s) (hu' : u' ∈ face s)
    (he : affMap v u = affMap v u') : u = u' := by
  classical
  let emb : ↥s ↪ ↥(s.image v) :=
    ⟨fun i => ⟨v i, Finset.mem_image_of_mem v i.2⟩,
      fun i j h => Subtype.ext (hv (congrArg Subtype.val h))⟩
  have hind' : AffineIndependent ℝ (fun i : ↥s => v i) := hind.comp_embedding emb
  let w : ↥s → ℝ := fun i => u i - u' i
  have hw : ∑ i, w i = 0 := by
    simp only [w, Finset.sum_sub_distrib]
    rw [Finset.sum_coe_sort s (fun i => u i), Finset.sum_coe_sort s (fun i => u' i),
      sum_eq_one_of_mem_face hu, sum_eq_one_of_mem_face hu', sub_self]
  have hvs : (univ : Finset ↥s).weightedVSub (fun i : ↥s => v i) w = 0 := by
    rw [Finset.weightedVSub_eq_linear_combination _ hw]
    simp only [w, sub_smul, Finset.sum_sub_distrib]
    rw [Finset.sum_coe_sort s (fun i => u i • v i), Finset.sum_coe_sort s (fun i => u' i • v i),
      ← affMap_eq_sum_of_mem_face v hu, ← affMap_eq_sum_of_mem_face v hu']
    exact sub_eq_zero.2 he
  have h0 := hind' univ w hw hvs
  funext j
  by_cases hj : j ∈ s
  · exact sub_eq_zero.1 (h0 ⟨j, hj⟩ (mem_univ _))
  · have h1 : u j = 0 := by
      by_contra h
      exact hj (hu.2 (Finset.mem_filter.2 ⟨mem_univ j, h⟩))
    have h2 : u' j = 0 := by
      by_contra h
      exact hj (hu'.2 (Finset.mem_filter.2 ⟨mem_univ j, h⟩))
    rw [h1, h2]

end Vertices

/-- **A triangulation of `|K|` on which a PL map is affine, as a complex `K'`.** For `f` PL on
`|K|` there are a complex `K' : Cx M` and vertex positions `v` such that `λ = affMap v` maps `|K'|`
injectively into `|K|`, every point of a face `τ` of `K` is the image of a point of a face `s` of
`K'` with `λ (face s) ⊆ face τ`, and `f ∘ λ = affMap (f ∘ v)` on `|K'|`. -/
theorem exists_flat {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : IsPLOn K f) :
    ∃ (M : ℕ) (K' : Cx M) (v : Fin (M + 1) → Fin (N + 1) → ℝ),
      MapsTo (affMap v) K'.space K.space ∧ InjOn (affMap v) K'.space ∧
      (∀ τ ∈ K.faces, ∀ z ∈ face τ, ∃ s ∈ K'.faces, (∀ u ∈ face s, affMap v u ∈ face τ) ∧
        ∃ u ∈ face s, affMap v u = z) ∧
      ∀ u ∈ K'.space, f (affMap v u) = affMap (fun i => f (v i)) u := by
  classical
  have hsp : K.space = ⋃ τ : K.faces, face (τ : Finset (Fin (N + 1))) := by
    rw [K.space_eq_biUnion, biUnion_eq_iUnion]
  have hfin : Finite K.faces := K.faces.toFinite.to_subtype
  have hPA : TauCeti.IsPiecewiseAffineOn f (⋃ τ : K.faces, face (τ : Finset (Fin (N + 1)))) :=
    hsp ▸ hf.isPiecewiseAffineOn
  obtain ⟨L, ⟨hLf, hLsp⟩, -, hD, haff⟩ := exists_triangulation_cells (ι := K.faces)
    (J := K.faces) (M := Unit) (C := fun τ => face (τ : Finset (Fin (N + 1))))
    (fun τ => ⟨isConvexPolyhedron_face _, isCompact_face _⟩)
    (D := fun τ => face (τ : Finset (Fin (N + 1)))) (fun τ => isConvexPolyhedron_face _)
    (f := fun _ => f) fun _ => hPA
  rw [← hsp] at hLsp
  -- the vertices
  set V : Finset (Fin (N + 1) → ℝ) := insert 0 (hLf.toFinset.biUnion id) with hV
  obtain ⟨M, hM⟩ : ∃ M, V.card = M + 1 :=
    ⟨V.card - 1, by
      have : V.Nonempty := ⟨0, by rw [hV]; exact Finset.mem_insert_self _ _⟩
      have := this.card_pos
      omega⟩
  let e : Fin (M + 1) ≃ V := (V.equivFinOfCardEq hM).symm
  set v : Fin (M + 1) → Fin (N + 1) → ℝ := fun i => (e i : Fin (N + 1) → ℝ) with hvdef
  have hv : Function.Injective v := fun i j h => e.injective (Subtype.ext h)
  have hvsurj : ∀ y ∈ V, ∃ i, v i = y := fun y hy => ⟨e.symm ⟨y, hy⟩, by simp [hvdef]⟩
  -- the faces of `L` in the new numbering
  have himage : ∀ S ∈ L.faces, (univ.filter fun i => v i ∈ S).image v = S := by
    intro S hS
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hy
      obtain ⟨i, rfl⟩ := hvsurj y (Finset.mem_insert_of_mem (Finset.mem_biUnion.2
        ⟨S, hLf.mem_toFinset.2 hS, hy⟩))
      exact ⟨i, hy, rfl⟩
  let K' : Cx M :=
    { faces := {s | s.Nonempty ∧ s.image v ∈ L.faces}
      nonempty_of_mem := fun s hs => hs.1
      down_closed := fun s hs t hts ht =>
        ⟨ht, L.down_closed hs.2 (Finset.image_subset_image hts) (ht.image v)⟩ }
  have hK'face : ∀ u ∈ K'.space, u ∈ face (supp u) ∧ supp u ∈ K'.faces :=
    fun u hu => ⟨⟨⟨hu.1, hu.2.1⟩, subset_rfl⟩, hu.2.2⟩
  have hmaps : MapsTo (affMap v) K'.space K.space := by
    intro u hu
    obtain ⟨hface, hs⟩ := hK'face u hu
    rw [← hLsp]
    exact L.convexHull_subset_space hs.2 (affMap_mem_convexHull v hface)
  refine ⟨M, K', v, hmaps, ?_, ?_, ?_⟩
  · -- injectivity
    intro u hu u' hu' he
    obtain ⟨hf1, hs1⟩ := hK'face u hu
    obtain ⟨hf2, hs2⟩ := hK'face u' hu'
    have hy1 := affMap_mem_convexHull v hf1
    have hy2 := affMap_mem_convexHull v hf2
    rw [he] at hy1
    have hmem := L.inter_subset_convexHull hs1.2 hs2.2 ⟨hy1, hy2⟩
    rw [← Finset.coe_inter, ← Finset.image_inter _ _ hv] at hmem
    obtain ⟨z, hz, hzy⟩ := exists_mem_face_affMap v hv hmem
    have hz1 : z ∈ face (supp u) := ⟨hz.1, hz.2.trans Finset.inter_subset_left⟩
    have hz2 : z ∈ face (supp u') := ⟨hz.1, hz.2.trans Finset.inter_subset_right⟩
    rw [affMap_injOn_face v hv (L.indep hs2.2) hf2 hz2 hzy.symm]
    exact affMap_injOn_face v hv (L.indep hs1.2) hf1 hz1 (he.trans hzy.symm)
  · -- faces of `K`
    intro τ hτ z hz
    have hzL : z ∈ L.space := hLsp ▸ K.face_subset_space hτ hz
    obtain ⟨t, ⟨ht, hzt⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hzL
    have hsub : convexHull ℝ (t : Set (Fin (N + 1) → ℝ)) ⊆ face τ := hD t ht ⟨τ, hτ⟩ ⟨z, hzt, hz⟩
    set s := univ.filter fun i => v i ∈ t
    have hst : s.image v = t := himage t ht
    have hs : s ∈ K'.faces := ⟨by
      have := L.nonempty_of_mem_faces ht
      rw [← hst] at this
      exact Finset.image_nonempty.1 this, hst ▸ ht⟩
    refine ⟨s, hs, fun u hu => hsub (hst ▸ affMap_mem_convexHull v hu), ?_⟩
    exact exists_mem_face_affMap v hv (hst ▸ intrinsicInterior_subset hzt)
  · -- `f` is affine on the simplices
    intro u hu
    obtain ⟨hface, hs⟩ := hK'face u hu
    obtain ⟨A, hA⟩ := haff _ hs.2 ()
    have hvS : ∀ i ∈ supp u,
        v i ∈ convexHull ℝ (↑((supp u).image v) : Set (Fin (N + 1) → ℝ)) := fun i hi =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem v hi))
    rw [hA (affMap_mem_convexHull v hface)]
    show A (∑ i, u i • v i) = ∑ i, u i • f (v i)
    rw [affMap_eq_sum_of_mem_face v hface, affMap_eq_sum_of_mem_face _ hface,
      continuousAffineMap_sum A _ _ _ (sum_eq_one_of_mem_face hface)]
    exact Finset.sum_congr rfl fun i hi => by rw [hA (hvS i hi)]

end TopComb.HW
