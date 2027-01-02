module

public import TopComb.PolyhedralSpheres.Subdivisions
public import TopComb.Polytopes.CellwiseHomeomorphisms
public import TopComb.Polytopes.FaceTruncations
public import TopComb.Polytopes.FacetComplex
public import TopComb.PolytopeTverberg.Affine.DeletedJoins
public import TopComb.QuasitoricManifolds.ChainWeights

/-!
# Cubical coordinates on a simple polytope

Let `Q` be a simple polytope. There is a homeomorphism of `Q` to the space
`orbitCube (facetComplex Q)` of all points `r` of the cube `[0, 1]^ι`, where `ι` is the set of the
facets of `Q`, such that the facets `F` with `r F < 1` have a common point. It maps every facet `F`
onto the set of the points `r` with `r F = 0`.

For the proof, choose a point `c G` in the relative interior of every nonempty face `G`. Every point
of `Q` is a unique convex combination `∑ w G • c G` of these points for which the faces `G` with
`w G ≠ 0` form a chain. The coordinate `F` of the point is the sum of the weights `w G` of the faces
`G` that are not contained in `F`.

## Main results

* `TopComb.QuasitoricManifolds.exists_homeomorph_orbitCube`: the homeomorphism.

## References

* V. M. Buchstaber, T. E. Panov, *Toric topology*, Mathematical Surveys and Monographs 204, 2015,
  Section 2.9.
-/

@[expose] public section

open Set Convex TopComb.Polytopes TauCeti.AbstractSimplicialComplex

namespace TopComb.QuasitoricManifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Set E}

variable [FiniteDimensional ℝ E]

/-- The polyhedral complex of the nonempty faces of a polytope. -/
abbrev faceCells (hQ : IsPolytope Q) : GeometricPolyhedralComplex E :=
  (PolytopeTverberg.isFaceFamily_faces hQ).toComplex

/-- The points of a finite polyhedral complex are, in a unique way, convex combinations of chosen
interior points of the cells in a chain. -/
theorem bijOn_chainWeights_sum {Γ : GeometricPolyhedralComplex E} [Fintype Γ.cells] {c : Set E → E}
    (hc : ∀ G ∈ Γ.cells, c G ∈ intrinsicInterior ℝ G) :
    BijOn (fun w : Γ.cells → ℝ => ∑ G, w G • c G) (chainWeights Γ.cells) (⋃₀ Γ.cells) := by
  classical
  let c' : Γ.cells → E := fun G => c G
  have hinj : Function.Injective c' := fun G H h =>
    Subtype.ext (GeometricPolyhedralComplex.injOn_of_mem_intrinsicInterior hc G.2 H.2 h)
  let K := Γ.pulledSubdivision c
    (GeometricPolyhedralComplex.isPointChoice_of_mem_intrinsicInterior hc)
  have hK (s : Finset E) : s ∈ K.faces ↔ ∃ σ ∈ orderComplex Γ.cells, σ.image c' = s :=
    GeometricPolyhedralComplex.mem_pulledSubdivision_iff_orderComplex hc
  have hspace : K.space = ⋃₀ Γ.cells := GeometricPolyhedralComplex.space_pulledSubdivision _
  -- a linear relation between the points of a chain is trivial
  have hind {σ : Finset Γ.cells} (hσ : σ ∈ orderComplex Γ.cells) {a : Γ.cells → ℝ}
      (ha : ∀ G ∉ σ, a G = 0) (h0 : ∑ G, a G = 0) (h1 : ∑ G, a G • c' G = 0) : a = 0 := by
    have h2 := K.indep ((hK _).2 ⟨σ, hσ, rfl⟩)
    have h3 : AffineIndependent ℝ fun G : σ => c' G := by
      let e : σ ≃ (σ.image c' : Finset E) :=
        Equiv.ofBijective (fun G => ⟨c' G, Finset.mem_image_of_mem c' G.2⟩)
          ⟨fun G H h => Subtype.ext (hinj (congrArg Subtype.val h)), fun ⟨x, hx⟩ => by
            obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hx
            exact ⟨⟨G, hG⟩, rfl⟩⟩
      exact h2.comp_embedding e.toEmbedding
    have h5 : ∑ G : σ, a G = 0 := by
      rw [Finset.sum_coe_sort σ a, ← h0]
      exact Finset.sum_subset (Finset.subset_univ _) fun G _ hG => ha G hG
    have h6 : ∑ G : σ, a G • c' G = 0 := by
      rw [Finset.sum_coe_sort σ fun G => a G • c' G, ← h1]
      exact Finset.sum_subset (Finset.subset_univ _) fun G _ hG => by rw [ha G hG, zero_smul]
    have h4 := (affineIndependent_iff.1 h3) Finset.univ (fun G => a G) h5 h6
    funext G
    by_cases hG : G ∈ σ
    · exact h4 ⟨G, hG⟩ (Finset.mem_univ _)
    · exact ha G hG
  -- the support of weights on a chain
  have hsupp {w : Γ.cells → ℝ} (hw : w ∈ chainWeights Γ.cells) :
      Finset.univ.filter (fun G => w G ≠ 0) ∈ orderComplex Γ.cells := by
    refine mem_orderComplex_iff.2 ⟨?_, fun G hG H hH _ => ?_⟩
    · by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hcon
      have h1 := hw.2.1
      rw [Finset.sum_eq_zero fun x hx => not_not.1 (hcon hx)] at h1
      exact zero_ne_one h1
    · exact hw.2.2 G H (Finset.mem_filter.1 hG).2 (Finset.mem_filter.1 hH).2
  have hhull {w : Γ.cells → ℝ} (hw : w ∈ chainWeights Γ.cells) :
      ∑ G, w G • c' G ∈ convexHull ℝ
        (((Finset.univ.filter fun G => w G ≠ 0).image c' : Finset E) : Set E) := by
    rw [← Finset.sum_filter_of_ne (p := fun G => w G ≠ 0) fun G _ h h0 => h (by rw [h0, zero_smul])]
    refine (convex_convexHull ℝ _).sum_mem (fun G _ => hw.1 G) ?_ fun G hG =>
      subset_convexHull ℝ _ (Finset.mem_image_of_mem c' hG)
    rw [Finset.sum_filter_ne_zero, hw.2.1]
  -- a point in the convex hull of a chain is a combination
  have hcomb {σ : Finset Γ.cells} {x : E}
      (hx : x ∈ convexHull ℝ ((σ.image c' : Finset E) : Set E)) : ∃ w : Γ.cells → ℝ,
        (∀ G, 0 ≤ w G) ∧ (∀ G ∉ σ, w G = 0) ∧ ∑ G, w G = 1 ∧ ∑ G, w G • c' G = x := by
    obtain ⟨w, h0, h1, h2⟩ := Finset.mem_convexHull'.1 hx
    rw [Finset.sum_image hinj.injOn] at h1 h2
    refine ⟨fun G => if G ∈ σ then w (c' G) else 0, fun G => ?_, fun G hG => ite_eq_right hG,
      ?_, ?_⟩
    · dsimp only
      split_ifs with hG
      · exact h0 _ (Finset.mem_image_of_mem c' hG)
      · exact le_rfl
    · rw [Finset.sum_ite_mem, Finset.univ_inter, h1]
    · simp only [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.univ_inter, h2]
  refine ⟨fun w hw => ?_, fun w hw v hv hwv => ?_, fun x hx => ?_⟩
  · exact hspace.subset (K.mem_space_iff.2 ⟨_, (hK _).2 ⟨_, hsupp hw, rfl⟩, hhull hw⟩)
  · -- the combinations agree with one on the intersection of the supports
    change ∑ G, w G • c' G = ∑ G, v G • c' G at hwv
    have h1 := K.inter_subset_convexHull ((hK _).2 ⟨_, hsupp hw, rfl⟩)
      ((hK _).2 ⟨_, hsupp hv, rfl⟩) ⟨hhull hw, hwv ▸ hhull hv⟩
    rw [← Finset.coe_inter, ← Finset.image_inter _ _ hinj] at h1
    obtain ⟨u, -, hu, hu1, hux⟩ := hcomb h1
    have key {z : Γ.cells → ℝ} (hz : z ∈ chainWeights Γ.cells)
        (hzx : ∑ G, z G • c' G = ∑ G, w G • c' G) (hzu : ∀ G, z G = 0 → u G = 0) : z = u := by
      refine sub_eq_zero.1 (hind (hsupp hz) (a := z - u) (fun G hG => ?_) ?_ ?_)
      · have h0 : z G = 0 := by simpa using hG
        rw [Pi.sub_apply, h0, hzu G h0, sub_zero]
      · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hz.2.1, hu1, sub_self]
      · simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hzx, hux, sub_self]
    rw [key hw rfl fun G hG => hu G (by simp [hG]), key hv hwv.symm fun G hG => hu G (by simp [hG])]
  · obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.1 (hspace.symm.subset hx)
    obtain ⟨σ, hσ, rfl⟩ := (hK s).1 hs
    obtain ⟨w, h0, h1, h2, h3⟩ := hcomb hxs
    refine ⟨w, ⟨h0, h2, fun G H hG hH => ?_⟩, h3⟩
    have hmem {G : Γ.cells} (hG : w G ≠ 0) : G ∈ σ := by
      by_contra hcon
      exact hG (h1 G hcon)
    exact (mem_orderComplex_iff.1 hσ).2.total (hmem hG) (hmem hH)

/-- **Cubical coordinates.** A simple polytope `Q` is homeomorphic to the space of the points of the
cube for which the facets with a coordinate smaller than `1` have a common point, such that the
facet `F` corresponds to the points with the coordinate `0` at `F`. -/
theorem exists_homeomorph_orbitCube (hQ : IsPolytope Q) (hs : IsSimple Q) (hne : Q.Nonempty)
    [Fintype {F // IsFacet Q F}] :
    ∃ φ : Q ≃ₜ orbitCube (facetComplex Q), ∀ x F, (φ x).1 F = 0 ↔ x.1 ∈ F.1 := by
  classical
  let Γ := faceCells hQ
  have hfin : Γ.cells.Finite := hQ.finite_faces.subset fun G hG => hG.1
  let inst := hfin.fintype
  obtain ⟨c, hc⟩ := Γ.exists_forall_mem_intrinsicInterior
  let s : Γ.cells → Finset {F // IsFacet Q F} := fun G => {F | G.1 ⊆ F.1}
  have hmem {G : Γ.cells} {F : {F // IsFacet Q F}} : F ∈ s G ↔ G.1 ⊆ F.1 := by simp [s]
  have hord (G H : Γ.cells) : G ≤ H ↔ s H ⊆ s G := by
    refine ⟨fun h F hF => hmem.2 (Subset.trans h (hmem.1 hF)), fun h => ?_⟩
    change G.1 ⊆ H.1
    by_cases hH : H.1 = Q
    · rw [hH]
      exact G.2.1.subset
    · rw [eq_sInter_facets hQ H.2.1 H.2.2 hH]
      exact fun x hx F hF => hmem.1 (h (hmem.2 hF.2 : (⟨F, hF.1⟩ : {F // IsFacet Q F}) ∈ s H)) hx
  have hrange : range s = augFaces (facetComplex Q) := by
    refine Subset.antisymm ?_ fun σ hσ => ?_
    · rintro _ ⟨G, rfl⟩
      obtain ⟨x, hx⟩ := G.2.2
      rcases (s G).eq_empty_or_nonempty with h | h
      · exact .inl h
      · exact .inr ⟨h, x, fun F hF => hmem.1 hF hx⟩
    · have hT : ∀ F ∈ (Subtype.val '' (σ : Set {F // IsFacet Q F})), IsFacet Q F := by
        rintro _ ⟨F, -, rfl⟩
        exact F.2
      have hne' : (Q ∩ ⋂₀ (Subtype.val '' (σ : Set {F // IsFacet Q F}))).Nonempty := by
        rcases hσ with rfl | ⟨⟨F, hF⟩, x, hx⟩
        · simpa using hne
        · refine ⟨x, F.2.1.subset (hx F hF), ?_⟩
          rintro _ ⟨H, hH, rfl⟩
          exact hx H hH
      refine ⟨⟨_, isFace_sInter hQ fun F hF => (hT F hF).1, hne'⟩, ?_⟩
      ext F
      rw [hmem]
      constructor
      · intro h
        obtain ⟨H, hH, hHF⟩ := hs.mem_of_sInter_subset hQ hT hne' F.2 h
        rwa [Subtype.ext hHF] at hH
      · exact fun hF x hx => hx.2 _ ⟨F, hF, rfl⟩
  have hunion : ⋃₀ Γ.cells = Q := Subset.antisymm (sUnion_subset fun G hG => hG.1.subset)
    (subset_sUnion_of_mem ⟨isFace_self Q, hne⟩)
  have hbij := hunion ▸ bijOn_chainWeights_sum hc
  have : CompactSpace (chainWeights Γ.cells) := isCompact_iff_compactSpace.1 isCompact_chainWeights
  let e : chainWeights Γ.cells ≃ₜ Q := Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv _)
    (Continuous.subtype_mk (continuous_finsetSum _ fun G _ =>
      ((continuous_apply G).comp continuous_subtype_val).smul continuous_const) _)
  refine ⟨e.symm.trans (chainWeightsHomeomorph hord hrange), fun x F => ?_⟩
  obtain ⟨w, rfl⟩ := e.surjective x
  rw [Homeomorph.trans_apply, e.symm_apply_apply, chainWeightsHomeomorph_apply,
    Finset.sum_eq_zero_iff_of_nonneg fun G _ => w.2.1 G]
  have hx : (e w).1 = ∑ G, w.1 G • c G := rfl
  have hcQ (G : Γ.cells) : c G ∈ Q := G.2.1.subset (intrinsicInterior_subset (hc G G.2))
  have hcF (G : Γ.cells) : c G ∈ F.1 ↔ G.1 ⊆ F.1 :=
    GeometricPolyhedralComplex.mem_iff_subset_of_mem_intrinsicInterior (Γ := Γ)
      ⟨F.2.1, F.2.2.1⟩ G.2 (hc G G.2)
  rw [hx]
  constructor
  · intro h
    rw [← Finset.sum_filter_of_ne (p := fun G => w.1 G ≠ 0) fun G _ h h0 =>
      h (by rw [h0, zero_smul])]
    refine (hQ.of_isFace F.2.1).convex.sum_mem (fun G _ => w.2.1 G) ?_ fun G hG => ?_
    · rw [Finset.sum_filter_ne_zero, w.2.2.1]
    · rw [hcF]
      by_contra hcon
      exact (Finset.mem_filter.1 hG).2 (h G (Finset.mem_filter.2 ⟨Finset.mem_univ G,
        fun h => hcon (hmem.1 h)⟩))
  · intro h G hG
    obtain ⟨l, hl⟩ := F.2.1 F.2.2.1
    rw [hl] at h
    by_contra hw
    have h1 : ∑ H, w.1 H * (l (∑ G, w.1 G • c G) - l (c H)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w.2.2.1, one_mul, map_sum,
        map_smul, smul_eq_mul, sub_self]
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun H _ =>
      mul_nonneg (w.2.1 H) (sub_nonneg.2 (h.2 _ (hcQ H)))).1 h1 G (Finset.mem_univ G)
    have h3 := sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hw)
    refine (Finset.mem_filter.1 hG).2 (hmem.2 ((hcF G).1 ?_))
    rw [hl]
    exact ⟨hcQ G, fun y hy => h3 ▸ h.2 y hy⟩

end TopComb.QuasitoricManifolds
