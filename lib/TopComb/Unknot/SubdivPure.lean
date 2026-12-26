module

public import TopComb.Unknot.Lemma23
public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
public import TauCeti.Analysis.Convex.OpenSimplex
public import TauCeti.Analysis.Convex.SimplicialComplex.Cone

@[expose] public section

/-!
# Subdivisions of pure complexes are pure

For step S1 of a stage of Lemma 23: the subdivision `K′` of the base of the cone is pure of the
same dimension, so that every `(n−1)`-face lies in an `n`-simplex (needed to place the blisters)
and the `(n−1)`-skeleton is pure (the next stage).

`TopComb.Stage.IsSubdivision.isPure`: a finite subdivision of a pure complex is pure.

**Proof.** Let `t` be a maximal face of `K′`, inside a top simplex `d` of `K`. If `t` were
smaller than `d`, take a vertex `e` of `d` off `aff t` and move the centroid `x` of `t` towards
`e`. The points `x + ε (e − x)`, `ε ∈ (0, 1]`, lie in `|K′|` but off `aff t`, hence in the closed
union of the other faces; so `x` lies in another face `t′`, and then `t ⊆ t′` (`x` is in the open
simplex of `t`), against maximality. No measure or Baire argument is needed.
-/

noncomputable section

open Set Geometry Filter Topology

namespace TopComb

namespace Stage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `K` is **pure** with top simplices of `c` vertices. For `c = d + 1` this is
`PreAbstractSimplicialComplex.IsPure` for the dimension `d`. -/
def IsPure (K : SimplicialComplex ℝ E) (c : ℕ) : Prop :=
  ∀ s ∈ K.faces, ∃ d ∈ K.faces, d.card = c ∧ s ⊆ d

/-- A face meeting the open simplex of another face contains it. -/
theorem subset_of_mem_intrinsicInterior {K : SimplicialComplex ℝ E} {s t : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) {x : E}
    (hxs : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hxt : x ∈ convexHull ℝ (t : Set E)) : s ⊆ t := by
  have hst := K.inter_subset_convexHull hs ht ⟨intrinsicInterior_subset hxs, hxt⟩
  rw [← Finset.setOfPred_mem, ← Subtype.range_coe_subtype] at hxs
  have h := (K.indep hs).eq_univ_of_mem_intrinsicInterior_convexHull hxs
    (s := {y | (y : E) ∈ t}) (by convert hst using 2; ext; simp [and_comm])
  intro y hy
  have hy' : (⟨y, hy⟩ : s) ∈ {y : s | (y : E) ∈ t} := h ▸ mem_univ _
  simpa using hy'

/-- The number of vertices of a face is one more than the dimension of its span. -/
theorem finrank_vectorSpan_face {K : SimplicialComplex ℝ E} {s : Finset E} (hs : s ∈ K.faces) :
    Module.finrank ℝ (vectorSpan ℝ (s : Set E)) + 1 = s.card := by
  obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 :=
    ⟨s.card - 1, by have := (K.nonempty_of_mem_faces hs).card_pos; omega⟩
  have := (K.indep hs).finrank_vectorSpan (n := n) (by simpa using hn)
  rw [Subtype.range_coe_subtype, Finset.setOfPred_mem] at this
  omega

variable [FiniteDimensional ℝ E]

/-- **A maximal face of a subdivision is as large as the simplex containing it.** -/
theorem card_eq_of_maximal {K K' : SimplicialComplex ℝ E} (h : K'.IsSubdivision K)
    (hK' : K'.faces.Finite) {t d : Finset E} (ht : t ∈ K'.faces) (hd : d ∈ K.faces)
    (htd : convexHull ℝ (t : Set E) ⊆ convexHull ℝ (d : Set E))
    (hmax : ∀ t' ∈ K'.faces, t ⊆ t' → t' = t) : t.card = d.card := by
  have hspan : vectorSpan ℝ (t : Set E) ≤ vectorSpan ℝ (d : Set E) := by
    rw [← direction_affineSpan (k := ℝ) (s := (t : Set E)), ← direction_affineSpan (k := ℝ) (s := (d : Set E))]
    exact AffineSubspace.direction_le ((affineSpan_le (k := ℝ)).2 fun y hy =>
      convexHull_subset_affineSpan _ (htd (subset_convexHull ℝ _ hy)))
  have h1 := finrank_vectorSpan_face ht
  have h2 := finrank_vectorSpan_face hd
  have hle := Submodule.finrank_mono hspan
  by_contra hne
  have hlt : Module.finrank ℝ (vectorSpan ℝ (t : Set E)) <
      Module.finrank ℝ (vectorSpan ℝ (d : Set E)) := by omega
  -- a vertex of `d` off the affine span of `t`
  obtain ⟨e, hed, het⟩ : ∃ e ∈ d, e ∉ affineSpan ℝ (t : Set E) := by
    by_contra hcon
    push Not at hcon
    have : vectorSpan ℝ (d : Set E) ≤ vectorSpan ℝ (t : Set E) := by
      rw [← direction_affineSpan (k := ℝ) (s := (t : Set E)), ← direction_affineSpan (k := ℝ) (s := (d : Set E))]
      exact AffineSubspace.direction_le ((affineSpan_le (k := ℝ)).2 fun y hy => hcon y hy)
    have := Submodule.finrank_mono this
    omega
  -- the centroid of `t` and the points moving towards `e`
  have htne : t.Nonempty := K'.nonempty_of_mem_faces ht
  have : Nonempty t := htne.to_subtype
  set x : E := Finset.univ.centroid ℝ ((↑) : t → E)
  have hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set E)) := by
    have := (K'.indep ht).centroid_mem_intrinsicInterior_convexHull
    rwa [Subtype.range_coe_subtype, Finset.setOfPred_mem] at this
  have hxd : x ∈ convexHull ℝ (d : Set E) := htd (intrinsicInterior_subset hx)
  have hed' : e ∈ convexHull ℝ (d : Set E) := subset_convexHull ℝ _ hed
  set z : ℝ → E := fun ε => x + ε • (e - x)
  have hzc : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
  -- the other faces
  set F : Set E := ⋃ t' ∈ {t' | t' ∈ K'.faces ∧ t' ≠ t}, convexHull ℝ (t' : Set E)
  have hFc : IsClosed F := by
    refine Set.Finite.isClosed_biUnion (hK'.subset fun t' h => h.1) fun t' _ => ?_
    exact (t'.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hzF : ∀ ε ∈ Ioc (0 : ℝ) 1, z ε ∈ F := by
    rintro ε ⟨hε0, hε1⟩
    have hzd : z ε ∈ convexHull ℝ (d : Set E) := by
      have := (convex_convexHull ℝ (d : Set E)).add_smul_sub_mem hxd hed' ⟨hε0.le, hε1⟩
      exact this
    have hzK : z ε ∈ K'.space := by
      rw [h.space_eq]; exact SimplicialComplex.convexHull_subset_space hd hzd
    obtain ⟨t', ht', hzt'⟩ := SimplicialComplex.mem_space_iff.1 hzK
    have hne' : t' ≠ t := by
      intro heq
      rw [heq] at hzt'
      apply het
      have hzaff : z ε ∈ affineSpan ℝ (t : Set E) := convexHull_subset_affineSpan _ hzt'
      have hxaff : x ∈ affineSpan ℝ (t : Set E) :=
        convexHull_subset_affineSpan _ (intrinsicInterior_subset hx)
      have : e = AffineMap.lineMap x (z ε) ε⁻¹ := by
        simp only [z, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left,
          smul_smul, inv_mul_cancel₀ hε0.ne', one_smul, sub_add_cancel]
      rw [this]
      exact AffineMap.lineMap_mem _ hxaff hzaff
    exact mem_biUnion ⟨ht', hne'⟩ hzt'
  have hxF : x ∈ F := by
    have hlim : Tendsto z (𝓝[>] 0) (𝓝 x) := by
      have := hzc.tendsto 0
      simp only [z, zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine hFc.mem_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε using hzF ε hε
  obtain ⟨t', ⟨ht', hne'⟩, hxt'⟩ := mem_iUnion₂.1 hxF
  exact hne' (hmax t' ht' (subset_of_mem_intrinsicInterior ht ht' hx hxt'))

/-- **A finite subdivision of a pure complex is pure.** -/
theorem IsSubdivision.isPure {K K' : SimplicialComplex ℝ E} (h : K'.IsSubdivision K)
    (hK' : K'.faces.Finite) {c : ℕ} (hK : IsPure K c) : IsPure K' c := by
  intro s hs
  -- a maximal face containing `s`
  obtain ⟨t, ⟨ht, hst⟩, htmax⟩ := Set.exists_max_image {t | t ∈ K'.faces ∧ s ⊆ t}
    Finset.card (hK'.subset fun t h => h.1) ⟨s, hs, subset_rfl⟩
  have hmax : ∀ t' ∈ K'.faces, t ⊆ t' → t' = t := fun t' ht' htt' =>
    (Finset.eq_of_subset_of_card_le htt' (htmax t' ⟨ht', hst.trans htt'⟩)).symm
  obtain ⟨σ, hσ, htσ⟩ := h.exists_convexHull_subset ht
  obtain ⟨d, hd, hdc, hσd⟩ := hK σ hσ
  refine ⟨t, ht, ?_, hst⟩
  rw [← hdc]
  exact card_eq_of_maximal h hK' ht hd
    (htσ.trans (convexHull_mono (Finset.coe_subset.2 hσd))) hmax

section Cone

open Classical

omit [FiniteDimensional ℝ E] in
/-- **The cone on a pure complex is a cone configuration** (`TopComb.IsConeComplex`). For `c ≥ 1`
the base must be nonempty; for `c = 0` purity forces the base to be empty and the cone is the
apex. -/
theorem isConeComplex_cone {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {v : E}
    (hv : K.IsConeApex v) {c : ℕ} (hp : IsPure K c) (hne : c = 0 ∨ K.faces.Nonempty) :
    IsConeComplex (K.cone v hv) v c := by
  refine ⟨(SimplicialComplex.finite_faces_cone_iff hv).2 hK, ?_, ?_, ?_⟩
  · simp
  · intro s hs hvs
    rw [SimplicialComplex.mem_cone_faces_iff_of_notMem hv hvs] at hs
    exact SimplicialComplex.insert_mem_cone_faces hv hs
  · intro s hs
    obtain ⟨hsne, hsK⟩ := (SimplicialComplex.mem_cone_faces hv).1 hs
    have htop : ∀ d ∈ K.faces, d.card = c → s.erase v ⊆ d →
        ∃ d : Finset E, v ∉ d ∧ d.card = c ∧ insert v d ∈ (K.cone v hv).faces ∧
          s ⊆ insert v d := fun d hd hdc hsd =>
      ⟨d, hv.notMem_of_mem_faces hd, hdc, SimplicialComplex.insert_mem_cone_faces hv hd,
        fun y hy => by
          by_cases hyv : y = v
          · exact hyv ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hsd (Finset.mem_erase.2 ⟨hyv, hy⟩))⟩
    rcases hsK with he | hsK
    · rcases hne with rfl | ⟨d₀, hd₀⟩
      · refine ⟨∅, by simp, rfl, ?_, ?_⟩
        · simp
        · intro y hy
          by_cases hyv : y = v
          · simp [hyv]
          · have : y ∈ s.erase v := Finset.mem_erase.2 ⟨hyv, hy⟩
            rw [he] at this; simp at this
      · obtain ⟨d, hd, hdc, -⟩ := hp d₀ hd₀
        exact htop d hd hdc (by rw [he]; exact Finset.empty_subset _)
    · obtain ⟨d, hd, hdc, hsd⟩ := hp _ hsK
      exact htop d hd hdc hsd

omit [FiniteDimensional ℝ E] in
/-- **The cone on a subdivision subdivides the cone.** -/
theorem isSubdivision_cone {K K' : SimplicialComplex ℝ E} (h : K'.IsSubdivision K) {v : E}
    (hv : K.IsConeApex v) (hv' : K'.IsConeApex v) :
    (K'.cone v hv').IsSubdivision (K.cone v hv) := by
  refine ⟨by rw [SimplicialComplex.space_cone, SimplicialComplex.space_cone, h.space_eq], ?_⟩
  intro s hs
  obtain ⟨hsne, hsK⟩ := (SimplicialComplex.mem_cone_faces hv').1 hs
  have hsub : (s : Set E) ⊆ insert v ((s.erase v : Finset E) : Set E) := by
    intro y hy
    by_cases hyv : y = v
    · exact hyv ▸ mem_insert _ _
    · exact mem_insert_of_mem _ (Finset.mem_erase.2 ⟨hyv, hy⟩)
  rcases hsK with he | hsK
  · refine ⟨{v}, by simp, convexHull_mono ?_⟩
    intro y hy
    rw [he] at hsub
    simpa using hsub hy
  · obtain ⟨σ, hσ, hsσ⟩ := h.exists_convexHull_subset hsK
    refine ⟨insert v σ, SimplicialComplex.insert_mem_cone_faces hv hσ, ?_⟩
    refine (convexHull_mono hsub).trans (convexHull_min ?_ (convex_convexHull ℝ _))
    rintro y (rfl | hy)
    · exact subset_convexHull ℝ _ (by simp)
    · exact convexHull_mono (by simp) (hsσ (subset_convexHull ℝ _ hy))

end Cone

end Stage

end TopComb
