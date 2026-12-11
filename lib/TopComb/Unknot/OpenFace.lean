module

public import TopComb.Unknot.PrismComplex
public import TauCeti.Analysis.Convex.OpenSimplex

@[expose] public section

/-!
# Open faces of simplices

For an affinely independent finite set `s`:
* `openFace_eq_intrinsicInterior`: the combinatorial open face `openHull s` (hull minus the hulls
  of proper subsets) is the intrinsic interior of `conv s`;
* `exists_mem_openFace`: every point of `conv s` lies in the open face of a nonempty subset of `s`
  (its carrier);
* `lt_on_openFace_of_exists_vertex_lt`, `eq_on_convexHull_of_forall_vertex_eq`: an affine
  function `≤ c` on the vertices is `< c` on the open face as soon as it is `< c` at one vertex,
  and `= c` on the whole simplex if it is `= c` at all vertices.

Used to build the prism complexes of Zeeman's prismwise collapses.
-/

noncomputable section

open Set Finset

namespace TopComb

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The hull of the empty set is empty, so a point of a hull has a nonempty carrier. -/
theorem exists_mem_openFace {s : Finset F} {y : F} (hy : y ∈ convexHull ℝ (s : Set F)) :
    ∃ t ⊆ s, t.Nonempty ∧ y ∈ openHull t := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases h : y ∈ openHull s
    · refine ⟨s, subset_rfl, ?_, h⟩
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simp at hy
      · exact hne
    · obtain ⟨t, hts, hyt⟩ := (not_mem_openFace_iff hy).1 h
      obtain ⟨u, hut, hune, hu⟩ := ih t hts hyt
      exact ⟨u, hut.trans hts.1, hune, hu⟩

/-- The intrinsic interior of a simplex is contained in its combinatorial open face. -/
theorem intrinsicInterior_subset_openFace {s : Finset F}
    (hs : AffineIndependent ℝ ((↑) : s → F)) :
    intrinsicInterior ℝ (convexHull ℝ (s : Set F)) ⊆ openHull s := by
  intro y hy
  have hrange : range ((↑) : s → F) = (s : Set F) := Subtype.range_coe
  refine ⟨intrinsicInterior_subset hy, ?_⟩
  simp only [mem_iUnion, exists_prop, not_exists, not_and]
  intro t hts hyt
  rw [← hrange] at hy
  have himage : ((↑) : s → F) '' {x | (x : F) ∈ t} = (t : Set F) := by
    ext z
    simp only [Set.mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right,
      Finset.mem_coe]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hts.1 h, h⟩⟩
  rw [← himage] at hyt
  have huniv := hs.eq_univ_of_mem_intrinsicInterior_convexHull hy hyt
  apply hts.2
  intro z hz
  have : (⟨z, hz⟩ : s) ∈ {x : s | (x : F) ∈ t} := huniv ▸ Set.mem_univ _
  exact this

/-- The combinatorial open face of a simplex is contained in its intrinsic interior. -/
theorem openFace_subset_intrinsicInterior [FiniteDimensional ℝ F] {s : Finset F}
    (hs : AffineIndependent ℝ ((↑) : s → F)) :
    openHull s ⊆ intrinsicInterior ℝ (convexHull ℝ (s : Set F)) := by
  classical
  intro y hy
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [openHull] at hy
  obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 := ⟨s.card - 1, by have := hne.card_pos; omega⟩
  set p := enum hk
  have hp : AffineIndependent ℝ p := affineIndependent_enum hk hs
  have hrange : range p = (s : Set F) := range_enum hk
  have hy' := hy.1
  rw [← hrange, ← simplexBaryMap_image_modelSimplex] at hy'
  obtain ⟨x, hx, rfl⟩ := hy'
  -- all coordinates are positive, else the point lies in a proper face
  have hpos : ∀ i, 0 < x i := by
    intro i
    refine lt_of_le_of_ne (hx.1 i) fun hxi => ?_
    have hface : simplexBaryMap p x ∈ convexHull ℝ (p '' ↑(Finset.univ.erase i)) := by
      rw [convexHull_image_eq]
      refine ⟨x, ⟨hx, fun j hj => ?_⟩, rfl⟩
      have hji : j = i := by
        by_contra hji
        exact hj (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)
      rw [hji]
      exact hxi.symm
    rw [image_enum_erase hk i] at hface
    exact ((not_mem_openFace_iff hy.1).2 ⟨_, Finset.erase_ssubset (enum_mem hk i), hface⟩) hy
  rw [← hrange]
  refine hp.mem_intrinsicInterior_convexHull_iff.2 ⟨x, hpos, hx.2, ?_⟩
  exact (simplexBaryMap_eq_affineCombination p hx.2).symm

theorem openFace_eq_intrinsicInterior [FiniteDimensional ℝ F] {s : Finset F}
    (hs : AffineIndependent ℝ ((↑) : s → F)) :
    openHull s = intrinsicInterior ℝ (convexHull ℝ (s : Set F)) :=
  (openFace_subset_intrinsicInterior hs).antisymm (intrinsicInterior_subset_openFace hs)

/-- Barycentric representation of a point of the open face. -/
theorem exists_weights_of_mem_openFace [FiniteDimensional ℝ F] {s : Finset F}
    (hs : AffineIndependent ℝ ((↑) : s → F)) {y : F} (hy : y ∈ openHull s) :
    ∃ w : s → ℝ, (∀ v, 0 < w v) ∧ ∑ v, w v = 1 ∧ y = ∑ v, w v • (v : F) := by
  rw [openFace_eq_intrinsicInterior hs] at hy
  have hrange : range ((↑) : s → F) = (s : Set F) := Subtype.range_coe
  rw [← hrange] at hy
  obtain ⟨w, hw0, hw1, rfl⟩ := hs.mem_intrinsicInterior_convexHull_iff.1 hy
  exact ⟨w, hw0, hw1, Finset.affineCombination_eq_linear_combination _ _ _ hw1⟩

theorem affine_apply_sum_weights {f : F →ᵃ[ℝ] ℝ} {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∑ i, w i = 1) (v : ι → F) : f (∑ i, w i • v i) = ∑ i, w i * f (v i) := by
  have h := Finset.map_affineCombination (Finset.univ) v w hw f
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ (by simpa using hw)] at h
  simpa [smul_eq_mul] using h

/-- An affine function `≤ c` at the vertices and `< c` at one vertex is `< c` on the open
face. -/
theorem lt_on_openFace_of_exists_vertex_lt [FiniteDimensional ℝ F] {s : Finset F}
    (hs : AffineIndependent ℝ ((↑) : s → F)) {f : F →ᵃ[ℝ] ℝ} {c : ℝ}
    (hle : ∀ v ∈ s, f v ≤ c) (hlt : ∃ v ∈ s, f v < c) {y : F} (hy : y ∈ openHull s) :
    f y < c := by
  obtain ⟨w, hw0, hw1, rfl⟩ := exists_weights_of_mem_openFace hs hy
  rw [affine_apply_sum_weights w hw1]
  obtain ⟨v₀, hv₀, hlt₀⟩ := hlt
  calc ∑ v, w v * f v < ∑ v : s, w v * c := by
        refine Finset.sum_lt_sum (fun v _ => mul_le_mul_of_nonneg_left (hle v v.2) (hw0 v).le)
          ⟨⟨v₀, hv₀⟩, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt₀ (hw0 _)⟩
    _ = c := by rw [← Finset.sum_mul, hw1, one_mul]

/-- An affine function `≤ c` at the vertices is `≤ c` on the hull. -/
theorem le_on_convexHull {s : Finset F} {f : F →ᵃ[ℝ] ℝ} {c : ℝ} (hle : ∀ v ∈ s, f v ≤ c) :
    ∀ y ∈ convexHull ℝ (s : Set F), f y ≤ c := by
  have : convexHull ℝ (s : Set F) ⊆ {y | f y ≤ c} :=
    convexHull_min (fun v hv => hle v hv) ((convex_Iic c).affine_preimage f)
  exact fun y hy => this hy

/-- An affine function `≥ c` at the vertices is `≥ c` on the hull. -/
theorem ge_on_convexHull {s : Finset F} {f : F →ᵃ[ℝ] ℝ} {c : ℝ} (hge : ∀ v ∈ s, c ≤ f v) :
    ∀ y ∈ convexHull ℝ (s : Set F), c ≤ f y := by
  have : convexHull ℝ (s : Set F) ⊆ {y | c ≤ f y} :=
    convexHull_min (fun v hv => hge v hv) ((convex_Ici c).affine_preimage f)
  exact fun y hy => this hy

end TopComb
