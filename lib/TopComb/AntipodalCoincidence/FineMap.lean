module

public import TopComb.AntipodalCoincidence.Theorem
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph

@[expose] public section

/-!
# Fine colored triangulations of the sphere

A `FineColoredMap d δ` is the data used to turn closed coverings of `Sᵈ` into labelings: a
simplicial complex `T`, a map `c : Sᵈ → |T|`, positions `w v ∈ Sᵈ` of the vertices and colors
`col v ∈ [d + 1]` that are pairwise different on every face, such that the vertices of every face
are placed within `δ` of each other and the vertices of the support of `c x` within `δ` of `x`.
No symmetry is required.

`nonempty_fineColoredMap_of_chart`: such data exist for every `δ > 0` as soon as `Sᵈ` is a
retract of the realization of a finite complex of dimension at most `d` (a continuous
`p : Sᵈ → |K|` with a continuous left inverse `s`). `T` is the barycentric subdivision of the
`m`-th edgewise subdivision of `K` for large `m`; a vertex of `T` is a face `F` of the edgewise
subdivision, placed at `s` of its barycenter and colored `|F| - 1`. The faces of the edgewise
subdivision have barycentric diameter at most `1 / m` (`abs_sub_edgewisePoint_le_of_subset`), and
`s` is uniformly continuous on the compact space `|K|`.
-/

noncomputable section

open Set Finset AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb.AntipodalCoincidence

open Examples

/-- Fine colored data on `Sᵈ` at scale `δ`. -/
structure FineColoredMap (d : ℕ) (δ : ℝ) where
  /-- The vertices. -/
  V : Type
  /-- The complex. -/
  T : AbstractSimplicialComplex V
  /-- The map from the sphere. -/
  c : C(Sphere d, T.Realization)
  /-- The positions of the vertices. -/
  w : V → Sphere d
  /-- The colors of the vertices. -/
  col : V → Fin (d + 1)
  col_injOn : ∀ τ ∈ T, Set.InjOn col τ
  dist_face : ∀ τ ∈ T, ∀ v ∈ τ, ∀ v' ∈ τ, dist (w v) (w v') < δ
  dist_point : ∀ x, ∀ v ∈ (c x).1.support, dist (w v) x < δ

section Edgewise

variable {ι : Type} [LinearOrder ι] {K : AbstractSimplicialComplex ι} {m : ℕ}

/-- Two points of `|sd_m K|` supported in one face have barycentric coordinates in `|K|` within
`2 / m`. -/
theorem abs_sub_le_of_support_subset (y y' : (K.edgewiseSubdivision m).Realization)
    {ρ : Finset (K.EdgewiseVertex m)} (hρ : ρ ∈ K.edgewiseSubdivision m)
    (hy : y.1.support ⊆ ρ) (hy' : y'.1.support ⊆ ρ) (i : ι) :
    |(edgewiseSubdivisionRealizationMap K m y).1 i -
      (edgewiseSubdivisionRealizationMap K m y').1 i| ≤ 2 * (m : ℝ)⁻¹ := by
  obtain ⟨u, hu⟩ := (K.edgewiseSubdivision m).isRelLowerSet_faces.prop_of_mem hρ
  have h1 := abs_sub_edgewisePoint_le_of_subset y hρ hy hu i
  have h2 := abs_sub_edgewisePoint_le_of_subset y' hρ hy' hu i
  calc _ = |((edgewiseSubdivisionRealizationMap K m y).1 i - TauCeti.edgewisePoint u.1 i) -
        ((edgewiseSubdivisionRealizationMap K m y').1 i - TauCeti.edgewisePoint u.1 i)| := by
          ring_nf
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := by linarith

end Edgewise

/-- Barycentric subdivision: a face-vertex in the support of a point lies in the support of its
image. -/
theorem subset_support_barycentricSubdivisionRealizationMap {ι : Type}
    {E : AbstractSimplicialComplex ι}
    (r : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      E.toPreAbstractSimplicialComplex).Realization) {F : TauCeti.SetLike.Face E}
    (hF : F ∈ r.1.support) : F.1 ⊆ (barycentricSubdivisionRealizationMap E r).1.support := by
  classical
  intro u hu
  rw [Finsupp.mem_support_iff, barycentricSubdivisionRealizationMap_val,
    barycentricSubdivisionLinearMap_apply]
  have hpos : 0 < r.1 F * (F.1.card : ℝ)⁻¹ := by
    have := Realization.pos_of_mem_support _ r hF
    have hc : (0 : ℝ) < F.1.card := by
      exact_mod_cast Finset.card_pos.2 ⟨u, hu⟩
    positivity
  refine ne_of_gt (lt_of_lt_of_le hpos ?_)
  have := Finset.single_le_sum (f := fun G : TauCeti.SetLike.Face E =>
      r.1 G * if u ∈ G.1 then (G.1.card : ℝ)⁻¹ else 0) (fun G _ => ?_) hF
  · simpa [hu] using this
  · have := Realization.nonneg _ r G
    split_ifs <;> positivity

/-- The barycenter of a face has the face as its support. -/
theorem support_faceBarycenter {ι : Type} {E : AbstractSimplicialComplex ι}
    (F : TauCeti.SetLike.Face E) : (faceBarycenter E F).support = F.1 := by
  classical
  ext u
  rw [Finsupp.mem_support_iff, faceBarycenter_apply]
  split_ifs with hu
  · simp only [hu, iff_true, ne_eq, inv_eq_zero, Nat.cast_eq_zero]
    exact (Finset.card_pos.2 ⟨u, hu⟩).ne'
  · simp [hu]

/-- **Fine colored data from a chart.** If `Sᵈ` is a retract of the realization of a finite
complex `K` with faces of at most `d + 1` vertices, there are fine colored data on `Sᵈ` at every
scale `δ > 0`. -/
theorem nonempty_fineColoredMap_of_chart {ι : Type} [Finite ι] (K : AbstractSimplicialComplex ι)
    {d : ℕ} (hK : ∀ σ ∈ K, σ.card ≤ d + 1) (p : C(Sphere d, K.Realization))
    (s : C(K.Realization, Sphere d)) (hsp : ∀ x, s (p x) = x) {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (FineColoredMap d δ) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  -- uniform continuity of `s` in barycentric coordinates
  have hfin : K.faces.Finite := Set.toFinite _
  set e := K.realizationHomeomorphRange hfin
  have : CompactSpace (range fun x : K.Realization => (x.1 : ι → ℝ)) := e.compactSpace
  have huc : UniformContinuous (s ∘ e.symm) :=
    CompactSpace.uniformContinuous_of_continuous (s.continuous.comp e.symm.continuous)
  obtain ⟨η, hη, hηs⟩ := Metric.uniformContinuous_iff.1 huc δ hδ
  have hclose : ∀ P Q : K.Realization, (∀ i, |P.1 i - Q.1 i| ≤ η / 2) →
      dist (s P) (s Q) < δ := by
    intro P Q hPQ
    have hle : ‖(P.1 : ι → ℝ) - Q.1‖ ≤ η / 2 :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
        rw [Pi.sub_apply, Real.norm_eq_abs]; exact hPQ i
    have h := @hηs (e P) (e Q) (by
      rw [Subtype.dist_eq, dist_eq_norm, coe_realizationHomeomorphRange_apply,
        coe_realizationHomeomorphRange_apply]
      linarith)
    simpa using h
  -- the edgewise subdivision
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / η)
  have hm0 : m ≠ 0 := by
    rintro rfl
    have : (0 : ℝ) < 4 / η := by positivity
    simp at hm; linarith
  have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have hmη : 2 * (m : ℝ)⁻¹ ≤ η / 2 := by
    rw [div_lt_iff₀ hη] at hm
    rw [← div_eq_mul_inv, div_le_iff₀ hmpos]
    linarith
  set E := K.edgewiseSubdivision m
  let Ψ := edgewiseSubdivisionRealizationHomeomorph K hm0
  have hΨ : ∀ y, Ψ y = edgewiseSubdivisionRealizationMap K m y := fun y =>
    edgewiseSubdivisionRealizationHomeomorph_apply hm0 y
  have hE : ∀ ρ ∈ E, ρ.card ≤ d + 1 := fun ρ hρ =>
    (card_le_of_mem_edgewiseSubdivision hρ).trans
      (hK _ (biUnion_image_mem_of_mem_edgewiseSubdivision hρ))
  have hnear : ∀ (y y' : E.Realization) (ρ : Finset (K.EdgewiseVertex m)), ρ ∈ E →
      y.1.support ⊆ ρ → y'.1.support ⊆ ρ → dist (s (Ψ y)) (s (Ψ y')) < δ :=
    fun y y' ρ hρ hy hy' => hclose _ _ fun i => by
      rw [hΨ, hΨ]
      exact (abs_sub_le_of_support_subset y y' hρ hy hy' i).trans hmη
  -- the barycentric subdivision
  let T := TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    E.toPreAbstractSimplicialComplex
  let B := barycentricSubdivisionRealizationHomeomorph E
  have hB : ∀ r, B r = barycentricSubdivisionRealizationMap E r := fun r =>
    barycentricSubdivisionRealizationHomeomorph_apply E r
  have hBv : ∀ F, (B (AbstractSimplicialComplex.vertex T F)).1.support = F.1 := fun F => by
    rw [hB, barycentricSubdivisionRealizationMap_vertex, support_faceBarycenter]
  have hcard : ∀ F : TauCeti.SetLike.Face E.toPreAbstractSimplicialComplex,
      F.1.card - 1 < d + 1 := fun F => by
    have := hE F.1 F.2
    have := (E.isRelLowerSet_faces.prop_of_mem F.2).card_pos
    omega
  refine ⟨{ V := TauCeti.SetLike.Face E.toPreAbstractSimplicialComplex
            T := T
            c := ⟨fun x => B.symm (Ψ.symm (p x)), by fun_prop⟩
            w := fun F => s (Ψ (B (AbstractSimplicialComplex.vertex T F)))
            col := fun F => ⟨F.1.card - 1, hcard F⟩
            col_injOn := ?_
            dist_face := ?_
            dist_point := ?_ }⟩
  · intro τ hτ F hF F' hF' h
    have h' : F.1.card = F'.1.card := by
      have := congrArg Fin.val h
      have h1 := (E.isRelLowerSet_faces.prop_of_mem F.2).card_pos
      have h2 := (E.isRelLowerSet_faces.prop_of_mem F'.2).card_pos
      simp only at this
      omega
    apply Subtype.ext
    rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
      hτ hF hF' with hs | hs
    · exact eq_of_subset_of_card_le hs h'.ge
    · exact (eq_of_subset_of_card_le hs h'.le).symm
  · intro τ hτ F hF F' hF'
    rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
      hτ hF hF' with hs | hs
    · exact hnear _ _ F'.1 F'.2 (by rw [hBv]; exact hs) (by rw [hBv])
    · exact hnear _ _ F.1 F.2 (by rw [hBv]) (by rw [hBv]; exact hs)
  · intro x F hF
    set q := Ψ.symm (p x)
    have hq : B (B.symm q) = q := B.apply_symm_apply q
    have hsub : F.1 ⊆ q.1.support := by
      have := subset_support_barycentricSubdivisionRealizationMap (B.symm q) hF
      rwa [← hB, hq] at this
    have h := hnear (B (AbstractSimplicialComplex.vertex T F)) q q.1.support (support_mem E q)
      (by rw [hBv]; exact hsub) subset_rfl
    rwa [Homeomorph.apply_symm_apply, hsp] at h

end TopComb.AntipodalCoincidence
