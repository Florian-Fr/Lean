module

public import TopComb.Dimension.HopfExtension.RelativeStep
public import TopComb.Dimension.NerveMap
public import TopComb.TopObstruction.BoundaryClass

@[expose] public section

/-!
# Covering dimension and extension of maps into spheres

`HopfExtension.hasCoveringDimLE_of_forall_sphere_extension`: let `X` be paracompact Hausdorff with
`dim X ≤ n + 1`. If for every closed `A ⊆ X` every map `A → Sⁿ` extends to `X`, then `dim X ≤ n`.
Together with `exists_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract` this is the
characterization of the dimension by the extension of maps into spheres (W. Hurewicz and H. Wallman,
*Dimension Theory*, Theorem VI 4, for separable metric spaces).

For the proof let `ρ` be a partition of unity of order at most `n + 2`. On the closed set where only
the members of a set `s` of `n + 2` indices are nonzero the barycentric map of `ρ` takes values in a
simplex of dimension `n + 1`. The extension property replaces it by a map into the boundary of the
simplex, without a change at the points that are mapped to the boundary. The coordinates of the map
obtained in this way define a cover of order at most `n + 1`.
-/

noncomputable section

open Convexity Finset Topology AbstractSimplicialComplex
open TopComb.TopObstruction

namespace TopComb.HopfExtension

/-- The boundary of the simplex with `n + 2` vertices is homeomorphic to `Sⁿ`. -/
theorem nonempty_rim_homeomorph_sphere (n : ℕ) :
    Nonempty (Rim (n + 1) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  have he : (⊤ : AbstractSimplicialComplex (Fin (n + 2))).skeleton n =
      standardSuccSimplexBoundary n := by
    apply SetLike.ext
    intro s
    rw [mem_skeleton, TauCeti.AbstractSimplicialComplex.mem_top_iff,
      mem_standardSuccSimplexBoundary_iff, Finset.ssubset_univ_iff,
      ← Finset.card_lt_iff_ne_univ, Fintype.card_fin]
    exact and_congr_right' (by omega)
  have h := layerHomeomorph n (n + 2)
  rw [he] at h
  exact ⟨h.symm.trans (realizationStandardSuccSimplexBoundaryHomeomorphSphere n)⟩

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- **Dimension and extension of maps into spheres.** Let `X` be paracompact Hausdorff with
`dim X ≤ n + 1`. If every map from a closed subset of `X` to `Sⁿ` extends to `X`, then
`dim X ≤ n`. -/
theorem hasCoveringDimLE_of_forall_sphere_extension [ParacompactSpace X] [T2Space X]
    (hdim : HasCoveringDimLE X (n + 1))
    (h : ∀ A : Set X, IsClosed A →
      ∀ φ : C(A, Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
        ∃ F : C(X, Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1), ∀ a : A, F a = φ a) :
    HasCoveringDimLE X n := by
  classical
  intro k U hUo hUc
  obtain ⟨ρ, hρ, hcard⟩ := exists_partitionOfUnity_card_finsupport_le hdim U hUo hUc
  obtain ⟨e⟩ := nonempty_rim_homeomorph_sphere n
  let C (s : Finset (Fin k)) : Set X := {x | ρ.finsupport x ⊆ s}
  have hC (s) : IsClosed (C s) := isClosed_finsupport_subset ρ s
  let D : Set X := {x | (ρ.finsupport x).card ≤ n + 1}
  have hD : IsClosed D := by
    have : D = ⋃ s ∈ {s : Finset (Fin k) | s.card ≤ n + 1}, C s := by
      ext x
      simp only [D, C, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      exact ⟨fun hx => ⟨_, hx, Subset.refl _⟩, fun ⟨s, hs, hx⟩ => (card_le_card hx).trans hs⟩
    rw [this]
    exact (Set.toFinite _).isClosed_biUnion fun s _ => hC s
  -- the maps into the boundaries of the simplices
  have hG (s : Finset (Fin k)) (hs : s.card = n + 2) : ∃ G : C(X, Rim (n + 1)),
      ∀ x ∈ C s, x ∈ D → (G x).1.map (s.orderEmbOfFin hs) = partitionWeights ρ x := by
    obtain ⟨q, hq⟩ := exists_partitionCoordinates ρ s hs
    have hc (x : (C s ∩ D : Set X)) : (q ⟨x.1, x.2.1⟩).weights.support.card ≤ n + 1 := by
      have h1 : (q ⟨x.1, x.2.1⟩).weights.support.card =
          (partitionWeights ρ x.1).weights.support.card := by
        rw [← hq ⟨x.1, x.2.1⟩, StdSimplex.weights_map,
          Finsupp.support_mapDomain_of_nonneg (fun i => (q ⟨x.1, x.2.1⟩).nonneg i),
          card_image_of_injective _ (s.orderEmbOfFin hs).injective]
      rw [h1, support_partitionWeights]
      exact x.2.2
    let φ : C((C s ∩ D : Set X), Rim (n + 1)) := ⟨fun x => ⟨q ⟨x.1, x.2.1⟩, hc x⟩,
      (q.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
    obtain ⟨F, hF⟩ := h _ ((hC s).inter hD) ⟨fun x => e (φ x), e.continuous.comp φ.continuous⟩
    refine ⟨⟨fun x => e.symm (F x), e.symm.continuous.comp F.continuous⟩, fun x hx hxD => ?_⟩
    have h1 : e.symm (F x) = φ ⟨x, hx, hxD⟩ := by
      rw [hF ⟨x, hx, hxD⟩]
      exact e.symm_apply_apply _
    change (e.symm (F x)).1.map _ = _
    rw [h1]
    exact hq ⟨x, hx⟩
  choose G hG using hG
  -- the barycentric map of the reduced partition of unity
  let μ (x : X) : StdSimplex ℝ (Fin k) := if hx : (ρ.finsupport x).card = n + 2 then
    (G _ hx x).1.map ((ρ.finsupport x).orderEmbOfFin hx) else partitionWeights ρ x
  have hμD (x) (hx : x ∈ D) : μ x = partitionWeights ρ x :=
    dite_eq_right fun h' => by
      have : (ρ.finsupport x).card ≤ n + 1 := hx
      omega
  have hμC (s) (hs : s.card = n + 2) (x) (hx : x ∈ C s) :
      μ x = (G s hs x).1.map (s.orderEmbOfFin hs) := by
    by_cases h1 : x ∈ D
    · rw [hμD x h1, hG s hs x hx h1]
    · have h2 : ρ.finsupport x = s := eq_of_subset_of_card_le hx (by
        have : ¬ (ρ.finsupport x).card ≤ n + 1 := h1
        omega)
      subst h2
      exact dite_eq_left hs
  have hμc (i : Fin k) : Continuous fun x => (μ x).weights i := by
    let S := {s : Finset (Fin k) // s.card = n + 2}
    let E : Option S → Set X := fun o => o.elim D fun s => C s.1
    have hE : ⋃ o, E o = Set.univ := by
      refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
      by_cases h1 : x ∈ D
      · exact ⟨none, h1⟩
      · refine ⟨some ⟨ρ.finsupport x, ?_⟩, Subset.refl _⟩
        have h2 : ¬ (ρ.finsupport x).card ≤ n + 1 := h1
        have h3 := hcard x
        omega
    rw [← continuousOn_univ, ← hE]
    refine (locallyFinite_of_finite E).continuousOn_iUnion (fun o => ?_) fun o => ?_
    · cases o with
      | none => exact hD
      | some s => exact hC s.1
    · cases o with
      | none =>
        refine ((ρ i).continuous.continuousOn (s := D)).congr fun x hx => ?_
        rw [hμD x hx, partitionWeights_apply]
      | some s =>
        have h1 : Continuous fun x => ((G s.1 s.2 x).1.map (s.1.orderEmbOfFin s.2)).weights i :=
          (StdSimplex.continuous_weights_apply ℝ i).comp ((StdSimplex.continuous_map ℝ _).comp
            (continuous_subtype_val.comp (G s.1 s.2).continuous))
        refine (h1.continuousOn (s := C s.1)).congr fun x hx => ?_
        rw [hμC s.1 s.2 x hx]
  have hμs (x : X) : (μ x).weights.support ⊆ ρ.finsupport x := by
    by_cases h1 : x ∈ D
    · rw [hμD x h1, support_partitionWeights]
    · have h2 : (ρ.finsupport x).card = n + 2 := by
        have h2 : ¬ (ρ.finsupport x).card ≤ n + 1 := h1
        have h3 := hcard x
        omega
      rw [hμC _ h2 x (Subset.refl _)]
      refine (support_map_subset _ _).trans ?_
      simp
  have hμk (x : X) : (μ x).weights.support.card ≤ n + 1 := by
    by_cases h1 : x ∈ D
    · rw [hμD x h1, support_partitionWeights]
      exact h1
    · have h2 : (ρ.finsupport x).card = n + 2 := by
        have h2 : ¬ (ρ.finsupport x).card ≤ n + 1 := h1
        have h3 := hcard x
        omega
      rw [hμC _ h2 x (Subset.refl _)]
      exact (card_support_map_le _ _).trans (G _ h2 x).2
  refine ⟨fun i => {x | (μ x).weights i ≠ 0}, fun i => isOpen_ne_fun (hμc i) continuous_const,
    fun i x hx => ?_, ?_, fun x => ?_⟩
  · exact Nerve.mem_of_isSubordinate ρ hρ
      ((ρ.mem_finsupport x).1 (hμs x (Finsupp.mem_support_iff.2 hx)))
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := (μ x).support_weights_nonempty
    exact Set.mem_iUnion.2 ⟨i, Finsupp.mem_support_iff.1 hi⟩
  · refine le_trans (le_of_eq ?_) (hμk x)
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp

end TopComb.HopfExtension
