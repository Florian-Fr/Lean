module

public import TopComb.Index.BoundaryDegree
public import TopComb.Index.SphereDegree

@[expose] public section

/-!
# Lemma 2.1 for compact oriented manifolds with boundary

Lemma 2.1 of arXiv:1902.00935 (Proposition 4.5 of Outerelo–Ruiz): for a compact oriented
`(n + 1)`-manifold `W` with boundary `X` and a continuous `f : W → ℝ^{n+1}` with finitely many
zeros, none on `X`, the degree of `f/|f| : X → Sⁿ` is the sum of the local degrees of `f` at its
zeros.

A compact manifold with boundary is a compact Hausdorff space `W` containing its interior, an
oriented `(m + 2)`-manifold `M`, as an open subset `ι(M)` whose complement `∂W` is collared. The
boundary carries the boundary orientation, given by the image `∂[W, ∂W]` of the relative
fundamental class (`TopComb.BoundaryDegree.boundaryClass`), and the sphere `S(V)` of a real inner
product space of dimension `m + 2` carries its orientation as the boundary of the unit ball
(`TopComb.BoundaryDegree.sphereClass`). Local degrees are the local homological indices
`TauCeti.HomologicalOrientation.localIndex` of `f ∘ ι`.
-/

noncomputable section

open Set Metric Module Topology TauCeti TopComb TopComb.BoundaryDegree

namespace StiefelBU

variable {W M E G V : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m : ℕ}
  [Fact (finrank ℝ V = m + 1 + 1)] {ι : M → W}

omit [T2Space W] [CompactSpace W] [T2Space M] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The zeros of `f ∘ ι` in the interior, for `f` with finitely many zeros. -/
theorem finite_interiorZeros (hι : IsOpenEmbedding ι) (f : C(W, V)) (hfin : (f ⁻¹' {0}).Finite) :
    ((f.comp ⟨ι, hι.continuous⟩) ⁻¹' {0}).Finite := by
  have h : (ι ⁻¹' (f ⁻¹' {0})).Finite := Set.Finite.preimage hι.injective.injOn hfin
  exact h

/-- **Lemma 2.1 of arXiv:1902.00935, homological form.** For a compact manifold `W` with oriented
interior `M` and collared boundary `∂W`, and a continuous `f : W → V` with finitely many zeros,
none on `∂W`, the map `f/|f| : ∂W → S(V)` carries the boundary orientation class `∂[W, ∂W]` to
the sum of the local degrees of `f` at its zeros times the orientation class of `S(V)`. -/
theorem lemma_2_1_boundaryClass (o : HomologicalOrientation M E (m + 1 + 1))
    (hE : finrank ℝ E = m + 1 + 1) (hι : IsOpenEmbedding ι)
    (hcol : IsCollared (Subtype.val : ((range ι)ᶜ : Set W) → W))
    (oV : HomologicalOrientation V V (m + 1 + 1)) (f : C(W, V))
    (hf : ∀ z ∈ (range ι)ᶜ, f z ≠ 0) (hfin : (f ⁻¹' {0}).Finite) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj Rℤ).map
        (TopCat.ofHom (boundaryMap ι f hf)) (boundaryClass o hE hι hcol) =
      (∑ x ∈ (finite_interiorZeros hι f hfin).toFinset,
        o.localIndex oV (f.comp ⟨ι, hι.continuous⟩) x) • sphereClass oV :=
  map_boundaryClass_eq_sum_localIndex o hE hι hcol oV f hf _

/-- **Lemma 2.1 of arXiv:1902.00935.** Let `W` be a compact manifold whose interior `M` is an
oriented `(m + 2)`-manifold and whose boundary `∂W` is a collared `(m + 1)`-manifold with the
boundary orientation, and let `S(V)` carry its orientation as the boundary of the unit ball of
`V`, `dim V = m + 2`. For every continuous `f : W → V` with finitely many zeros, none on `∂W`, the
degree of `f/|f| : ∂W → S(V)` is the sum of the local degrees of `f` at its zeros. -/
theorem lemma_2_1_manifold (o : HomologicalOrientation M E (m + 1 + 1))
    (hE : finrank ℝ E = m + 1 + 1) (hι : IsOpenEmbedding ι)
    (hcol : IsCollared (Subtype.val : ((range ι)ᶜ : Set W) → W))
    [ChartedSpace G ((range ι)ᶜ : Set W)]
    (oB : HomologicalOrientation ((range ι)ᶜ : Set W) G (m + 1)) (hG : finrank ℝ G = m + 1)
    (hB : ∀ z, (oB z).val =
      singularHomologyToLocalHomology Rℤ z (m + 1) (boundaryClass o hE hι hcol))
    (oV : HomologicalOrientation V V (m + 1 + 1))
    (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
    (hS : oS.fundamentalClass (by simp) = sphereClass oV) (f : C(W, V))
    (hf : ∀ z ∈ (range ι)ᶜ, f z ≠ 0) (hfin : (f ⁻¹' {0}).Finite) :
    oB.degree oS hG (boundaryMap ι f hf) =
      ∑ x ∈ (finite_interiorZeros hι f hfin).toFinset,
        o.localIndex oV (f.comp ⟨ι, hι.continuous⟩) x :=
  degree_boundary_eq_sum_localIndex o hE hι hcol oB hG hB oV oS hS f hf _

/-- The boundary orientation of Lemma 2.1 exists: a collared boundary that is a manifold of
dimension `m + 1` has an orientation whose local orientations are the images of `∂[W, ∂W]`. -/
theorem lemma_2_1_boundaryOrientation (o : HomologicalOrientation M E (m + 1 + 1))
    (hE : finrank ℝ E = m + 1 + 1) (hι : IsOpenEmbedding ι)
    (hcol : IsCollared (Subtype.val : ((range ι)ᶜ : Set W) → W))
    [ChartedSpace G ((range ι)ᶜ : Set W)] :
    ∃ oB : HomologicalOrientation ((range ι)ᶜ : Set W) G (m + 1), ∀ z,
      (oB z).val = singularHomologyToLocalHomology Rℤ z (m + 1) (boundaryClass o hE hι hcol) :=
  exists_boundaryOrientation o hE hι hcol

/-- The sphere orientation of Lemma 2.1 exists for spheres of dimension at least two. -/
theorem lemma_2_1_sphereOrientation (hm : 1 ≤ m) (oV : HomologicalOrientation V V (m + 1 + 1)) :
    ∃ oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1),
      oS.fundamentalClass (by simp) = sphereClass oV := by
  obtain ⟨oS⟩ := SphereDegree.nonempty_orientation_sphere (V := V) (n := m + 1) (by omega)
  exact exists_orientation_fundamentalClass_eq_sphereClass oV oS

end StiefelBU
