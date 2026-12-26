module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.HalfSpace
public import TopComb.LocalHomology.Munkres

/-!
# Buchsbaum complexes

A finite simplicial complex `K` is *Buchsbaum over `R`* if it is pure and the reduced homology of
the link of every nonempty face vanishes below the dimension of this link. So the Buchsbaum property
is the Cohen–Macaulay property without the condition on the homology of `K` itself. For a field `R`
this is the characterization of the complexes with a Buchsbaum face ring due to P. Schenzel (1981),
which is used here as the definition; the ring-theoretic notion does not appear.

* `TopComb.IsBuchsbaum`: the definition.
* `TopComb.isBuchsbaum_iff_vertex`: `K` is Buchsbaum if and only if it is pure and the links of the
  vertices are Cohen–Macaulay.
* `TopComb.LocalHomology.isBuchsbaum_iff_of_homeomorph`: a triangulation of dimension `d` of a space
  `X` is Buchsbaum if and only if the local homology of `X` vanishes below `d`.
* `TopComb.LocalHomology.isBuchsbaum_congr`: **the Buchsbaum property is a topological invariant.**
* `TopComb.LocalHomology.isCohenMacaulay_iff_isBuchsbaum`: `K` is Cohen–Macaulay if and only if it
  is Buchsbaum and `H̃_i(K; R) = 0` for `i < d`.
* `TopComb.LocalHomology.isBuchsbaum_of_homologyManifold`: triangulations of homology manifolds,
  with or without boundary, are Buchsbaum.
* `TopComb.LocalHomology.isBuchsbaum_of_chartedSpace`,
  `TopComb.LocalHomology.isBuchsbaum_of_chartedSpace_halfSpace`: triangulations of topological
  manifolds, without or with boundary, are Buchsbaum over every commutative ring.

## References

* P. Schenzel, *On the number of faces of simplicial complexes and the purity of Frobenius*, Math.
  Z. 178 (1981), 125–142.
* I. Novik and E. Swartz, *Gorenstein rings through face rings of manifolds*, arXiv:0711.0783.
-/

@[expose] public section

open CategoryTheory Limits Topology TauCeti PreAbstractSimplicialComplex
open TauCeti.PreAbstractSimplicialComplex

namespace TopComb

section Definition

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
  {d : ℕ}

variable (R K) in
/-- A complex `K` is **Buchsbaum over `R`** if it is pure and for every nonempty face `σ` the
reduced homology of the link of `σ` with coefficients in `R` vanishes in all degrees below the
dimension of the link. -/
def IsBuchsbaum : Prop :=
  (∃ d, IsPure K d) ∧ ∀ σ ∈ K, IsAcyclicBelowDim R (link K σ)

/-- Cohen–Macaulay complexes on a finite set of vertices are Buchsbaum. -/
theorem IsCohenMacaulay.isBuchsbaum [Nontrivial R] [Finite ι] (h : IsCohenMacaulay R K) :
    IsBuchsbaum R K :=
  have := Fintype.ofFinite ι
  ⟨h.exists_isPure (n := Fintype.card ι) fun τ _ => τ.card_le_univ, fun σ hσ => h σ (.inr hσ)⟩

theorem isBuchsbaum_iff_of_isPure (hK : IsPure K d) (hne : K ≠ ⊥) :
    IsBuchsbaum R K ↔ ∀ σ ∈ K, IsAcyclicBelow R (link K σ) (d + 1 - σ.card) := by
  constructor
  · rintro ⟨-, h⟩ σ hσ
    rcases le_or_gt σ.card d with hd | hd
    · obtain ⟨τ, hτ, hτd⟩ := exists_mem_link_card_eq hK hne (.inr hσ) hd
      exact hτd ▸ h σ hσ τ hτ
    · rw [Nat.sub_eq_zero_of_le hd]
      exact isAcyclicBelow_zero
  · exact fun h => ⟨⟨d, hK⟩, fun σ hσ τ hτ =>
      (h σ hσ).mono (by have := card_le_of_mem_link hK hτ; omega)⟩

/-- A complex is Buchsbaum if and only if it is pure and the links of its vertices are
Cohen–Macaulay. -/
theorem isBuchsbaum_iff_vertex :
    IsBuchsbaum R K ↔ (∃ d, IsPure K d) ∧ ∀ v, {v} ∈ K → IsCohenMacaulay R (link K {v}) := by
  refine and_congr_right fun _ => ⟨fun h v hv σ hσ => ?_, fun h σ hσ => ?_⟩
  · obtain ⟨hdis, hσv⟩ := (mem_augFaces_link (.inr hv)).mp hσ
    rw [link_link hdis.symm]
    refine h _ ?_
    rw [Finset.union_comm]
    exact (mem_augFaces_of_nonempty ⟨v, by simp⟩).mp hσv
  · obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
    have hvK := singleton_mem_of_mem hσ hv
    rw [← link_link_singleton_erase hv]
    refine h v hvK _ ((mem_augFaces_link (.inr hvK)).mpr ⟨by simp, .inr ?_⟩)
    rwa [Finset.union_comm, Finset.singleton_union, Finset.insert_erase hv]

theorem isBuchsbaum_bot : IsBuchsbaum R (⊥ : PreAbstractSimplicialComplex ι) :=
  ⟨⟨0, isPure_iff.mpr fun _ h => (notMem_bot h).elim⟩, fun _ h => (notMem_bot h).elim⟩

end Definition

namespace LocalHomology

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {d : ℕ} {ι κ : Type*} [Finite ι]
  [Finite κ] [DecidableEq ι] [DecidableEq κ] {K : PreAbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex κ}

/-- If the local homology of the polyhedron vanishes below the dimension, the complex is pure. -/
theorem isPure_of_isLocallyAcyclicBelow [Nontrivial R] (hd : ∀ σ ∈ K, σ.card ≤ d + 1)
    (e : Nerve.Poly K ≃ₜ X) (h : IsLocallyAcyclicBelow R X d) : IsPure K d := by
  rw [isLocallyAcyclicBelow_iff e] at h
  refine isPure_iff.mpr fun ρ hρ => ?_
  obtain ⟨σ, hρσ, hσ⟩ := (Set.toFinite K.faces).exists_le_maximal hρ
  have hσK : σ ∈ K := hσ.prop
  refine ⟨σ, hσK, hρσ, le_antisymm (hd σ hσK) ?_⟩
  by_contra! hlt
  obtain ⟨v, hv⟩ := ((h σ hσK).mono (by omega : 1 ≤ d + 1 - σ.card)).exists_mem
  obtain ⟨-, hdis, hv⟩ := mem_link.mp hv
  have := hσ.le_of_ge hv (Finset.subset_union_right)
  exact Finset.disjoint_singleton_left.mp hdis (this (by simp))

/-- **Buchsbaum complexes and local homology.** A triangulation `K` of dimension `d` of a space `X`
is Buchsbaum over `R` if and only if `H_i(X, X ∖ {x}; R) = 0` for all points `x` and all `i < d`. -/
theorem isBuchsbaum_iff_of_homeomorph [Nontrivial R] (hd : ∀ σ ∈ K, σ.card ≤ d + 1)
    (hσ : ∃ σ ∈ K, σ.card = d + 1) (e : Nerve.Poly K ≃ₜ X) :
    IsBuchsbaum R K ↔ IsLocallyAcyclicBelow R X d := by
  have hne : K ≠ ⊥ := by
    rintro rfl
    exact hσ.elim fun _ h => notMem_bot h.1
  constructor
  · intro h
    obtain ⟨d', hd'⟩ := h.1
    obtain ⟨σ, hσ, hc⟩ := hσ
    obtain ⟨τ, hτ, -, hτc⟩ := isPure_iff.mp hd' σ hσ
    have h₁ := hd'.card_le hσ
    have h₂ := hd τ hτ
    obtain rfl : d = d' := by omega
    exact (isLocallyAcyclicBelow_iff e).mpr ((isBuchsbaum_iff_of_isPure hd' hne).mp h)
  · intro h
    exact (isBuchsbaum_iff_of_isPure (isPure_of_isLocallyAcyclicBelow hd e h) hne).mpr
      ((isLocallyAcyclicBelow_iff e).mp h)

/-- **The Buchsbaum property is a topological invariant.** -/
theorem isBuchsbaum_congr [Nontrivial R] (e : Nerve.Poly K ≃ₜ Nerve.Poly L) :
    IsBuchsbaum R K ↔ IsBuchsbaum R L := by
  by_cases hK : K = ⊥
  · have hL : L = ⊥ := by
      by_contra hL
      exact nonempty_poly_iff.mp ((nonempty_poly_iff.mpr hL).map e.symm) hK
    subst hK hL
    exact iff_of_true isBuchsbaum_bot isBuchsbaum_bot
  have hL : L ≠ ⊥ := nonempty_poly_iff.mp ((nonempty_poly_iff.mpr hK).map e)
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  obtain ⟨d, hd, hσ⟩ := (FaceRing.eq_bot_or_exists_card_eq K).resolve_left hK
  obtain ⟨d', hd', hσ'⟩ := (FaceRing.eq_bot_or_exists_card_eq L).resolve_left hL
  obtain rfl := dimension_eq_of_homeomorph hd hσ hd' hσ' e
  obtain ⟨n, f, hf, ⟨e'⟩⟩ := exists_relabel L
  rw [isBuchsbaum_iff_of_homeomorph hd hσ (e.trans e'), isBuchsbaum_iff_of_homeomorph hd' hσ' e']

/-- A complex of dimension `d` is Cohen–Macaulay if and only if it is Buchsbaum and its reduced
homology vanishes below degree `d`. -/
theorem isCohenMacaulay_iff_isBuchsbaum [Nontrivial R] (hd : ∀ σ ∈ K, σ.card ≤ d + 1)
    (hσ : ∃ σ ∈ K, σ.card = d + 1) :
    IsCohenMacaulay R K ↔ IsBuchsbaum R K ∧ IsAcyclicBelow R K (d + 1) := by
  obtain ⟨n, f, hf, ⟨e⟩⟩ := exists_relabel K
  have hne : K ≠ ⊥ := by
    rintro rfl
    exact hσ.elim fun _ h => notMem_bot h.1
  rw [isCohenMacaulay_iff_of_homeomorph hd hσ e, isBuchsbaum_iff_of_homeomorph hd hσ e,
    isHomologyAcyclicBelow_iff hne e, and_comm]

/-! ### Manifolds -/

/-- **Homology manifolds are Buchsbaum.** Let `X` be a space such that for every point `x` the local
homology `H_i(X, X ∖ {x}; R)` vanishes for `i ≠ d`. In the degree `d` there is no condition; for a
homology manifold this group is `R` at the interior points and zero at the points of the boundary.
Then every triangulation of `X` on a finite set of vertices is Buchsbaum over `R`. -/
theorem isBuchsbaum_of_homologyManifold [Nontrivial R]
    (h : ∀ x : X, ∀ i, i ≠ d → IsZero (localHomology (ModuleCat.of R R) {x} i))
    (e : Nerve.Poly K ≃ₜ X) : IsBuchsbaum R K := by
  by_cases hK : K = ⊥
  · subst hK
    exact isBuchsbaum_bot
  have := Fintype.ofFinite ι
  obtain ⟨d', hd', hσ'⟩ := (FaceRing.eq_bot_or_exists_card_eq K).resolve_left hK
  obtain ⟨x, hx⟩ := (localHomology_dimension (R := R) hd' hσ' e).2
  obtain rfl : d' = d := by
    by_contra hne
    exact hx (h x d' hne)
  exact (isBuchsbaum_iff_of_homeomorph hd' hσ' e).mpr fun x i hi => h x i hi.ne

/-- The local homology of a topological manifold vanishes outside the dimension. -/
theorem isZero_of_chartedSpace [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [T1Space X] (x : X)
    {i : ℕ} (hi : i ≠ d) : IsZero (localHomology (ModuleCat.of R R) {x} i) :=
  isZero_singularHomology_complSingleton_of_ne (ModuleCat.of R R)
    (chartAt (EuclideanSpace ℝ (Fin d)) x) (mem_chart_source _ x) finrank_euclideanSpace_fin hi

/-- **Triangulated manifolds are Buchsbaum.** -/
theorem isBuchsbaum_of_chartedSpace (d : ℕ) [Nontrivial R]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [T1Space X] (e : Nerve.Poly K ≃ₜ X) : IsBuchsbaum R K :=
  isBuchsbaum_of_homologyManifold (d := d) (fun x _ => isZero_of_chartedSpace x) e

/-- The local homology of an open subset of a finite-dimensional space, in a space that contains
this subset as an open subset. -/
theorem isZero_of_isOpenEmbedding {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = d) {U : Type} [TopologicalSpace U]
    {j : U → X} (hj : IsOpenEmbedding j) {j' : U → E} (hj' : IsOpenEmbedding j') [T1Space X] (u : U)
    {i : ℕ} (hi : i ≠ d) : IsZero (localHomology (ModuleCat.of R R) {j u} i) := by
  have h : IsZero (localHomology (ModuleCat.of R R) {j' u} i) :=
    isZero_singularHomology_complSingleton_of_ne (ModuleCat.of R R)
      (OpenPartialHomeomorph.refl E) (x := j' u) trivial hE hi
  exact (h.of_iso (localHomologyIsoOfIsOpenEmbedding _ hj' u i)).of_iso
    (localHomologyIsoOfIsOpenEmbedding _ hj u i).symm

/-- The local homology of the half-space vanishes outside the dimension, and at the boundary points
it vanishes in all degrees. -/
theorem isZero_halfSpace [NeZero d] (y : EuclideanHalfSpace d) {i : ℕ} (hi : i ≠ d) :
    IsZero (localHomology (ModuleCat.of R R) {y} i) := by
  rcases y.2.eq_or_lt with h0 | h0
  · have hf : (EuclideanSpace.proj (0 : Fin d) : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) ≠ 0 :=
      fun h ↦ by simpa using congrArg (· (EuclideanSpace.single (0 : Fin d) (1 : ℝ))) h
    let e : EuclideanHalfSpace d ≃ₜ
        ↥{x : EuclideanSpace ℝ (Fin d) | 0 ≤ EuclideanSpace.proj (0 : Fin d) x} :=
      (Homeomorph.refl _).subtype fun x ↦ by simp
    exact (isZero_localHomology_halfSpace_singleton (ModuleCat.of R R) hf (x := e y)
      h0.symm i).of_iso (isoOfHomeomorph _ e y i)
  · have ho : IsOpen {x : EuclideanSpace ℝ (Fin d) | 0 < x 0} :=
      isOpen_lt continuous_const (by fun_prop)
    let j : {x : EuclideanSpace ℝ (Fin d) | 0 < x 0} → EuclideanHalfSpace d :=
      fun u => ⟨u.1, u.2.le⟩
    have hjc : Continuous j := by fun_prop
    have hr : Set.range j = Subtype.val ⁻¹' {x : EuclideanSpace ℝ (Fin d) | 0 < x 0} :=
      Set.ext fun z => ⟨by rintro ⟨u, rfl⟩; exact u.2, fun hz => ⟨⟨z.1, hz⟩, rfl⟩⟩
    have hj : IsOpenEmbedding j :=
      ⟨.of_comp hjc continuous_subtype_val ho.isOpenEmbedding_subtypeVal.isEmbedding,
        hr ▸ ho.preimage continuous_subtype_val⟩
    have : T1Space (EuclideanHalfSpace d) :=
      inferInstanceAs (T1Space {x : EuclideanSpace ℝ (Fin d) // 0 ≤ x 0})
    exact isZero_of_isOpenEmbedding finrank_euclideanSpace_fin hj ho.isOpenEmbedding_subtypeVal
      ⟨y.1, h0⟩ hi

/-- The local homology of a topological manifold with boundary vanishes outside the dimension. -/
theorem isZero_of_chartedSpace_halfSpace [NeZero d] [ChartedSpace (EuclideanHalfSpace d) X]
    [T1Space X] (x : X) {i : ℕ} (hi : i ≠ d) :
    IsZero (localHomology (ModuleCat.of R R) {x} i) := by
  have : T1Space (EuclideanHalfSpace d) :=
    inferInstanceAs (T1Space {x : EuclideanSpace ℝ (Fin d) // 0 ≤ x 0})
  let φ := chartAt (EuclideanHalfSpace d) x
  let u : φ.source := ⟨x, mem_chart_source _ x⟩
  exact ((isZero_halfSpace (φ x) hi).of_iso
    (localHomologyIsoOfIsOpenEmbedding _ φ.isOpenEmbedding_restrict u i)).of_iso
      (localHomologyIsoOfIsOpenEmbedding _ φ.open_source.isOpenEmbedding_subtypeVal u i).symm

/-- **Triangulated manifolds with boundary are Buchsbaum.** -/
theorem isBuchsbaum_of_chartedSpace_halfSpace (d : ℕ) [Nontrivial R] [NeZero d]
    [ChartedSpace (EuclideanHalfSpace d) X] [T1Space X] (e : Nerve.Poly K ≃ₜ X) :
    IsBuchsbaum R K :=
  isBuchsbaum_of_homologyManifold (d := d)
    (fun x _ => isZero_of_chartedSpace_halfSpace x) e

end LocalHomology

end TopComb
