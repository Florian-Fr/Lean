module

public import TopComb.Unknot.Transport
public import TopComb.Unknot.CylCollapse
public import TopComb.PLMfd.LinearSimplicial

@[expose] public section

/-!
# Collapsing a region of the current polyhedron onto its top

The generic step of steps S3–S5 of a stage of Lemma 23 (`TopComb.Unknot.Lemma23Stage`), after
transport through `g`. The current polyhedron of Lemma 23 is `g |Q|`, where `g` is a PL embedding of
a finite complex `Q`. A subcomplex `A ≤ Q` (the region: `cl(vD − Z)` in steps S3–S4, a blister in
step S5) has segment fibres in a direction `u` and a closed set `T` of topmost points. If the
removed points `R \ T` lie in no face of `Q` outside `A`, and removing them is sunny, then `g |Q|`
has a sunny chain to `g (|Q| \ (R \ T))`.

**Proof.** Subdivide `A` so that the projection along `u` is simplicial
(`TopComb.exists_isSubdivision_simplicial_of_affine`), extend to a subdivision `M` of `Q` (TauCeti's
`IsSubdivision.exists_finite_extension`), collapse the region onto `T` (Lemma CYL,
`TopComb.Cyl.collapsesTo_topSet`), extend the collapse to `M` (`TopComb.collapsesTo_of_le`) and
transport it through `g` (`TopComb.sunnyChain_image_of_collapsesTo`). The new complex is returned,
so the steps can be chained with fresh subdivisions (`TopComb.SunnyChain`).

Main result: `TopComb.Stage.sunnyChain_region`.
-/

noncomputable section

open Set Geometry

namespace TopComb

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A PL embedding of a complex is a PL embedding of every subdivision. -/
theorem IsPLEmbedding.of_isSubdivision {Q M : SimplicialComplex ℝ E} {g : E → F × ℝ}
    (hg : IsPLEmbedding Q g) (h : M.IsSubdivision Q) : IsPLEmbedding M g := by
  refine ⟨fun s hs => ?_, h.space_eq ▸ hg.injOn⟩
  obtain ⟨q, hq, hsq⟩ := h.exists_convexHull_subset hs
  obtain ⟨A, hA⟩ := hg.affine q hq
  exact ⟨A, hA.mono hsq⟩

namespace Stage

omit [FiniteDimensional ℝ F] in
/-- **The region step** (steps S3–S5, transported). -/
theorem sunnyChain_region [DecidableEq E] [DecidableEq G] {Q A : SimplicialComplex ℝ E}
    (hQ : Q.faces.Finite) (hAQ : A ≤ Q) {g : E → F × ℝ} (hg : IsPLEmbedding Q g)
    (hfin : ∀ y : F, {q ∈ g '' Q.space | q.1 = y}.Finite) {Qb : Set F}
    (hproj : ∀ q ∈ g '' Q.space, q.1 ∈ Qb) (π : E →ᵃ[ℝ] G) {u : E} (hu : u ≠ 0)
    (hπu : ∀ x (t : ℝ), π (x + t • u) = π x) (hker : ∀ x y, π x = π y → ∃ t : ℝ, y = x + t • u)
    (hfib : ∀ x ∈ A.space, ∀ y ∈ A.space, π x = π y → segment ℝ x y ⊆ A.space)
    (htop : IsClosed (Cyl.topSet A.space u))
    (hfree : ∀ x ∈ A.space \ Cyl.topSet A.space u, ∀ q ∈ Q.faces,
      x ∈ convexHull ℝ (q : Set E) → q ∈ A.faces)
    (hsunny : SunnyRemoval (g '' Q.space)
      (g '' (Q.space \ (A.space \ Cyl.topSet A.space u)))) :
    SunnyChain Qb (g '' Q.space) (g '' (Q.space \ (A.space \ Cyl.topSet A.space u))) ∧
      ∃ Q' : SimplicialComplex ℝ E, Q'.faces.Finite ∧ IsPLEmbedding Q' g ∧
        Q'.space = Q.space \ (A.space \ Cyl.topSet A.space u) := by
  set T := Cyl.topSet A.space u
  have hAf : A.faces.Finite := hQ.subset fun s hs => hAQ hs
  -- S2 on the region, then extend to `Q`
  obtain ⟨K', K₀, hK'A, hK'f, -, hsimp⟩ := exists_isSubdivision_simplicial_of_affine hAf π
  obtain ⟨M, hMQ, hMA, hMf⟩ := hK'A.exists_finite_extension hAQ hQ hK'f
  have hgM := hg.of_isSubdivision hMQ
  have hK'M : K' ≤ M := fun s hs => by
    rw [← hMA] at hs; exact (SimplicialComplex.mem_restrict_faces.1 hs).1
  have hK'sp : K'.space = A.space := hK'A.space_eq
  -- CYL on the region
  obtain ⟨hcol, htopsp⟩ := Cyl.collapsesTo_topSet hK'f π hsimp hu hπu hker
    (by rw [hK'sp]; exact hfib) (by rw [hK'sp]; exact htop)
  rw [hK'sp] at hcol htopsp
  -- faces of `M` through a removed point lie in the region
  have hfreeM : ∀ x ∈ A.space \ T, ∀ ω ∈ M.faces, x ∈ convexHull ℝ (ω : Set E) → ω ∈ K'.faces := by
    intro x hx ω hω hxω
    obtain ⟨q, hq, hωq⟩ := hMQ.exists_convexHull_subset hω
    have hqA := hfree x hx q hq (hωq hxω)
    rw [← hMA]
    refine SimplicialComplex.mem_restrict_faces.2 ⟨hω, fun y hy => ?_⟩
    exact SimplicialComplex.convexHull_subset_space hqA (hωq (subset_convexHull ℝ _ hy))
  -- extend the collapse to `M`
  obtain ⟨P', hcolP, hP'⟩ := collapsesTo_of_le (P := M.toPreAbstractSimplicialComplex)
    (A := K'.toPreAbstractSimplicialComplex)
    (A' := (subcomplexIn K' T).toPreAbstractSimplicialComplex) (fun s hs => hK'M hs) hcol
    (by
      intro ρ hρ hρ' ω hω hρω
      have hρT : ¬ convexHull ℝ (ρ : Set E) ⊆ T := fun h' => hρ' ⟨hρ, h'⟩
      obtain ⟨x, hxρ, hxT⟩ := not_subset.1 hρT
      have hxA : x ∈ A.space := hK'sp ▸ SimplicialComplex.convexHull_subset_space hρ hxρ
      exact hfreeM x ⟨hxA, hxT⟩ ω hω (convexHull_mono (Finset.coe_subset.2 hρω) hxρ))
  have hP'M : P' ≤ M.toPreAbstractSimplicialComplex := fun ω hω => ((hP' ω).1 hω).1
  -- the space of `P'`
  have hsp : subSpace P' = Q.space \ (A.space \ T) := by
    ext x
    constructor
    · rintro hx
      obtain ⟨ω, hω, hxω⟩ := mem_iUnion₂.1 hx
      obtain ⟨hωM, himp⟩ := (hP' ω).1 hω
      refine ⟨hMQ.space_eq ▸ SimplicialComplex.convexHull_subset_space hωM hxω, fun hxR => ?_⟩
      have hωK := hfreeM x hxR ω hωM hxω
      exact hxR.2 ((himp hωK).2 hxω)
    · rintro ⟨hxQ, hxR⟩
      rw [← hMQ.space_eq] at hxQ
      obtain ⟨ω, hωM, hxω⟩ := SimplicialComplex.mem_space_iff.1 hxQ
      by_cases hωK : ω ∈ K'.faces
      · have hxA : x ∈ A.space := hK'sp ▸ SimplicialComplex.convexHull_subset_space hωK hxω
        have hxT : x ∈ T := by by_contra h'; exact hxR ⟨hxA, h'⟩
        rw [show T = (subcomplexIn K' T).space from htopsp.symm] at hxT
        obtain ⟨τ, hτ, hxτ⟩ := SimplicialComplex.mem_space_iff.1 hxT
        exact mem_biUnion ((hP' τ).2 ⟨hK'M hτ.1, fun _ => hτ⟩) hxτ
      · exact mem_biUnion ((hP' ω).2 ⟨hωM, fun h' => absurd h' hωK⟩) hxω
  have hMsp : subSpace M.toPreAbstractSimplicialComplex = Q.space := hMQ.space_eq
  have hfinM : ∀ y : F, {q ∈ g '' M.space | q.1 = y}.Finite := by rw [hMQ.space_eq]; exact hfin
  have hprojM : ∀ q ∈ g '' M.space, q.1 ∈ Qb := by rw [hMQ.space_eq]; exact hproj
  have hchain := sunnyChain_image_of_collapsesTo hgM hMf hfinM hprojM le_rfl hcolP
    (by rw [hMsp, hsp]; exact hsunny)
  rw [hMsp, hsp] at hchain
  refine ⟨hchain, subComplex M P' hP'M, hMf.subset fun s hs => hP'M hs, ?_, ?_⟩
  · refine ⟨fun s hs => hgM.affine s (hP'M hs), hgM.injOn.mono ?_⟩
    rw [space_subComplex]; exact subSpace_le_space hP'M
  · rw [space_subComplex, hsp]

end Stage

end TopComb
