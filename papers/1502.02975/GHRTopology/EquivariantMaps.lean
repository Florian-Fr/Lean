module

public import TopComb.TopObstruction.Cohomological

@[expose] public section

/-!
# Section 6: Lemma 6.4 and Theorem 6.3

Simplicial models: a compact `G`-CW complex `X` is a finite simplicial complex `K` on a finite
linearly ordered vertex type `ι` with a regular simplicial action of the finite group `G`
(Bredon's condition (B), `TopComb.Smith.IsRegularAction`; every simplicial action is regular on
the second barycentric subdivision, `TopComb.Smith.isRegularAction_sd_sd`). Its orbit space `X/G`
is the orbit complex `K.quotient G`, and `H^i(X; ℤ)` is the simplicial cohomology
`cohomInt K i` (Bredon's chains, `TopComb.Smith.relCohomology` with integer coefficients). The
geometric realization `|K|` is `Realization (TopObstruction.faceSet K)` in `ι → ℝ`, with `G`
acting by `AKS.pAct`.

* `lemma_6_4`: Lemma 6.4 (Bredon, Exercise III.9).
* `theorem_6_3`: Theorem 6.3 in the case `dim X ≤ dim W`, that is `|I| ≤ 1`, where only the
  primary obstruction occurs; the hypothesis (ii) for `i = dim W − 1` is read as: every element
  of `G` acts on `W` with positive determinant.
-/

noncomputable section

open TopComb TopComb.Smith

namespace GHRTopology

universe u

/-- Integral simplicial cohomology `H^i(K; ℤ)` of a simplicial complex. -/
abbrev cohomInt {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι) (i : ℕ) :
    ModuleCat.{u} ℤ :=
  relCohomology K ⊥ ℤ intCoeff.{u} i

/-- **Lemma 6.4** of arXiv:1502.02975 (Bredon, *Introduction to Compact Transformation Groups*,
Exercise III.9): a finite group `G` acts regularly on a finite simplicial complex `K`; if
`H^i(K; ℤ) = 0` for all `i > n`, then `H^i(K/G; ℤ) = 0` for all `i > n`. -/
theorem lemma_6_4 {ι : Type u} [LinearOrder ι] [Finite ι] {G : Type*} [Group G] [Finite G]
    [MulAction G ι] (K : AbstractSimplicialComplex ι) [IsRegularAction K G]
    [LinearOrder (MulAction.orbitRel.Quotient G ι)] (n : ℕ)
    (h : ∀ i, n < i → Subsingleton (cohomInt K i)) :
    ∀ i, n < i → Subsingleton (cohomInt (K.quotient G) i) := by
  have := quotient_subsingleton_cohomology_int_gt (L := ⊥) (G := G) (fun _ h => h.elim) n h
  rwa [preQuotient_bot] at this

/-- An orthogonal representation as a representation by continuous linear equivalences. -/
def orthogonalRep {G : Type*} [Group G] {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (ρ : G →* (W ≃ₗᵢ[ℝ] W)) : G →* (W ≃L[ℝ] W) where
  toFun g := (ρ g).toContinuousLinearEquiv
  map_one' := by
    ext x
    simp
  map_mul' g h := by
    ext x
    simp [map_mul]

/-- **Theorem 6.3** of arXiv:1502.02975, in the case `dim X ≤ dim W` (`|I| ≤ 1`): let a finite
group `G` act freely and regularly on a finite simplicial complex `X = |K|` with
`dim X ≤ dim W`, and orthogonally on `W` (`ρ`). If (i) `2 ≤ cohdim X < dim W` and (ii), when
`dim X = dim W` (`I = {dim W − 1}`), `π_{dim W − 1} S(W)` is a trivial `ℤ[G]`-module (every
element of `G` acts on `W` with positive determinant), then there is a `G`-equivariant map
`X → S(W)`. -/
theorem theorem_6_3 {G : Type*} [Group G] [Fintype G] {ι : Type} [LinearOrder ι] [Fintype ι]
    [MulAction G ι] (K : AbstractSimplicialComplex ι) [IsRegularAction K G]
    (hfree : ∀ (g : G) (v : ι), g • v = v → g = 1)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (ρ : G →* (W ≃ₗᵢ[ℝ] W)) (hdimX : ∀ s ∈ K, s.card ≤ Module.finrank ℝ W + 1)
    (hi : (∃ i, 2 ≤ i ∧ Nontrivial (cohomInt K i)) ∧
      ∀ i, Module.finrank ℝ W ≤ i → Subsingleton (cohomInt K i))
    (hii : (∃ s ∈ K, Module.finrank ℝ W + 1 ≤ s.card) →
      ∀ g, 0 < LinearMap.det ((ρ g).toLinearEquiv : W →ₗ[ℝ] W)) :
    ∃ f : (ι → ℝ) → W, ContinuousOn f (Realization (TopObstruction.faceSet K)) ∧
      Set.MapsTo f (Realization (TopObstruction.faceSet K)) (Metric.sphere 0 1) ∧
      ∀ (g : G), ∀ p ∈ Realization (TopObstruction.faceSet K),
        f (AKS.pAct g p) = ρ g (f p) := by
  classical
  let _ : LinearOrder (MulAction.orbitRel.Quotient G ι) := orbitQuotientLinearOrder G ι
  obtain ⟨⟨i₀, hi₀, hnt⟩, hvan⟩ := hi
  have hw : 3 ≤ Module.finrank ℝ W := by
    by_contra h
    have := hvan i₀ (by omega)
    exact not_subsingleton _ this
  have hq := lemma_6_4 (G := G) K (Module.finrank ℝ W - 1)
    (fun i hi => hvan i (by omega)) (Module.finrank ℝ W) (by omega)
  obtain ⟨f, hfc, hf0, hfe⟩ := TopObstruction.exists_equivariant_ne_zero_of_subsingleton K hfree
    (by omega) (orthogonalRep ρ) hdimX (fun h g => hii h g) hq
  have hn : ∀ p ∈ Realization (TopObstruction.faceSet K), ‖f p‖ ≠ 0 :=
    fun p hp => norm_ne_zero_iff.mpr (hf0 p hp)
  refine ⟨fun p => ‖f p‖⁻¹ • f p, (hfc.norm.inv₀ hn).smul hfc, fun p hp => ?_, fun g p hp => ?_⟩
  · simp [norm_smul, inv_mul_cancel₀ (hn p hp)]
  · change ‖f (AKS.pAct g p)‖⁻¹ • f (AKS.pAct g p) = ρ g (‖f p‖⁻¹ • f p)
    rw [hfe g p hp]
    change ‖ρ g (f p)‖⁻¹ • ρ g (f p) = ρ g (‖f p‖⁻¹ • f p)
    rw [LinearIsometryEquiv.norm_map, map_smul]

end GHRTopology
