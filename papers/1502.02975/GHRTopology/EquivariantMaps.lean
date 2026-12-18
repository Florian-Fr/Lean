module

public import TopComb.TopObstruction.Cohomological
public import TopComb.MassPartition.FreeMaps
public import TopComb.MassPartition.SpineHomology

@[expose] public section

/-!
# Section 6: Lemma 6.4, Theorem 6.3, Theorem 6.1 for `dk ≤ (2^k − 1) j + 1`, Corollary 6.2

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
* `theorem_6_1_of_le`: Theorem 6.1 in the case `dk ≤ (2^k − 1) j = dim U_k^{⊕j}`, from a
  codimension-one `W_k`-spine of `Z_{d,k}` (`TopComb.MassPartition.exists_spine`), on which the
  only obstruction lies in `H^{dim U}` of a complex of dimension `dk − 1 < dim U`
  (`TopComb.MassPartition.exists_wkMap_of_le`).
* `theorem_6_1_of_le_succ`: Theorem 6.1 in the case `dk ≤ (2^k − 1) j + 1`; for
  `dk = (2^k − 1) j + 1` the obstruction lies in `H^{dim U}(X/W_k; ℤ)` for the spine `X` of
  dimension `dk − 1 = dim U`, which vanishes because `H_{dk−1}(X; 𝔽_p) = 0`: `|X|` is a retract of
  `Z_{d,k}`, and `H_{dk−1}(Z_{d,k}) ≅ H¹_c(Z_{d,k}) = 0` by Poincaré duality
  (`TopComb.MassPartition.exists_wkMap_of_le_succ`).
* `theorem_6_1_three`: Theorem 6.1 for `k = 3`, as printed (the hypothesis gives
  `3d ≤ 7j + 1`).
* `corollary_6_2`: Corollary 6.2, a `W_4`-map `Z_{4,4} → S(U_4)` (`dk = 16 = dim U_4 + 1`).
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

/-- **Theorem 6.1** of arXiv:1502.02975, in the case `dk ≤ (2^k − 1) j`: let `d ≥ k ≥ 3` and
`(2^k − 1) j + 2 ≥ max {dk, dk + 4 − k}`. If `dk ≤ (2^k − 1) j`, there is a `W_k`-equivariant map
`Z_{d,k} → S(U_k^{⊕j})` (continuous on `Z_{d,k}`). -/
theorem theorem_6_1_of_le {d k j : ℕ} (hdk : k ≤ d) (hk : 3 ≤ k)
    (_hj : max (d * k) (d * k + 4 - k) ≤ (2 ^ k - 1) * j + 2) (hle : d * k ≤ (2 ^ k - 1) * j) :
    ∃ f : (Fin k → TopComb.Examples.Sphere d) → TopComb.SphereDegree.testSpace j k,
      ContinuousOn f (TopComb.MassPartition.freeConfig d k) ∧
      Set.MapsTo f (TopComb.MassPartition.freeConfig d k) (Metric.sphere 0 1) ∧
      ∀ g, ∀ x ∈ TopComb.MassPartition.freeConfig d k,
        f (TopComb.MassPartition.wkAct g x) = TopComb.MassPartition.wkTest j k g (f x) := by
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · rw [mul_zero] at hle
      have : 0 < d * k := Nat.mul_pos (by omega) (by omega)
      omega
    · exact h
  exact TopComb.MassPartition.exists_wkMap_of_le (by omega) (by omega) hj1 hle

theorem one_le_of_dk_le {d k j : ℕ} (hdk : k ≤ d) (hk : 3 ≤ k) (h : d * k ≤ (2 ^ k - 1) * j + 1) :
    1 ≤ j := by
  rcases Nat.eq_zero_or_pos j with rfl | h'
  · rw [mul_zero] at h
    have : 9 ≤ d * k := Nat.mul_le_mul (by omega : 3 ≤ d) hk
    omega
  · exact h'

/-- **Theorem 6.1** of arXiv:1502.02975, in the case `dk ≤ (2^k − 1) j + 1`: let `d ≥ k ≥ 3` and
`(2^k − 1) j + 2 ≥ max {dk, dk + 4 − k}`. If `dk ≤ (2^k − 1) j + 1`, there is a
`W_k`-equivariant map `Z_{d,k} → S(U_k^{⊕j})` (continuous on `Z_{d,k}`). -/
theorem theorem_6_1_of_le_succ {d k j : ℕ} (hdk : k ≤ d) (hk : 3 ≤ k)
    (_hj : max (d * k) (d * k + 4 - k) ≤ (2 ^ k - 1) * j + 2)
    (hle : d * k ≤ (2 ^ k - 1) * j + 1) :
    ∃ f : (Fin k → TopComb.Examples.Sphere d) → TopComb.SphereDegree.testSpace j k,
      ContinuousOn f (TopComb.MassPartition.freeConfig d k) ∧
      Set.MapsTo f (TopComb.MassPartition.freeConfig d k) (Metric.sphere 0 1) ∧
      ∀ g, ∀ x ∈ TopComb.MassPartition.freeConfig d k,
        f (TopComb.MassPartition.wkAct g x) = TopComb.MassPartition.wkTest j k g (f x) :=
  TopComb.MassPartition.exists_wkMap_of_le_succ (by omega) hk (one_le_of_dk_le hdk hk hle) hle

/-- **Theorem 6.1** of arXiv:1502.02975 for `k = 3`, as printed: let `d ≥ 3` and
`7j + 2 ≥ max {3d, 3d + 1}`. Then there is a `W_3`-equivariant map `Z_{d,3} → S(U_3^{⊕j})`
(continuous on `Z_{d,3}`). -/
theorem theorem_6_1_three {d j : ℕ} (hdk : 3 ≤ d)
    (hj : max (d * 3) (d * 3 + 4 - 3) ≤ (2 ^ 3 - 1) * j + 2) :
    ∃ f : (Fin 3 → TopComb.Examples.Sphere d) → TopComb.SphereDegree.testSpace j 3,
      ContinuousOn f (TopComb.MassPartition.freeConfig d 3) ∧
      Set.MapsTo f (TopComb.MassPartition.freeConfig d 3) (Metric.sphere 0 1) ∧
      ∀ g, ∀ x ∈ TopComb.MassPartition.freeConfig d 3,
        f (TopComb.MassPartition.wkAct g x) = TopComb.MassPartition.wkTest j 3 g (f x) :=
  theorem_6_1_of_le_succ hdk le_rfl hj (by omega)

/-- **Corollary 6.2** of arXiv:1502.02975 (Živaljević's Theorem 5.9): there is a
`W_4`-equivariant map `f : Z_{4,4} → S(U_4)` (continuous on `Z_{4,4}`). -/
theorem corollary_6_2 :
    ∃ f : (Fin 4 → TopComb.Examples.Sphere 4) → TopComb.SphereDegree.testSpace 1 4,
      ContinuousOn f (TopComb.MassPartition.freeConfig 4 4) ∧
      Set.MapsTo f (TopComb.MassPartition.freeConfig 4 4) (Metric.sphere 0 1) ∧
      ∀ g, ∀ x ∈ TopComb.MassPartition.freeConfig 4 4,
        f (TopComb.MassPartition.wkAct g x) = TopComb.MassPartition.wkTest 1 4 g (f x) :=
  theorem_6_1_of_le_succ le_rfl (by norm_num) (by norm_num) (by norm_num)

end GHRTopology
