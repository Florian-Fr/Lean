module

public import TopComb.TransformationGroups.LinearOrbitSpace
public import TopComb.Manifold.OneManifold

/-!
# The manifold part of the orbit space

Section IV.4 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), pp. 186–187, for a compact Lie group `G` acting locally smoothly on a Hausdorff space `X`.
At a point `x` with a linear slice `ℝᵐ`, the orbit space `X/G` is locally `ℝᵐ/G_x`
(`TopComb.IsSlice.exists_isOpenEmbedding_orbitSpace`). The codimension `n - d` of the principal
orbits enters through the principal orbits: when `X` is locally `ℝⁿ` with connected orbit space
and principal orbits of dimension `d`, the points of `X/G` with a neighbourhood homeomorphic to
`ℝⁿ⁻ᵈ` are dense (`TopComb.dense_isLocallyEuclideanAt_orbitSpace`), and this density passes to
the local models `ℝᵐ/G_x`.

## Main results

* `TopComb.dense_isLocallyEuclideanAt_orbitSpace`: the points of `X/G` with a neighbourhood
  homeomorphic to `ℝⁿ⁻ᵈ` are dense;
* `TopComb.discreteTopology_orbitSpace_of_dense`: Lemma IV.4.1 for `n = d`, `X/G` is discrete;
* `TopComb.isManifoldWithBoundaryOfDim_orbitSpace_of_dense`: Lemma IV.4.1 for `n - d ∈ {1, 2}`,
  `X/G` is a manifold with boundary;
* `TopComb.isManifoldWithBoundaryOfDim_orthogonal_one`: an orbit space `ℝᵐ/K` of codimension `2`
  is a `2`-manifold with boundary, the cone on an arc or a circle;
* `TopComb.isManifoldWithBoundaryOfDim_orthogonal_of_le`: Lemma IV.4.2 for an orthogonal
  representation, `ℝᵐ/K = W/K × V^K` with `dim W/K ≤ 2`;
* `TopComb.exists_isOpen_isManifoldWithBoundaryOfDim_orbitSpace`: Lemma IV.4.2;
* `TopComb.lowDimComponents`, `TopComb.isClosed_lowDimComponents`,
  `TopComb.coveringDim_lowDimComponents_add_le`,
  `TopComb.isManifoldWithBoundaryOfDim_compl_lowDimComponents`: Theorem IV.4.3, the union `C*` of
  the components of the strata of dimension at most `n - d - 3` is closed, of dimension at most
  `n - d - 3`, and `X/G - C*` is a manifold with boundary.

The dimension of a component of a stratum `X*_(K)` is the dimension of the Euclidean space it is
locally homeomorphic to (`TopComb.coveringDim_connectedComponentIn_quotientPointsOfType`); near a
point `G(z)` the other strata meet `X/G` in components of larger dimension (from
`TopComb.exists_local_strata`), which gives the closedness of `C*`. Lemma IV.3.4 and the local
finiteness of the orbit types are not needed for it.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function

namespace TopComb

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- **Euclidean points of the orbit space.** Let a compact Lie group act locally smoothly on a
Hausdorff, second countable space `X`, locally Euclidean of dimension `n`, with connected orbit
space and a principal isotropy group `H`, `d = dim G/H`. Then the points of `X/G` with a
neighbourhood homeomorphic to `ℝⁿ⁻ᵈ` are dense: they include the principal orbits. -/
theorem dense_isLocallyEuclideanAt_orbitSpace [T2Space X] [SecondCountableTopology X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X) {n : ℕ}
    (hn : ∀ x : X, IsLocallyEuclideanAt x n) [PreconnectedSpace (orbitRel.Quotient G X)]
    [Nonempty X] {H : Subgroup G} (hH : IsPrincipalIsotropy G X H) {d : ℕ}
    (hd : coveringDim (G ⧸ H) = d) :
    Dense {q : orbitRel.Quotient G X | IsLocallyEuclideanAt q (n - d)} := by
  have := hG.isTopologicalGroup
  obtain ⟨hHo, hHd⟩ := hH.isOpen_dense_pointsOfType hG hX
  refine (Quotient.mk_surjective.denseRange.dense_image continuous_quotient_mk' hHd).mono ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨b, c, d', -, hd', -, -, hq, h1, -⟩ := exists_local_principal hG hX hn hH z
  obtain ⟨-, hcb⟩ := h1 hz
  have hcd : c = d := by
    obtain ⟨hcd', -⟩ := h1 hz
    have : (d' : WithBot ℕ∞) = d := hd'.symm.trans hd
    rw [hcd']
    exact_mod_cast this
  have hset : quotientPointsOfType G (stabilizer G z) =
      (quotientPointsOfType G H : Set (orbitRel.Quotient G X)) := by
    change Quotient.mk _ '' _ = Quotient.mk _ '' _
    rw [← pointsOfType_eq_of_mem hz]
  have hopen : IsOpen (quotientPointsOfType G (stabilizer G z) : Set (orbitRel.Quotient G X)) := by
    rw [hset, ← isQuotientMap_quotient_mk'.isOpen_preimage]
    change IsOpen (Quotient.mk _ ⁻¹' quotientPointsOfType G H)
    rw [preimage_quotientPointsOfType]
    exact hHo
  have hb : b = n - d := by omega
  rw [← hb]
  exact hq.map hopen.isOpenEmbedding_subtypeVal

variable [IsTopologicalGroup G]

omit [CompactSpace G] in
/-- **The orbit space near a linear slice.** Every point of a locally smooth `X` has a linear
slice `ℝᵐ` with an open embedding `ℝᵐ/G_x → X/G` whose range contains `G(x)`. -/
theorem IsLocallySmooth.exists_isOpenEmbedding_orbitSpace (hX : IsLocallySmooth G X) (x : X) :
    ∃ (m : ℕ) (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ), Continuous ρ ∧
      letI := orthogonalMulAction ρ
      ∃ f : orbitRel.Quotient (stabilizer G x) (EuclideanSpace ℝ (Fin m)) →
          orbitRel.Quotient G X,
        IsOpenEmbedding f ∧ Quotient.mk _ x ∈ range f := by
  obtain ⟨S, hSl, m, ρ, ψ, hρ, hψ⟩ := hX x
  let _ := orthogonalMulAction ρ
  obtain ⟨f, hf, hfs⟩ := hSl.exists_isOpenEmbedding_orbitSpace ψ hψ
  exact ⟨m, ρ, hρ, f, hf, _, hfs ⟨x, hSl.mem⟩⟩

/-- **Lemma IV.4.1 in codimension `0`** (Bredon, *Introduction to Compact Transformation Groups*,
p. 186). If the points of `X/G` with a neighbourhood homeomorphic to `ℝ⁰` are dense, then `X/G`
is discrete. -/
theorem discreteTopology_orbitSpace_of_dense [T2Space X] (hX : IsLocallySmooth G X)
    (hD : Dense {q : orbitRel.Quotient G X | IsLocallyEuclideanAt q 0}) :
    DiscreteTopology (orbitRel.Quotient G X) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun q => ?_
  induction q using Quotient.inductionOn with | h x => ?_
  obtain ⟨m, ρ, hρ, f, hf, y, hy⟩ := hX.exists_isOpenEmbedding_orbitSpace x
  let _ := orthogonalMulAction ρ
  have : Nonempty (orbitRel.Quotient (stabilizer G x) (EuclideanSpace ℝ (Fin m))) :=
    ⟨Quotient.mk _ 0⟩
  obtain ⟨q', hq'⟩ := (dense_isLocallyEuclideanAt_of_isOpenEmbedding hD hf).nonempty
  have := compactSpace_stabilizer (G := G) x
  obtain rfl := eq_zero_of_isLocallyEuclideanAt_zero_orthogonal ρ hρ q' hq'
  convert hf.isOpen_range using 1
  ext q
  refine ⟨fun hq => (mem_singleton_iff.1 hq) ▸ ⟨y, hy⟩, ?_⟩
  rintro ⟨y', rfl⟩
  obtain ⟨w, rfl⟩ := Quotient.exists_rep y'
  obtain ⟨w', rfl⟩ := Quotient.exists_rep y
  rw [Subsingleton.elim w w', hy]
  rfl

/-- **Lemma IV.4.1 in codimension `1`** (Bredon, *Introduction to Compact Transformation Groups*,
p. 186). Let a compact Lie group act locally smoothly on a Hausdorff space `X`. If the points of
`X/G` with a neighbourhood homeomorphic to `ℝ` are dense, then `X/G` is a `1`-manifold with
boundary. -/
theorem isManifoldWithBoundaryOfDim_orbitSpace_of_dense_one [T2Space X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    (hD : Dense {q : orbitRel.Quotient G X | IsLocallyEuclideanAt q 1}) :
    IsManifoldWithBoundaryOfDim (orbitRel.Quotient G X) 0 := by
  refine isManifoldWithBoundaryOfDim_of_forall_exists_isOpen fun q => ?_
  induction q using Quotient.inductionOn with | h x => ?_
  obtain ⟨m, ρ, hρ, f, hf, hx⟩ := hX.exists_isOpenEmbedding_orbitSpace x
  let _ := orthogonalMulAction ρ
  have := compactSpace_stabilizer (G := G) x
  have hM := isManifoldWithBoundaryOfDim_orthogonal_zero ρ (isFiniteDimRealLieGroup_stabilizer hG x)
    hρ (dense_isLocallyEuclideanAt_of_isOpenEmbedding hD hf)
  exact ⟨range f, hf.isOpen_range, hx,
    (isManifoldWithBoundaryOfDim_congr hf.isEmbedding.toHomeomorph).1 hM⟩

/-! ### Orthogonal representations of codimension two -/

section Orthogonal

open Module

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] {m : ℕ}
  (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ)

/-- **Orbit spaces of codimension two.** Let a compact Lie group `K` act orthogonally on `ℝᵐ`.
If the points of `ℝᵐ/K` with a neighbourhood homeomorphic to `ℝ²` are dense, then `ℝᵐ/K` is a
`2`-manifold with boundary: `ℝ²` if `K` acts trivially, and otherwise the open cone on `S/K`, a
compact connected `1`-manifold with boundary, hence an arc or a circle (Bredon, *Introduction to
Compact Transformation Groups*, proof of Lemma IV.4.1, p. 187). -/
theorem isManifoldWithBoundaryOfDim_orthogonal_one
    (hK : TopologicalGroup.IsFiniteDimRealLieGroup K) (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    Dense {q : orbitRel.Quotient K (EuclideanSpace ℝ (Fin m)) | IsLocallyEuclideanAt q 2} →
      IsManifoldWithBoundaryOfDim (orbitRel.Quotient K (EuclideanSpace ℝ (Fin m))) 1 := by
  let _ := orthogonalMulAction ρ
  have := hK.isTopologicalGroup
  have := continuousSMul_orthogonalMulAction ρ hρ
  set h := isLinearIsometricAction_orthogonalMulAction ρ
  intro hD
  by_cases htriv : ∀ (k : K) (v : EuclideanSpace ℝ (Fin m)), k • v = v
  · let e := homeomorphOrbitRelQuotientOfTrivial htriv
    have : Nonempty (orbitRel.Quotient K (EuclideanSpace ℝ (Fin m))) := ⟨Quotient.mk _ 0⟩
    obtain ⟨q, hq⟩ := hD.nonempty
    have hqm : IsLocallyEuclideanAt q m := by
      simpa using (isLocallyEuclideanAt_euclideanSpace (e q)).map e.symm.isOpenEmbedding
    obtain rfl : m = 2 := hqm.eq hq
    exact (isManifoldWithBoundaryOfDim_congr e).2 isManifoldWithBoundaryOfDim_euclideanSpace
  push Not at htriv
  obtain ⟨k₀, v₀, hk₀⟩ := htriv
  have hv₀ : v₀ ≠ 0 := fun hv => hk₀ (by rw [hv, h.smul_zero])
  have : Nonempty h.sphere := ⟨⟨_, h.inv_norm_smul_mem_sphere hv₀⟩⟩
  have : Nonempty (orbitRel.Quotient K h.sphere) := ⟨Quotient.mk _ (Classical.arbitrary _)⟩
  have := preconnectedSpace_sphere_quotient ρ k₀ v₀ hk₀
  have : ConnectedSpace (orbitRel.Quotient K h.sphere) :=
    { toPreconnectedSpace := inferInstance, toNonempty := inferInstance }
  have : SecondCountableTopology (orbitRel.Quotient K h.sphere) :=
    MulAction.isOpenQuotientMap_quotientMk.secondCountableTopology
  have hDS := dense_isLocallyEuclideanAt_of_isOpenEmbedding_prod
    (isLocallySmooth_orthogonalSphere ρ hK hρ)
    (dense_isPrincipalOrbit_orthogonalSphere ρ hK hρ k₀ v₀ hk₀) (A := ℝ) (j := 1)
    (fun a => by simpa using isLocallyEuclideanAt_finiteDimensional a)
    (isOpenEmbedding_orthogonal_ray ρ hρ) hD
  have hDS1 : Dense {q : orbitRel.Quotient K h.sphere | IsLocallyEuclideanAt q 1} :=
    hDS.mono fun q hq => by
      obtain ⟨e, he, he1⟩ := hq
      obtain rfl : e = 1 := by omega
      exact he
  have hM := isManifoldWithBoundaryOfDim_orbitSpace_of_dense_one hK
    (isLocallySmooth_orthogonalSphere ρ hK hρ) hDS1
  rcases classification_oneManifold_of_compactSpace hM with ⟨e, -⟩ | ⟨⟨e⟩, -⟩
  · exact (isManifoldWithBoundaryOfDim_congr h.coneHomeomorph).2
      (isManifoldWithBoundaryOfDim_openCone_of_homeomorph_icc e)
  · exact (isManifoldWithBoundaryOfDim_congr h.coneHomeomorph).2
      (isManifoldWithBoundaryOfDim_openCone_of_homeomorph_circle e)

/-- **Orbit spaces of orthogonal representations with many fixed vectors.** Let a compact Lie
group `K` act orthogonally on `ℝᵐ` with fixed subspace `V^K` of dimension at least `k - 1`. If the
points of `ℝᵐ/K` with a neighbourhood homeomorphic to `ℝᵏ⁺¹` are dense, then `ℝᵐ/K` is a manifold
with boundary of dimension `k + 1`: it is `W/K × V^K` with `W/K` of dimension at most `2`
(Bredon, *Introduction to Compact Transformation Groups*, proof of Lemma IV.4.2, p. 187). -/
theorem isManifoldWithBoundaryOfDim_orthogonal_of_le
    (hK : TopologicalGroup.IsFiniteDimRealLieGroup K) (hρ : Continuous ρ) {k : ℕ}
    (hk : k ≤ finrank ℝ (orthogonalFixed ρ) + 1) :
    letI := orthogonalMulAction ρ
    Dense {q : orbitRel.Quotient K (EuclideanSpace ℝ (Fin m)) | IsLocallyEuclideanAt q (k + 1)} →
      IsManifoldWithBoundaryOfDim (orbitRel.Quotient K (EuclideanSpace ℝ (Fin m))) k := by
  let _ := orthogonalMulAction ρ
  let _ := orthogonalMulAction (orthogonalFixedComplRep ρ)
  have hρW := continuous_orthogonalFixedComplRep ρ hρ
  have := hK.isTopologicalGroup
  have := continuousSMul_orthogonalMulAction _ hρW
  intro hD
  have e := orthogonalFixedHomeomorph ρ hρ
  have hXW := isLocallySmooth_orthogonalMulAction_of_isFiniteDimRealLieGroup hK
    (orthogonalFixedComplRep ρ) hρW
  obtain ⟨H, hH, -, hHd, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hK hXW
  have hDW := dense_isLocallyEuclideanAt_of_isOpenEmbedding_prod hXW
    (hHd.mono fun s hs => (isPrincipalOrbit_iff_mem_pointsOfType hH).2 hs)
    (A := EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ))))
    (j := finrank ℝ (orthogonalFixed ρ)) isLocallyEuclideanAt_euclideanSpace
    (e.isOpenEmbedding.comp (Homeomorph.prodComm _ _).isOpenEmbedding) hD
  have : Nonempty (orbitRel.Quotient K
      (EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ)))) := ⟨Quotient.mk _ 0⟩
  obtain ⟨q, e', hq, he'⟩ := hDW.nonempty
  have hdense : ∀ j, finrank ℝ (orthogonalFixed ρ) + j = k + 1 → Dense {q : orbitRel.Quotient K
      (EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ))) | IsLocallyEuclideanAt q j} :=
    fun j hj => hDW.mono fun q hq => by
      obtain ⟨e'', he'', h1⟩ := hq
      obtain rfl : e'' = j := by omega
      exact he''
  rcases (by omega : finrank ℝ (orthogonalFixed ρ) + 1 = k ∨
    finrank ℝ (orthogonalFixed ρ) = k ∨ finrank ℝ (orthogonalFixed ρ) = k + 1) with hbk | hbk | hbk
  · have h := (isManifoldWithBoundaryOfDim_congr e).1
      (isManifoldWithBoundaryOfDim_orthogonal_one (orthogonalFixedComplRep ρ) hK hρW
        (hdense 2 (by omega))).prod_euclideanSpace
    rwa [show 1 + finrank ℝ (orthogonalFixed ρ) = k by omega] at h
  · have h := (isManifoldWithBoundaryOfDim_congr e).1
      (isManifoldWithBoundaryOfDim_orthogonal_zero (orthogonalFixedComplRep ρ) hK hρW
        (hdense 1 (by omega))).prod_euclideanSpace
    rwa [show 0 + finrank ℝ (orthogonalFixed ρ) = k by omega] at h
  · obtain rfl : e' = 0 := by omega
    have hc : finrank ℝ (orthogonalFixed ρ)ᗮ = 0 :=
      eq_zero_of_isLocallyEuclideanAt_zero_orthogonal (orthogonalFixedComplRep ρ) hρW q hq
    have : Subsingleton (EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ))) := by
      rw [hc]
      infer_instance
    have : Unique (orbitRel.Quotient K
        (EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ)))) :=
      { default := Quotient.mk _ 0
        uniq := fun q => Quotient.inductionOn q fun _ => congrArg _ (Subsingleton.elim _ _) }
    have h : IsManifoldWithBoundaryOfDim
        (EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)))) k := by
      rw [hbk]
      exact isManifoldWithBoundaryOfDim_euclideanSpace
    exact (isManifoldWithBoundaryOfDim_congr ((Homeomorph.uniqueProd _ _).symm.trans e)).1 h

end Orthogonal

/-! ### Components of the strata of low dimension -/

section Components

/-- For `a ∈ WithBot ℕ∞`: if `¬ a + k ≤ n` and `j + k = n + 2`, then `j ≤ a + 1`. -/
theorem natCast_le_add_one_of_not_add_le {a : WithBot ℕ∞} {j k n : ℕ} (h : ¬ a + k ≤ n)
    (hjk : j + k = n + 2) : (j : WithBot ℕ∞) ≤ a + 1 := by
  induction a using WithBot.recBotCoe with
  | bot => simp at h
  | coe a =>
    induction a using ENat.recTopCoe with
    | top => exact WithBot.coe_le_coe.2 le_top
    | coe a =>
      have : ¬ a + k ≤ n := fun h' => h (by exact_mod_cast h')
      exact_mod_cast (by omega : j ≤ a + 1)

/-- For `a ∈ WithBot ℕ∞`: if `d + j + 1 ≤ a + d + 2`, then `j ≤ a + 1`. -/
theorem natCast_le_add_one_of_le_add_add {a : WithBot ℕ∞} {j d : ℕ}
    (h : ((d + j + 1 : ℕ) : WithBot ℕ∞) ≤ a + d + 2) : (j : WithBot ℕ∞) ≤ a + 1 := by
  induction a using WithBot.recBotCoe with
  | bot => simp at h
  | coe a =>
    induction a using ENat.recTopCoe with
    | top => exact WithBot.coe_le_coe.2 le_top
    | coe a =>
      rw [show ((a : ℕ∞) : WithBot ℕ∞) = ((a : ℕ) : WithBot ℕ∞) from rfl] at h ⊢
      have : d + j + 1 ≤ a + d + 2 := by exact_mod_cast h
      exact_mod_cast (by omega : j ≤ a + 1)

variable (G X) in
/-- **The components of the strata of low dimension.** The union, over the subgroups `K ⊆ G`, of
the components `D` of `X*_(K)` with `dim D + k ≤ n`. For `k = d + 3`, `d` the dimension of the
principal orbits of a locally smooth action on an `n`-manifold, this is the set `C*` of
Theorem IV.4.3 of Bredon, *Introduction to Compact Transformation Groups* (p. 187), the union of
the components of dimension at most `n - d - 3`. -/
def lowDimComponents (k n : ℕ) : Set (orbitRel.Quotient G X) :=
  {q | ∃ K : Subgroup G, q ∈ quotientPointsOfType G K ∧
    coveringDim (connectedComponentIn (quotientPointsOfType G K) q) + k ≤ n}

omit [TopologicalSpace G] [CompactSpace G] [ContinuousSMul G X] [IsTopologicalGroup G] in
/-- `G(z)` lies in a component of low dimension exactly when the component of `X*_(G_z)` through
`G(z)` has low dimension. -/
theorem mk_mem_lowDimComponents_iff {k n : ℕ} {z : X} :
    Quotient.mk _ z ∈ lowDimComponents G X k n ↔
      coveringDim (connectedComponentIn (quotientPointsOfType G (stabilizer G z))
        (Quotient.mk (orbitRel G X) z)) + k ≤ n := by
  refine ⟨fun ⟨K, hK, h⟩ => ?_, fun h => ⟨_, ⟨z, mem_pointsOfType_stabilizer z, rfl⟩, h⟩⟩
  have hz : z ∈ pointsOfType G K := by
    rw [← preimage_quotientPointsOfType]
    exact hK
  have : quotientPointsOfType G K = quotientPointsOfType G (stabilizer G z) (X := X) := by
    rw [quotientPointsOfType, quotientPointsOfType, pointsOfType_eq_of_mem hz]
  rwa [← this]

variable [T2Space X] [SecondCountableTopology X]

/-- **Dimension of a component of a stratum.** If `X*_(G_z)` is locally `ℝᵇ` at `G(z)`, then the
component of `X*_(G_z)` through `G(z)` has dimension `b`. -/
theorem coveringDim_connectedComponentIn_quotientPointsOfType
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X) {z : X} {b : ℕ}
    (hb : IsLocallyEuclideanAt (⟨Quotient.mk _ z, z, mem_pointsOfType_stabilizer z, rfl⟩ :
      quotientPointsOfType G (stabilizer G z)) b) :
    coveringDim (connectedComponentIn (quotientPointsOfType G (stabilizer G z))
      (Quotient.mk (orbitRel G X) z)) = b := by
  have := hX.metrizableSpace hG
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  exact coveringDim_connectedComponentIn_eq
    (exists_isLocallyEuclideanAt_quotientPointsOfType hG hX _) _ hb

/-- **The components of low dimension form a closed set** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem IV.4.3, p. 187). -/
theorem isClosed_lowDimComponents (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) (k n : ℕ) : IsClosed (lowDimComponents G X k n) := by
  have := hX.metrizableSpace hG
  refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun q hq => ?_)
  induction q using Quotient.inductionOn with | h z => ?_
  obtain ⟨U, b, c, hU, hzU, -, -, -, hqloc, hA⟩ := exists_local_strata hG hX z
  have hdim := coveringDim_connectedComponentIn_quotientPointsOfType hG hX hqloc
  obtain ⟨φ, hφ, hzφ⟩ := hqloc
  obtain ⟨O, hO, hOφ⟩ := isOpen_induced_iff.1 hφ.isOpen_range
  refine ⟨O ∩ Quotient.mk _ '' U, ?_, hO.inter (isOpenMap_quotient_mk'_mul _ hU), ?_,
    z, hzU, rfl⟩
  · rintro _ ⟨hxO, x, hxU, rfl⟩ hxL
    rw [mk_mem_lowDimComponents_iff] at hxL
    refine hq (mk_mem_lowDimComponents_iff.2 ?_)
    by_cases hzx : z ∈ pointsOfType G (stabilizer G x)
    · have hF : quotientPointsOfType G (stabilizer G x) =
          quotientPointsOfType G (stabilizer G z) (X := X) := by
        rw [quotientPointsOfType, quotientPointsOfType, pointsOfType_eq_of_mem hzx]
      rw [hF] at hxL
      have hxF : Quotient.mk _ x ∈ quotientPointsOfType G (stabilizer G z) (X := X) :=
        hF ▸ ⟨x, mem_pointsOfType_stabilizer x, rfl⟩
      have hxφ : (⟨_, hxF⟩ : quotientPointsOfType G (stabilizer G z)) ∈ range φ := by
        rw [← hOφ]
        exact hxO
      have hsub := (isPreconnected_range (continuous_subtype_val.comp hφ.continuous)
        ).subset_connectedComponentIn (x := Quotient.mk _ z)
          (by obtain ⟨v, hv⟩ := hzφ; exact ⟨v, congrArg Subtype.val hv⟩)
          (by rintro _ ⟨v, rfl⟩; exact (φ v).2)
      obtain ⟨v, hv⟩ := hxφ
      rwa [← connectedComponentIn_eq (hsub ⟨v, congrArg Subtype.val hv⟩)] at hxL
    · obtain ⟨A, hApc, hxA, hAK, h1, -⟩ :=
        hA (stabilizer G x) x hxU (mem_pointsOfType_stabilizer x) hzx
      have h2 := h1 _ (hApc.subset_connectedComponentIn hxA hAK)
      rw [hdim]
      calc (b : WithBot ℕ∞) + k ≤ ((b + 1 : ℕ) : WithBot ℕ∞) + k := by
            gcongr
            exact_mod_cast Nat.le_succ b
        _ ≤ _ + k := by gcongr
        _ ≤ n := hxL
  · have : _ ∈ Subtype.val ⁻¹' O := hOφ ▸ hzφ
    exact this

/-- **Dimension of the components of low dimension** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem IV.4.3, p. 187): `dim (⋃ D) + k ≤ n` for the union of the
components `D` of the strata `X*_(K)` with `dim D + k ≤ n`. -/
theorem coveringDim_lowDimComponents_add_le (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) (k n : ℕ) :
    coveringDim (lowDimComponents G X k n) + k ≤ n := by
  have := hX.metrizableSpace hG
  refine coveringDim_add_le_of_forall_quotientPointsOfType hG hX fun z hz => ?_
  obtain ⟨-, b, -, -, -, -, -, -, hqloc, -⟩ := exists_local_strata hG hX z
  refine ⟨b, hqloc, ?_⟩
  rw [← coveringDim_connectedComponentIn_quotientPointsOfType hG hX hqloc]
  exact mk_mem_lowDimComponents_iff.1 hz

/-- **The orbit space near a component of large dimension** (Bredon, *Introduction to Compact
Transformation Groups*, Lemma IV.4.2, p. 187). Let the points of `X/G` with a neighbourhood
homeomorphic to `ℝᵏ⁺¹` be dense, and let the component of `X*_(G_z)` through `G(z)` have
dimension at least `k - 1`. Then `G(z)` has an open neighbourhood in `X/G` which is a manifold
with boundary of dimension `k + 1`. -/
theorem exists_isOpen_isManifoldWithBoundaryOfDim_orbitSpace
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X) {k : ℕ}
    (hD : Dense {q : orbitRel.Quotient G X | IsLocallyEuclideanAt q (k + 1)}) {z : X}
    (hz : (k : WithBot ℕ∞) ≤ coveringDim (connectedComponentIn
      (quotientPointsOfType G (stabilizer G z)) (Quotient.mk (orbitRel G X) z)) + 1) :
    ∃ U : Set (orbitRel.Quotient G X), IsOpen U ∧ Quotient.mk _ z ∈ U ∧
      IsManifoldWithBoundaryOfDim U k := by
  obtain ⟨S, hSl, m, ρ, ψ, hρ, hψ⟩ := hX z
  let _ := orthogonalMulAction ρ
  obtain ⟨f, hf, hfs⟩ := hSl.exists_isOpenEmbedding_orbitSpace ψ hψ
  obtain ⟨c, -, hc⟩ := exists_coveringDim_quotient_eq hG
    (TauCeti.isClosed_stabilizer (x := z) (continuous_id.smul continuous_const))
  have hloc := (isLocallyEuclideanAt_pointsOfType_of_slice hX hSl hψ hc).2
  rw [coveringDim_connectedComponentIn_quotientPointsOfType hG hX hloc] at hz
  have := compactSpace_stabilizer (G := G) z
  have hM := isManifoldWithBoundaryOfDim_orthogonal_of_le ρ
    (isFiniteDimRealLieGroup_stabilizer hG z) hρ (by exact_mod_cast hz)
    (dense_isLocallyEuclideanAt_of_isOpenEmbedding hD hf)
  exact ⟨range f, hf.isOpen_range, ⟨_, hfs ⟨z, hSl.mem⟩⟩,
    (isManifoldWithBoundaryOfDim_congr hf.isEmbedding.toHomeomorph).1 hM⟩

/-- **The orbit space in codimension at most two is a manifold with boundary** (Bredon,
*Introduction to Compact Transformation Groups*, Lemma IV.4.1, p. 186, for `n - d = k + 1`). Let
`k ≤ 1` and let the points of `X/G` with a neighbourhood homeomorphic to `ℝᵏ⁺¹` be dense. Then
`X/G` is a manifold with boundary of dimension `k + 1`. -/
theorem isManifoldWithBoundaryOfDim_orbitSpace_of_dense
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X) {k : ℕ}
    (hk : k ≤ 1) (hD : Dense {q : orbitRel.Quotient G X | IsLocallyEuclideanAt q (k + 1)}) :
    IsManifoldWithBoundaryOfDim (orbitRel.Quotient G X) k := by
  refine isManifoldWithBoundaryOfDim_of_forall_exists_isOpen fun q => ?_
  induction q using Quotient.inductionOn with | h z => ?_
  refine exists_isOpen_isManifoldWithBoundaryOfDim_orbitSpace hG hX hD ?_
  have hne : coveringDim (connectedComponentIn (quotientPointsOfType G (stabilizer G z))
      (Quotient.mk (orbitRel G X) z)) ≠ ⊥ := fun h =>
    (coveringDim_eq_bot_iff.1 h).false
      ⟨_, mem_connectedComponentIn ⟨z, mem_pointsOfType_stabilizer z, rfl⟩⟩
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1 hne
  rw [← ha]
  exact_mod_cast (le_trans (by exact_mod_cast hk) le_add_self : (k : ℕ∞) ≤ a + 1)

/-- **The complement of the components of low dimension is a manifold with boundary**
(Bredon, *Introduction to Compact Transformation Groups*, Theorem IV.4.3, p. 187). Let the points
of `X/G` with a neighbourhood homeomorphic to `ℝʲ⁺¹` be dense, and `j + k = n + 2`. Then the
complement of the union of the components `D` of the strata with `dim D + k ≤ n` is a manifold
with boundary of dimension `j + 1`. -/
theorem isManifoldWithBoundaryOfDim_compl_lowDimComponents
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X) {j k n : ℕ}
    (hD : Dense {q : orbitRel.Quotient G X | IsLocallyEuclideanAt q (j + 1)})
    (hjk : j + k = n + 2) :
    IsManifoldWithBoundaryOfDim ((lowDimComponents G X k n)ᶜ : Set (orbitRel.Quotient G X)) j := by
  refine isManifoldWithBoundaryOfDim_of_forall_mem_exists_isOpen
    (isClosed_lowDimComponents hG hX k n).isOpen_compl fun q hq => ?_
  induction q using Quotient.inductionOn with | h z => ?_
  rw [mem_compl_iff, mk_mem_lowDimComponents_iff] at hq
  exact exists_isOpen_isManifoldWithBoundaryOfDim_orbitSpace hG hX hD
    (natCast_le_add_one_of_not_add_le hq hjk)

end Components

end TopComb
