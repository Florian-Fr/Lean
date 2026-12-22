module

public import TopComb.TransformationGroups.CodimensionOne
public import TopComb.TransformationGroups.Homogeneous
public import TopComb.TransformationGroups.LocallySmoothDifferentiable

/-!
# The complementary dimension theorem: the local model at a fixed point

The local analysis in the proof of Theorem V.2.1 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), p. 230. Near a fixed point `x` of a locally smooth
action of a compact Lie group `G` there is an invariant open set `U` and a `G`-equivariant
homeomorphism `f : U ≅ ℝᵐ` onto an orthogonal representation `ρ`
(`TopComb.IsLocallySmooth.exists_fixedPoints_chart`). Write `ℝᵐ = W ⊥ V^G` with `V^G` the fixed
vectors and `W` its orthogonal complement, on which `G` acts through `orthogonalFixedComplRep ρ`.

* `TopComb.eq_zero_of_forall_orthogonalOp_complRep_eq`: `W` has no fixed vectors except `0`;
* `TopComb.smul_eq_iff_of_chart`, `TopComb.mem_fixedPoints_iff_of_chart`: in the chart, `g` fixes
  `y` iff `ρ(g)` fixes `f(y)`, and `U ∩ M^G` corresponds to `V^G`;
* `TopComb.isLocallyEuclideanAt_fixedPoints_of_chart`: every fixed point in `U` has a
  neighbourhood in `M^G` homeomorphic to `ℝ^{dim V^G}`;
* `TopComb.exists_isPrincipalIsotropy_orthogonal_of_chart`: the principal orbit type of the
  linear model is that of `M`;
* `TopComb.forall_exists_orthogonalOp_eq_of_chart`: if `dim V^G = n - d - 1` for principal
  orbits of dimension `d`, then `G` is transitive on the unit sphere `Sᵈ` of `W`;
* `TopComb.mem_pointsOfType_of_chart`: then every point of `U` that is not fixed lies on a
  principal orbit;
* `TopComb.exists_homeomorph_sphere_of_transitive`: a compact group transitive on the unit sphere
  of an orthogonal representation has `G/G_u ≅ Sᵈ` equivariantly.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Module

namespace TopComb

/-! ### Splitting off the fixed vectors -/

section Split

variable {K : Type*} [Group K] {m : ℕ} (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ)

/-- In the splitting `ℝᵐ = W ⊥ (ℝᵐ)^ρ`, `ρ(k)` fixes `(u, v)` iff it fixes `u`. -/
theorem orthogonalOp_orthogonalFixedSplit_eq_iff (k : K)
    (p : EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ)) ×
      EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)))) :
    orthogonalOp ρ k (orthogonalFixedSplit ρ p) = orthogonalFixedSplit ρ p ↔
      orthogonalOp (orthogonalFixedComplRep ρ) k p.1 = p.1 := by
  rw [orthogonalOp_orthogonalFixedSplit, (orthogonalFixedSplit ρ).injective.eq_iff, Prod.ext_iff]
  simp

/-- **No fixed vectors in the complement.** The orthogonal complement `W` of the fixed vectors of
`ρ` has no nonzero fixed vectors. -/
theorem eq_zero_of_forall_orthogonalOp_complRep_eq
    {u : EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ))}
    (hu : ∀ k, orthogonalOp (orthogonalFixedComplRep ρ) k u = u) : u = 0 := by
  set x : EuclideanSpace ℝ (Fin m) :=
    ((stdOrthonormalBasis ℝ (orthogonalFixed ρ)ᗮ).repr.symm u : EuclideanSpace ℝ (Fin m))
  have hsplit : orthogonalFixedSplit ρ (u, 0) = x := by
    rw [orthogonalFixedSplit_apply, map_zero, Submodule.coe_zero, add_zero]
  have hxV : x ∈ orthogonalFixed ρ := mem_orthogonalFixed.2 fun k => by
    rw [← hsplit]
    exact (orthogonalOp_orthogonalFixedSplit_eq_iff ρ k _).2 (hu k)
  have hx : x = 0 := inner_self_eq_zero (𝕜 := ℝ).1
    (Submodule.inner_right_of_mem_orthogonal hxV (Submodule.coe_mem _))
  have : (stdOrthonormalBasis ℝ (orthogonalFixed ρ)ᗮ).repr.symm u = 0 := Subtype.ext hx
  simpa using congrArg (stdOrthonormalBasis ℝ (orthogonalFixed ρ)ᗮ).repr this

/-- The fixed vectors have dimension `m - dim W`. -/
theorem finrank_orthogonalFixed_add_finrank_orthogonal :
    finrank ℝ (orthogonalFixed ρ) + finrank ℝ (orthogonalFixed ρ)ᗮ = m := by
  rw [Submodule.finrank_add_finrank_orthogonal, finrank_euclideanSpace_fin]

end Split

/-! ### Equivariant charts -/

section Chart

variable {L : Type*} [Group L] {M : Type*} [TopologicalSpace M] [MulAction L M] {m : ℕ}
  {ρ : L →* Matrix.orthogonalGroup (Fin m) ℝ} {U : Set M} {f : U ≃ₜ EuclideanSpace ℝ (Fin m)}

/-- In an equivariant chart, `g` fixes `y` iff `ρ(g)` fixes `f(y)`. -/
theorem smul_eq_iff_of_chart
    (hf : ∀ (g : L) (v : EuclideanSpace ℝ (Fin m)),
      ((f.symm (orthogonalOp ρ g v) : U) : M) = g • (f.symm v : M)) (g : L) (y : U) :
    g • (y : M) = y ↔ orthogonalOp ρ g (f y) = f y := by
  have h := hf g (f y)
  rw [f.symm_apply_apply] at h
  rw [← h]
  constructor
  · intro h1
    have h3 := congrArg f (Subtype.ext h1 : f.symm (orthogonalOp ρ g (f y)) = y)
    rwa [f.apply_symm_apply] at h3
  · intro h2
    rw [h2, f.symm_apply_apply]

/-- In an equivariant chart, `U ∩ M^L` corresponds to the fixed vectors of `ρ`. -/
theorem mem_fixedPoints_iff_of_chart
    (hf : ∀ (g : L) (v : EuclideanSpace ℝ (Fin m)),
      ((f.symm (orthogonalOp ρ g v) : U) : M) = g • (f.symm v : M)) (y : U) :
    (y : M) ∈ fixedPoints L M ↔ f y ∈ orthogonalFixed ρ := by
  rw [mem_orthogonalFixed]
  exact forall_congr' fun g => smul_eq_iff_of_chart hf g y

/-- The domain of an equivariant chart is invariant. -/
theorem smul_mem_of_chart
    (hf : ∀ (g : L) (v : EuclideanSpace ℝ (Fin m)),
      ((f.symm (orthogonalOp ρ g v) : U) : M) = g • (f.symm v : M)) (g : L) {y : M}
    (hy : y ∈ U) : g • y ∈ U := by
  have h := hf g (f ⟨y, hy⟩)
  rw [f.symm_apply_apply] at h
  rw [← h]
  exact Subtype.coe_prop _

/-- **The fixed set in an equivariant chart.** Every fixed point in the domain of an equivariant
chart `f : U ≅ ℝᵐ` has a neighbourhood in `M^L` homeomorphic to `ℝ^{dim V^L}`. -/
theorem isLocallyEuclideanAt_fixedPoints_of_chart (hU : IsOpen U)
    (hf : ∀ (g : L) (v : EuclideanSpace ℝ (Fin m)),
      ((f.symm (orthogonalOp ρ g v) : U) : M) = g • (f.symm v : M)) (y : U)
    (hy : (y : M) ∈ fixedPoints L M) :
    IsLocallyEuclideanAt (⟨y, hy⟩ : fixedPoints L M) (finrank ℝ (orthogonalFixed ρ)) := by
  set F := fixedPoints L M
  let φ : orthogonalFixed ρ → F := fun v =>
    ⟨f.symm v, (mem_fixedPoints_iff_of_chart hf _).2 (by simp)⟩
  have hφ : IsOpenEmbedding φ := by
    have h1 : IsEmbedding fun v : orthogonalFixed ρ => ((f.symm v : U) : M) :=
      IsEmbedding.subtypeVal.comp (f.symm.isEmbedding.comp IsEmbedding.subtypeVal)
    refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 h1, ?_⟩
    have : range φ = ((↑) : F → M) ⁻¹' U := by
      ext p
      constructor
      · rintro ⟨v, rfl⟩
        exact (f.symm v).2
      · intro hp
        refine ⟨⟨f ⟨p, hp⟩, (mem_fixedPoints_iff_of_chart hf _).1 p.2⟩, Subtype.ext ?_⟩
        simp [φ]
    rw [this]
    exact hU.preimage continuous_subtype_val
  have h := (isLocallyEuclideanAt_finiteDimensional
    (⟨f y, (mem_fixedPoints_iff_of_chart hf y).1 hy⟩ : orthogonalFixed ρ)).map hφ
  convert h using 1
  exact Subtype.ext (by simp [φ])

end Chart

/-! ### The principal orbits near a fixed point -/

section Principal

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {M : Type*}
  [TopologicalSpace M] [MulAction G M] {m : ℕ} {ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ}
  {U : Set M} {f : U ≃ₜ EuclideanSpace ℝ (Fin m)}

/-- **The principal orbit type of the linear model.** If the points of type `G/H` are open and
dense in `M`, then the orthogonal representation `ρ` of an equivariant chart `U ≅ ℝᵐ` has a
principal isotropy group of the same type `G/H`. -/
theorem exists_isPrincipalIsotropy_orthogonal_of_chart
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hρ : Continuous ρ) (hU : IsOpen U)
    (hf : ∀ (g : G) (v : EuclideanSpace ℝ (Fin m)),
      ((f.symm (orthogonalOp ρ g v) : U) : M) = g • (f.symm v : M)) {H : Subgroup G}
    (hHd : Dense (pointsOfType G H : Set M)) :
    letI := orthogonalMulAction ρ
    ∃ K : Subgroup G, IsPrincipalIsotropy G (EuclideanSpace ℝ (Fin m)) K ∧
      OrbitType.mk K = OrbitType.mk H := by
  let _ := orthogonalMulAction ρ
  have := hG.isTopologicalGroup
  have := continuousSMul_orthogonalMulAction ρ hρ
  have hE := isLocallySmooth_orthogonalMulAction_of_isFiniteDimRealLieGroup hG ρ hρ
  obtain ⟨K, hK, hKo, hKd, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hG hE
  have h1 : Dense (f '' ((↑) ⁻¹' (pointsOfType G H : Set M))) :=
    f.surjective.denseRange.dense_image f.continuous (hHd.preimage hU.isOpenMap_subtype_val)
  obtain ⟨v, hvK, y, hyH, rfl⟩ := (hKd.inter_of_isOpen_left h1 hKo).nonempty
  have hst : stabilizer G (f y) = stabilizer G (y : M) := by
    ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff, smul_eq_iff_of_chart hf]
    rfl
  refine ⟨K, hK, ?_⟩
  have h2 : OrbitType.mk (stabilizer G (f y)) = OrbitType.mk K := hvK
  have h3 : OrbitType.mk (stabilizer G (y : M)) = OrbitType.mk H := hyH
  rw [← h2, hst, h3]

omit [TopologicalSpace G] [CompactSpace G] in
/-- In the chart, the isotropy group of `y` is that of the `W`-component of `f(y)`. -/
theorem stabilizer_eq_of_chart
    (hf : ∀ (g : G) (v : EuclideanSpace ℝ (Fin m)),
      ((f.symm (orthogonalOp ρ g v) : U) : M) = g • (f.symm v : M)) (y : U) :
    letI := orthogonalMulAction (orthogonalFixedComplRep ρ)
    stabilizer G (y : M) = stabilizer G ((orthogonalFixedSplit ρ).symm (f y)).1 := by
  let _ := orthogonalMulAction (orthogonalFixedComplRep ρ)
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, smul_eq_iff_of_chart hf,
    ← (orthogonalFixedSplit ρ).apply_symm_apply (f y), orthogonalOp_orthogonalFixedSplit_eq_iff,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

omit [TopologicalSpace G] [CompactSpace G] in
/-- A point of the chart that is not fixed has a nonzero `W`-component. -/
theorem split_fst_ne_zero_of_chart
    (hf : ∀ (g : G) (v : EuclideanSpace ℝ (Fin m)),
      ((f.symm (orthogonalOp ρ g v) : U) : M) = g • (f.symm v : M)) {y : U}
    (hy : (y : M) ∉ fixedPoints G M) : ((orthogonalFixedSplit ρ).symm (f y)).1 ≠ 0 := by
  intro h0
  refine hy fun g => (smul_eq_iff_of_chart hf g y).2 ?_
  rw [← (orthogonalFixedSplit ρ).apply_symm_apply (f y), orthogonalOp_orthogonalFixedSplit_eq_iff,
    h0, map_zero]

omit [TopologicalSpace G] [CompactSpace G] in
/-- The isotropy group of a nonzero vector is that of its normalization. -/
theorem stabilizer_inv_norm_smul {c : ℕ} (σ : G →* Matrix.orthogonalGroup (Fin c) ℝ)
    {u : EuclideanSpace ℝ (Fin c)} (hu : u ≠ 0) :
    letI := orthogonalMulAction σ
    stabilizer G (‖u‖⁻¹ • u) = stabilizer G u := by
  let _ := orthogonalMulAction σ
  have hc : ‖u‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hu)
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, orthogonalMulAction_smul, orthogonalMulAction_smul,
    map_smul]
  exact smul_right_injective _ hc |>.eq_iff

/-- **Transitivity on the unit sphere of `W`** (Bredon, *Introduction to Compact Transformation
Groups*, proof of Theorem V.2.1, p. 230). Let `G` be a compact Lie group, `U ≅ ℝᵐ` an equivariant
chart onto an orthogonal representation `ρ`, and let the points of type `G/H` be open and dense,
`d = dim G/H`. If `dim V^G + d + 1 = m`, then `G` is transitive on the unit sphere `Sᵈ` of the
orthogonal complement `W` of `V^G`: `ℝᵐ/G = W/G × V^G` has dense points with neighbourhoods
`ℝ^{m-d}`, so `W/G` has dense points with neighbourhoods `ℝ`, and the codimension one model
applies. -/
theorem forall_exists_orthogonalOp_eq_of_chart (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous ρ) (hU : IsOpen U)
    (hf : ∀ (g : G) (v : EuclideanSpace ℝ (Fin m)),
      ((f.symm (orthogonalOp ρ g v) : U) : M) = g • (f.symm v : M)) {H : Subgroup G}
    (hHd : Dense (pointsOfType G H : Set M)) {d : ℕ} (hd : coveringDim (G ⧸ H) = d)
    (hdim : finrank ℝ (orthogonalFixed ρ) + d + 1 = m) :
    ∀ u w : EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ)), ‖u‖ = 1 → ‖w‖ = 1 →
      ∃ g : G, orthogonalOp (orthogonalFixedComplRep ρ) g u = w := by
  let _ := orthogonalMulAction ρ
  let _ := orthogonalMulAction (orthogonalFixedComplRep ρ)
  have hρW := continuous_orthogonalFixedComplRep ρ hρ
  have := hG.isTopologicalGroup
  have := continuousSMul_orthogonalMulAction ρ hρ
  have := continuousSMul_orthogonalMulAction _ hρW
  have hE := isLocallySmooth_orthogonalMulAction_of_isFiniteDimRealLieGroup hG ρ hρ
  obtain ⟨K, hK, hKH⟩ := exists_isPrincipalIsotropy_orthogonal_of_chart hG hρ hU hf hHd
  have hdK : coveringDim (G ⧸ K) = d := (coveringDim_quotient_eq_of_mk_eq hKH).trans hd
  have hD := dense_isLocallyEuclideanAt_orbitSpace hG hE (n := m)
    isLocallyEuclideanAt_euclideanSpace hK hdK
  have e := orthogonalFixedHomeomorph ρ hρ
  have hXW := isLocallySmooth_orthogonalMulAction_of_isFiniteDimRealLieGroup hG
    (orthogonalFixedComplRep ρ) hρW
  obtain ⟨H', hH', -, hH'd, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hG hXW
  have hDW := dense_isLocallyEuclideanAt_of_isOpenEmbedding_prod hXW
    (hH'd.mono fun s hs => (isPrincipalOrbit_iff_mem_pointsOfType hH').2 hs)
    (A := EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ))))
    (j := finrank ℝ (orthogonalFixed ρ)) isLocallyEuclideanAt_euclideanSpace
    (e.isOpenEmbedding.comp (Homeomorph.prodComm _ _).isOpenEmbedding) hD
  have hD1 : Dense {q : orbitRel.Quotient G
      (EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ))) | IsLocallyEuclideanAt q 1} :=
    hDW.mono fun q hq => by
      obtain ⟨e', he', h1⟩ := hq
      obtain rfl : e' = 1 := by omega
      exact he'
  have hc := finrank_orthogonalFixed_add_finrank_orthogonal ρ
  have : Nontrivial (EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ))) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨u, hu⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ)))
  obtain ⟨g, hg⟩ : ∃ g : G, g • u ≠ u := by
    by_contra h
    push Not at h
    exact hu (eq_zero_of_forall_orthogonalOp_complRep_eq ρ h)
  exact (exists_homeomorph_euclideanHalfSpace_orthogonal _ hG hρW hD1 g u hg).1

omit [TopologicalSpace G] [CompactSpace G] in
/-- **Nonfixed points of the chart have the same orbit type** when `G` is transitive on the unit
sphere of the complement `W` of the fixed vectors. -/
theorem orbitType_mk_eq_of_chart
    (hf : ∀ (g : G) (v : EuclideanSpace ℝ (Fin m)),
      ((f.symm (orthogonalOp ρ g v) : U) : M) = g • (f.symm v : M))
    (htr : ∀ u w : EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ)), ‖u‖ = 1 → ‖w‖ = 1 →
      ∃ g : G, orthogonalOp (orthogonalFixedComplRep ρ) g u = w) {y y' : U}
    (hy : (y : M) ∉ fixedPoints G M) (hy' : (y' : M) ∉ fixedPoints G M) :
    OrbitType.mk (stabilizer G (y : M)) = OrbitType.mk (stabilizer G (y' : M)) := by
  let _ := orthogonalMulAction (orthogonalFixedComplRep ρ)
  set u := ((orthogonalFixedSplit ρ).symm (f y)).1
  set u' := ((orthogonalFixedSplit ρ).symm (f y')).1
  have hu := split_fst_ne_zero_of_chart hf hy
  have hu' := split_fst_ne_zero_of_chart hf hy'
  obtain ⟨g, hg⟩ := htr (‖u'‖⁻¹ • u') (‖u‖⁻¹ • u) (norm_smul_inv_norm hu')
    (norm_smul_inv_norm hu)
  have h1 : stabilizer G (‖u‖⁻¹ • u) = (stabilizer G (‖u'‖⁻¹ • u')).map
      (MulAut.conj g).toMonoidHom := by
    rw [← stabilizer_smul_eq_stabilizer_map_conj, orthogonalMulAction_smul, hg]
  rw [stabilizer_eq_of_chart hf y, stabilizer_eq_of_chart hf y',
    ← stabilizer_inv_norm_smul _ hu, ← stabilizer_inv_norm_smul _ hu', h1]
  exact orbitType_mk_eq_mk_iff.2 ⟨g⁻¹, by rw [map_conj_map_conj, inv_mul_cancel, map_conj_one]⟩

omit [TopologicalSpace G] [CompactSpace G] in
/-- **Nonfixed points of the chart are principal** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem V.2.1, p. 230): if `G` is transitive on the unit sphere
of `W` and the points of type `G/H` are open and dense, every point of `U` that is not fixed has
type `G/H`. -/
theorem mem_pointsOfType_of_chart (hU : IsOpen U)
    (hf : ∀ (g : G) (v : EuclideanSpace ℝ (Fin m)),
      ((f.symm (orthogonalOp ρ g v) : U) : M) = g • (f.symm v : M))
    (htr : ∀ u w : EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ)), ‖u‖ = 1 → ‖w‖ = 1 →
      ∃ g : G, orthogonalOp (orthogonalFixedComplRep ρ) g u = w) {H : Subgroup G}
    (hHd : Dense (pointsOfType G H : Set M)) {y : U} (hy : (y : M) ∉ fixedPoints G M) :
    (y : M) ∈ pointsOfType G H := by
  -- the points of `U` that are not fixed form an open set
  set O : Set U := f ⁻¹' (orthogonalFixed ρ : Set (EuclideanSpace ℝ (Fin m)))ᶜ
  have hO : IsOpen O :=
    (Submodule.isClosed_of_finiteDimensional (orthogonalFixed ρ)).isOpen_compl.preimage f.continuous
  have hyO : y ∈ O := fun h => hy ((mem_fixedPoints_iff_of_chart hf y).2 h)
  obtain ⟨_, ⟨y₁, hy₁O, rfl⟩, hy₁H⟩ := hHd.inter_open_nonempty _
    (hU.isOpenMap_subtype_val O hO) ⟨y, y, hyO, rfl⟩
  have hy₁ : (y₁ : M) ∉ fixedPoints G M := fun h => hy₁O ((mem_fixedPoints_iff_of_chart hf y₁).1 h)
  change OrbitType.mk (stabilizer G (y : M)) = OrbitType.mk H
  rw [orbitType_mk_eq_of_chart hf htr hy hy₁]
  exact hy₁H

omit [TopologicalSpace G] [CompactSpace G] in
/-- A chart whose fixed vectors have dimension less than `m` contains a point that is not
fixed. -/
theorem exists_notMem_fixedPoints_of_chart
    (hf : ∀ (g : G) (v : EuclideanSpace ℝ (Fin m)),
      ((f.symm (orthogonalOp ρ g v) : U) : M) = g • (f.symm v : M))
    (hk : finrank ℝ (orthogonalFixed ρ) < m) : ∃ y : U, (y : M) ∉ fixedPoints G M := by
  obtain ⟨v, hv⟩ : ∃ v, v ∉ orthogonalFixed ρ := by
    by_contra h
    push Not at h
    have htop : orthogonalFixed ρ = ⊤ := eq_top_iff.2 fun v _ => h v
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hk
    exact lt_irrefl _ hk
  exact ⟨f.symm v, fun h => hv (by simpa using (mem_fixedPoints_iff_of_chart hf (f.symm v)).1 h)⟩

omit [TopologicalSpace G] [CompactSpace G] in
/-- A point of the chart of type `G/H` that is not fixed has a translate in the chart with
isotropy group exactly `H`. -/
theorem exists_stabilizer_eq_of_chart
    (hf : ∀ (g : G) (v : EuclideanSpace ℝ (Fin m)),
      ((f.symm (orthogonalOp ρ g v) : U) : M) = g • (f.symm v : M)) {H : Subgroup G} {y : U}
    (hyF : (y : M) ∉ fixedPoints G M) (hyH : (y : M) ∈ pointsOfType G H) :
    ∃ y' : U, (y' : M) ∉ fixedPoints G M ∧ stabilizer G (y' : M) = H := by
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1
    (hyH : OrbitType.mk (stabilizer G (y : M)) = OrbitType.mk H)
  refine ⟨⟨a • (y : M), smul_mem_of_chart hf a y.2⟩, fun h => hyF fun g => ?_,
    by rw [stabilizer_smul_eq_stabilizer_map_conj, ha]⟩
  have : (a * g * a⁻¹) • (a • (y : M)) = a • (y : M) := h (a * g * a⁻¹)
  rwa [mul_smul, mul_smul, inv_smul_smul, smul_left_cancel_iff] at this

end Principal

/-! ### Homogeneous spheres -/

section Sphere

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {c : ℕ}

/-- **Homogeneous spheres.** If a compact group `G` acts through a continuous orthogonal
representation `σ` on `ℝᶜ`, transitively on the unit sphere, then for a unit vector `u` the map
`g G_u ↦ σ(g) u` is a `G`-equivariant homeomorphism `G/G_u ≅ Sᶜ⁻¹`. -/
theorem exists_homeomorph_sphere_of_transitive (σ : G →* Matrix.orthogonalGroup (Fin c) ℝ)
    (hσ : Continuous σ)
    (htr : ∀ u w : EuclideanSpace ℝ (Fin c), ‖u‖ = 1 → ‖w‖ = 1 → ∃ g : G, orthogonalOp σ g u = w)
    {u : EuclideanSpace ℝ (Fin c)} (hu : ‖u‖ = 1) :
    letI := orthogonalMulAction σ
    ∃ e : G ⧸ stabilizer G u ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin c)) 1,
      ∀ (g : G) (q : G ⧸ stabilizer G u),
        (e (g • q) : EuclideanSpace ℝ (Fin c)) = orthogonalOp σ g (e q) := by
  let _ := orthogonalMulAction σ
  have := continuousSMul_orthogonalMulAction σ hσ
  have horb : orbit G u = Metric.sphere 0 1 := by
    ext w
    rw [mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨g, rfl⟩
      change ‖orthogonalOp σ g u‖ = 1
      rw [norm_orthogonalOp_apply, hu]
    · intro hw
      obtain ⟨g, hg⟩ := htr u w hu hw
      exact ⟨g, hg⟩
  set e := (quotientStabilizerHomeomorphOrbit u).trans (Homeomorph.setCongr horb)
  have he : ∀ q, (e q : EuclideanSpace ℝ (Fin c)) = (quotientStabilizerHomeomorphOrbit u q :
      EuclideanSpace ℝ (Fin c)) := fun q => rfl
  refine ⟨e, fun g q => ?_⟩
  induction q using QuotientGroup.induction_on with | H g' => ?_
  rw [he, he, MulAction.Quotient.smul_coe, quotientStabilizerHomeomorphOrbit_mk,
    quotientStabilizerHomeomorphOrbit_mk, smul_eq_mul, mul_smul]
  rfl

end Sphere

end TopComb
