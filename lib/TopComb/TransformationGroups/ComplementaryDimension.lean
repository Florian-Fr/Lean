module

public import TopComb.TransformationGroups.ComplementaryDimensionLocal
public import TopComb.TransformationGroups.NonprincipalConnected
public import TopComb.Cech.PuncturedManifold

/-!
# The complementary dimension theorem, part (a)

Theorem V.2.1(a) of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), p. 230. Let a compact Lie group `G` act locally smoothly on a compact `n`-manifold
`M` that is an integral Čech cohomology `n`-sphere, with principal isotropy group `H`,
`d = dim G/H`, and let some point of `M^G` have a neighbourhood in `M^G` homeomorphic to
`ℝⁿ⁻ᵈ⁻¹` with `n - d - 1 ≥ 1`. Then every orbit that is not fixed is principal, every point of
`M^G` has a neighbourhood in `M^G` homeomorphic to `ℝⁿ⁻ᵈ⁻¹`, and `G/H` is `G`-homeomorphic to the
unit sphere `Sᵈ` of an orthogonal representation of `G` on `ℝᵈ⁺¹`.

The proof follows the book. Near a point `x` of the set `F₀` of fixed points of dimension
`n - d - 1` the action is `V^G × W` with `G` transitive on the unit sphere of `W ≅ ℝᵈ⁺¹`
(`TopComb.forall_exists_orthogonalOp_eq_of_chart`), so the nonprincipal points near `x` are the
fixed points, and `F₀` is open and closed in the set of nonprincipal points. That set, with a
point of `F₀` removed, is connected by Theorem IV.7.2 applied to `M - {x}`, which is acyclic
(`TopComb.Cech.isAcyclic_compl_singleton`); so it lies in `F₀`.

* `TopComb.exists_fixedPoints_chart_of_chartedSpace`: an equivariant chart `U ≅ ℝⁿ` at a fixed
  point of a locally smooth action on an `n`-manifold;
* `TopComb.complementaryDimension_principal`: **Theorem V.2.1(a)**.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Module

namespace TopComb

universe u

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {M : Type u}
  [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M] {n : ℕ}
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

omit [CompactSpace G] [ContinuousSMul G M] in
/-- **An equivariant chart at a fixed point of a manifold.** At a fixed point `x` of a locally
smooth action on a manifold modelled on `ℝⁿ` there is an invariant open set `U ∋ x` and an
equivariant homeomorphism `f : U ≅ ℝⁿ` onto an orthogonal representation `ρ` with `f(x) = 0`. -/
theorem exists_fixedPoints_chart_of_chartedSpace (hM : IsLocallySmooth G M) {x : M}
    (hx : x ∈ fixedPoints G M) :
    ∃ (U : Set M) (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ)
      (f : U ≃ₜ EuclideanSpace ℝ (Fin n)), IsOpen U ∧ Continuous ρ ∧
      (∀ (g : G) (v : EuclideanSpace ℝ (Fin n)),
        ((f.symm (orthogonalOp ρ g v) : U) : M) = g • (f.symm v : M)) ∧
      ∃ hxU : x ∈ U, f ⟨x, hxU⟩ = 0 := by
  obtain ⟨U, m, ρ, f, hU, hρ, hf, ⟨hxU, hf0⟩, -⟩ := hM.exists_fixedPoints_chart hx
  have h1 : IsLocallyEuclideanAt x m :=
    ⟨fun v => (f.symm v : M), hU.isOpenEmbedding_subtypeVal.comp f.symm.isOpenEmbedding,
      f ⟨x, hxU⟩, by simp⟩
  have h2 : IsLocallyEuclideanAt x n := by
    simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x
  obtain rfl := h1.eq h2
  exact ⟨U, ρ, f, hU, hρ, hf, hxU, hf0⟩

omit [ContinuousSMul G M] in
/-- The local data at a fixed point: the fixed points of the chart have dimension `k`; if
`k = n - d - 1`, the chart contains a point that is not fixed, a second fixed point, and all its
points that are not fixed are principal. -/
theorem exists_fixedPoints_local (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsLocallySmooth G M) {H : Subgroup G} (hHd : Dense (pointsOfType G H : Set M)) {d : ℕ}
    (hd : coveringDim (G ⧸ H) = d) (hdn : 1 ≤ n - d - 1) {x : M} (hx : x ∈ fixedPoints G M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ k : ℕ,
      (∀ (y : M) (hy : y ∈ fixedPoints G M), y ∈ U →
        IsLocallyEuclideanAt (⟨y, hy⟩ : fixedPoints G M) k) ∧
      (k = n - d - 1 → (∀ y ∈ U, y ∉ fixedPoints G M → y ∈ pointsOfType G H) ∧
        (∃ y ∈ U, y ∉ fixedPoints G M) ∧ (∃ y ∈ U, y ∈ fixedPoints G M ∧ y ≠ x) ∧
        ∃ ρ : G →* Matrix.orthogonalGroup (Fin (d + 1)) ℝ, Continuous ρ ∧
          ∃ e : G ⧸ H ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
            ∀ (g : G) (q : G ⧸ H),
              (e (g • q) : EuclideanSpace ℝ (Fin (d + 1))) = orthogonalOp ρ g (e q)) := by
  obtain ⟨U, ρ, f, hU, hρ, hf, hxU, hf0⟩ := exists_fixedPoints_chart_of_chartedSpace (n := n) hM hx
  refine ⟨U, hU, hxU, finrank ℝ (orthogonalFixed ρ), fun y hy hyU =>
    isLocallyEuclideanAt_fixedPoints_of_chart hU hf ⟨y, hyU⟩ hy, fun hk => ?_⟩
  have htr := forall_exists_orthogonalOp_eq_of_chart hG hρ hU hf hHd hd (by omega)
  have hprin : ∀ y ∈ U, y ∉ fixedPoints G M → y ∈ pointsOfType G H := fun y hyU hyF =>
    mem_pointsOfType_of_chart hU hf htr hHd (y := ⟨y, hyU⟩) hyF
  -- a point that is not fixed
  obtain ⟨⟨y₁, hy₁U⟩, hy₁F⟩ := exists_notMem_fixedPoints_of_chart hf (by omega)
  refine ⟨hprin, ⟨y₁, hy₁U, hy₁F⟩, ?_, ?_⟩
  · obtain ⟨v, hv, hv0⟩ : ∃ v ∈ orthogonalFixed ρ, v ≠ 0 := by
      refine Submodule.exists_mem_ne_zero_of_ne_bot fun h => ?_
      have := congrArg (fun V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) => finrank ℝ V) h
      simp only [finrank_bot] at this
      omega
    refine ⟨f.symm v, (f.symm v).2, (mem_fixedPoints_iff_of_chart hf (f.symm v)).2 (by simpa),
      fun h => hv0 ?_⟩
    have h' : f.symm v = ⟨x, hxU⟩ := Subtype.ext h
    rw [← hf0, ← h', f.apply_symm_apply]
  -- a point of the chart with isotropy group `H`
  obtain ⟨y₂, hy₂F, hst₂⟩ := exists_stabilizer_eq_of_chart hf (y := ⟨y₁, hy₁U⟩) hy₁F
    (hprin y₁ hy₁U hy₁F)
  let _ := orthogonalMulAction (orthogonalFixedComplRep ρ)
  set u := ((orthogonalFixedSplit ρ).symm (f y₂)).1
  have hu := split_fst_ne_zero_of_chart hf hy₂F
  have hstu : stabilizer G (‖u‖⁻¹ • u) = H := by
    rw [stabilizer_inv_norm_smul _ hu, ← stabilizer_eq_of_chart hf y₂]
    exact hst₂
  have hρW := continuous_orthogonalFixedComplRep ρ hρ
  have h := exists_homeomorph_sphere_of_transitive _ hρW htr (u := ‖u‖⁻¹ • u)
    (norm_smul_inv_norm hu)
  rw [hstu] at h
  have hsph : ∃ σ : G →* Matrix.orthogonalGroup (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ)) ℝ,
      Continuous σ ∧ ∃ e : G ⧸ H ≃ₜ Metric.sphere
        (0 : EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ))) 1,
        ∀ (g : G) (q : G ⧸ H), (e (g • q) : EuclideanSpace ℝ (Fin (finrank ℝ
          (orthogonalFixed ρ)ᗮ))) = orthogonalOp σ g (e q) :=
    ⟨_, hρW, h⟩
  have hc : finrank ℝ (orthogonalFixed ρ)ᗮ = d + 1 := by
    have := finrank_orthogonalFixed_add_finrank_orthogonal ρ
    omega
  rwa [hc] at hsph

variable [T2Space M] [CompactSpace M] [SecondCountableTopology M]

/-- **Theorem V.2.1(a)** (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.2.1,
p. 230). Let a compact Lie group `G` act locally smoothly on a compact `n`-manifold `M` that is an
integral Čech cohomology `n`-sphere, with principal isotropy group `H` and principal orbits of
dimension `d = dim G/H`. Let `n - d - 1 ≥ 1` and let some point of `M^G` have a neighbourhood in
`M^G` homeomorphic to `ℝⁿ⁻ᵈ⁻¹`. Then every orbit that is not fixed is principal, every point of
`M^G` has a neighbourhood in `M^G` homeomorphic to `ℝⁿ⁻ᵈ⁻¹`, and there are a continuous
orthogonal representation `ρ` of `G` on `ℝᵈ⁺¹` and a `G`-equivariant homeomorphism of `G/H` onto
the unit sphere `Sᵈ ⊆ ℝᵈ⁺¹`. -/
theorem complementaryDimension_principal (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsLocallySmooth G M) (hS : Cech.IsIntCohomologySphere M n) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G M H) {d : ℕ} (hd : coveringDim (G ⧸ H) = d)
    (hdn : 1 ≤ n - d - 1) {x₀ : M} (hx₀ : x₀ ∈ fixedPoints G M)
    (hloc : IsLocallyEuclideanAt (⟨x₀, hx₀⟩ : fixedPoints G M) (n - d - 1)) :
    (∀ x : M, x ∉ fixedPoints G M → IsPrincipalOrbit G x) ∧
      (∀ (x : M) (hx : x ∈ fixedPoints G M),
        IsLocallyEuclideanAt (⟨x, hx⟩ : fixedPoints G M) (n - d - 1)) ∧
      ∃ ρ : G →* Matrix.orthogonalGroup (Fin (d + 1)) ℝ, Continuous ρ ∧
        ∃ e : G ⧸ H ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          ∀ (g : G) (q : G ⧸ H),
            (e (g • q) : EuclideanSpace ℝ (Fin (d + 1))) = orthogonalOp ρ g (e q) := by
  have := hG.isTopologicalGroup
  have hn2 : 2 ≤ n := by omega
  have : PreconnectedSpace M := hS.preconnectedSpace (by omega)
  have : Nonempty M := ⟨x₀⟩
  have : ConnectedSpace M := { toNonempty := ⟨x₀⟩ }
  have : PreconnectedSpace (orbitRel.Quotient G M) :=
    inferInstanceAs (PreconnectedSpace (Quotient (orbitRel G M)))
  have hn : ∀ x : M, IsLocallyEuclideanAt x n := fun x => by
    simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x
  obtain ⟨-, hHd⟩ := hH.isOpen_dense_pointsOfType hG hM
  set F := fixedPoints G M with hFdef
  have hFc : IsClosed F := by
    have : F = ⋂ g : G, {x : M | g • x = x} := by
      ext x
      simp [F, MulAction.mem_fixedPoints]
    rw [this]
    exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul g) continuous_id
  choose U hU hxU k hk hloc' using fun x (hx : x ∈ F) =>
    exists_fixedPoints_local hG hM hHd hd hdn hx
  -- the fixed points of dimension `n - d - 1`
  set F₀ := {x : M | ∃ hx : x ∈ F, IsLocallyEuclideanAt (⟨x, hx⟩ : F) (n - d - 1)} with hF₀
  have hkF₀ : ∀ x (hx : x ∈ F), x ∈ F₀ → k x hx = n - d - 1 := fun x hx h =>
    (hk x hx x hx (hxU x hx)).eq h.2
  have hF₀U : ∀ x (hx : x ∈ F), k x hx = n - d - 1 → ∀ y ∈ U x hx, y ∈ F → y ∈ F₀ :=
    fun x hx hkx y hyU hy => ⟨hy, hkx ▸ hk x hx y hy hyU⟩
  have hx₀F₀ : x₀ ∈ F₀ := ⟨hx₀, hloc⟩
  have hk₀ := hkF₀ x₀ hx₀ hx₀F₀
  obtain ⟨hprin₀, ⟨y₁, hy₁U, hy₁F⟩, ⟨x₂, hx₂U, hx₂F, hx₂ne⟩, hsph⟩ := hloc' x₀ hx₀ hk₀
  have hy₁P := hprin₀ y₁ hy₁U hy₁F
  -- fixed points are not principal
  have hFnp : ∀ x ∈ F, x ∉ pointsOfType G H := fun x hx hxP => by
    have h1 : OrbitType.mk (stabilizer G x) = OrbitType.mk (stabilizer G y₁) :=
      (show OrbitType.mk (stabilizer G x) = OrbitType.mk H from hxP).trans hy₁P.symm
    have hst : stabilizer G x = ⊤ := eq_top_iff.2 fun g _ => hx g
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 h1
    rw [hst, Subgroup.map_top_of_surjective _ (MulAut.conj a).surjective] at ha
    exact hy₁F fun g => (ha ▸ Subgroup.mem_top g : g ∈ stabilizer G y₁)
  -- near a point of `F₀`, the nonprincipal points lie in `F₀`
  have hnear : ∀ x (hx : x ∈ F₀), ∀ y ∈ U x hx.1, y ∉ pointsOfType G H → y ∈ F₀ :=
    fun x hx y hyU hyP => by
      by_cases hyF : y ∈ F
      · exact hF₀U x hx.1 (hkF₀ x hx.1 hx) y hyU hyF
      · exact absurd ((hloc' x hx.1 (hkF₀ x hx.1 hx)).1 y hyU hyF) hyP
  -- `F₀` is closed
  have hF₀c : IsClosed F₀ := by
    refine isClosed_of_closure_subset fun x hx => ?_
    have hxF : x ∈ F := hFc.closure_subset (closure_mono (fun y (hy : y ∈ F₀) => hy.1) hx)
    obtain ⟨y, hyU, hyF₀⟩ := mem_closure_iff.1 hx (U x hxF) (hU x hxF) (hxU x hxF)
    have hkx : k x hxF = n - d - 1 := (hk x hxF y hyF₀.1 hyU).eq hyF₀.2
    exact hF₀U x hxF hkx x (hxU x hxF) hxF
  -- Theorem IV.7.2 on `M - {x₀}`
  let M' : SubMulAction G M :=
    { carrier := {x₀}ᶜ
      smul_mem' := fun g y hy h => hy (by
        have h' : g • y = x₀ := h
        rw [mem_singleton_iff, ← inv_smul_smul g y, h', hx₀ g⁻¹]) }
  have hM'o : IsOpen (M' : Set M) := isOpen_compl_singleton
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) M' :=
    TopologicalSpace.Opens.instChartedSpace ⟨(M' : Set M), hM'o⟩
  obtain ⟨hXm, -⟩ := metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt (X := M)
    fun x => ⟨n, hn x⟩
  have : ParacompactSpace M' := by
    let := TopologicalSpace.metrizableSpaceMetric M
    infer_instance
  have hac : Cech.IsAcyclic M' :=
    Cech.isAcyclic_compl_singleton Cech.isLocallyEuclidean_of_chartedSpace hn2 hS x₀
  have hpre := isPreconnected_singular_union_exceptional hG (hM.subtype M' hM'o) (n := n)
    (fun p hp => by
      have := Fact.mk hp
      exact Cech.IsAcyclic.isModCohomologyDisk p hac)
    (Or.inl ⟨⟨x₂, hx₂ne⟩, fun g => Subtype.ext (hx₂F g)⟩)
  have hH' : IsPrincipalIsotropy G M' H := by
    obtain ⟨y, hy⟩ := hH.1
    have hyne : y ≠ x₀ := fun h => by
      rw [h] at hy
      exact hFnp x₀ hx₀ (by change OrbitType.mk _ = _; rw [hy])
    refine ⟨⟨⟨y, hyne⟩, by rw [SubMulAction.stabilizer_of_subMul]; exact hy⟩, fun z => ?_⟩
    rw [SubMulAction.stabilizer_of_subMul]
    exact hH.2 z
  set Z' := {x : M | x ≠ x₀ ∧ x ∉ pointsOfType G H}
  have hZ' : IsPreconnected Z' := by
    have h := hpre.image ((↑) : M' → M) continuous_subtype_val.continuousOn
    convert h using 1
    ext x
    constructor
    · rintro ⟨hx, hxP⟩
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      rw [mem_ofPred_eq, isSingularOrbit_or_isExceptionalOrbit_iff hH',
        isPrincipalOrbit_iff_mem_pointsOfType hH']
      intro h
      apply hxP
      change OrbitType.mk (stabilizer G (⟨x, hx⟩ : M')) = OrbitType.mk H at h
      rwa [SubMulAction.stabilizer_of_subMul] at h
    · rintro ⟨x', hx', rfl⟩
      rw [mem_ofPred_eq, isSingularOrbit_or_isExceptionalOrbit_iff hH',
        isPrincipalOrbit_iff_mem_pointsOfType hH'] at hx'
      refine ⟨x'.2, fun h => hx' ?_⟩
      change OrbitType.mk (stabilizer G x') = OrbitType.mk H
      rw [SubMulAction.stabilizer_of_subMul]
      exact h
  -- the nonprincipal points lie in `F₀`
  have hF₀F : ∀ x, x ∈ F₀ → x ∈ F := fun x hx => hx.1
  set A₁ := ⋃ (x : M) (hx : x ∈ F₀), U x (hF₀F x hx)
  have hA₁ : IsOpen A₁ := isOpen_iUnion fun x => isOpen_iUnion fun hx => hU x (hF₀F x hx)
  have hZ'A₁ : ∀ z ∈ Z', z ∈ A₁ → z ∈ F₀ := fun z hz hzA => by
    obtain ⟨x, hx, hzU⟩ := mem_iUnion₂.1 hzA
    exact hnear x hx z hzU hz.2
  have hnp : ∀ x : M, x ∉ pointsOfType G H → x ∈ F₀ := by
    rcases isPreconnected_iff_subset_of_disjoint.1 hZ' A₁ F₀ᶜ hA₁ hF₀c.isOpen_compl
      (fun z hz => by
        by_cases hzF : z ∈ F₀
        · exact Or.inl (mem_iUnion₂.2 ⟨z, hzF, hxU z hzF.1⟩)
        · exact Or.inr hzF)
      (eq_empty_of_forall_notMem fun z ⟨hz, hzA, hzF⟩ => hzF (hZ'A₁ z hz hzA)) with h | h
    · intro x hxP
      by_cases hx : x = x₀
      · exact hx ▸ hx₀F₀
      · exact hZ'A₁ x ⟨hx, hxP⟩ (h ⟨hx, hxP⟩)
    · exact absurd (hF₀U x₀ hx₀ hk₀ x₂ hx₂U hx₂F) (h ⟨hx₂ne, hFnp x₂ hx₂F⟩)
  refine ⟨fun x hx => ?_, fun x hx => (hnp x (hFnp x hx)).2, hsph⟩
  rw [isPrincipalOrbit_iff_mem_pointsOfType hH]
  by_contra hxP
  exact hx (hnp x hxP).1

end TopComb
