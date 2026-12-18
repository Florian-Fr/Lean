module

public import TopComb.TransformationGroups.ToralSubgroups
public import TopComb.TransformationGroups.SliceTheorem
public import TopComb.Cech.ManifoldFinitistic

/-!
# Orbit types of toral actions on acyclic manifolds

Lemma IV.1.4, Theorem IV.1.3 and the mod `p` form of Corollary IV.1.5 of G. E. Bredon,
*Introduction to Compact Transformation Groups* (Academic Press, 1972), pp. 173–174, for a
compact commutative Lie group `G` acting locally smoothly on a paracompact manifold `M` modelled
on `ℝⁿ` that is mod `p` acyclic for every prime `p` (`Cech.IsModCohomologyDisk p M ∅ 0`).

* `eventually_fixedPoints_eq` (**Lemma IV.1.4**): if the subgroups `P i` of `G` converge to `G`
  (every nonempty open subset of `G` meets `P i` for all large `i`, `LowerConverges P univ`),
  then `M^{P i} = M^G` for all large `i`; in particular the `M^{P i}` are eventually equal.
* `finite_image_orbitTypeOf_of_isModCohomologyDisk` (**Theorem IV.1.3**): `M` has only finitely
  many orbit types.
* `isModCohomologyDisk_fixedPoints_of_connectedSpace` (**Corollary IV.1.5**, mod `p` form): for a
  torus `G` (compact, connected, commutative) and a prime `p`, if `M` is mod `p` acyclic, so
  is `M^G`.

The proof of Lemma IV.1.4 follows the book with one change: the induction on `dim G` through the
action of `G/S` on `F(S, M)` is replaced by an induction, at a fixed point `x` of the identity
component `T` of `G`, on the dimension of the subspace of a linear chart at `x` corresponding to
`F(S, M)`, for tori `S ⊆ T` (`eventually_fixedPoints_sup_eq_of_connectedSpace`). The fixed sets
`F(S, M)` of tori and `F(P ⊔ S, M)` of finite `p`-groups `P` are mod `p` acyclic, hence
connected (`ToralFixedSets`); if `T` acts nontrivially on that subspace, a character `χ` of `T`
detecting this action gives finite `pᵢ`-groups `Pᵢ` in the given subgroups converging to a torus
`R` with `χ(R) ≠ 1` (`exists_lowerConverges_torus`), so that `F(Pᵢ ⊔ S, M) = F(Pᵢ ⊔ R ⊔ S, M)`
near `x`, hence everywhere, and the dimension drops for `R ⊔ S`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter MulAction

open scoped Pointwise

namespace TopComb

universe u

/-! ### Convergence of subgroups -/

section Convergence

/-- Subgroups `P i` accumulate at every point of `G` exactly when every nonempty open subset of
`G` meets `P i` for all large `i`. -/
theorem lowerConverges_univ_iff {G : Type*} [Group G] [TopologicalSpace G] (P : ℕ → Subgroup G) :
    LowerConverges P univ ↔
      ∀ U : Set G, IsOpen U → U.Nonempty → ∀ᶠ i in atTop, ((P i : Set G) ∩ U).Nonempty := by
  refine ⟨fun h U hU ⟨g, hg⟩ => h g (mem_univ g) U (hU.mem_nhds hg), fun h g _ W hW => ?_⟩
  filter_upwards [h _ isOpen_interior ⟨g, mem_interior_iff_mem_nhds.2 hW⟩] with i hi
  exact hi.mono (inter_subset_inter_right _ interior_subset)

/-- **Convergence of subgroups in the Hausdorff metric** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem IV.1.3, p. 173). In a compact group with a compatible
(pseudo)metric, the subgroups `P i` converge to the whole group in the Hausdorff metric exactly
when every nonempty open set meets `P i` for all large `i` (`LowerConverges P univ`), the form
of "`G_i` converges to `G`" used in Lemma IV.1.4. -/
theorem lowerConverges_univ_iff_tendsto_hausdorffEDist {G : Type*} [Group G]
    [PseudoEMetricSpace G] [CompactSpace G] (P : ℕ → Subgroup G) :
    LowerConverges P univ ↔
      Tendsto (fun i => Metric.hausdorffEDist (univ : Set G) (P i)) atTop (𝓝 0) := by
  constructor
  · intro h
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun g : G => Metric.eball g (ε / 2))
      (fun _ => Metric.isOpen_eball) (fun g _ => mem_iUnion.2 ⟨g, Metric.mem_eball_self hε2⟩)
    filter_upwards [(eventually_all_finset t).2 fun c _ =>
      h c (mem_univ _) _ (Metric.eball_mem_nhds (x := c) hε2)] with i hi
    refine Metric.hausdorffEDist_le_of_mem_edist (fun x _ => ?_) fun x hx =>
      ⟨x, mem_univ _, by simp⟩
    obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    obtain ⟨y, hyP, hyc⟩ := hi c hct
    refine ⟨y, hyP, ?_⟩
    calc edist x y ≤ edist x c + edist c y := edist_triangle _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (Metric.mem_eball.1 hxc).le
          (by rw [edist_comm]; exact (Metric.mem_eball.1 hyc).le)
      _ = ε := ENNReal.add_halves ε
  · rintro h g - W hW
    obtain ⟨ε, hε, hεW⟩ := EMetric.mem_nhds_iff.1 hW
    have hδ : 0 < min ε 1 := lt_min hε one_pos
    have hδt : min ε 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    filter_upwards [ENNReal.tendsto_nhds_zero.1 h (min ε 1 / 2) (ENNReal.half_pos hδ.ne')]
      with i hi
    obtain ⟨y, hyP, hgy⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt (mem_univ g)
      (hi.trans_lt (ENNReal.half_lt_self hδ.ne' hδt))
    exact ⟨y, hyP, hεW (by
      rw [Metric.mem_eball, edist_comm]
      exact hgy.trans_le (min_le_left _ _))⟩

end Convergence

/-! ### Fixed sets -/

section Fixed

variable {G : Type*} [Group G] {M : Type*} [MulAction G M]

/-- If `M^{P ⊔ S} = M^{P ⊔ S'}` with `S ⊆ S'`, then `M^{Q ⊔ S} = M^{Q ⊔ S'}` for `P ⊆ Q`. -/
theorem fixedPoints_sup_eq_of_le {P Q S S' : Subgroup G} (hPQ : P ≤ Q) (hSS : S ≤ S')
    (h : fixedPoints ↥(P ⊔ S) M = fixedPoints ↥(P ⊔ S') M) :
    fixedPoints ↥(Q ⊔ S) M = fixedPoints ↥(Q ⊔ S') M := by
  ext z
  have h' := Set.ext_iff.1 h z
  simp only [mem_fixedPoints_subgroup_iff, sup_le_iff] at h' ⊢
  exact ⟨fun ⟨hQ, hS⟩ => ⟨hQ, (h'.1 ⟨hPQ.trans hQ, hS⟩).2⟩,
    fun ⟨hQ, hS'⟩ => ⟨hQ, hSS.trans hS'⟩⟩

/-- The fixed set of the subgroup `⊤` is `M^G`. -/
theorem fixedPoints_top_subgroup : fixedPoints ↥(⊤ : Subgroup G) M = fixedPoints G M := by
  ext z
  exact ⟨fun h g => h ⟨g, Subgroup.mem_top g⟩, fun h g => h g⟩

/-- A mod `p` acyclic set is connected. -/
theorem isPreconnected_of_isModCohomologyDisk {X : Type u} [TopologicalSpace X] {s : Set X}
    {p : ℕ} (hp : p.Prime) (h : Cech.IsModCohomologyDisk p s ∅ 0) : IsPreconnected s := by
  have := Fact.mk hp
  have := Cech.IsModCohomologyDisk.connectedSpace p h
  exact isPreconnected_iff_preconnectedSpace.2 inferInstance

end Fixed

/-! ### Tori -/

section Torus

variable {T : Type*} [CommGroup T] [TopologicalSpace T] [CompactSpace T] {M : Type u}
  [TopologicalSpace M] [T2Space M] [MulAction T M] [ContinuousSMul T M]

omit [TopologicalSpace M] [T2Space M] [ContinuousSMul T M] in
/-- **A character detecting the action on a fixed subspace.** Let `x` be a fixed point of a
compact connected commutative group `T` with a continuous orthogonal representation `ρ` of
`T = T_x`, and let `S ⊆ T` be a subgroup such that `T` acts nontrivially on the subspace
`chartFix ρ S` of `S`-fixed vectors. Then there is a surjective continuous character `χ` of `T`
such that every `t` with `χ(t) ≠ 1` moves some vector of `chartFix ρ S`. -/
theorem exists_character_chartFix [ConnectedSpace T] {x : M} (hx : x ∈ fixedPoints T M) {m : ℕ}
    {ρ : stabilizer T x →* Matrix.orthogonalGroup (Fin m) ℝ} (hρ : Continuous ρ)
    {S : Subgroup T} (hS : chartFix ρ ⊤ ≠ chartFix ρ S) :
    ∃ χ : T →* Circle, Continuous χ ∧ Function.Surjective χ ∧ ∀ t, χ t ≠ 1 →
      ∃ w ∈ chartFix ρ S, orthogonalOp ρ ⟨t, hx t⟩ w ≠ w := by
  set W := chartFix ρ S
  let _ := orthogonalMulAction ρ
  have hW : ∀ (h : stabilizer T x), ∀ w ∈ W, h • w ∈ W := by
    intro h w hw
    rw [mem_chartFix] at hw ⊢
    intro k hk
    rw [orthogonalMulAction_smul, ← orthogonalOp_mul_apply, mul_comm, orthogonalOp_mul_apply,
      hw k hk]
  have hlin := isLinearIsometricAction_orthogonalMulAction ρ
  have hadd := orthogonalMulAction_smul_add ρ
  let σ₀ := subspaceRep hlin hadd W hW
  have hσ₀ : Continuous σ₀ := by
    have := continuousSMul_orthogonalMulAction ρ hρ
    exact continuous_subspaceRep hlin hadd W hW
  let ι : T →* stabilizer T x :=
    { toFun t := ⟨t, hx t⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hι : Continuous ι := continuous_id.subtype_mk _
  have key : ∀ t, σ₀ (ι t) = 1 ↔ ∀ w ∈ W, orthogonalOp ρ (ι t) w = w := by
    intro t
    constructor
    · intro h w hw
      have h1 : orthogonalOp σ₀ (ι t) = 1 := by
        rw [orthogonalOp, h, Submonoid.coe_one, map_one]
      have := orthogonalOp_subspaceRep hlin hadd W hW (ι t) ((stdOrthonormalBasis ℝ W).repr ⟨w, hw⟩)
      rw [h1, subspaceRepIsometry_apply] at this
      have h2 := congrArg Subtype.val ((stdOrthonormalBasis ℝ W).repr.injective this.symm)
      simpa only [LinearIsometryEquiv.symm_apply_apply, orthogonalMulAction_smul] using h2
    · intro h
      have h3 : orthogonalOp σ₀ (ι t) = orthogonalOp σ₀ 1 := by
        rw [orthogonalOp_one]
        refine ContinuousLinearMap.ext fun v => ?_
        rw [orthogonalOp_subspaceRep, subspaceRepIsometry_apply]
        simp only [orthogonalMulAction_smul, one_apply_eq_self]
        conv_rhs => rw [← (stdOrthonormalBasis ℝ W).repr.apply_symm_apply v]
        exact congrArg _ (Subtype.ext (h _ ((stdOrthonormalBasis ℝ W).repr.symm v).2))
      have h4 : ((σ₀ (ι t) : Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ W)) ℝ)) =
          ((σ₀ 1 : Matrix.orthogonalGroup (Fin (Module.finrank ℝ W)) ℝ) :
            Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ W)) ℝ) :=
        (Matrix.toEuclideanCLM (n := Fin (Module.finrank ℝ W)) (𝕜 := ℝ)).injective h3
      exact Subtype.ext (h4.trans (by rw [map_one]))
  have hne : ∃ t, (σ₀.comp ι) t ≠ 1 := by
    obtain ⟨w, hwS, hwT⟩ : ∃ w ∈ W, w ∉ chartFix ρ ⊤ := by
      by_contra! h
      exact hS (le_antisymm (chartFix_antitone ρ le_top) h)
    rw [mem_chartFix] at hwT
    simp only [not_forall] at hwT
    obtain ⟨h, -, hh⟩ := hwT
    refine ⟨h, fun h1 => hh ?_⟩
    exact (key h).1 h1 w hwS
  obtain ⟨χ, hχ, hχs, hker⟩ := exists_character (σ₀.comp ι) (hσ₀.comp hι) hne
  refine ⟨χ, hχ, hχs, fun t ht => ?_⟩
  by_contra! h
  exact ht (hker t ((key t).2 h))

/-- **The induction of Lemma IV.1.4** (Bredon, *Introduction to Compact Transformation Groups*,
proof of Lemma IV.1.4, p. 174). Let a compact connected commutative Lie group `T` (a torus) act
locally smoothly on a finitistic paracompact manifold `M` modelled on `ℝⁿ`, let `S` be a subgroup
of `T` with `M^S` mod `q` acyclic for every prime `q`, and let `Q i` be closed subgroups of `T`
converging to `T`. Then `M^{Q i ⊔ S} = M^T` for all large `i`. -/
theorem eventually_fixedPoints_sup_eq_of_connectedSpace
    (hT : TopologicalGroup.IsFiniteDimRealLieGroup T) [ConnectedSpace T]
    (hM : IsLocallySmooth T M) {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [ParacompactSpace M] (hfin : Cech.Finitistic M) {S : Subgroup T}
    (hS : ∀ q, q.Prime → Cech.IsModCohomologyDisk q (fixedPoints S M) ∅ 0)
    {Q : ℕ → Subgroup T} (hQc : ∀ i, IsClosed (Q i : Set T)) (hQ : LowerConverges Q univ) :
    ∀ᶠ i in atTop, fixedPoints ↥(Q i ⊔ S) M = fixedPoints T M := by
  have := hT.isTopologicalGroup
  have hgoodsup : ∀ R : Subgroup T, IsClosed (R : Set T) → IsConnected (R : Set T) →
      ∀ S : Subgroup T, (∀ q, q.Prime → Cech.IsModCohomologyDisk q (fixedPoints S M) ∅ 0) →
      ∀ q, q.Prime → Cech.IsModCohomologyDisk q (fixedPoints ↥(R ⊔ S) M) ∅ 0 :=
    fun R hRc hRconn S hS q hq => by
      have := Fact.mk hq
      exact isModCohomologyDisk_fixedPoints_torus_sup hT hM (n := n) hfin hRc hRconn (hS q hq)
  have hgoodT : ∀ q, q.Prime → Cech.IsModCohomologyDisk q (fixedPoints T M) ∅ 0 := by
    intro q hq
    have h := hgoodsup ⊤ (by simp) (by simpa using isConnected_univ) S hS q hq
    rwa [top_sup_eq, fixedPoints_top_subgroup] at h
  obtain ⟨x, hx⟩ := Cech.nonempty_of_isModCohomologyDisk (hgoodT 2 Nat.prime_two)
  have hxK : ∀ K : Subgroup T, (x : M) ∈ fixedPoints K M := fun K k => hx k
  have hstab : ∀ K : Subgroup T, K ≤ stabilizer T (x : M) := fun K k _ => hx k
  obtain ⟨U, m, ρ, f, hU, hρ, ⟨hxU, -⟩, hf⟩ := exists_stabilizer_chart hT hM (x : M)
  have hfinS : ∀ K : Subgroup T, Cech.Finitistic (fixedPoints K M) := fun K =>
    hfin.subtype_of_isClosed (isClosed_fixedPoints_subgroup K)
  suffices H : ∀ k, ∀ S : Subgroup T,
      (∀ q, q.Prime → Cech.IsModCohomologyDisk q (fixedPoints S M) ∅ 0) →
      Module.finrank ℝ (chartFix ρ S) = k → ∀ Q : ℕ → Subgroup T,
      (∀ i, IsClosed (Q i : Set T)) → LowerConverges Q univ →
      ∀ᶠ i in atTop, fixedPoints ↥(Q i ⊔ S) M = fixedPoints T M from
    H _ S hS rfl Q hQc hQ
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S hS hk Q hQc hQ
  by_contra hev
  obtain ⟨φ, hφ, hφne⟩ := extraction_of_frequently_atTop (not_eventually.1 hev)
  by_cases hbase : chartFix ρ ⊤ = chartFix ρ S
  · have hFS : fixedPoints ↥(⊤ : Subgroup T) M = fixedPoints S M := by
      refine fixedPoints_eq_of_eventually hT hM (fixedPoints_subgroup_antitone le_top)
        (isPreconnected_of_isModCohomologyDisk Nat.prime_two
          (by rw [fixedPoints_top_subgroup]; exact hgoodT 2 Nat.prime_two))
        (isPreconnected_of_isModCohomologyDisk Nat.prime_two (hS 2 Nat.prime_two)) (hxK ⊤) ?_
      filter_upwards [hU.mem_nhds hxU] with z hz hzS
      exact (hf ⊤ (hstab _) ⟨z, hz⟩).2 (hbase ▸ (hf S (hstab _) ⟨z, hz⟩).1 hzS)
    apply hφne 0
    rw [fixedPoints_subgroup_sup, ← hFS, fixedPoints_top_subgroup]
    exact inter_eq_right.2 fun z hz g => hz g
  obtain ⟨χ, hχ, hχs, hχW⟩ := exists_character_chartFix hx hρ hbase
  obtain ⟨ψ, p, P, R, hψ, hP, hRc, hRconn, hPR, r, hrR, hχr⟩ :=
    exists_lowerConverges_torus hT hχ hχs (fun i => hQc (φ i)) (hQ.comp hφ)
  have hS' := hgoodsup R hRc hRconn S hS
  have hlt : Module.finrank ℝ (chartFix ρ (R ⊔ S)) < k := by
    rw [← hk]
    refine Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (chartFix_antitone ρ le_sup_right) fun heq => ?_)
    obtain ⟨w, hw, hrw⟩ := hχW r hχr
    rw [← heq, mem_chartFix] at hw
    exact hrw (hw ⟨r, hx r⟩ (le_sup_left (α := Subgroup T) hrR))
  have hIH := ih _ hlt (R ⊔ S) hS' rfl (fun i => Q (φ (ψ i))) (fun i => hQc _)
    ((hQ.comp hφ).comp hψ)
  obtain ⟨U', hU', hev'⟩ := eventually_le_stabilizer_of_lowerConverges hT hM hPR (x : M)
  have hstep : ∀ᶠ i in atTop,
      fixedPoints ↥(Q (φ (ψ i)) ⊔ S) M = fixedPoints ↥(Q (φ (ψ i)) ⊔ (R ⊔ S)) M := by
    filter_upwards [hev'] with i hi
    have := Fact.mk (hP i).1
    have := (hP i).2.1
    refine fixedPoints_sup_eq_of_le (hP i).2.2.2 le_sup_right
      (fixedPoints_eq_of_eventually hT hM
        (fixedPoints_subgroup_antitone (sup_le_sup_left le_sup_right _))
        (isPreconnected_of_isModCohomologyDisk (hP i).1
          (isModCohomologyDisk_fixedPoints_sup (P i) (R ⊔ S) (hP i).2.2.1 (hS' _ (hP i).1)
            (hfinS _)))
        (isPreconnected_of_isModCohomologyDisk (hP i).1
          (isModCohomologyDisk_fixedPoints_sup (P i) S (hP i).2.2.1 (hS _ (hP i).1)
            (hfinS _))) (hxK _) ?_).symm
    filter_upwards [hU'] with z hz hzK
    rw [mem_fixedPoints_subgroup_iff] at hzK ⊢
    have hPz := le_sup_left.trans hzK
    exact sup_le hPz (sup_le (hi z hz hPz) (le_sup_right.trans hzK))
  obtain ⟨i, hi1, hi2⟩ := (hIH.and hstep).exists
  exact hφne (ψ i) (hi2.trans hi1)

end Torus

/-! ### Lemma IV.1.4, Theorem IV.1.3 and Corollary IV.1.5 -/

section Main

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G] {M : Type u}
  [TopologicalSpace M] [T2Space M] [MulAction G M] [ContinuousSMul G M]

omit [MulAction G M] [ContinuousSMul G M] in
/-- A paracompact manifold that is mod `p` acyclic for some prime `p` is finitistic. -/
theorem finitistic_of_isModCohomologyDisk {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [ParacompactSpace M] {p : ℕ} (hp : p.Prime)
    (h : Cech.IsModCohomologyDisk p M ∅ 0) : Cech.Finitistic M := by
  have := Fact.mk hp
  have := Cech.IsModCohomologyDisk.connectedSpace p h
  exact Cech.finitistic_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) M

/-- **Lemma IV.1.4** (Bredon, *Introduction to Compact Transformation Groups*, Lemma IV.1.4,
p. 173). Let a compact commutative Lie group `G` act locally smoothly on a paracompact manifold
`M` modelled on `ℝⁿ` which is mod `p` acyclic for every prime `p`, and let `P i` be subgroups of
`G` converging to `G`: every nonempty open subset of `G` meets `P i` for all large `i`. Then
`M^{P i} = M^G` for all large `i`; in particular the fixed sets `M^{P i}` are eventually equal. -/
theorem eventually_fixedPoints_eq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsLocallySmooth G M) {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [ParacompactSpace M]
    (hacyc : ∀ p, p.Prime → Cech.IsModCohomologyDisk p M ∅ 0) {P : ℕ → Subgroup G}
    (hP : LowerConverges P univ) :
    ∀ᶠ i in atTop, fixedPoints (P i) M = fixedPoints G M := by
  have := hG.isTopologicalGroup
  have hfin := finitistic_of_isModCohomologyDisk (n := n) Nat.prime_two (hacyc 2 Nat.prime_two)
  set T := Subgroup.connectedComponentOfOne G
  have hTo : IsOpen (T : Set G) := hG.isOpen_connectedComponent 1
  have hTc : IsClosed (T : Set G) := isClosed_connectedComponent
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTc.isCompact
  have : ConnectedSpace T :=
    isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := (1 : G)))
  have hTL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG T hTc
  have hMT := IsLocallySmooth.subgroup hG hM T hTc
  let Q : ℕ → Subgroup T := fun i => (P i).topologicalClosure.subgroupOf T
  have hQc : ∀ i, IsClosed (Q i : Set T) := fun i => by
    rw [Subgroup.coe_subgroupOf]
    exact (Subgroup.isClosed_topologicalClosure _).preimage continuous_subtype_val
  have hQ : LowerConverges Q univ := by
    rintro g - W hW
    obtain ⟨W', hW', hW'W⟩ := (mem_nhds_subtype _ _ _).1 hW
    filter_upwards [hP g (mem_univ _) _ (inter_mem hW' (hTo.mem_nhds g.2))] with i
      ⟨y, hyP, hyW, hyT⟩
    exact ⟨⟨y, hyT⟩, (P i).le_topologicalClosure hyP, hW'W hyW⟩
  have hbot : ∀ q, q.Prime →
      Cech.IsModCohomologyDisk q (fixedPoints ↥(⊥ : Subgroup T) M) ∅ 0 := by
    intro q hq
    rw [fixedPoints_subgroup_bot]
    exact (hacyc q hq).of_homeomorph (Homeomorph.Set.univ M).symm (by simp)
  have hML := eventually_fixedPoints_sup_eq_of_connectedSpace hTL hMT (n := n) hfin hbot hQc hQ
  have : Finite (G ⧸ T) := Subgroup.quotient_finite_of_isOpen T hTo
  have hcos : ∀ᶠ i in atTop, ∀ ζ : G ⧸ T,
      ((P i : Set G) ∩ {y | (Quotient.out ζ)⁻¹ * y ∈ T}).Nonempty := by
    refine eventually_all.2 fun ζ => hP (Quotient.out ζ) (mem_univ _) _ ?_
    refine (hTo.preimage (continuous_const.mul continuous_id :
      Continuous fun y : G => (Quotient.out ζ)⁻¹ * y)).mem_nhds ?_
    change (Quotient.out ζ)⁻¹ * Quotient.out ζ ∈ T
    rw [inv_mul_cancel]
    exact one_mem T
  filter_upwards [hML, hcos] with i h1 h2
  ext z
  refine ⟨fun hz g => ?_, fun hz g => hz g⟩
  have hcl : (P i).topologicalClosure ≤ stabilizer G z :=
    Subgroup.topologicalClosure_minimal _ (mem_fixedPoints_subgroup_iff.1 hz)
      (isClosed_stabilizer_of_continuousSMul (G := G) z)
  have hzQ : z ∈ fixedPoints ↥(Q i ⊔ ⊥) M := by
    rw [sup_bot_eq]
    rintro ⟨q, hq⟩
    exact hcl hq
  rw [h1] at hzQ
  have hT : ∀ t ∈ T, t • z = z := fun t ht => hzQ ⟨t, ht⟩
  set ζ : G ⧸ T := QuotientGroup.mk g
  obtain ⟨y, hyP, hyT⟩ := h2 ζ
  have hgT : (Quotient.out ζ)⁻¹ * g ∈ T :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' ζ)
  have hg : g = y * ((Quotient.out ζ)⁻¹ * y)⁻¹ * ((Quotient.out ζ)⁻¹ * g) := by group
  rw [hg, mul_smul, mul_smul, hT _ hgT, hT _ (inv_mem hyT)]
  exact hz ⟨y, hyP⟩

/-- **Theorem IV.1.3** (Bredon, *Introduction to Compact Transformation Groups*, Theorem IV.1.3,
p. 173). A locally smooth action of a compact commutative Lie group `G` (for instance a toral
group) on a paracompact manifold `M` modelled on `ℝⁿ` which is mod `p` acyclic for every prime
`p` has only finitely many orbit types. -/
theorem finite_image_orbitTypeOf_of_isModCohomologyDisk
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsLocallySmooth G M) {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ParacompactSpace M]
    (hacyc : ∀ p, p.Prime → Cech.IsModCohomologyDisk p M ∅ 0) :
    (orbitTypeOf G '' (univ : Set M)).Finite := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := secondCountableTopology_of_isFiniteDimRealLieGroup hG
  suffices hfin : (range fun x : M => stabilizer G x).Finite by
    refine (hfin.image OrbitType.mk).subset ?_
    rintro _ ⟨x, -, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, rfl⟩
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  let H : ℕ → Subgroup G := fun i => (e i : Subgroup G)
  choose x hx using fun i => (e i).2
  have hHx : ∀ i, stabilizer G (x i) = H i := hx
  have hHc : ∀ i, IsClosed (H i : Set G) := fun i => by
    rw [← hHx]
    exact isClosed_stabilizer_of_continuousSMul (G := G) (x i)
  obtain ⟨ψ, L, hψ, hLc, hlow, hup⟩ := exists_subseq_lowerConverges H hHc
  -- `H (ψ i) ⊆ L` for large `i` (Corollary II.5.6)
  obtain ⟨W, hW, -, hWK⟩ := subconjugateNear_of_isFiniteDimRealLieGroup hG L hLc univ univ_mem
  have hle : ∀ᶠ i in atTop, H (ψ i) ≤ L := by
    have hO : IsOpen (interior W * (L : Set G)) := isOpen_interior.mul_right
    have hLO : (L : Set G) ⊆ interior W * (L : Set G) := fun l hl =>
      ⟨1, mem_interior_iff_mem_nhds.2 hW, l, hl, one_mul l⟩
    filter_upwards [hup _ hO hLO] with i hi
    obtain ⟨u, -, hu⟩ := hWK (H (ψ i)) (hi.trans (Set.mul_subset_mul_right interior_subset))
    intro h hh
    refine hu ⟨h, hh, ?_⟩
    simp [mul_assoc]
  -- Lemma IV.1.4 for `L`
  have hLL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG L hLc
  have : CompactSpace L := isCompact_iff_compactSpace.mp hLc.isCompact
  have hML := IsLocallySmooth.subgroup hG hM L hLc
  let Q : ℕ → Subgroup L := fun i => (H (ψ i)).subgroupOf L
  have hQ : LowerConverges Q univ := by
    rintro g - W' hW'
    obtain ⟨W'', hW'', hW''W⟩ := (mem_nhds_subtype _ _ _).1 hW'
    filter_upwards [hlow g g.2 W'' hW'', hle] with i ⟨y, hyH, hyW⟩ hiL
    exact ⟨⟨y, hiL hyH⟩, hyH, hW''W hyW⟩
  have h14 := eventually_fixedPoints_eq hLL hML (n := n) hacyc hQ
  have hFH : ∀ᶠ i in atTop, fixedPoints (H (ψ i)) M = fixedPoints L M := by
    filter_upwards [h14, hle] with i hi hiL
    rw [← hi]
    ext z
    exact ⟨fun hz q => hz ⟨q.1, q.2⟩, fun hz h => hz ⟨⟨h.1, hiL h.2⟩, h.2⟩⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hFH
  have hxH : ∀ i, x i ∈ fixedPoints (H i) M := fun i =>
    mem_fixedPoints_subgroup_iff.2 (hHx i).ge
  have h1 : H (ψ (N + 1)) ≤ H (ψ N) := by
    rw [← hHx (ψ N)]
    refine mem_fixedPoints_subgroup_iff.1 ?_
    rw [hN (N + 1) (by omega), ← hN N le_rfl]
    exact hxH _
  have h2 : H (ψ N) ≤ H (ψ (N + 1)) := by
    rw [← hHx (ψ (N + 1))]
    refine mem_fixedPoints_subgroup_iff.1 ?_
    rw [hN N le_rfl, ← hN (N + 1) (by omega)]
    exact hxH _
  have := hψ.injective (e.injective (Subtype.ext (le_antisymm h2 h1)))
  omega

/-- **Corollary IV.1.5, mod `p` form** (Bredon, *Introduction to Compact Transformation Groups*,
Corollary IV.1.5, p. 174). Let a toral group `G` (a compact connected commutative Lie group) act
locally smoothly on a paracompact manifold `M` modelled on `ℝⁿ`. If `M` is mod `p` acyclic, then
so is `M^G`. -/
theorem isModCohomologyDisk_fixedPoints_of_connectedSpace [ConnectedSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsLocallySmooth G M) {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ParacompactSpace M] {p : ℕ}
    [hp : Fact p.Prime] (h : Cech.IsModCohomologyDisk p M ∅ 0) :
    Cech.IsModCohomologyDisk p (fixedPoints G M) ∅ 0 := by
  have := hG.isTopologicalGroup
  have hfin := finitistic_of_isModCohomologyDisk (n := n) hp.out h
  have hbot : Cech.IsModCohomologyDisk p (fixedPoints ↥(⊥ : Subgroup G) M) ∅ 0 := by
    rw [fixedPoints_subgroup_bot]
    exact h.of_homeomorph (Homeomorph.Set.univ M).symm (by simp)
  have := isModCohomologyDisk_fixedPoints_torus_sup hG hM (n := n) hfin (R := ⊤) (by simp)
    (by simpa using isConnected_univ) hbot
  rwa [sup_bot_eq, fixedPoints_top_subgroup] at this

end Main

end TopComb
